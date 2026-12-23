import Canon.Lemmas.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Section
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Drawn.Reading
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Marking.Join
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Marking.Rim
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Marking.Word
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Moved
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.PuncturedReading
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.FrameChange.Frames
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.DualGenerators

/-!
# The model of a layout

A layout on a line of a closed surface of positive genus, in which a chart about the basepoint
draws small discs as the outsides of large circles, carries a model for the grading.  Its disc is
such a chart disc, the zeros of the section lie in a smaller one, and the marking is the inverse
of the generators of the layout, read at the rim of the smaller disc.  The diffeomorphisms that
fix the disc act on this marking through their reading, so they move the classes of the circles by
its matrix and shift the windings by four times the crossed homomorphism; and the layout reads
the marking as words in the sides.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.exists_gradingModel`: the model.
-/

open Set Function Metric Topology FundamentalGroup

open HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.IND

open FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore (Aut omega)

open FurtherProofs.DInvariant.Surface.Johnson (genA genB wordStabilizer)

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {n : ℕ}

/-- The turns of a circle of a family run backwards. -/
private theorem circleTurning_backwards {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {g : Fin n → Circle → S} {σ : S → ℂ} (hg : IsCurveFamily g)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    (hσ0 : ∀ k t, σ (g k t) ≠ 0) (k : Fin n) :
    circleTurning σ (fun t => g k t⁻¹) = -circleTurning σ (g k) := by
  have h := circleTurning_orient (ε := fun _ : Fin n => false) hg hσ hσ0 k
  rw [show orient (fun _ => false) g k = fun t => g k t⁻¹ from
    funext fun t => by simp [orient]] at h
  simpa [signOf] using h

/-- **The model of a layout**: if a chart about the basepoint draws its small discs as the outsides
of large circles, the layout and its stems carry a model for the grading, with a drawn reading and
a round disc. -/
theorem LineLayout.exists_gradingModel {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [NeZero n] {z : S} {D : Set S} {a b : Fin n → Circle → S}
    {stem : Fin n → ℝ → S} {β : Fin n → ℝ} (L : LineLayout z D a b stem β)
    (hS : Surface.IsOfType S n 0 0) {R₁ : ℝ} (hR₁ : 0 < R₁)
    (htgt₁ : closedBall (chartAt ℂ z z) R₁ ⊆ (chartAt ℂ z).target)
    (hfar₁ : ∀ r ≤ R₁, ∀ x ∈ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r, x ≠ z →
      x ∈ cutDomain z a ∧ r⁻¹ ≤ ‖L.draw x‖)
    (hrim₁ : ∀ r, 0 < r → r ≤ R₁ → ∀ u : Circle,
      ‖L.draw ((chartAt ℂ z).symm (chartAt ℂ z z + r * u))‖ = r⁻¹)
    (hmem₁ : ∀ r, 0 < r → ∀ x ∈ cutDomain z a, r⁻¹ ≤ ‖L.draw x‖ →
      x ∈ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r)
    (hstem : ∀ i, Continuous (stem i)) (hstem₀ : ∀ i t, t ≤ 0 → stem i t = z)
    (hstem₁ : ∀ i t, 1 ≤ t → stem i t = a i (Circle.exp (β i)))
    (hstemz : ∀ i t, 0 < t → stem i t ≠ z) (hstema : ∀ i t, t < 1 → stem i t ∉ ⋃ j, range (a j))
    (hthin : ∀ i, interior (range (stem i)) = ∅)
    (htan : ∀ i, IsTangentTo (range (stem i)) (a i (Circle.exp (β i)))
      (velocity (a i) (Circle.exp (β i))))
    (hleft : ∀ i, ArrivesSide 1 (stem i) (a i) (β i)) {v : ℂ} (hv : v ≠ 0)
    (hstart : ∀ i, IsTangentTo (range (stem i)) z v) :
    ∃ M : GradingModel n, Nonempty M.DrawnReading ∧ M.HasRoundDisc := by
  have : CompactSpace S := hS.compactSpace
  have : ConnectedSpace S := hS.connectedSpace
  have : Nonempty S := ⟨z⟩
  set c := chartAt ℂ z with hc
  obtain ⟨τ, hτ, hdual⟩ := L.exists_dual_generators
  set Φ := L.generators hτ with hΦ
  have hinj : ∀ i, Injective (L.circleBack i) := fun i s t e => inv_injective
    ((L.circle_attaching.1 i).isEmbedding.injective (congrArg Subtype.val e))
  have hC : ∀ i, Subtype.val '' range (L.circleBack i) = range (a i) := fun i => by
    rw [← range_comp]
    exact inv_surjective.range_comp (a i)
  obtain ⟨δ, hδ, -, hdisj, hmark⟩ := L.exists_rimMarking hS Φ (L.generators_surfaceRelator hτ)
    (fun k => ⟨L.sideLasso k, (L.generators_sideWord hτ k).symm⟩) L.circleBack hinj hC
    (L.representsLoop_generators hτ)
  -- the radii
  have hout0 := L.outer_pos
  set R := min (min δ R₁) (L.outer + 1)⁻¹ with hR
  have hR0 : 0 < R := lt_min (lt_min hδ hR₁) (by positivity)
  have hRδ : R ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hR1 : R ≤ R₁ := (min_le_left _ _).trans (min_le_right _ _)
  set r := R / 2 with hr
  set r₀ := R / 4 with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  have hr₀r : r₀ < r := by rw [hr, hr₀]; linarith
  have hrR : r < R := by rw [hr]; exact half_lt_self hR0
  have hr₀R : r₀ ≤ R₁ := (hr₀r.trans hrR).le.trans hR1
  have hout : L.outer < r⁻¹ ∧ L.far < r⁻¹ ∧ r⁻¹ < r₀⁻¹ := by
    have h1 : L.outer + 1 ≤ r⁻¹ := by
      rw [le_inv_comm₀ (by positivity) (by positivity)]
      exact hrR.le.trans (min_le_right _ _)
    have ho : L.outer = L.far + 1 := rfl
    exact ⟨(lt_add_of_pos_right _ zero_lt_one).trans_le h1, by linarith, inv_strictAnti₀ hr₀0 hr₀r⟩
  have htgt : closedBall (c z) R ⊆ c.target :=
    (closedBall_subset_closedBall hR1).trans htgt₁
  -- the discs
  set W : Set S := c.symm '' closedBall (c z) r₀ with hW
  set W' : Set S := c.symm '' closedBall (c z) r with hW'
  have hWW : W ⊆ W' := image_mono (closedBall_subset_closedBall hr₀r.le)
  have hnhds : W ∈ 𝓝 z := Filter.mem_of_superset
    ((c.isOpen_image_symm_of_subset_target isOpen_ball
      ((ball_subset_closedBall.trans
        (closedBall_subset_closedBall (hr₀r.trans hrR).le)).trans htgt)).mem_nhds
      ⟨c z, mem_ball_self hr₀0, c.left_inv (mem_chart_source ℂ z)⟩)
    (image_mono ball_subset_closedBall)
  have hsub : closedBall (c z) r ⊆ c.target :=
    (closedBall_subset_closedBall hrR.le).trans htgt
  have hoff : ∀ i, Disjoint (range (a i) ∪ range (b i))
      (c.symm '' closedBall (c z) R) := fun i =>
    (hdisj i).mono_right (image_mono (closedBall_subset_closedBall hRδ))
  have hW'R : W' ⊆ c.symm '' closedBall (c z) R := image_mono (closedBall_subset_closedBall hrR.le)
  have hfar : ∀ x ∈ W, x ≠ z → x ∈ cutDomain z a ∧ r₀⁻¹ ≤ ‖L.draw x‖ := fun x hx h =>
    hfar₁ r₀ hr₀R x hx h
  -- the rim and the marking
  have hu : ∀ u : Circle, c z + r₀ * u ∈ closedBall (c z) r₀ := fun u => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hr₀0.le]
  have hrimne : ∀ u : Circle, c.symm (c z + r₀ * u) ≠ z := fun u e => by
    have h := c.symm.injOn (hsub (closedBall_subset_closedBall hr₀r.le (hu u)))
      (mem_chart_target ℂ z) (e.trans (c.left_inv (mem_chart_source ℂ z)).symm)
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr₀0.ne') (Circle.coe_ne_zero u) (add_eq_left.1 h)
  obtain ⟨rim, hrim⟩ : ∃ rim : C(Circle, ↥({z}ᶜ : Set S)),
      ∀ u, (rim u : S) = c.symm (c z + r₀ * u) :=
    ⟨⟨fun u => ⟨_, hrimne u⟩, (c.continuousOn_symm.comp_continuous (by fun_prop) fun u =>
      hsub (closedBall_subset_closedBall hr₀r.le (hu u))).subtype_mk _⟩, fun u => rfl⟩
  obtain ⟨Rm, -, rfl, p, k, E, hk, hE, hrel, -⟩ :=
    hmark r₀ hr₀0 ((hr₀r.trans hrR).le.trans hRδ) rim hrim
  have hnorm : ∀ u, ‖(Rm u : ℂ)‖ = r₀⁻¹ := fun u => by
    rw [← (L.surfaceMap_mem (Rm u)).2, show L.surfaceMap (Rm u) = L.surfaceMap.comp Rm u from rfl,
      hrim u]
    exact hrim₁ r₀ hr₀0 hr₀R u
  -- the section
  obtain ⟨σ, zeros, sign, hσ, hzeros, hin, hsimple, hsum, hturnA, hturnB⟩ :=
    exists_windingSection hS L.circle_attaching L.dual_attaching L.isDualPair (fun _ => 0)
      (fun _ => 4) hnhds
  have hzero : ∀ q, σ q = 0 → W ∈ 𝓝 q := fun q hq =>
    mem_interior_iff_mem_nhds.1 (hin q ((hzeros q).1 hq)).1
  have hzfar : ∀ x, σ x = 0 → x ∈ cutDomain z a ∧ r₀⁻¹ ≤ ‖L.draw x‖ := fun x hx =>
    hfar x (mem_of_mem_nhds (hzero x hx)) (hin x ((hzeros x).1 hx)).2.1
  have hne : ∀ j t, σ (Sum.elim a b j t) ≠ 0 := fun j t e => by
    have h := (hin _ ((hzeros _).1 e)).2.2
    rcases j with i | i
    exacts [h.1 (mem_iUnion.2 ⟨i, t, rfl⟩), h.2 (mem_iUnion.2 ⟨i, t, rfl⟩)]
  -- the circles of the generators
  set circ : Fin n ⊕ Fin n → C(Circle, ↥({z}ᶜ : Set S)) :=
    Sum.elim L.circleBack L.dualBack with hcirc
  have hoffW : ∀ j t, (circ j t : S) ∉ W := fun j t h => by
    rcases j with i | i
    exacts [disjoint_left.1 (hoff i) (.inl ⟨t⁻¹, rfl⟩) (hW'R (hWW h)),
      disjoint_left.1 (hoff i) (.inr ⟨t⁻¹, rfl⟩) (hW'R (hWW h))]
  have hemb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun t => (circ j t : S) := by
    rintro (i | i)
    exacts [(L.circle_attaching.1 i).comp_diffeomorph circleReversal,
      (L.dual_attaching.1 i).comp_diffeomorph circleReversal]
  have hone : ∀ {g : Fin n → Circle → S}, IsAttachingFamily g z → ∀ i,
      IsPreconnected (range fun t => g i t⁻¹)ᶜ := fun {g} hg i => by
    rw [show range (fun t => g i t⁻¹) = range (g i) from inv_surjective.range_comp _]
    obtain ⟨hs, hd, hconn, -⟩ := hg
    refine hconn.subset_closure
      (compl_subset_compl.2 (subset_iUnion_of_subset i subset_rfl)) ?_
    rw [Manifold3.circleSet, (FloerAnalysis.dense_compl_iUnion_range
      (Diag.isCurveFamily_of_isSmoothEmbedding hs hd)).closure_eq]
    exact subset_univ _
  have hconn : ∀ j, IsPreconnected (range fun t => (circ j t : S))ᶜ := by
    rintro (i | i)
    exacts [hone L.circle_attaching i, hone L.dual_attaching i]
  have hloop : ∀ (w : FreeGroup (Fin n ⊕ Fin n)) (γ : C(Circle, ↥({z}ᶜ : Set S))),
      RepresentsLoop (Φ w) γ → RepresentsLoop (E.symm w) γ := fun w γ h => by
    rw [E.symm_apply_eq.2 (hE w).symm]
    refine (representsLoop_mulEquivOfPath_iff (p.map L.surfaceMap.continuous)).1 ?_
    exact (congrArg (fun y => RepresentsLoop y γ)
      ((fundamentalGroupMulEquivOfPath (p.map L.surfaceMap.continuous)).apply_symm_apply (Φ w))).mpr h
  have hword : ∀ j, RepresentsLoop (E.symm (FreeGroup.of j)) (circ j) := by
    rintro (i | i)
    exacts [hloop _ _ (L.representsLoop_generators hτ i), hloop _ _ (hdual i)]
  have hA : ∀ i, circleTurning σ (fun t => (circ (.inl i) t : S)) = 0 := fun i =>
    (circleTurning_backwards L.circle_attaching.isCurveFamily hσ (fun i => hne (.inl i)) i).trans
      (by rw [hturnA, neg_zero])
  have hB : ∀ i, circleTurning σ (fun t => (circ (.inr i) t : S)) = -4 := fun i =>
    (circleTurning_backwards L.dual_attaching.isCurveFamily hσ (fun i => hne (.inr i)) i).trans
      (by rw [hturnB])
  obtain ⟨ρ, hact, hmul, hshift⟩ := exists_puncturedReading hS hr₀0 (hr₀r.trans hrR) htgt hrim hk
    E hrel hσ hzero hoffW hemb hconn hword hA hB fun i j hi hj => by
      have h1 : 1 < n := hj ▸ j.2
      obtain ⟨γ, hγ, hγin, hγc, hγw, hγt⟩ := L.exists_joinCircle h1 hσ
        (fun x hx => ⟨(hzfar x hx).1, (hout.1.trans hout.2.2).trans_le (hzfar x hx).2⟩) hturnA
      refine ⟨γ, fun t h => ?_, hγ, hγc, hloop _ _ ?_, hγt⟩
      · have hne : (γ t : S) ≠ z := (γ t).2
        exact (hfar _ h hne).2.not_gt ((hγin t).2.trans_le (hout.1.le.trans hout.2.2.le))
      · obtain rfl : i = 0 := Fin.ext hi
        obtain rfl : j = ⟨1, h1⟩ := Fin.ext hj
        rw [map_mul, L.generators_genA hτ, L.generators_genA hτ, ← map_mul, L.sideLasso_zero,
          L.spanA_mul_sideLasso (by simp)]
        exact hγw
  have hfix : fixedSubgroup S W' ⊆ fixedSubgroup S W := fun s hs =>
    ⟨hs.1, hs.2.mono hWW⟩
  have hzW : z ∈ W' := hWW (mem_of_mem_nhds hnhds)
  have hx₀ : (L.surfaceMap (Rm 1) : S) ∈ W := ⟨_, hu 1, (hrim 1).symm⟩
  have hpun : ∀ s ∈ fixedSubgroup S W', ∃ g : C(↥({z}ᶜ : Set S),
      ↥({z}ᶜ : Set S)), (∀ x, (g x : S) = s x) ∧
        g (L.surfaceMap (Rm 1)) = L.surfaceMap (Rm 1) := fun s hs =>
    ⟨⟨fun x => ⟨s x, fun h => x.2 (s.injective (h.trans (hs.2 hzW).symm))⟩,
      (s.continuous.comp continuous_subtype_val).subtype_mk _⟩, fun _ => rfl,
      Subtype.ext (hs.2 (hWW hx₀))⟩
  have hdeg : ∀ s ∈ fixedSubgroup S W', ∀ (e : Fin n ⊕ Fin n → C(Circle, S)),
      (∀ j, ⇑(e j) = Sum.elim a b j) → ∀ j (u : Bruschlinsky.H1 S),
        Bruschlinsky.degree ((⟨s, s.continuous⟩ : C(S, S)).comp (e j)) u =
          ∑ i, FiniteTypeFoundations.MoritaCore.classMatrix (ρ s : Aut n) i j *
            Bruschlinsky.degree (e i) u := by
    intro s hs e he j u
    obtain ⟨g, hg, hgx⟩ := hpun s hs
    refine degree_moved_of_marking (ι := ⟨Subtype.val, continuous_subtype_val⟩) E
      ⟨s, s.continuous⟩ g (ContinuousMap.ext hg) (ρ s : Aut n) (fun w γ h => ?_) circ hword e
      (fun j t => ?_) j u
    · rw [show E.symm ((ρ s : Aut n) w) = mapOfEq g hgx (E.symm w) by
        rw [MulEquiv.symm_apply_eq, ← hact s (hfix hs) g hg hgx, E.apply_symm_apply],
        mapOfEq_eq_mulEquivOfPath]
      exact (representsLoop_mulEquivOfPath_iff _).2 (h.map g)
    · rw [he]
      rcases j with i | i
      all_goals exact congrArg _ (inv_inv t).symm
  have hturns : ∀ s ∈ fixedSubgroup S W', ∀ j,
      loopTurns (shiftRatio s σ ∘ Sum.elim a b j) =
        4 * omega (windingCrossed (ρ s)) (Pi.single j 1) := by
    intro s hs j
    have hfz : IsFixedNearZeros s σ := isFixedNearZeros_of_eqOn hzero (hfix hs).2
    have hf : Continuous (shiftRatio s σ ∘ fun t => (circ j t : S)) :=
      (continuous_shiftRatio hσ hfz).comp (continuous_subtype_val.comp (circ j).continuous)
    have h := hshift s (hfix hs) j
    rw [show shiftRatio s σ ∘ Sum.elim a b j =
        fun t => (shiftRatio s σ ∘ fun t => (circ j t : S)) t⁻¹ by
      funext t
      rcases j with i | i
      · exact congrArg (fun x => shiftRatio s σ (a i x)) (inv_inv t).symm
      · exact congrArg (fun x => shiftRatio s σ (b i x)) (inv_inv t).symm,
      loopTurns_comp_inv hf (fun t => shiftRatio_ne_zero (fun q => hs.1 q (mem_univ q)) hfz _), h]
    exact neg_eq_iff_eq_neg.2 (neg_mul _ _)
  have hdm : W' ∈ 𝓝 z := Filter.mem_of_superset hnhds hWW
  have hdc : IsClosed W' := ((isCompact_closedBall (c z) r).image_of_continuousOn
    (c.continuousOn_symm.mono hsub)).isClosed
  have hdp : IsPathConnected W' :=
    ((convex_closedBall (c z) r).isPathConnected ⟨c z, mem_closedBall_self (by positivity)⟩).image'
      (c.continuousOn_symm.mono hsub)
  have hdoff : ∀ i, Disjoint W' (range (a i)) ∧ Disjoint W' (range (b i)) := fun i =>
    ⟨((hoff i).mono subset_union_left hW'R).symm, ((hoff i).mono subset_union_right hW'R).symm⟩
  have hzsub : (zeros : Set S) ⊆ interior W' := fun q hq => interior_mono hWW (hin q hq).1
  have htrans : ∀ s ∈ fixedSubgroup S W', ∀ t ∈ fixedSubgroup S W',
      ρ (t.trans s) = ρ s * ρ t := fun s hs t ht => hmul s (hfix hs) t (hfix ht)
  -- the drawing and the marking
  have hlt : ∀ q, ‖L.centre q‖ + L.radius q < r⁻¹ := fun q => (L.lt_far q).trans hout.2.1
  have hmem : ∀ x ∈ cutDomain z a, r⁻¹ ≤ ‖L.draw x‖ → x ∈ W' := fun x hx h =>
    hmem₁ r (by positivity) x hx h
  have hzdraw : ∀ x ∈ cutDomain z a, σ x = 0 → r⁻¹ < ‖L.draw x‖ := fun x _ h =>
    hout.2.2.trans_le (hzfar x h).2
  have hinward : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, r⁻¹ ≤ ‖L.draw (L.track i u)‖ →
      ∀ t ∈ Ioo 0 u, ‖L.draw (L.track i u)‖ < ‖L.draw (L.track i t)‖ := fun i u hu h =>
    L.track_inward i u hu (hout.2.1.le.trans h)
  have horigin : r⁻¹ < ‖(L.widen (Rm 1) : ℂ)‖ := (hnorm 1).symm ▸ hout.2.2
  have hmap : ∀ s ∈ fixedSubgroup S W',
      ∀ l l' : Path (L.surfaceMap (Rm 1)) (L.surfaceMap (Rm 1)),
        (∀ t, (l' t : S) = s (l t : S)) →
          E (fromPath (Path.Homotopic.Quotient.mk l')) =
            (ρ s : Aut n) (E (fromPath (Path.Homotopic.Quotient.mk l))) := fun s hs l l' h => by
    obtain ⟨g, hg, hgx⟩ := hpun s hs
    refine Eq.trans ?_ (hact s (hfix hs) g hg hgx _).symm
    refine congrArg E ?_
    rw [mapOfEq_apply]
    exact congrArg (fun q => fromPath (Path.Homotopic.Quotient.mk q))
      (Path.ext (funext fun t => Subtype.ext ((h t).trans (hg _).symm)))
  obtain ⟨word, hmw, hexp, hrimw, hexw⟩ := L.exists_wordReading (Rm 1) p E.toMonoidHom fun k =>
    (congrArg (fun y => E ((fundamentalGroupMulEquivOfPath
      (p.map L.surfaceMap.continuous)).symm y)) (L.generators_sideWord hτ k).symm).trans
      (hE (sideWord k))
  let C : CutDrawing z W' a σ stem β := { L.toCutDrawing with
    far := r⁻¹
    lt_far := hlt
    mem_of_far := hmem
    far_of_zero := hzdraw
    track_inward := hinward }
  let M : GradingModel n :=
    { Surface := S
      isOfType := hS
      base := z
      disc := W'
      disc_mem := hdm
      disc_closed := hdc
      disc_connected := hdp
      circle := a
      dual := b
      circle_attaching := L.circle_attaching
      dual_attaching := L.dual_attaching
      isDualPair := L.isDualPair
      intersection_eq_one := L.intersection_eq_one
      disc_off := hdoff
      sect := σ
      zeros := zeros
      sign := sign
      sect_continuous := hσ
      zero_iff := hzeros
      zeros_subset := hzsub
      zeros_simple := hsimple
      sum_sign := hsum
      turning_circle := hturnA
      turning_dual := hturnB
      baseAngle := β
      stem := stem
      stem_continuous := hstem
      stem_of_nonpos := hstem₀
      stem_of_one_le := hstem₁
      stem_ne_base := hstemz
      stem_off := hstema
      stem_thin := hthin
      stem_tangent := htan
      stem_left := hleft
      stemDir := v
      stemDir_ne_zero := hv
      stem_start := hstart
      reading := ρ
      reading_trans := htrans
      degree_moved := hdeg
      turns_shift := hturns }
  exact ⟨M, ⟨⟨C, L.widen (Rm 1), horigin, E.toMonoidHom, word, hmw, hexp, hrimw, hexw, hmap⟩⟩,
    r, R, by positivity, hrR, htgt, rfl⟩

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
