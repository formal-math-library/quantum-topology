/-
Admissible general position of β-circles against finitely many families of α-curves.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Curves
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension

/-!
# Positioning

On the surface of a bordered diagram an isotopy, fixed on a disc at the puncture, carries given
β-circles to circles that cross each of finitely many families of α-curves and make an admissible
diagram with each: fingers of the β-circles reach the basepoint side of the disc off all the
α-curves, and a translation puts them in general position.

## Main results

* `FloerTheory.BorderedMoves.exists_position`: the isotopy.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric Function HeegaardFloer BorderedFloer FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedMoves

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {r : ℝ}

/-- A smooth closed curve with the points and velocities of an arc outside a neighbourhood of
the puncture. -/
theorem AlphaCurves.exists_arcSubstitute (A : AlphaCurves H r) (i : Fin (2 * k))
    {V : Set H.Surface} (hV : IsOpen V) (hpV : H.puncture ∈ V) :
    ∃ b : Circle → H.Surface, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ b ∧
      ∀ s, A.arc i s ∉ V → b s = A.arc i s ∧ velocity b s = velocity (A.arc i) s := by
  obtain ⟨he, h1, hs, -⟩ := A.arc_spec.1 i
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1
    ((hV.preimage he.continuous).mem_nhds (show (1 : Circle) ∈ A.arc i ⁻¹' V by
      rw [mem_preimage, h1]; exact hpV))
  obtain ⟨ρ, hρ, hρ1, hρid⟩ := exists_circleMap_avoid_one (half_pos hδ)
  refine ⟨A.arc i ∘ ρ, fun s => (hs _ (hρ1 s)).1.comp s (hρ s), fun s hsV => ?_⟩
  have hfar : δ / 2 < dist (s : ℂ) 1 := by
    by_contra hle
    exact hsV (hδV (show dist (s : ℂ) ((1 : Circle) : ℂ) < δ by
      rw [Circle.coe_one]
      linarith [not_lt.1 hle]))
  have heq : A.arc i ∘ ρ =ᶠ[𝓝 s] A.arc i := by
    filter_upwards [(continuous_subtype_val.dist continuous_const).continuousAt.eventually
      (eventually_gt_nhds hfar)] with u hu
    exact congrArg (A.arc i) (hρid u hu.le)
  exact ⟨heq.eq_of_nhds, velocity_congr_of_eventuallyEq heq⟩

/-- The curves form a closed set. -/
theorem AlphaCurves.isClosed_points (A : AlphaCurves H r) : IsClosed A.points :=
  (isClosed_singleton.union (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (A.circle_spec.1 i).1.isEmbedding.continuous).isClosed)).union
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (A.arc_spec.1 i).1.continuous).isClosed)

/-- Disjoint circles have different sets of points. -/
theorem injective_range_of_pairwise_disjoint {S : Type*} {n : ℕ} {c : Fin n → Circle → S}
    (h : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    Injective fun i => range (c i) := fun i j (hij : range (c i) = range (c j)) => by
  by_contra hne
  exact disjoint_left.1 (h hne) (mem_range_self 1) (hij ▸ mem_range_self 1)

/-- **Positioning.**  An isotopy of the surface, fixed near the puncture, carries the β-circles
to circles that cross every family of α-curves, with an admissible diagram for each. -/
theorem exists_position (hr : r ∈ Ioc (0 : ℝ) 1) {σ : Type*} [Finite σ]
    (A : σ → AlphaCurves H r) (B : BetaCurves H r) :
    ∃ (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) (hsr : s ≤ r) (B' : BetaCurves H s),
      (∃ N ∈ 𝓝 H.puncture, ∃ Φ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) N,
        ∀ j, Φ.map 1 '' range (B.beta j) = range (B'.beta j)) ∧
      ∀ l, ∃ h : ((A l).shrink hs.1 hsr).Crosses B',
        (((A l).shrink hs.1 hsr).diagram B' hs h).IsAdmissible := by
  classical
  have : LocallyConnectedSpace H.Surface := ChartedSpace.locallyConnectedSpace ℂ H.Surface
  have : LocallyPathConnectedSpace H.Surface := ChartedSpace.locallyPathConnectedSpace ℂ H.Surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  set s : ℝ := r / 2 with hsdef
  have hs : s ∈ Ioc (0 : ℝ) 1 := ⟨half_pos hr.1, (half_le_self hr.1.le).trans hr.2⟩
  have hsr : s < r := half_lt_self hr.1
  obtain ⟨hp, hp0, htgt, -, -⟩ := H.endChart_spec
  have hball : closedBall (0 : ℂ) s ⊆ H.endChart.target :=
    htgt ▸ closedBall_subset_ball (hsr.trans_le hr.2)
  set D : Set H.Surface := H.endChart.symm '' closedBall (0 : ℂ) s with hD
  have hDc : IsClosed D := H.isClosed_image_closedBall (hsr.trans_le hr.2)
  have hDr : D ⊆ endDisc H r := image_mono (closedBall_subset_ball hsr)
  have hsD : endDisc H s ⊆ D := image_mono ball_subset_closedBall
  set Bset : Set H.Surface := ⋃ j, range (B.beta j) with hBset
  have hDβ : Disjoint D Bset := disjoint_left.2 fun x hx hxb => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxb
    exact disjoint_left.1 (B.circle_spec.1 j).2 hj (hDr hx)
  have hpD : H.puncture ∈ D := hsD (puncture_mem_endDisc hs.1)
  set w : H.Surface := H.endChart.symm (s : ℂ)
  have hsmem : (s : ℂ) ∈ closedBall (0 : ℂ) s := by
    simp [Complex.norm_real, abs_of_pos hs.1]
  have hwD : w ∈ D := mem_image_of_mem _ hsmem
  set O : Set H.Surface := (⋃ l, (A l).points)ᶜ with hO
  have hwO : w ∈ O := by
    simp only [hO, mem_compl_iff, mem_iUnion, not_exists]
    exact fun l => (A l).symm_ofReal_notMem_points hr.2 ⟨hs.1, hsr⟩
  have hOo : IsOpen O := (isClosed_iUnion_of_finite fun l => (A l).isClosed_points).isOpen_compl
  have hwD' : w ∈ closure Dᶜ := by
    have hin : Ioo s r ⊆ (fun u : ℝ => H.endChart.symm (u : ℂ)) ⁻¹' Dᶜ := by
      rintro u hu ⟨z, hz, he⟩
      have hut : (u : ℂ) ∈ H.endChart.target := by
        rw [htgt, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hs.1.trans hu.1)]
        exact hu.2.trans_le hr.2
      have h1 : z = (u : ℂ) := H.endChart.symm.injOn (hball hz) hut he
      rw [h1, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hs.1.trans hu.1)] at hz
      exact absurd hz (not_le.2 hu.1)
    refine closure_mono (image_subset_iff.2 hin) (ContinuousWithinAt.mem_closure_image
      (x := s) ?_ ?_)
    · exact (ContinuousAt.comp (g := H.endChart.symm) (H.endChart.continuousAt_symm (hball hsmem))
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    · rw [closure_Ioo hsr.ne]
      exact left_mem_Icc.2 hsr.le
  -- the fingers
  obtain ⟨F, hF⟩ := Isotopy.exists_cutFamily_of_circles (fun j => (B.circle_spec.1 j).1)
    B.circle_spec.2
  have hFu : F.union = Bset := by simp only [Isotopy.CutFamily.union, hBset, hF]
  have hFo : IsOpen F.unionᶜ := F.isClosed_union.isOpen_compl
  have hpre : IsPreconnected Bsetᶜ := by
    refine B.connected.isPreconnected.subset_closure (compl_subset_compl.2 subset_union_right) ?_
    rw [compl_union, inter_comm]
    exact (Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ)
      (finite_singleton H.puncture)).open_subset_closure_inter (hFu ▸ hFo)
  have hwb : w ∉ Bset := disjoint_left.1 hDβ hwD
  have hjoin : ∀ x, x ∉ F.union → JoinedIn F.unionᶜ w x := fun x hx =>
    (hFo.isConnected_iff_isPathConnected.1 ⟨⟨w, hFu ▸ hwb⟩, hFu ▸ hpre⟩).joinedIn w
      (hFu ▸ hwb) x hx
  have hT : IsPreconnected (connectedComponentIn F.unionᶜ w \ D) := by
    have hφ : D = (fun z : ℂ => H.endChart.symm ((s : ℂ) * z)) '' closedBall 0 1 := by
      show _ = (H.endChart.symm ∘ fun z : ℂ => (s : ℂ) * z) '' closedBall 0 1
      rw [hD, image_comp]
      congr 1
      rw [show (fun z : ℂ => (s : ℂ) * z) = fun z => (s : ℂ) • z from rfl, image_smul,
        _root_.smul_closedBall _ _ zero_le_one, smul_zero, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs.1.le]
    have hmaps : MapsTo (fun z : ℂ => (s : ℂ) * z) (closedBall 0 1) (closedBall 0 s) := by
      intro z hz
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
      exact mul_le_of_le_one_right hs.1.le hz
    have hsub : D ⊆ connectedComponentIn F.unionᶜ w :=
      ((convex_closedBall (0 : ℂ) s).isPreconnected.image _
        (H.endChart.symm.continuousOn.mono hball)).subset_connectedComponentIn hwD
        fun x hx => hFu ▸ disjoint_left.1 hDβ hx
    rw [hφ] at hsub ⊢
    refine Manifold.isPreconnected_sdiff_image_closedBall hFo.connectedComponentIn
      isPreconnected_connectedComponentIn ?_ ?_ hsub
    · exact H.endChart.symm.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
        fun z hz => hball (hmaps hz)
    · intro z hz z' hz' h
      exact mul_left_cancel₀ (show (s : ℂ) ≠ 0 by exact_mod_cast hs.1.ne')
        (H.endChart.symm.injOn (hball (hmaps hz)) (hball (hmaps hz')) h)
  obtain ⟨L, -, Φ₁, Q, hQf, hQD, hQF, hfing⟩ := Isotopy.exists_fingers_of_isClosed
    (I := 𝓘(ℝ, ℂ)) (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) F hDc
    (b := {w}) (singleton_subset_iff.2 hwD) (singleton_subset_iff.2 hwD')
    (hFu ▸ hDβ) (fun x hx => (mem_singleton_iff.1 hx) ▸ hT)
    (fun x hx => ⟨w, rfl, hjoin x hx⟩) (U := fun _ => O)
    fun x hx => ⟨hOo, (mem_singleton_iff.1 hx) ▸ hwO⟩
  set F₁ := F.comap (Φ₁.back 1) with hF₁
  have hF₁c : ∀ j, F₁.curve j = range (Φ₁.map 1 ∘ B.beta j) := fun j => by
    ext x
    show Φ₁.back 1 x ∈ F.curve j ↔ _
    rw [hF]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, by show Φ₁.map 1 (B.beta j u) = x; rw [hu, Φ₁.map_back_one]⟩,
      fun ⟨u, hu⟩ => ⟨u, by rw [← hu]; exact (Φ₁.back_one_map _).symm⟩⟩
  have hK : ∀ j, Disjoint (range (Φ₁.map 1 ∘ B.beta j)) (D ∪ Q) := fun j => by
    refine disjoint_union_right.2 ⟨disjoint_left.2 ?_, (hQF.mono_right
      ((hF₁c j).symm.subset.trans (subset_iUnion F₁.curve j))).symm⟩
    rintro _ ⟨u, rfl⟩ hu
    refine disjoint_left.1 hDβ ?_ (mem_iUnion.2 ⟨j, u, rfl⟩)
    have h := (Φ₁.map 1).injective (Φ₁.map_eq_self 1 _ (Or.inl hu)).symm
    rwa [h]
  -- the translation
  choose sub hsub hsubarc using fun p : σ × Fin (2 * k) =>
    (A p.1).exists_arcSubstitute p.2
      (H.endChart.isOpen_image_symm_of_subset_target isOpen_ball
        (ball_subset_closedBall.trans hball))
      (show H.puncture ∈ H.endChart.symm '' ball 0 s from puncture_mem_endDisc hs.1)
  have : Fintype σ := Fintype.ofFinite σ
  obtain ⟨c, -, hcemb, hcdis, hcK, hiso, htr, -, -, -, -⟩ :=
    MOV.exists_transverse_translate
      (fun j => (B.circle_spec.1 j).1.diffeomorph_comp (Φ₁.map 1))
      (fun i j hij => by
        simp only [range_comp]
        exact disjoint_image_of_injective (Φ₁.map 1).injective (B.circle_spec.2 hij))
      (hDc.union hQf.isClosed) hK
      (b := Sum.elim (fun p : σ × Fin H.alphaCount => (A p.1).alpha p.2) sub)
      (by rintro (p | p); exacts [((A p.1).circle_spec.1 p.2).1.contMDiff, hsub p])
  obtain ⟨Δ, hΔ, hΔ', hΔ0, hΔfix, hΔrange⟩ := BP.exists_diffeotopy_of_isSmoothCircleIsotopy
    (hDc.union hQf.isClosed) isCompact_univ (subset_univ _) hiso
  let Φ₂ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (D ∪ Q) := ⟨Δ, hΔ, hΔ', hΔ0, hΔfix⟩
  -- the isotopy numbers the translated circles
  set g : Fin H.genus → Set H.Surface :=
    fun j => Δ 1 '' range (Φ₁.map 1 ∘ B.beta j) with hg
  have hginj : Injective g := by
    refine fun i j hij => injective_range_of_pairwise_disjoint B.circle_spec.2 ?_
    simp only [hg, range_comp] at hij
    exact (Φ₁.map 1).injective.image_injective ((Δ 1).injective.image_injective hij)
  have hcinj := injective_range_of_pairwise_disjoint hcdis
  let π : Fin H.genus ≃ Fin H.genus := (Equiv.ofInjective _ hginj).trans
    ((Equiv.setCongr hΔrange).trans (Equiv.ofInjective _ hcinj).symm)
  set b : Fin H.genus → Circle → H.Surface := fun j => c (π j) with hb
  have hπ : ∀ j, range (b j) = Δ 1 '' range (Φ₁.map 1 ∘ B.beta j) := fun j =>
    Equiv.apply_ofInjective_symm hcinj ((Equiv.setCongr hΔrange) ⟨g j, mem_range_self j⟩)
  obtain ⟨Φ, hΦ⟩ := Isotopy.AmbientIsotopy.exists_trans subset_union_left
    (Φ₁.restrict subset_union_left) Φ₂
  have hΦrange : ∀ j, Φ.map 1 '' range (B.beta j) = range (b j) := fun j => by
    rw [hπ, range_comp, image_image]
    exact image_congr fun x _ => (hΦ x).1
  have hbD : ∀ j, Disjoint (range (b j)) D := fun j => (hcK (π j)).mono_right subset_union_left
  have hswap : ∀ x y : ℂ, (conj x * y).im = -(conj y * x).im := fun x y => by
    simp [Complex.mul_im]
    ring
  have hfixp : Φ.map 1 H.puncture = H.puncture := Φ.map_eq_self 1 _ hpD
  have hconn : IsConnected ({H.puncture} ∪ ⋃ j, range (b j))ᶜ := by
    have hu : ({H.puncture} ∪ ⋃ j, range (b j)) =
        Φ.map 1 '' ({H.puncture} ∪ ⋃ j, range (B.beta j)) := by
      rw [image_union, image_singleton, hfixp, image_iUnion]
      simp only [hΦrange]
    rw [hu, ← image_compl_eq (f := ⇑(Φ.map 1)) (Φ.map 1).bijective]
    exact B.connected.image _ (Φ.map 1).continuous.continuousOn
  let B' : BetaCurves H s :=
    ⟨b, ⟨fun j => ⟨hcemb (π j), (hbD j).mono_right hsD⟩, hcdis.comp_of_injective π.injective⟩,
      hconn⟩
  refine ⟨s, hs, hsr.le, B', ⟨D, Filter.mem_of_superset (endDisc_mem_nhds hs) hsD, Φ, hΦrange⟩,
    fun l => ?_⟩
  have ht : ((A l).shrink hs.1 hsr.le).Crosses B' := by
    refine ⟨fun i j u t h => ?_, fun i j u t h => ?_⟩
    · rw [hswap]
      exact neg_ne_zero.2 (htr (π j) (.inl (l, i)) t u h.symm)
    · obtain ⟨hcs, hcv⟩ := hsubarc (l, i) u fun hu =>
        disjoint_left.1 (hbD j) ⟨t, h.symm⟩ (hsD hu)
      rw [hswap]
      refine neg_ne_zero.2 ?_
      have := htr (π j) (.inr (l, i)) t u (h.symm.trans hcs.symm)
      rwa [show velocity (Sum.elim (fun p : σ × Fin H.alphaCount => (A p.1).alpha p.2) sub
        (Sum.inr (l, i))) u = velocity ((A l).arc i) u from hcv] at this
  refine ⟨ht, ?_⟩
  -- admissibility
  set H' := ((A l).shrink hs.1 hsr.le).diagram B' hs ht
  set F₂ := F₁.comap (Φ₂.back 1) with hF₂
  have hF₂c : ∀ j, F₂.curve j = range (b j) := fun j => by
    ext x
    show Φ₂.back 1 x ∈ F₁.curve j ↔ _
    rw [hF₁c, hπ]
    exact ⟨fun h => ⟨_, h, Φ₂.map_back_one x⟩,
      fun ⟨y, hy, e⟩ => by rw [← e]; exact (Φ₂.back_one_map y).symm ▸ hy⟩
  have hfixK : ∀ x ∈ D ∪ Q, x ∉ F₂.union := fun x hx h => by
    obtain ⟨j, hj⟩ := F₂.mem_union.1 h
    exact disjoint_left.1 (hcK (π j)) (hF₂c j ▸ hj) hx
  intro φ hφ hpos
  have hA : H'.alphaSet = (A l).points := rfl
  have hB : H'.betaSet = F₂.union := by
    simp only [Isotopy.CutFamily.union, hF₂c]
    rfl
  have hOA : ∀ x ∈ O, x ∉ (A l).points := fun x hx h => hx (mem_iUnion.2 ⟨l, h⟩)
  -- the basepoint lies on the region of the direction of the basepoint
  have hφw : φ w = 0 := by
    set S : Set H.Surface := (fun u : ℝ => H.endChart.symm (u : ℂ)) '' Ioc 0 s
    have hmem : ∀ u ∈ Ioc (0 : ℝ) s, (u : ℂ) ∈ closedBall (0 : ℂ) s := fun u hu => by
      simpa [Complex.norm_real, abs_of_pos hu.1] using hu.2
    have hS : IsPreconnected S := isPreconnected_Ioc.image _
      (H.endChart.symm.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun u hu => hball (hmem u hu))
    have hoff : S ⊆ univ \ ((A l).points ∪ F₂.union) := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨mem_univ _, ?_⟩
      rintro (h | h)
      · exact (A l).symm_ofReal_notMem_points hr.2 ⟨hu.1, hu.2.trans_lt hsr⟩ h
      · exact hfixK _ (Or.inl (mem_image_of_mem _ (hmem u hu))) h
    have hy : H.endChart.symm ((s / 2 : ℝ) : ℂ) ∈ H'.baseRay :=
      ⟨1 / 2, by norm_num, by
        show (H.shrunkChart hs.1.ne').symm _ = _
        rw [AnalyticBorderedDiagram.shrunkChart_symm_apply]
        push_cast
        ring_nf⟩
    rw [AnalyticBorderedDiagram.IsPeriodicDomain, hA, hB] at hφ
    rw [← hφ.2.1 _ hy]
    exact (hφ.1 w (hoff ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩) _ (hS.subset_connectedComponentIn
      ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩ hoff ⟨s / 2, ⟨half_pos hs.1, half_le_self hs.1.le⟩, rfl⟩)).symm
  rw [AnalyticBorderedDiagram.IsPeriodicDomain, hA, hB] at hφ
  rw [hA, hB] at hpos ⊢
  intro x hx
  have hAc := (A l).isClosed_points
  refine Isotopy.periodicDomain_eq_zero_of_crossing (X := H.Surface) hAc
    (hfixK w (Or.inl hwD)) (fun p hp => ?_) (fun i e he => ?_) (fun y hy => ?_) hφ hφw hpos hx
  · have := H'.exists_isCrossingChart (p := p) (by rwa [hA, hB])
    rwa [hA, hB] at this
  · obtain ⟨w', hw', y, hy, -, γ, hγ, h1, h2⟩ := hfing i e he
    obtain rfl : w' = w := hw'
    have hkeep : ∀ j, Isotopy.crossing (F₂.isCut j) γ = Isotopy.crossing (F₁.isCut j) γ := fun j =>
      Isotopy.crossing_comp_eq_self (e := fun t => Φ₂.back t) Φ₂.continuous_back Φ₂.back_zero
        (F₁.isCut j) (fun t => Φ₂.back_eq_self t (Or.inl hwD))
        (fun t => Φ₂.back_eq_self t (Or.inr hy)) γ
    exact ⟨y, hfixK y (Or.inr hy), γ, fun t => hOA _ (hγ t), (hkeep i).trans h1,
      fun j hj => (hkeep j).trans (h2 j hj)⟩
  · exact (hAc.isOpen_compl.isConnected_iff_isPathConnected.1 (A l).connected).joinedIn w
      (hOA w hwO) y hy

end FloerTheory.BorderedMoves

end
