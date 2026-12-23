/-
A drawn circle in a disc, drawn again as a diamond.
-/
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.CircleDrawing
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingArcs
import Canon.Lemmas.FloerLinks.MoveStep.Placement.TightChains
import Canon.Lemmas.Jordan.NestedIsotopy
import Canon.Lemmas.Jordan.AnnulusFilling
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# A circle of a diagram drawn again as a diamond

If the segments of a diagram inside a disc form one closed polygon that nothing crosses, the
component drawn by them projects to a Jordan curve in the open disc.  An isotopy of the plane
supported in the disc carries a diamond about the centre onto it, so with the chart moved by this
isotopy the link is drawn by the diagram without the polygon and a diamond more.

## Main results

* `FloerLinks.MorseFlat.exists_monotone_lift`: one closed curve read in the parameter of another.
* `FloerLinks.MorseFlat.exists_homeomorph_circle`: a Jordan curve in a disc as a moved circle.
* `FloerLinks.MorseFlat.exists_diamondRedrawing`: the drawing.
-/

open Set FoamCat Real
open FoamCat.RoundCircle FoamCat.DrawnCurves
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.MorseFlat

/-- A continuous periodic curve that is injective up to its period is read monotonically in the
parameter of another one through the same points. -/
theorem exists_monotone_lift {X : Type*} [TopologicalSpace X] [T2Space X] {g γ : ℝ → X} {P Q : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hg : Continuous g) (hgP : Function.Periodic g P)
    (hginj : ∀ s t, g s = g t → ∃ k : ℤ, s - t = k * P) (hγ : Continuous γ)
    (hγQ : Function.Periodic γ Q) (hγinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * Q)
    (hsub : range γ ⊆ range g) :
    ∃ v : ℝ → ℝ, Continuous v ∧ (StrictMono v ∨ StrictAnti v) ∧ ∀ t, g (v t) = γ t := by
  have : Fact (0 < P) := ⟨hP⟩
  set G : AddCircle P → X := hgP.lift
  have hGc : Continuous G := isQuotientMap_quotient_mk'.continuous_iff.2 hg
  have hGi : Function.Injective G := fun a b h => by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective b
    obtain ⟨k, hk⟩ := hginj s t h
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub]
    exact (AddCircle.coe_eq_zero_iff _).2 ⟨k, by rw [zsmul_eq_mul, hk]⟩
  have hemb := hGc.isClosedEmbedding hGi
  have hmem : ∀ t, γ t ∈ range G := fun t => by
    obtain ⟨s, hs⟩ := hsub ⟨t, rfl⟩
    exact ⟨(s : AddCircle P), hs⟩
  choose q hq using hmem
  have hqc : Continuous q := by
    rw [hemb.isEmbedding.continuous_iff]
    exact (funext hq : G ∘ q = γ) ▸ hγ
  obtain ⟨s₀, hs₀⟩ := QuotientAddGroup.mk_surjective (q 0)
  obtain ⟨w, ⟨-, hw⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe P).existsUnique_continuousMap_lifts ⟨q, hqc⟩ 0 s₀ hs₀
  have hgw : ∀ t, g (w t) = γ t := fun t =>
    (congrArg G (congrFun hw t)).trans (hq t)
  -- the increase over a period
  have hstep : ∀ t, ∃ k : ℤ, w (t + Q) - w t = k * P := fun t =>
    hginj _ _ (by rw [hgw, hgw, hγQ])
  choose k hk using hstep
  have hkc : Continuous fun t => (k t : ℝ) := by
    have : (fun t => (k t : ℝ)) = fun t => (w (t + Q) - w t) / P := funext fun t => by
      rw [hk, mul_div_cancel_right₀ _ hP.ne']
    rw [this]
    fun_prop
  have hkconst : ∀ t, k t = k 0 := fun t => PreconnectedSpace.constant inferInstance
    (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hkc)
  have hmul : ∀ (n : ℤ) t, w (t + n * Q) = w t + n * (k 0 * P) := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro t
      have h := hk (t + (n : ℤ) * Q)
      have h' := ih t
      rw [hkconst, add_assoc, ← add_one_mul] at h
      push_cast at h h' ⊢
      linarith
    | pred n ih =>
      intro t
      have h := hk (t + ((-n - 1 : ℤ) : ℝ) * Q)
      have h' := ih t
      rw [hkconst, add_assoc, ← add_one_mul] at h
      push_cast at h h' ⊢
      rw [sub_add_cancel] at h
      linarith
  have hne : k 0 ≠ 0 := by
    intro h0
    have hinj : ∀ s t, |s - t| < Q → w s = w t → s = t := fun s t hst h => by
      obtain ⟨j, hj⟩ := hγinj s t (by rw [← hgw, ← hgw, h])
      rw [hj, abs_mul, abs_of_pos hQ, mul_lt_iff_lt_one_left hQ] at hst
      have hj0 : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hst)
      rw [hj0, Int.cast_zero, zero_mul] at hj
      linarith
    have hper : w Q = w 0 := by
      have h := hk 0
      rw [h0, zero_add] at h
      simpa [sub_eq_zero] using h
    have hmid : w (Q / 2) ≠ w 0 := fun h => by
      have := hinj _ _ (by rw [sub_zero, abs_of_pos (by positivity)]; linarith) h
      linarith
    set y := (w 0 + w (Q / 2)) / 2 with hy
    have hy0 : y ∈ uIcc (w 0) (w (Q / 2)) := by
      rw [mem_uIcc]
      rcases le_total (w 0) (w (Q / 2)) with h | h
      · exact .inl ⟨by linarith, by linarith⟩
      · exact .inr ⟨by linarith, by linarith⟩
    have hy1 : y ≠ w 0 ∧ y ≠ w (Q / 2) :=
      ⟨fun h => hmid (by linarith), fun h => hmid (by linarith)⟩
    obtain ⟨a, ha, hay⟩ := intermediate_value_uIcc w.continuous.continuousOn hy0
    obtain ⟨b, hb, hby⟩ := intermediate_value_uIcc (a := Q) w.continuous.continuousOn (hper ▸ hy0)
    rw [uIcc_of_le (by linarith)] at ha
    rw [uIcc_of_ge (by linarith)] at hb
    have ha' : a ≠ 0 ∧ a ≠ Q / 2 :=
      ⟨fun h => hy1.1 (h ▸ hay.symm), fun h => hy1.2 (h ▸ hay.symm)⟩
    have hb' : b ≠ Q := fun h => hy1.1 (by rw [← hby, h, hper])
    have hab := hinj a b (by
      rw [abs_lt]
      constructor <;> linarith [ha.1.lt_of_ne' ha'.1, hb.2.lt_of_ne hb', ha.2, hb.1])
      (hay.trans hby.symm)
    exact ha'.2 (le_antisymm ha.2 (hab ▸ hb.1))
  refine ⟨w, w.continuous, Continuous.strictMono_of_inj w.continuous fun s t h => ?_, hgw⟩
  obtain ⟨j, hj⟩ := hγinj s t (by rw [← hgw, ← hgw, h])
  have := hmul j t
  rw [← hj, add_sub_cancel, ← h, left_eq_add, mul_eq_zero, mul_eq_zero] at this
  rcases this with h' | h' | h'
  · rw [h', zero_mul] at hj
    linarith
  · exact absurd (Int.cast_eq_zero.1 h') hne
  · exact absurd h' hP.ne'

variable {c : ℝ × ℝ} {R : ℝ}

/-- The length of the place relative to a centre is the distance from it. -/
theorem norm_planeVector_eq_eucl (p : ℝ × ℝ) :
    ‖MovePlacement.planeVector c p‖ = eucl (p - c) := by
  rw [MovePlacement.planeVector, Complex.norm_def, Complex.normSq_mk, eucl, sq, sq]
  rfl

/-- A closed curve in the open disc, without double points, is a round circle about the centre
moved by a homeomorphism that is the end of an isotopy and fixes the outside. -/
theorem exists_homeomorph_circle {g : ℝ → ℝ × ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * π))
    (hinj : ∀ s t, g s = g t → ∃ k : ℤ, s - t = k * (2 * π))
    (hin : ∀ t, eucl (g t - c) < R) :
    ∃ (ρ : ℝ) (ψ : PlaneIsotopy), 0 < ρ ∧ ρ < R ∧
      (∀ p, R ≤ eucl (p - c) → ψ.toFun 1 p = p) ∧
      ψ.toFun 1 '' {p | eucl (p - c) = ρ} = range g := by
  have hec : Continuous fun t => eucl (g t - c) := by
    unfold eucl
    fun_prop
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 Real.two_pi_pos.le)
    hec.continuousOn
  have hle : ∀ t, eucl (g t - c) ≤ eucl (g t₀ - c) := fun t => by
    obtain ⟨s, hs, he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
    rw [he]
    exact ht₀ (Ico_subset_Icc_self hs)
  set ρ := (eucl (g t₀ - c) + R) / 2 with hρ
  have hlt := hin t₀
  have h0 := eucl_nonneg (g t₀ - c)
  have hρ0 : 0 < ρ := by linarith
  set e := MovePlacement.unitChart c one_pos with he
  have hnorm : ∀ p, ‖e p‖ = eucl (p - c) := fun p => by
    rw [he, MovePlacement.norm_unitChart, div_one, norm_planeVector_eq_eucl]
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  set G : AddCircle (2 * π) → ℂ := fun a => e (hper.lift a)
  have hGc : Continuous G :=
    e.continuous.comp (isQuotientMap_quotient_mk'.continuous_iff.2 hg)
  have hJ : Jordan.IsJordanCurve (e '' range g) := by
    refine ⟨G ∘ (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm,
      hGc.comp (Homeomorph.continuous _), ?_, ?_⟩
    · refine Function.Injective.comp (fun a b h => ?_) (Homeomorph.injective _)
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective b
      obtain ⟨k, hk⟩ := hinj s t (e.injective h)
      rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub]
      exact (AddCircle.coe_eq_zero_iff _).2 ⟨k, by rw [zsmul_eq_mul, hk]⟩
    · rw [(Homeomorph.surjective _).range_comp, ← QuotientAddGroup.mk_surjective.range_comp,
        ← range_comp]
      rfl
  have hsub : e '' range g ⊆ Jordan.inside (Metric.sphere (0 : ℂ) ρ) := by
    rw [Jordan.inside_sphere hρ0]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    rw [mem_ball_zero_iff, hnorm]
    linarith [hle t]
  obtain ⟨K, hK, hK0, hK1, A, -, hA, hfix⟩ :=
    Jordan.isotopicIn_of_subset_inside hJ (Jordan.isJordanCurve_sphere hρ0) hsub
      (Metric.isOpen_ball (x := (0 : ℂ)) (ε := R)) (by
        rw [Jordan.cell_sphere hρ0]
        exact sdiff_subset.trans (Metric.closedBall_subset_ball (by linarith)))
  refine ⟨ρ, ⟨fun t => e.trans ((K (projIcc 0 1 zero_le_one t)).trans e.symm),
    e.symm.continuous.comp (hK.comp (((continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).comp
      continuous_fst).prodMk
      (e.continuous.comp continuous_snd))), fun x => by
      show e.symm (K (projIcc 0 1 zero_le_one 0) (e x)) = x
      rw [projIcc_left, show (⟨0, _⟩ : unitInterval) = 0 from rfl, hK0]
      simp⟩, hρ0, by linarith, fun p hp => ?_, ?_⟩
  · show e.symm (K (projIcc 0 1 zero_le_one 1) (e p)) = p
    rw [hfix _ _ fun h => ?_, e.symm_apply_apply]
    have := mem_ball_zero_iff.1 (hA h)
    rw [hnorm] at this
    linarith
  · show (fun p => e.symm (K (projIcc 0 1 zero_le_one 1) (e p))) '' _ = _
    rw [projIcc_right, show (⟨1, _⟩ : unitInterval) = 1 from rfl]
    have hs : e '' {p | eucl (p - c) = ρ} = Metric.sphere (0 : ℂ) ρ := by
      ext z
      obtain ⟨p, rfl⟩ := e.surjective z
      rw [e.injective.mem_set_image, mem_sphere_zero_iff_norm, hnorm]
      rfl
    rw [show (fun p => e.symm (K 1 (e p))) = e.symm ∘ K 1 ∘ e from rfl, image_comp, image_comp,
      hs, hK1, ← image_comp, e.symm_comp_self, image_id]

variable {D D' : GlFoam.DrawnDiagram} {m n : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- **A diagram whose inside is one polygon is drawn again with a diamond inside**, the chart moved
inside the disc. -/
theorem exists_diamondRedrawing (hR : 0 < R) (hag : AgreeOutside D D' (roundDisc c R) m)
    (hm : D.numCrossings = m) (hm' : D'.numCrossings = m)
    (hempty : ∀ e, Disjoint (segment ℝ (D.tail e) (D.head e)) (roundDisc c R))
    (hout : ∀ e, ¬ InDisc D' (roundDisc c R) e →
      Disjoint (segment ℝ (D'.tail e) (D'.head e)) (roundDisc c R))
    (hin : ∀ e, InDisc D' (roundDisc c R) e →
      D'.tail e ∈ interior (roundDisc c R) ∧ D'.head e ∈ interior (roundDisc c R))
    (hne : ∃ e, InDisc D' (roundDisc c R) e)
    (hone : ∀ e e', InDisc D' (roundDisc c R) e → InDisc D' (roundDisc c R) e' →
      Relation.ReflTransGen (fun x y => D'.tail y = D'.head x) e e')
    (hdraw : Draws D' L χ) :
    ∃ (l : ℝ) (ccw : Bool) (hl : 0 < l) (hDl : MissesDisc D (roundDisc c l)), l < R ∧
      ∃ H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ x ∉ interior (roundDisc c R), H x = x) ∧
        Draws (addDiamond c l D ccw hl hDl) L (H.trans χ) := by
  obtain ⟨⟨ψχ, hψχ⟩, hP, comp, u, hu, hnext, hcov, hover⟩ := hdraw
  obtain ⟨hconvU, -, -, -, -, hfit, hfit', hedges, hcross⟩ := hag
  set U := roundDisc c R with hU
  obtain ⟨e₀, he₀⟩ := hne
  set j₀ := comp e₀
  have hint : ∀ p, p ∈ interior U ↔ eucl (p - c) < R := fun p => by
    rw [MovePlacement.mem_interior_roundDisc_iff hR, norm_planeVector_eq_eucl]
  -- the component of the polygon
  have hcompeq : ∀ e, InDisc D' U e → comp e = j₀ := fun e he => by
    have key : ∀ e', Relation.ReflTransGen (fun x y => D'.tail y = D'.head x) e₀ e' →
        comp e' = j₀ := fun e' h => by
      induction h with
      | refl => rfl
      | tail _ hxy ih => exact ((L.injective (hnext _ _ hxy)).1).trans ih
    exact key e (hone e₀ e he₀ he)
  set g : ℝ → ℝ × ℝ := fun θ => χ.symm (planeProj (L j₀ θ)) with hg
  have hgc : Continuous g :=
    χ.symm.continuous.comp ((show Continuous planeProj by unfold planeProj; fun_prop).comp
      (L.contMDiff' j₀).continuous)
  have hgper : Function.Periodic g (2 * π) := fun θ => by simp only [hg, L.periodic j₀ θ]
  have hgu : ∀ e, comp e = j₀ → ∀ s ∈ Icc (0 : ℝ) 1,
      g (u e s) = AffineMap.lineMap (D'.tail e) (D'.head e) s := fun e he s hs => by
    rw [hg]
    show χ.symm (planeProj (L j₀ (u e s))) = _
    rw [← he, (hu e).2.2 s hs, Homeomorph.symm_apply_apply]
  have hgpre : ∀ θ, ∃ e s, s ∈ Icc (0 : ℝ) 1 ∧ comp e = j₀ ∧ L j₀ θ = L j₀ (u e s) ∧
      g θ = AffineMap.lineMap (D'.tail e) (D'.head e) s := fun θ => by
    obtain ⟨e, s, hs, hL⟩ := hcov j₀ θ
    have he := (L.injective hL).1.symm
    rw [he] at hL
    exact ⟨e, s, hs, he, hL, by rw [← hgu e he s hs, hg]; simp only [hL]⟩
  have hseg : ∀ (e : Fin D'.numEdges) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      AffineMap.lineMap (D'.tail e) (D'.head e) s ∈ segment ℝ (D'.tail e) (D'.head e) :=
    fun e s hs => by
      rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ hs
  have hsegin : ∀ e, InDisc D' U e → segment ℝ (D'.tail e) (D'.head e) ⊆ interior U := fun e he =>
    hconvU.convex.interior.segment_subset (hin e he).1 (hin e he).2
  -- the whole component is in the disc
  have hgall : ∀ θ, ∃ e s, s ∈ Icc (0 : ℝ) 1 ∧ InDisc D' U e ∧ L j₀ θ = L j₀ (u e s) ∧
      g θ = AffineMap.lineMap (D'.tail e) (D'.head e) s := by
    have hclosed : ∀ S : Set (Fin D'.numEdges),
        IsClosed (g ⁻¹' ⋃ e ∈ S, segment ℝ (D'.tail e) (D'.head e)) := fun S =>
      (S.toFinite.isClosed_biUnion fun e _ => by
        rw [segment_eq_image_lineMap]
        exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed).preimage hgc
    have hdisj : ∀ θ, g θ ∈ ⋃ e ∈ {e | InDisc D' U e}, segment ℝ (D'.tail e) (D'.head e) →
        g θ ∉ ⋃ e ∈ {e | InDisc D' U e}ᶜ, segment ℝ (D'.tail e) (D'.head e) := fun θ h h' => by
      simp only [mem_iUnion] at h h'
      obtain ⟨e, he, hp⟩ := h
      obtain ⟨e', he', hp'⟩ := h'
      exact disjoint_left.1 (hout e' he') hp' (interior_subset (hsegin e he hp))
    have hall : ∀ θ, g θ ∈ ⋃ e ∈ {e | InDisc D' U e}, segment ℝ (D'.tail e) (D'.head e) := by
      have hclopen : IsClopen (g ⁻¹' ⋃ e ∈ {e | InDisc D' U e},
          segment ℝ (D'.tail e) (D'.head e)) := by
        refine ⟨hclosed _, isClosed_compl_iff.1 ?_⟩
        convert hclosed {e | InDisc D' U e}ᶜ using 1
        ext θ
        refine ⟨fun h => ?_, fun h h' => hdisj θ h' h⟩
        obtain ⟨e, s, hs, -, -, he⟩ := hgpre θ
        refine mem_iUnion₂.2 ⟨e, fun hi => h (mem_iUnion₂.2 ⟨e, hi, he ▸ hseg e s hs⟩),
          he ▸ hseg e s hs⟩
      rcases isClopen_iff.1 hclopen with h | h
      · exact absurd (mem_preimage.2 (mem_iUnion₂.2 ⟨e₀, he₀, (hgu e₀ rfl 0
          (left_mem_Icc.2 zero_le_one)).symm ▸ hseg e₀ 0 (left_mem_Icc.2 zero_le_one)⟩))
          (h ▸ notMem_empty (u e₀ 0))
      · exact fun θ => mem_preimage.1 (eq_univ_iff_forall.1 h θ)
    intro θ
    obtain ⟨e, s, hs, -, hL, he⟩ := hgpre θ
    by_cases hi : InDisc D' U e
    · exact ⟨e, s, hs, hi, hL, he⟩
    · exact absurd (mem_iUnion₂.2 ⟨e, hi, he ▸ hseg e s hs⟩) (hdisj θ (hall θ))
  -- nothing crosses the polygon
  have hnocross : ∀ e, InDisc D' U e → ∀ x, D'.overEdge x ≠ e ∧ D'.underEdge x ≠ e :=
      fun e he x => by
    have hx : (x : ℕ) < m := hm' ▸ x.2
    constructor <;>
    · intro h
      refine (hfit'.2.2.1 x hx).le ⟨subset_convexHull ℝ _ ?_, (hin e he).1⟩
      simp [corners, ← h]
  have hginjL : ∀ θ θ', g θ = g θ' → L j₀ θ = L j₀ θ' := fun θ θ' h => by
    obtain ⟨e, s, hs, he, hL, hp⟩ := hgall θ
    obtain ⟨e', s', hs', he', hL', hp'⟩ := hgall θ'
    have hpp := (hp.symm.trans h).trans hp'
    rw [hL, hL']
    by_cases hee : e = e'
    · subst hee
      rw [(AffineMap.lineMap_injective ℝ (D'.tail_ne_head e)) hpp]
    have hmeet := D'.meet e e' hee (fun x => ⟨fun hx => (hnocross e he x).1 hx.1,
      fun hx => (hnocross e he x).2 hx.2⟩) ⟨hseg e s hs, hpp ▸ hseg e' s' hs'⟩
    have hend : ∀ (f : Fin D'.numEdges) (a : ℝ), AffineMap.lineMap (D'.tail f) (D'.head f) a ∈
        ({D'.tail f, D'.head f} : Set (ℝ × ℝ)) → a = 0 ∨ a = 1 := fun f a ha => by
      rcases ha with ha | ha
      · exact .inl (AffineMap.lineMap_injective ℝ (D'.tail_ne_head f)
          (ha.trans (AffineMap.lineMap_apply_zero _ _).symm))
      · exact .inr (AffineMap.lineMap_injective ℝ (D'.tail_ne_head f)
          ((mem_singleton_iff.1 ha).trans (AffineMap.lineMap_apply_one _ _).symm))
    rcases hend e s hmeet.1 with rfl | rfl <;>
      rcases hend e' s' (hpp ▸ hmeet.2) with rfl | rfl <;>
      simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at hpp
    · obtain ⟨p, hp₁⟩ := D'.existsUnique_prev e
      exact absurd ((D'.existsUnique_next p).unique hp₁.1.symm (hpp.symm.trans hp₁.1.symm)) hee
    · have hn := hnext e' e hpp
      rwa [hcompeq e he, hcompeq e' he'] at hn
    · have hn := hnext e e' hpp.symm
      rw [hcompeq e he, hcompeq e' he'] at hn
      exact hn.symm
    · obtain ⟨p, hp₁⟩ := D'.existsUnique_next e
      exact absurd ((D'.existsUnique_prev p).unique hp₁.1.symm (hpp.symm.trans hp₁.1.symm)) hee
  have hginj : ∀ s t, g s = g t → ∃ k : ℤ, s - t = k * (2 * π) := fun s t h =>
    (L.injective (hginjL s t h)).2
  -- the isotopy
  obtain ⟨ρ, ψK, hρ, hρR, hψK, hψKimg⟩ := exists_homeomorph_circle (c := c) (R := R) hgc hgper
    hginj fun θ => by
      obtain ⟨e, s, hs, he, -, hp⟩ := hgall θ
      rw [← hint, hp]
      exact hsegin e he (hseg e s hs)
  have hOK : RadiiOK R ρ ρ := ⟨hρ.le, hρ.le, hρR, hρR, Iff.rfl⟩
  obtain ⟨ψm, hψm⟩ := exists_planeIsotopy_moveAt (c := c) hOK
  set H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (moveAt c hOK).trans (ψK.toFun 1)
  have hH : ∀ x ∉ interior U, H x = x := fun x hx => by
    show ψK.toFun 1 (moveAt c hOK x) = x
    rw [moveAt_of_notMem hOK hx, hψK x (not_lt.1 fun h => hx ((hint x).2 h))]
  set r' := (ρ + R) / 2 with hr'
  have hsub' : roundDisc c r' ⊆ interior U := fun p hp => (hint p).2
    (((mem_roundDisc_iff_eucl (by linarith)).1 hp).trans_lt (by linarith))
  have hDr : MissesDisc D (roundDisc c r') :=
    ⟨fun e => (hempty e).mono_right (hsub'.trans interior_subset), fun x =>
      (disjoint_iff_inter_eq_empty.2 (hfit.2.2.1 x (hm ▸ x.2))).mono_right hsub'⟩
  have hDl : MissesDisc D (roundDisc c ρ) := hDr.mono fun p hp =>
    (mem_roundDisc_iff_eucl (by linarith)).2
      (((mem_roundDisc_iff_eucl hρ.le).1 hp).trans (by linarith))
  -- the parameter by the angle
  set γ : ℝ → ℝ × ℝ := fun α => ψK.toFun 1 (c + ρ • (cos α, sin α)) with hγ
  have hcirc : ∀ α, eucl ((c + ρ • (cos α, sin α)) - c) = ρ := fun α => by
    rw [add_sub_cancel_left, eucl_smul hρ.le, eucl]
    simp
  obtain ⟨v, hvc, hvm, hv⟩ := exists_monotone_lift Real.two_pi_pos Real.two_pi_pos hgc hgper hginj
    (show Continuous γ by fun_prop) (fun α => by simp [hγ])
    (fun s t h => by
      have h1 := smul_right_injective _ hρ.ne' (add_left_cancel ((ψK.toFun 1).injective h))
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
        (Real.Angle.cos_sin_inj (congrArg Prod.fst h1) (congrArg Prod.snd h1))
      exact ⟨k, by linarith⟩)
    (by
      rw [← hψKimg]
      rintro _ ⟨α, rfl⟩
      exact mem_image_of_mem _ (hcirc α))
  have hvproj : ∀ α, planeProj (L j₀ (v α)) = χ (γ α) := fun α => by
    rw [← hv, hg, Homeomorph.apply_symm_apply]
  have hside : ∀ (e : Fin 4), ∀ t ∈ Icc (0 : ℝ) 1,
      H.trans χ (place c ρ (AffineMap.lineMap (corner e) (corner (e + 1)) t)) =
        planeProj (L j₀ (v (roundParam e t))) := fun e t ht => by
    have hq := roundChart_lineMap e ht
    have h1 : taxi (AffineMap.lineMap (corner e) (corner (e + 1)) t) = 1 := by
      rw [← eucl_roundChart, hq]
      simp [eucl]
    rw [hvproj, hγ]
    show χ (ψK.toFun 1 (moveAt c hOK _)) = _
    rw [place, moveAt_add_smul hOK hρ h1, hq]
  obtain ⟨ccw, w, hw⟩ : ∃ (ccw : Bool) (w : Fin 4 → ℝ → ℝ), ∀ j, Continuous (w j) ∧
      StrictMono (w j) ∧ ∀ t ∈ Icc (0 : ℝ) 1, planeProj (L j₀ (w j t)) = H.trans χ
          (AffineMap.lineMap (newTailPoint c ρ ccw j) (newHeadPoint c ρ ccw j) t) := by
    rcases hvm with hvm | hvm
    · refine ⟨true, fun j t => v (roundParam j t), fun j =>
        ⟨hvc.comp (continuous_roundParam j), hvm.comp (strictMono_roundParam j), fun t ht => ?_⟩⟩
      rw [← hside j t ht, place_lineMap]
      rfl
    · refine ⟨false, fun j t => v (roundParam j (1 - t)), fun j =>
        ⟨hvc.comp ((continuous_roundParam j).comp (continuous_const.sub continuous_id)),
          fun x y hxy => hvm (strictMono_roundParam j (by linarith)), fun t ht => ?_⟩⟩
      rw [← hside j (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, place_lineMap,
        AffineMap.lineMap_apply_one_sub]
      rfl
  -- the segments outside
  have hno : ∀ e, ¬ InDisc D U e := fun e h =>
    disjoint_left.1 (hempty e) (left_mem_segment ℝ _ _) h.1
  have hpair : ∀ e, ∃ f, ¬ InDisc D' U f ∧ D'.tail f = D.tail e ∧ D'.head f = D.head e :=
      fun e => by
    obtain ⟨f, hf, hfe⟩ := hedges.subset
      (show (D.tail e, D.head e) ∈ {x | ∃ e, ¬InDisc D U e ∧ x = (D.tail e, D.head e)} from
        ⟨e, hno e, rfl⟩)
    exact ⟨f, hf, (congrArg Prod.fst hfe).symm, (congrArg Prod.snd hfe).symm⟩
  choose f hf hft hfh using hpair
  have hDseg : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, H.trans χ (AffineMap.lineMap (D.tail e) (D.head e) t) =
      planeProj (L (comp (f e)) (u (f e) t)) := fun e t ht => by
    rw [(hu (f e)).2.2 t ht, hft, hfh]
    refine congrArg χ (hH _ fun hi => disjoint_left.1 (hempty e) ?_ (interior_subset hi))
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ ht
  have htail : ∀ e e', D'.tail e = D'.tail e' → e = e' := fun e e' h => by
    obtain ⟨p, hp, -⟩ := D'.existsUnique_prev e
    exact (D'.existsUnique_next p).unique hp.symm (h.symm.trans hp.symm)
  let comp' : Fin (D.numEdges + 4) → Fin n := Fin.addCases (fun e => comp (f e)) fun _ => j₀
  let u' : Fin (D.numEdges + 4) → ℝ → ℝ := Fin.addCases (fun e => u (f e)) w
  refine ⟨ρ, ccw, hρ, hDl, hρR, H, hH,
    ⟨PlaneBends.transIsotopy (PlaneBends.transIsotopy ψm ψK) ψχ, fun x => ?_⟩, hP, comp', u',
    fun e => ?_, fun e e' he => ?_, fun i θ => ?_, fun x => ?_⟩
  · rw [PlaneBends.transIsotopy_one, PlaneBends.transIsotopy_one, hψm, hψχ]
    rfl
  · change Fin (D.numEdges + 4) at e
    induction e using Fin.addCases with
    | left e =>
      simp only [comp', u', Fin.addCases_left, addDiamond, newTail_left, newHead_left]
      exact ⟨(hu _).1, (hu _).2.1, fun t ht => (hDseg e t ht).symm⟩
    | right j =>
      simp only [comp', u', Fin.addCases_right, addDiamond, newTail_right, newHead_right]
      exact ⟨(hw j).1.continuousOn, (hw j).2.1.strictMonoOn _, (hw j).2.2⟩
  · change Fin (D.numEdges + 4) at e e'
    change newTail c ρ D ccw e' = newHead c ρ D ccw e at he
    induction e using Fin.addCases with
    | left e =>
      induction e' using Fin.addCases with
      | left e' =>
        rw [newTail_left, newHead_left] at he
        simp only [comp', u', Fin.addCases_left]
        exact hnext _ _ (by rw [hft, hfh, he])
      | right j =>
        rw [newHead_left] at he
        exact absurd (left_mem_segment ℝ _ _)
          (he.symm ▸ notMem_segment_new hρ hDl e j (right_mem_segment ℝ _ _))
    | right i =>
      induction e' using Fin.addCases with
      | left e' =>
        rw [newTail_left] at he
        exact absurd (right_mem_segment ℝ _ _)
          (he ▸ notMem_segment_new hρ hDl e' i (left_mem_segment ℝ _ _))
      | right j =>
        rw [newTail_right, newHead_right] at he
        simp only [comp', u', Fin.addCases_right]
        refine hginjL _ _ (congrArg χ.symm ?_)
        rw [(hw j).2.2 0 (left_mem_Icc.2 zero_le_one), (hw i).2.2 1 (right_mem_Icc.2 zero_le_one),
          AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
        exact congrArg _ he
  · obtain ⟨e, s, hs, hL⟩ := hcov i θ
    by_cases he : InDisc D' U e
    · obtain ⟨rfl, -⟩ := L.injective hL
      rw [hcompeq e he] at hL ⊢
      have hp : g (u e s) ∈ ψK.toFun 1 '' {p | eucl (p - c) = ρ} :=
        hψKimg.symm ▸ mem_range_self _
      obtain ⟨p, hp, hpe⟩ := hp
      have hq : (moveAt c hOK).symm p ∈
          discSupport (addDiamond c ρ D ccw hρ hDl) (roundDisc c r') :=
        (mem_discSupport_addDiamond hρ (by linarith) hDl hDr _).2
          ((taxi_moveAt_symm_iff hOK p).2 hp)
      simp only [discSupport, discSegments_addDiamond hρ (show ρ < r' by linarith) hDl hDr,
        mem_iUnion, exists_range_iff, exists_prop] at hq
      obtain ⟨j, hj⟩ := hq
      rw [segment_eq_image_lineMap] at hj
      obtain ⟨t, ht, htj⟩ := hj
      refine ⟨Fin.natAdd _ j, t, ht, ?_⟩
      simp only [comp', u', Fin.addCases_right]
      rw [hL]
      refine hginjL _ _ (hpe.symm.trans ?_)
      rw [hg]
      simp only [(hw j).2.2 t ht, htj, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
      show _ = ψK.toFun 1 (moveAt c hOK ((moveAt c hOK).symm p))
      rw [Homeomorph.apply_symm_apply]
    · obtain ⟨e', -, he'⟩ := hedges.superset
        (show (D'.tail e, D'.head e) ∈
            {x | ∃ e, ¬InDisc D' U e ∧ x = (D'.tail e, D'.head e)} from ⟨e, he, rfl⟩)
      obtain rfl : f e' = e := htail _ _ ((hft e').trans (congrArg Prod.fst he').symm)
      refine ⟨Fin.castAdd 4 e', s, hs, ?_⟩
      simp only [comp', u', Fin.addCases_left]
      exact hL
  · intro s hs s' hs' hx
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hcross x ⟨x, hm'.symm ▸ hm ▸ x.2⟩ rfl (hm ▸ x.2)
    have ho := htail _ _ ((hft (D.overEdge x)).trans h₁)
    have hu' := htail _ _ ((hft (D.underEdge x)).trans h₃)
    simp only [addDiamond, newTail_left, newHead_left, h₁, h₂, h₃, h₄] at hx
    simp only [comp', u', addDiamond, Fin.addCases_left, ho, hu']
    exact hover _ s hs s' hs' hx

end FloerLinks.MorseFlat

end
