/-
The torsion of an exterior with a solid torus glued to it.
-/
import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.CWComplex.SurgeryTorsion.Gluing
import Canon.Lemmas.FloerLinks.Greene.Torsion.Monodromy

/-!
# Gluing a solid torus

Let `H : ℝ × ℂ → Y` parametrize a solid torus of a space `X ⊆ Y` and let `A` be what is left of
`X` when the open torus of radius `ρ` is removed.  If the core has monodromy `t`, the torsion of
`X` is that of `A` over `φ t - 1`.

## Main results

* `FloerLinks.Greene.isModelTorsion_of_solidTorus`
-/

open scoped Topology Real
open Metric Set Function MulAction Topology Topology.RelCWComplex

noncomputable section

namespace FloerLinks.Greene

/-- **The solid torus formula.** -/
theorem isModelTorsion_of_solidTorus {Y : Type} [TopologicalSpace Y] [T2Space Y] {X : Set Y}
    {H : ℝ × ℂ → Y} (hH : Continuous H) (hHo : IsOpenMap H)
    (hHi : ∀ p p', H p = H p' ↔ p.2 = p'.2 ∧ ∃ m : ℤ, p.1 - p'.1 = m * (2 * π))
    {ρ : ℝ} (hρ : 0 < ρ) (hX : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 3 * ρ → H (t, w) ∈ X) {A : Set X}
    (hA : A = {x : X | (x : Y) ∉ H '' (univ ×ˢ ball 0 ρ)}) {F G : Type} [TopologicalSpace F]
    [CommGroup G] [MulAction G F] [ContinuousConstSMul G F] {Q : F → X}
    (hQ : IsQuotientCoveringMap Q G) {K : Type} [Field K] (φ : MonoidAlgebra ℤ G →+* K)
    (z : ℝ → X) (hz : ∀ x, (z x : Y) = H (2 * π * x, 0)) {t : G} (ht : HasMonodromy Q z t)
    (hφ : φ (MonoidAlgebra.of ℤ G t) ≠ 1) {τA : K}
    (hτA : IsModelTorsion (preimageSubMulAction (fun g e => hQ.map_smul g (e := e)) A) φ τA) :
    IsModelTorsion F φ (τA * (φ (MonoidAlgebra.of ℤ G t) - 1)⁻¹) := by
  subst hA
  set A := {x : X | (x : Y) ∉ H '' (univ ×ˢ ball 0 ρ)} with hAdef
  have hper : ∀ (w : ℂ), Periodic (fun s : ℝ => H (2 * π * s, w)) 1 := fun w s =>
    (hHi _ _).2 ⟨rfl, 1, by push_cast; ring⟩
  -- the closed solid torus
  let D := closedBall (0 : ℂ) (3 * ρ)
  let κ₀ : UnitAddCircle × D → Y := fun p => (hper (p.2 : ℂ)).lift p.1
  have hκ₀ : ∀ (s : ℝ) (w : D), κ₀ ((s : UnitAddCircle), w) = H (2 * π * s, w) := fun s w =>
    Periodic.lift_coe _ s
  have hκ₀c : Continuous κ₀ := by
    refine ((QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).prodMap
      (IsOpenQuotientMap.id (X := D))).isQuotientMap.continuous_iff.2 ?_
    have h : κ₀ ∘ Prod.map ((↑) : ℝ → UnitAddCircle) id =
        fun p => H (2 * π * p.1, (p.2 : ℂ)) := funext fun p => hκ₀ p.1 p.2
    exact h ▸ hH.comp (by fun_prop)
  have hκ₀X : ∀ p, κ₀ p ∈ X := by
    rintro ⟨a, w⟩
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
    rw [hκ₀]
    exact hX _ _ (mem_closedBall_zero_iff.1 w.2)
  have hπ0 : (2 * π) ≠ 0 := Real.two_pi_pos.ne'
  have hκ₀i : Injective κ₀ := by
    rintro ⟨a, w⟩ ⟨a', w'⟩ h
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨s', rfl⟩ := QuotientAddGroup.mk_surjective a'
    rw [hκ₀, hκ₀, hHi] at h
    obtain ⟨hw, m, hm⟩ := h
    refine Prod.ext ?_ (Subtype.ext hw)
    show (s : UnitAddCircle) = s'
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-m, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    push_cast
    exact mul_right_cancel₀ hπ0 (by linear_combination hm)
  let κ : UnitAddCircle × D → X := fun p => ⟨κ₀ p, hκ₀X p⟩
  have : CompactSpace D := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 (3 * ρ))
  have hκ : IsEmbedding κ := ((hκ₀c.subtype_mk _).isClosedEmbedding fun p p' h =>
    hκ₀i (congrArg Subtype.val h)).isEmbedding
  -- the torus times an interval
  let S := Icc ρ (3 * ρ)
  let pt : UnitAddCircle × S → D := fun p =>
    ⟨((p.2 : ℝ) : ℂ) * (AddCircle.toCircle p.1 : ℂ), mem_closedBall_zero_iff.2 (by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hρ.le.trans p.2.2.1)]
      exact p.2.2.2)⟩
  let ω : (UnitAddCircle × UnitAddCircle) × S → X := fun p => κ (p.1.1, pt (p.1.2, p.2))
  have hptc : Continuous pt := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst))
  have hnorm : ∀ p, ‖(pt p : ℂ)‖ = p.2 := fun p => by
    show ‖((p.2 : ℝ) : ℂ) * (AddCircle.toCircle p.1 : ℂ)‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hρ.le.trans p.2.2.1)]
  have hω : IsEmbedding ω := by
    refine (Continuous.isClosedEmbedding ((hκ₀c.subtype_mk _).comp ((continuous_fst.comp
      continuous_fst).prodMk (hptc.comp ((continuous_snd.comp continuous_fst).prodMk
        continuous_snd)))) fun p p' h => ?_).isEmbedding
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hκ.injective h)
    have h₂' := congrArg Subtype.val h₂
    have hs : (p.2 : ℝ) = p'.2 := (hnorm _).symm.trans ((congrArg norm h₂').trans (hnorm _))
    have hs' : p.2 = p'.2 := Subtype.ext hs
    simp only [Function.comp_apply, pt, hs] at h₂'
    exact Prod.ext (Prod.ext h₁ ((AddCircle.injective_toCircle one_ne_zero) (Subtype.ext
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hρ.trans_le p'.2.2.1).ne') h₂')))) hs'
  have hωr : range ω = A ∩ range κ := by
    ext x
    constructor
    · rintro ⟨⟨⟨a, c⟩, r⟩, rfl⟩
      refine ⟨?_, mem_range_self _⟩
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
      rintro ⟨⟨t', w⟩, ⟨-, hw⟩, h⟩
      rw [show ((ω ((↑s, c), r) : X) : Y) = H (2 * π * s, pt (c, r)) from hκ₀ s _, hHi] at h
      have h1 : ‖w‖ = r := by rw [show w = pt (c, r) from h.1, hnorm]
      linarith [mem_ball_zero_iff.1 hw, r.2.1]
    · rintro ⟨hx, ⟨a, w⟩, rfl⟩
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
      have h1 : ρ ≤ ‖(w : ℂ)‖ := by
        by_contra h
        exact hx ⟨(2 * π * s, w), ⟨mem_univ _, mem_ball_zero_iff.2 (not_le.1 h)⟩, (hκ₀ s w).symm⟩
      refine ⟨(((s : UnitAddCircle), ((Complex.arg (w : ℂ) / (2 * π) : ℝ) : UnitAddCircle)),
        ⟨‖(w : ℂ)‖, h1, mem_closedBall_zero_iff.1 w.2⟩), congrArg κ (Prod.ext rfl ?_)⟩
      refine Subtype.ext ?_
      simp only [pt, AddCircle.toCircle_apply_mk, Circle.coe_exp]
      rw [show (2 * π / 1 * (Complex.arg (w : ℂ) / (2 * π))) = Complex.arg (w : ℂ) by field_simp,
        Complex.norm_mul_exp_arg_mul_I]
  have key : ∀ (y : range κ) p, (y : X) = κ p → hκ.toHomeomorph.symm y = p :=
    fun y p hy => hκ.toHomeomorph.symm_apply_eq.2 (Subtype.ext hy)
  have : ContractibleSpace D :=
    (convex_closedBall (0 : ℂ) (3 * ρ)).contractibleSpace ⟨0, mem_closedBall_self (by linarith)⟩
  have : LocallyPathConnectedSpace D :=
    (convex_closedBall (0 : ℂ) (3 * ρ)).locallyPathConnectedSpace
  have : ContractibleSpace S :=
    (convex_Icc ρ (3 * ρ)).contractibleSpace ⟨ρ, left_mem_Icc.2 (by linarith)⟩
  have : LocallyPathConnectedSpace S := (convex_Icc ρ (3 * ρ)).locallyPathConnectedSpace
  obtain ⟨Λ, hΛ, hΛt⟩ := ht
  have h := IsModelTorsion.glueSolidTori hQ φ (ι := Unit) (B := fun _ => range κ) (A := A)
    (fun x => ?_) (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun _ => hκ.toHomeomorph.symm)
    (fun _ => (Homeomorph.setCongr hωr.symm).trans hω.toHomeomorph.symm)
    (fun _ w => ?_) (fun _ => Λ) (fun _ => t) (fun _ x => ?_)
    (fun _ => by simpa using hΛt 0) (fun _ => hφ) hτA
  · simpa using h
  · -- the interiors cover
    by_cases hx : (x : Y) ∈ H '' (univ ×ˢ ball 0 (3 * ρ))
    · refine Or.inr ⟨(), mem_interior.2 ⟨Subtype.val ⁻¹' (H '' (univ ×ˢ ball 0 (3 * ρ))), ?_,
        (hHo _ (isOpen_univ.prod isOpen_ball)).preimage continuous_subtype_val, hx⟩⟩
      rintro y ⟨⟨s, w⟩, ⟨-, hw⟩, hy⟩
      refine ⟨(((s / (2 * π) : ℝ) : UnitAddCircle), ⟨w, ball_subset_closedBall hw⟩),
        Subtype.ext ?_⟩
      refine (hκ₀ _ _).trans ?_
      rw [← hy, mul_div_cancel₀ _ hπ0]
    · refine Or.inl (mem_interior.2 ⟨Subtype.val ⁻¹' (H '' (Icc 0 (2 * π) ×ˢ closedBall 0 ρ))ᶜ,
        ?_, (((isCompact_Icc.prod (isCompact_closedBall 0 ρ)).image hH).isClosed.isOpen_compl
          ).preimage continuous_subtype_val, ?_⟩)
      · rintro y hy ⟨⟨s, w⟩, ⟨-, hw⟩, hsy⟩
        obtain ⟨s', hs', m, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul s
        exact hy ⟨(s', w), ⟨Ico_subset_Icc_self hs', ball_subset_closedBall hw⟩,
          ((hHi _ _).2 ⟨rfl, -m, by push_cast; ring⟩ :
            H (s', w) = H (s' + (m : ℝ) * (2 * π), w)).trans hsy⟩
      · rintro ⟨⟨s, w⟩, ⟨-, hw⟩, hs⟩
        exact hx ⟨(s, w), ⟨mem_univ _, closedBall_subset_ball (by linarith) hw⟩, hs⟩
  · obtain ⟨p, rfl⟩ := ((Homeomorph.setCongr hωr.symm).trans
      hω.toHomeomorph.symm).symm.surjective w
    rw [Homeomorph.apply_symm_apply]
    exact congrArg Prod.fst (key ⟨ω p, mem_range_self _⟩ _ rfl)
  · have e : Q (Λ x) = κ ((x : UnitAddCircle), ⟨0, mem_closedBall_self (by linarith)⟩) :=
      Subtype.ext (((congrArg Subtype.val (hΛ x)).trans (hz x)).trans
        (hκ₀ x ⟨0, mem_closedBall_self (by linarith)⟩).symm)
    exact ⟨⟨_, e.symm⟩, congrArg Prod.fst (key ⟨_, ⟨_, e.symm⟩⟩ _ e)⟩

end FloerLinks.Greene

end
