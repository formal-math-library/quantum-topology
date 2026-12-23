/-
The elements killed by the square of the radical of the dual of a pointed bialgebra.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Maximal
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Radical.Nilpotent

/-!
# The first step of the coradical filtration

With forms `e a` dual to the group-like elements `a`, an element `x` killed by all products of two
forms vanishing on the group splits into parts `φ ↦ (e a * φ * e b) x`, each of which is skew
primitive up to a multiple of `a`.  So for a maximal skew primitive family the square of the
radical consists of the forms vanishing on the group and on its translates of the members.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.IsMaximal.mem_span_of_forall_mul`: the span.
* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.IsMaximal.mem_vanishing_sq`: the dual form.
-/

noncomputable section

open TensorProduct Coalgebra Hopf

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k H Γ ι : Type*} [Field k] [Ring H] [Bialgebra k H] [CommGroup Γ]
  [FiniteDimensional k H] {F : SkewFamily k H Γ ι}

/-- Evaluation of a two-sided translate at `x` is an element. -/
theorem exists_eval_eq (φ ψ : Dual k H) (x : H) :
    ∃ y : H, ∀ ξ : Dual k H, ξ y = (φ * ξ * ψ) x := by
  let L : Module.Dual k (Module.Dual k H) :=
    Module.Dual.eval k H x ∘ₗ (Hopf.Dual.linearEquiv k H).toLinearMap ∘ₗ
      LinearMap.mulLeft k φ ∘ₗ LinearMap.mulRight k ψ ∘ₗ
        (Hopf.Dual.linearEquiv k H).symm.toLinearMap
  refine ⟨(Module.evalEquiv k H).symm L, fun ξ => ?_⟩
  rw [← Hopf.Dual.linearEquiv_apply, Module.apply_evalEquiv_symm_apply]
  simp [L, mul_assoc]

/-- A group of group-like elements in a finite-dimensional bialgebra is finite. -/
theorem SkewFamily.finite_group (F : SkewFamily k H Γ ι) : Finite Γ :=
  (linearIndependent_group F.isGroupLikeElem F.injective_group).finite

omit [FiniteDimensional k H] in
/-- A form is, up to the radical, constant on the forms dual to one group-like element. -/
theorem SkewFamily.mul_sub_mem_vanishing
    (hG : ∀ g, IsGroupLikeElem k g → g ∈ Set.range F.group) {a : Γ} {e : Dual k H}
    (ha : e (F.group a) = 1) (ha' : ∀ b, b ≠ a → e (F.group b) = 0) (φ : Dual k H) :
    e * φ - φ (F.group a) • e ∈ vanishing k H ∧ φ * e - φ (F.group a) • e ∈ vanishing k H := by
  constructor <;> intro g hg <;> obtain ⟨b, rfl⟩ := hG g hg <;>
    rw [Hopf.Dual.sub_apply, Hopf.Dual.smul_apply, dual_mul_apply_groupLike _ _ hg] <;>
    by_cases hb : b = a
  all_goals first
    | (subst hb; rw [ha]; ring)
    | (rw [ha' b hb]; ring)

/-- An element killed by the products of two forms of the radical has, between two group-like
elements, a part which differs from a skew primitive element by a multiple of the first. -/
theorem SkewFamily.comul_part (hG : ∀ g, IsGroupLikeElem k g → g ∈ Set.range F.group) {x y : H}
    (hx : ∀ φ ∈ vanishing k H, ∀ ψ ∈ vanishing k H, (φ * ψ) x = 0) {a b : Γ} {ea eb : Dual k H}
    (ha : ea (F.group a) = 1) (ha' : ∀ c, c ≠ a → ea (F.group c) = 0) (hb : eb (F.group b) = 1)
    (hb' : ∀ c, c ≠ b → eb (F.group c) = 0) (hy : ∀ ξ, ξ y = (ea * ξ * eb) x) :
    comul (R := k) (y - (ea * eb) x • F.group a) =
      (y - (ea * eb) x • F.group a) ⊗ₜ F.group b +
        F.group a ⊗ₜ (y - (ea * eb) x • F.group a) := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun f => ?_)
  obtain ⟨s, rfl⟩ := (Hopf.Dual.dualDistribEquiv k H).surjective f
  rw [map_sub, sub_eq_zero]
  simp only [Hopf.Dual.dualDistribEquiv_apply]
  induction s with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply] at hs ht ⊢; rw [hs, ht]; ring
  | tmul φ ψ =>
    set E := (ea * eb) x
    have hmain : (φ * ψ) y =
        φ (F.group a) * ψ y + ψ (F.group b) * φ y - φ (F.group a) * ψ (F.group b) * E := by
      have h0 := hx _ (F.mul_sub_mem_vanishing hG ha ha' φ).1 _
        (F.mul_sub_mem_vanishing hG hb hb' ψ).2
      simp only [hy]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Hopf.Dual.sub_apply,
        Hopf.Dual.smul_apply, ← mul_assoc] at h0 ⊢
      linear_combination h0
    rw [← Hopf.Dual.mul_apply_eq_dualDistrib]
    simp only [map_add, Hopf.Dual.dualDistrib_tmul, map_sub, map_smul, smul_eq_mul, hmain,
      dual_mul_apply_groupLike _ _ (F.isGroupLikeElem a)]
    ring

omit [FiniteDimensional k H] in
variable (F) in
/-- The span of the group and of its translates of the members is kept by the group. -/
theorem SkewFamily.group_mul_mem_span (a : Γ) {y : H} (hy : y ∈ Submodule.span k
      (Set.range (Sum.elim F.group fun p : Γ × ι => F.group p.1 * F.x p.2))) :
    F.group a * y ∈ Submodule.span k
      (Set.range (Sum.elim F.group fun p : Γ × ι => F.group p.1 * F.x p.2)) := by
  refine (Submodule.span_le.2 ?_ : _ ≤ (Submodule.span k _).comap (LinearMap.mulLeft k _)) hy
  rintro _ ⟨b | ⟨b, i⟩, rfl⟩
  · exact Submodule.subset_span ⟨Sum.inl (a * b), map_mul F.group a b⟩
  · exact Submodule.subset_span ⟨Sum.inr (a * b, i), by simp [mul_assoc]⟩

/-- **The first step of the coradical filtration.**  With a maximal family over all group-like
elements, an element killed by the products of two forms of the radical is in the span of the
group and of its translates of the members. -/
theorem SkewFamily.IsMaximal.mem_span_of_forall_mul (hF : F.IsMaximal)
    (hG : ∀ g, IsGroupLikeElem k g → g ∈ Set.range F.group) {x : H}
    (hx : ∀ φ ∈ vanishing k H, ∀ ψ ∈ vanishing k H, (φ * ψ) x = 0) :
    x ∈ Submodule.span k
      (Set.range (Sum.elim F.group fun p : Γ × ι => F.group p.1 * F.x p.2)) := by
  classical
  have := F.finite_group
  have := Fintype.ofFinite Γ
  set W := Submodule.span k
    (Set.range (Sum.elim F.group fun p : Γ × ι => F.group p.1 * F.x p.2))
  have hgW : ∀ a, F.group a ∈ W := fun a => Submodule.subset_span ⟨Sum.inl a, rfl⟩
  have hex : ∀ a, ∃ φ : Dual k H, φ (F.group a) = 1 ∧ ∀ b, b ≠ a → φ (F.group b) = 0 := fun a =>
    exists_dual_group F.isGroupLikeElem F.injective_group a
  choose d he he' using hex
  set j : Dual k H := ∑ a, d a - 1
  have hj : j ∈ vanishing k H := fun g hg => by
    obtain ⟨b, rfl⟩ := hG g hg
    have : (∑ a, d a : Dual k H) (F.group b) = ∑ a, d a (F.group b) := by
      induction (Finset.univ : Finset Γ) using Finset.induction with
      | empty => simp
      | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, Hopf.Dual.add_apply, ih]
    rw [Hopf.Dual.sub_apply, this, Hopf.Dual.one_apply, hg.counit_eq_one,
      Finset.sum_eq_single b (fun c _ hc => he' c b (Ne.symm hc))
        (fun h => absurd (Finset.mem_univ b) h),
      he b, sub_self]
  choose y hy using fun a b => exists_eval_eq (d a) (d b) x
  -- the parts
  have hyW : ∀ a b, y a b ∈ W := by
    intro a b
    have hc := F.comul_part hG hx (he a) (he' a) (he b) (he' b) (hy a b)
    set z := y a b - (d a * d b) x • F.group a with hz
    have hz' : comul (R := k) (F.group b⁻¹ * z) =
        (F.group b⁻¹ * z) ⊗ₜ 1 + F.group (b⁻¹ * a) ⊗ₜ (F.group b⁻¹ * z) := by
      rw [Bialgebra.comul_mul, (F.isGroupLikeElem _).comul_eq_tmul_self, hc, mul_add,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul,
        ← map_mul, inv_mul_cancel, map_one]
    have hmem : F.group b⁻¹ * z ∈ W := by
      refine (sup_le ?_ ?_ : _ ≤ W) (hF _ _ hz')
      · exact Submodule.span_mono (by rintro _ ⟨c, rfl⟩; exact ⟨Sum.inl c, rfl⟩)
      · exact Submodule.span_mono (by rintro _ ⟨i, -, rfl⟩; exact ⟨Sum.inr (1, i), by simp⟩)
    have hb := F.group_mul_mem_span b hmem
    rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at hb
    rw [← sub_add_cancel (y a b) ((d a * d b) x • F.group a), ← hz]
    exact add_mem hb (W.smul_mem _ (hgW a))
  -- what is left
  have key : x = ∑ a, ∑ b, y a b - ∑ a, (j * d a) x • F.group a -
      ∑ a, (d a * j) x • F.group a := by
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun f => ?_)
    set ξ : Dual k H := (Hopf.Dual.linearEquiv k H).symm f
    have hξ : ∀ v, f v = ξ v := fun v => rfl
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, hξ, hy]
    let ev : Dual k H →ₗ[k] k :=
      Module.Dual.eval k H x ∘ₗ (Hopf.Dual.linearEquiv k H).toLinearMap
    change ev ξ - (∑ a, ∑ b, ev (d a * ξ * d b) - ∑ a, ev (j * d a) * ξ (F.group a) -
      ∑ a, ev (d a * j) * ξ (F.group a)) = 0
    have h1 : ∑ a, ev (j * d a) * ξ (F.group a) = ev (j * ξ * (1 + j)) := by
      rw [show 1 + j = ∑ a, d a from add_sub_cancel _ _, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h := hx _ hj _ (F.mul_sub_mem_vanishing hG (he a) (he' a) ξ).2
      simp only [mul_sub, mul_smul_comm, Hopf.Dual.sub_apply, Hopf.Dual.smul_apply,
        ← mul_assoc] at h
      exact (mul_comm _ _).trans (sub_eq_zero.1 h).symm
    have h2 : ∑ a, ev (d a * j) * ξ (F.group a) = ev ((1 + j) * ξ * j) := by
      rw [show 1 + j = ∑ a, d a from add_sub_cancel _ _, Finset.sum_mul, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h := hx _ (F.mul_sub_mem_vanishing hG (he a) (he' a) ξ).1 _ hj
      simp only [sub_mul, smul_mul_assoc, Hopf.Dual.sub_apply, Hopf.Dual.smul_apply] at h
      exact (mul_comm _ _).trans (sub_eq_zero.1 h).symm
    have h3 : ∑ a, ∑ b, ev (d a * ξ * d b) = ev ((1 + j) * ξ * (1 + j)) := by
      simp only [show 1 + j = ∑ a, d a from add_sub_cancel _ _, Finset.sum_mul, Finset.mul_sum,
        map_sum]
      rw [Finset.sum_comm]
    have h4 : ev (j * ξ * j) = 0 := hx _ (mul_mem_vanishing_right hj ξ) _ hj
    rw [h1, h2, h3]
    simp only [add_mul, mul_add, one_mul, mul_one, map_add, h4]
    ring
  rw [key]
  exact sub_mem (sub_mem (W.sum_mem fun a _ => W.sum_mem fun b _ => hyW a b)
    (W.sum_mem fun a _ => W.smul_mem _ (hgW a))) (W.sum_mem fun a _ => W.smul_mem _ (hgW a))

/-- **The square of the radical** consists of the forms vanishing on the group and on its
translates of the members. -/
theorem SkewFamily.IsMaximal.mem_vanishing_sq (hF : F.IsMaximal)
    (hG : ∀ g, IsGroupLikeElem k g → g ∈ Set.range F.group) {φ : Dual k H}
    (h0 : ∀ a, φ (F.group a) = 0) (h1 : ∀ a i, φ (F.group a * F.x i) = 0) :
    φ ∈ vanishing k H ^ 2 := by
  set P := (vanishing k H ^ 2).map (Hopf.Dual.linearEquiv k H).toLinearMap with hP
  have hle : P.dualCoannihilator ≤ LinearMap.ker φ.ofConv := by
    intro x hx
    rw [Submodule.mem_dualCoannihilator] at hx
    have hx' : ∀ a ∈ vanishing k H, ∀ b ∈ vanishing k H, (a * b) x = 0 := fun a ha b hb =>
      hx _ ⟨a * b, by rw [pow_two]; exact Submodule.mul_mem_mul ha hb, rfl⟩
    refine Submodule.span_le.2 ?_ (hF.mem_span_of_forall_mul hG hx')
    rintro _ ⟨a | ⟨a, i⟩, rfl⟩
    · exact h0 a
    · exact h1 a i
  have h : Hopf.Dual.linearEquiv k H φ ∈ P.dualCoannihilator.dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 fun x hx => hle hx
  rw [Subspace.dualCoannihilator_dualAnnihilator_eq, hP, Submodule.mem_map] at h
  obtain ⟨ψ, hψ, e⟩ := h
  rwa [(Hopf.Dual.linearEquiv k H).injective e] at hψ

end GarsideBaxter.FiniteGeneration.Pointed
