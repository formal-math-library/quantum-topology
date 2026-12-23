/-
The horizontal elements of the interval below an affine Coxeter element.
-/
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Frame
import Canon.Lemmas.Links3.Proofs.GarsideBaxter.HorizontalRoots
import Canon.Published3.Coxeter.HorizontalElement

/-!
# Horizontal elements of the interval below an affine Coxeter element

The proofs about an affine Coxeter element `c` call an element of `[1, c]` horizontal if all roots
of its shortest words are horizontal.  A vector is fixed by the element if and only if it is
orthogonal to these roots, so these are the elements that fix the direction of the Coxeter axis, and
on the dual space such an element moves all points at right angles to the axis.
-/

open GarsideBaxter

namespace Published3.Links.HorizontalElements

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}

/-- A product of reflections in a triangular list of roots fixes the vectors that are orthogonal to
all the roots, and no others. -/
theorem rootProd_apply_eq_iff (hmem : ∀ b, b ∈ l) {as : List (B → ℝ)} (has : ∀ a ∈ as, IsRoot M a)
    (htri : as.Pairwise fun a b => eulerForm M l b a = 0) (v : B → ℝ) :
    M.titsRepresentation (rootProd M as) v = v ↔ ∀ a ∈ as, cartanForm M a v = 0 := by
  have hspan : ∀ (bs : List (B → ℝ)), (∀ b ∈ bs, IsRoot M b) →
      M.titsRepresentation (rootProd M bs) v - v ∈ Submodule.span ℝ {x | x ∈ bs} := by
    intro bs hbs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have h1 := ih fun x hx => hbs x (List.mem_cons_of_mem b hx)
      rw [rootProd_cons, map_mul, Module.End.mul_apply,
        titsRepresentation_reflectionOf (hbs b List.mem_cons_self), rootReflection_apply,
        sub_right_comm]
      exact Submodule.sub_mem _ (Submodule.span_mono (fun x hx => List.mem_cons_of_mem b hx) h1)
        (Submodule.smul_mem _ _ (Submodule.subset_span List.mem_cons_self))
  induction as with
  | nil => simp
  | cons a as ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 htri
    have has' : ∀ b ∈ as, IsRoot M b := fun b hb => has b (List.mem_cons_of_mem a hb)
    have ha := has a List.mem_cons_self
    have h3 : M.titsRepresentation (rootProd M as) v = v ↔ ∀ b ∈ as, cartanForm M b v = 0 :=
      ih has' h2
    rw [List.forall_mem_cons, ← h3, rootProd_cons, map_mul, Module.End.mul_apply,
      titsRepresentation_reflectionOf ha, rootReflection_apply]
    constructor
    · intro h
      set w := M.titsRepresentation (rootProd M as) v
      have h4 : eulerForm M l (w - v) a = 0 := by
        have : Submodule.span ℝ {x | x ∈ as} ≤ LinearMap.ker ((eulerForm M l).flip a) :=
          Submodule.span_le.2 fun x hx => h1 x hx
        exact this (hspan as has')
      have h5 : w - v = cartanForm M a w • a := by
        rw [sub_eq_iff_eq_add] at h ⊢
        exact h.trans (add_comm _ _)
      rw [h5, map_smul, LinearMap.smul_apply, ha.eulerForm_self M hmem, smul_eq_mul, mul_one] at h4
      rw [h4, zero_smul, sub_zero] at h
      exact ⟨h ▸ h4, h⟩
    · rintro ⟨h4, h5⟩
      rw [h5, h4, zero_smul, sub_zero]

variable (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hM hl hmem in
/-- **The horizontal elements of the proofs are the horizontal elements** below the Coxeter
element. -/
theorem isHorizontalElement_iff {u : M.Group} : IsHorizontalElement M l u ↔
    Coxeter.IsHorizontalElement M (M.toCoxeterSystem.wordProd l) u := by
  refine and_congr_right fun hu => ?_
  have hker := finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
  obtain ⟨as, has, hla, hp⟩ := exists_minimal_rootList u
  have has' : ∀ a ∈ as, IsRoot M a := fun a ha => (has a ha).1
  have h1 : intervalSpace M u ≤ LinearMap.ker (eulerForm M l (nullVector M)) ↔
      ∀ a ∈ as, ∀ v ∈ Coxeter.axisDirection M (M.toCoxeterSystem.wordProd l),
        cartanForm M a v = 0 := by
    rw [intervalSpace_eq_span hl hmem hker hu has' hp hla, Submodule.span_le]
    refine forall₂_congr fun a ha => ?_
    have h2 : ∀ v, cartanForm M a v = 0 ↔ Coxeter.bilinearForm M v a = 0 := fun v => by
      rw [cartanForm_comm, RootReflections.cartanForm_eq, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_zero_iff_right two_ne_zero]
    have h3 := HorizontalRoots.isHorizontalRoot_iff hM hl hmem (α := a)
    rw [Coxeter.mem_rootsAlong_horizontalRootSystem] at h3
    simp only [h2]
    exact ⟨fun h => (h3.1 ⟨has' a ha, (has a ha).2, h⟩).1.2, fun h => (h3.2
      ⟨⟨(CoxeterRoots.isRoot_iff_mem_rootSystem M a).1 (has' a ha), h⟩, (has a ha).2⟩).2.2⟩
  have h2 : ∀ v, (∀ f : B → ℝ, (M.dualTitsRepresentation u f - f) ⬝ᵥ v = 0) ↔
      M.titsRepresentation u v = v := fun v => by
    have h3 : ∀ f : B → ℝ, (M.dualTitsRepresentation u f - f) ⬝ᵥ v =
        f ⬝ᵥ (M.titsRepresentation u⁻¹ v - v) := fun f => by
      rw [sub_dotProduct, dualTitsRepresentation_dotProduct, dotProduct_sub]
    simp only [h3]
    constructor
    · intro h
      have h4 : M.titsRepresentation u⁻¹ v = v := sub_eq_zero.1 (dotProduct_eq_zero _ fun f => by
        rw [dotProduct_comm]
        exact h f)
      conv_lhs => rw [← h4]
      exact M.titsRepresentation.self_inv_apply u v
    · intro h f
      conv_lhs => rw [← h, M.titsRepresentation.inv_self_apply, h, sub_self, dotProduct_zero]
  have htri := pairwise_of_mem hl hmem hker hu has' hp hla
  have h3 : ∀ v, M.titsRepresentation u v = v ↔ ∀ a ∈ as, cartanForm M a v = 0 := fun v => by
    rw [← hp]
    exact rootProd_apply_eq_iff hmem has' htri v
  rw [h1]
  exact ⟨fun h f v hv => (h2 v).2 ((h3 v).2 fun a ha => h a ha v hv) f,
    fun h a ha v hv => (h3 v).1 ((h2 v).1 fun f => h f v hv) a ha⟩

end Published3.Links.HorizontalElements
