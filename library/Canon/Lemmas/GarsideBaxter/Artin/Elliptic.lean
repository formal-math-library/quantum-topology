import Canon.Lemmas.GarsideBaxter.Artin.Interval
import Canon.Lemmas.GarsideBaxter.NonCrossing.Carter

/-!
# The order between elliptic elements of the interval

Let `v` be an element of `[1, c]` whose subspace is annihilated by a form in the interior of the
Tits cone (an elliptic element). A triangular list of roots inside the subspace of `v` has a
product below `v`; so below such elements the order is inclusion of subspaces.

* `GarsideBaxter.rootProd_le_of_forall_mem`: the product of a triangular list lies below `v`.
* `GarsideBaxter.le_of_intervalSpace_le`: inclusion of subspaces implies the order.
-/

namespace GarsideBaxter

open Module Submodule

variable {B : Type*} {M : CoxeterMatrix B} [Fintype B] [DecidableEq B]

/-- A form that vanishes on the displacements of `g` is fixed by `g`. -/
theorem dualTitsRepresentation_eq_self_of_forall {g : M.Group} {ξ : B → ℝ}
    (h : ∀ y : B → ℝ, ∑ r, (y - M.titsRepresentation g y) r * ξ r = 0) :
    M.dualTitsRepresentation g ξ = ξ := by
  refine funext fun s => ?_
  rw [M.dualTitsRepresentation_apply]
  have h1 := h (M.titsRepresentation g⁻¹ (Pi.single s 1))
  rw [Representation.self_inv_apply] at h1
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at h1
  simp [CoxeterMatrix.root, h1, Pi.single_apply]

section Coxeter

variable {l : List B} (hl : l.Nodup) (hmem : ∀ b, b ∈ l)
variable (hker : finrank ℝ (LinearMap.ker (cartanForm M)) ≤ 1)
variable {v : M.Group}
  (hv : v ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))
variable {ξ : B → ℝ} (hξ : ξ ∈ interior M.titsCone)
  (hξv : ∀ x ∈ intervalSpace M v, ∑ r, x r * ξ r = 0)

include hl hmem hker hv hξ hξv in
/-- The product of a triangular list of roots in the subspace of an elliptic element `v` is an
element below `v`, of reflection length the number of roots. -/
theorem rootProd_le_of_forall_mem {as : List (B → ℝ)} (has : ∀ a ∈ as, IsRoot M a)
    (htri : as.Pairwise fun a b => eulerForm M l b a = 0)
    (hmemv : ∀ a ∈ as, a ∈ intervalSpace M v) :
    reflectionLength M.toCoxeterSystem (rootProd M as) = as.length ∧
      reflectionLength M.toCoxeterSystem (rootProd M as) +
        reflectionLength M.toCoxeterSystem ((rootProd M as)⁻¹ * v) =
          reflectionLength M.toCoxeterSystem v := by
  set u := rootProd M as with hu
  set g := u⁻¹ * v with hg
  have hE := eulerForm_add_flip M hmem
  have hsq := cartanForm_self_of_forall_isRoot has
  have hS : span ℝ {x | x ∈ as} ≤ intervalSpace M v := span_le.2 hmemv
  have hU : ∀ z, z - M.titsRepresentation u z ∈ span ℝ {x | x ∈ as} := fun z => by
    rw [hu, titsRepresentation_rootProd has]
    exact Triangular.sub_prod_mem_span as z
  have hUE : ∀ a ∈ as, ∀ z, eulerForm M l a (z - M.titsRepresentation u z) = cartanForm M a z :=
    fun a ha z => by
      rw [hu, titsRepresentation_rootProd has]
      exact Triangular.apply_sub_prod hE hsq htri (x := a) (subset_span ha) z
  -- the displacements of `g` lie in the subspace of `v`, left orthogonal to the roots
  let Z : Submodule ℝ (B → ℝ) :=
    intervalSpace M v ⊓ ⨅ a ∈ as, LinearMap.ker ((eulerForm M l).flip a)
  have hZ : LinearMap.range (1 - M.titsRepresentation g) ≤ Z := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.sub_apply, Module.End.one_apply]
    suffices H : ∀ z, z = y - M.titsRepresentation g y → z ∈ Z from H _ rfl
    intro z hz
    have huz : M.titsRepresentation u z =
        (y - M.titsRepresentation v y) - (y - M.titsRepresentation u y) := by
      rw [hz, map_sub, ← Module.End.mul_apply (M.titsRepresentation u), ← map_mul, hg,
        mul_inv_cancel_left]
      abel
    have hzv : z ∈ intervalSpace M v := by
      have h1 := add_mem (hS (hU z))
        (sub_mem (sub_titsRepresentation_mem_intervalSpace hl hmem hker hv y) (hS (hU y)))
      rwa [← huz, sub_add_cancel] at h1
    refine mem_inf.2 ⟨hzv, (Submodule.mem_iInf _).2 fun a => (Submodule.mem_iInf _).2 fun ha => ?_⟩
    have h1 := hUE a ha z
    rw [map_sub, huz, map_sub,
      eulerForm_sub_titsRepresentation hl hmem hker hv (hmemv a ha) y, hUE a ha y, sub_self,
      sub_zero] at h1
    rw [LinearMap.mem_ker, LinearMap.BilinForm.flip_apply]
    linarith [hE a z]
  have hdisj : Disjoint Z (span ℝ {x | x ∈ as}) := by
    refine disjoint_iff_inf_le.2 fun x hx => ?_
    obtain ⟨hxZ, hxS⟩ := mem_inf.1 hx
    refine (mem_bot ℝ).2 (Triangular.eq_zero_of_forall_right hE hsq htri hxS fun a ha => ?_)
    have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (mem_inf.1 hxZ).2 a) ha
    simpa using this
  have hfix : M.dualTitsRepresentation g ξ = ξ :=
    dualTitsRepresentation_eq_self_of_forall fun y =>
      hξv _ (mem_inf.1 (hZ ⟨y, by simp⟩)).1
  have h1 := reflectionLength_eq_finrank_of_mem_interior hξ hfix
  rw [← LinearMap.range_neg, neg_sub] at h1
  have h2 := Submodule.finrank_mono hZ
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq Z (span ℝ {x | x ∈ as})
  rw [hdisj.eq_bot, finrank_bot, add_zero, Triangular.finrank_span hE hsq htri] at h3
  have h4 : finrank ℝ (Z ⊔ span ℝ {x | x ∈ as} : Submodule ℝ (B → ℝ)) ≤
      finrank ℝ (intervalSpace M v) := Submodule.finrank_mono (sup_le inf_le_left hS)
  rw [finrank_intervalSpace hl hmem hker hv] at h4
  have h5 := reflectionLength_mul_le M.toCoxeterSystem u g
  rw [show u * g = v by rw [hg, mul_inv_cancel_left]] at h5
  have h6 := reflectionLength_rootProd_le (M := M) has
  rw [← hu] at h6
  constructor <;> omega

include hl hmem hker hv hξ hξv in
/-- Below an elliptic element, inclusion of subspaces implies the order. -/
theorem le_of_intervalSpace_le {u : M.Group}
    (hu : u ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))
    (hle : intervalSpace M u ≤ intervalSpace M v) :
    reflectionLength M.toCoxeterSystem u + reflectionLength M.toCoxeterSystem (u⁻¹ * v) =
      reflectionLength M.toCoxeterSystem v := by
  obtain ⟨as, has, hla, hp⟩ := exists_minimal_rootList u
  obtain ⟨bs, hbs, hlb, hq⟩ := exists_minimal_rootList (u⁻¹ * M.toCoxeterSystem.wordProd l)
  have has' : ∀ a ∈ as, IsRoot M a := fun a ha => (has a ha).1
  have htri := (List.pairwise_append.1 (pairwise_append_of_mem hl hmem hker hu has'
    (fun b hb => (hbs b hb).1) hp hq hla hlb).1).1
  rw [← hp]
  refine (rootProd_le_of_forall_mem hl hmem hker hv hξ hξv has' htri fun a ha => hle ?_).2
  rw [intervalSpace_eq_span hl hmem hker hu has' hp hla]
  exact subset_span ha

end Coxeter

end GarsideBaxter
