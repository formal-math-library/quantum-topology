import Canon.Bridge.Proofs.TorusTheorem.Fibre.GroupCut
import Canon.Bridge.Proofs.TorusTheorem.Fibre.NestedTree
import Canon.Lemmas.TorusTheorem.Ends
import Canon.Published2.AlmostStabilizer
import Canon.Published2.NestedSets.Basic
import Canon.Published2.RelativeEnds.HFinite

/-!
# Cuts of a group in the proof of the torus theorem

The proof of the torus theorem has its own forms of three notions of the theory of ends of groups.
They agree with the official ones for every group, every subgroup and every subset.

## Main results

* `Published2.Links.TorusTheorem.jumpGroup_eq`: the elements of a group whose right translation
  moves finitely many elements across a subset are the almost stabiliser of the subset for the
  action of the group on itself on the right.
* `Published2.Links.TorusTheorem.sides_eq`: the sides of a cut of a group are its translates and
  their complements.
* `Published2.Links.TorusTheorem.cosetFinite_iff`: a subset lies in finitely many cosets of a
  subgroup exactly when it is finite modulo the subgroup.
-/

open Set MulOpposite
open scoped Pointwise symmDiff

namespace Published2.Links.TorusTheorem

variable {G : Type*} [Group G]

/-- **The jump group of a subset is its almost stabiliser** for the action of the group on itself
on the right. -/
theorem jumpGroup_eq (S : Set G) :
    Canon.OptimalCut.jumpGroup S = (AlmostStabilizer.almostStabilizer Gᵐᵒᵖ S).unop := by
  ext s
  have h : (op s • S) ∆ S = (· * s) '' {q | ¬(q ∈ S ↔ q * s ∈ S)} := by
    ext q
    have hq : q ∈ op s • S ↔ q * s⁻¹ ∈ S := mem_smul_set_iff_inv_smul_mem
    rw [mem_symmDiff, hq]
    constructor
    · exact fun h => ⟨q * s⁻¹, fun e => by
        rw [inv_mul_cancel_right] at e; tauto, inv_mul_cancel_right q s⟩
    · rintro ⟨r, hr, rfl⟩
      have hr' : ¬(r ∈ S ↔ r * s ∈ S) := hr
      show _ ∧ _ ∨ _ ∧ _
      rw [mul_inv_cancel_right]
      tauto
  show {q | ¬(q ∈ S ↔ q * s ∈ S)}.Finite ↔ ((op s • S) ∆ S).Finite
  rw [h, finite_image_iff (mul_left_injective s).injOn]

/-- **The sides of a cut are its translates and their complements.** -/
theorem sides_eq (C : Set G) :
    _root_.TorusTheorem.NestedTree.sides C = NestedSets.translates G C :=
  rfl

/-- **A subset lies in finitely many cosets of a subgroup exactly when it is finite modulo the
subgroup.** -/
theorem cosetFinite_iff (H : Subgroup G) (A : Set G) :
    _root_.TorusTheorem.CosetFinite H A ↔ RelativeEnds.IsHFinite H A := by
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨T, T.finite_toSet, fun x hx => (hT x hx).elim fun f hf =>
      ⟨x * f⁻¹, hf.2, f, hf.1, inv_mul_cancel_right x f⟩⟩
  · rintro ⟨F, hF, hA⟩
    refine ⟨hF.toFinset, fun x hx => ?_⟩
    obtain ⟨h, hh, f, hf, rfl⟩ := hA hx
    exact ⟨f, hF.mem_toFinset.2 hf, by simpa using hh⟩

end Published2.Links.TorusTheorem
