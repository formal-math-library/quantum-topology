/-
Invertible graded vector spaces.
-/
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TensorCat.VecG.SingleBraiding

/-!
# Invertible graded vector spaces

* `FurtherTheory.nonempty_mulEquiv_units_vecG`: the classes of invertible `G`-graded vector spaces
  are the lines, a copy of `G`.
-/

noncomputable section

namespace FurtherTheory

open TensorCat CategoryTheory MonoidalCategory

universe u v

variable (k : Type u) [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- **The invertible objects among the `G`-graded vector spaces are the lines.** -/
theorem nonempty_mulEquiv_units_vecG : Nonempty (G ≃* (Skeleton (VecG k ω))ˣ) := by
  have hmul (a b : G) : toSkeleton (VecG.single k ω (a * b)) =
      toSkeleton (VecG.single k ω a) * toSkeleton (VecG.single k ω b) := by
    obtain ⟨i⟩ := VecG.nonempty_single_tensor_single_iso (k := k) (ω := ω) a b
    exact (congr_toSkeleton_of_iso i.symm).trans (Skeleton.toSkeleton_tensorObj _ _)
  let φ : G →* Skeleton (VecG k ω) :=
    { toFun := fun a => toSkeleton (VecG.single k ω a)
      map_one' := Skeleton.one_eq.symm
      map_mul' := hmul }
  refine ⟨MulEquiv.ofBijective φ.toHomUnits ⟨fun a b h => ?_, fun x => ?_⟩⟩
  · obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.1 (congrArg Units.val h)
    obtain ⟨_, hi⟩ := VecG.exists_deg_eq_of_iso e PUnit.unit
    exact hi
  · obtain ⟨X, hX⟩ : ∃ X, toSkeleton X = x.1 := _root_.Quotient.exists_rep _
    have hf : IsFusion k (VecG k ω) := VecG.isFusion
    have hi : IsInvertible X :=
      (exists_exactPairing_isIso_iff _).2 ((isUnit_toSkeleton_iff _).1 (hX ▸ x.isUnit))
    have : Simple (𝟙_ (VecG k ω)) := IsFusion.simple_unit k (VecG k ω)
    have := hi.simple_tensor_left k (𝟙_ (VecG k ω))
    have : Simple X := Simple.of_iso (ρ_ X).symm
    obtain ⟨i, _⟩ := VecG.exists_iso_single_of_simple X
    exact ⟨X.deg i, Units.ext ((congr_toSkeleton_of_iso (asIso (VecG.incl X i))).trans hX)⟩

end FurtherTheory

end
