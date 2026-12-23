import Canon.Lemmas.FurtherTheory.StolzTeichner.LabelCircle
import Canon.Lemmas.FurtherTheory.StolzTeichner.PartTwist
import Canon.Lemmas.FurtherTheory.StolzTeichner.PointCircle
import Canon.Lemmas.FurtherTheory.StolzTeichner.SuperLine
import Canon.Lemmas.FurtherTheory.StolzTeichner.TensorFrames

/-!
# The dimension of the algebra of the circle

## Main definitions

* `FurtherTheory.Twist.HasRank T n`: the algebra of the circle is free with `n` even generators.

## Main results

* `FurtherTheory.Twist.HasRank.finrank_eq`: the rank is the dimension.
* `FurtherTheory.hasRank_labelTwist`: for the twist of a set of labels it is the number of labels.
* `FurtherTheory.finrank_partTwist`: the twist of the empty part of the point gives it zero.
-/

open TopologicalSpace Set Module
open scoped Manifold

noncomputable section

namespace FurtherTheory

open CSManifold ModuleSheaf SuperCylinder Bordism.Over

theorem finrank_functions_point : finrank ℂ ((superDomain 0 0 ⊤).functions ⊤) = 1 := by
  have := nontrivial_functions (S := superDomain 0 0 ⊤) (U := ⊤) (x := ⟨0, trivial⟩) trivial
  refine finrank_eq_one 1 one_ne_zero fun w => ?_
  obtain ⟨φ, hφ⟩ := (superDomain 0 0 ⊤).exists_value (U := ⊤) (x := ⟨0, trivial⟩) trivial
  refine ⟨φ w, (Algebra.algebraMap_eq_smul_one _).symm.trans
    (eq_algebraMap_of_hasValue fun s => ?_).symm⟩
  obtain rfl : s = ⟨0, trivial⟩ := Subtype.ext (Subsingleton.elim _ _)
  exact (hφ w (φ w)).2 rfl

/-- The algebra that the twist `T` gives to the circle is free with `n` even generators. -/
def Twist.HasRank (T : Twist.{0} 𝓘(ℝ, Unit) Unit) (n : ℕ) : Prop :=
  ∃ e : Fin n → (T.obj (refl pointCircle)).sections ⊤, (T.obj (refl pointCircle)).IsFrame e

theorem Twist.HasRank.finrank_eq {T : Twist.{0} 𝓘(ℝ, Unit) Unit} {n : ℕ} (h : T.HasRank n) :
    finrank ℂ ((T.obj (refl pointCircle)).sections ⊤) = n := by
  obtain ⟨e, he⟩ := h
  have : Module.Finite ℂ ((superDomain 0 0 ⊤).functions ⊤) :=
    Module.finite_of_finrank_pos (finrank_functions_point ▸ one_pos)
  rw [← ((LinearEquiv.ofBijective _ (he.bijective le_rfl)).restrictScalars ℂ).finrank_eq,
    finrank_pi_fintype]
  simp [finrank_functions_point]

/-- If the algebra of the circle is free on an even element, then its rank is one. -/
theorem Twist.hasRank_one {T : Twist.{0} 𝓘(ℝ, Unit) Unit}
    {e : (T.obj (refl pointCircle)).sections ⊤} (he : (T.obj (refl pointCircle)).IsFreeOn e)
    (hp : (T.obj (refl pointCircle)).parity ⊤ e = e) : T.HasRank 1 :=
  ⟨_, he.isFrame hp⟩

theorem hasRank_labelTwist (F : Type) [Finite F] : (labelTwist F _ _).HasRank (Nat.card F) :=
  let ⟨e, he, _⟩ := exists_idempotents (Finite.equivFin F).symm pointCircle
    (connectedSpace_circle ⊤ 0)
  ⟨e, he⟩

theorem finrank_partTwist :
    finrank ℂ (((partTwist 𝓘(ℝ, Unit) ⊥).obj (refl pointCircle)).sections ⊤) = 0 := by
  have : Subsingleton (((partTwist 𝓘(ℝ, Unit) ⊥).obj (refl pointCircle)).sections ⊤) :=
    subsingleton_cutFunctions (within_bot fun s =>
      let ⟨x, hx⟩ := (connectedSpace_circle ⊤ 0 s).toNonempty
      ⟨x, hx⟩) ⊤
  exact finrank_zero_of_subsingleton

end FurtherTheory

end
