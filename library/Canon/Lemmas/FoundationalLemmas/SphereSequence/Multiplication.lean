import Canon.AlgebraicTopology.Spectrum.Symmetric.SmashProduct

/-!
# The multiplication of the sphere sequence

On the summand of bidegree `(p, q)` of `S ⊗ S` the multiplication `m : S ⊗ S → S` sends `v ∧ w` to
the juxtaposition of the coordinates of `v` and `w`.

## Main results

* `FoundationalLemmas.SphereSequence.sphereMul_summand_some`: the value on non-base simplices.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  SSet.SymmetricSpectrum

namespace FoundationalLemmas.SphereSequence

/-- The restriction of `m : S ⊗ S → S` to `Sᵖ × S^q`. -/
noncomputable abbrev summandMul (p q : ℕ) :
    sphereLevel.{u} p ⊗ sphereLevel.{u} q ⟶ sphereLevel.{u} (p + q) :=
  pushout.inl _ _ ≫
    (((tensor PermutationCategory).lanUnit.app (SymmetricSequence.externalSmash.obj
      (sphereSequence.{u}, sphereSequence.{u}))).app (⟨p⟩, ⟨q⟩) ≫
        sphereMul.app ⟨p + q⟩).right

/-- The multiplication of the sphere sequence juxtaposes coordinates. -/
theorem sphereMul_summand_some (p q : ℕ) (k : SimplexCategoryᵒᵖ) (v : OpenCube.{u} p k)
    (w : OpenCube.{u} q k) :
    (summandMul p q).app k ⟨some v, some w⟩ = some ⟨Fin.append v.1 w.1, fun i =>
      Fin.addCases (fun a => (Fin.append_left v.1 w.1 a).symm ▸ v.2 a)
        (fun b => (Fin.append_right v.1 w.1 b).symm ▸ w.2 b) i⟩ := by
  have hfac : ((tensor PermutationCategory).lanUnit.app (SymmetricSequence.externalSmash.obj
      (sphereSequence.{u}, sphereSequence.{u}))).app (⟨p⟩, ⟨q⟩) ≫ sphereMul.app ⟨p + q⟩ =
        sphereMulExternal.app (⟨p⟩, ⟨q⟩) :=
    Functor.descOfIsLeftKanExtension_fac_app _ _ _ _ _
  have h : summandMul.{u} p q = sphereLevelμ p q (p + q) rfl := by
    rw [summandMul, hfac]
    exact pushout.inl_desc _ _ _
  rw [h]
  exact congrArg some (Subtype.ext (funext fun i => by simp [OpenCube.append]))

end FoundationalLemmas.SphereSequence
