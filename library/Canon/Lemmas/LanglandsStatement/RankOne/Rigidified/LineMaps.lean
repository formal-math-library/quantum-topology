import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorAdjoint
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Generators
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.LinePullback

/-!
# Maps of torsors of the multiplicative group are maps of their lines

A map of torsors over `f` is the same as a map from the line of the target to the direct image of
the line of the source whose adjoint is an isomorphism.

## Main results

* `AlgebraicGeometry.SchemeTorsor.isIso_adjoint_bundleComparison`: the adjoint of the comparison
  is an isomorphism.
* `AlgebraicGeometry.SchemeTorsor.existsUnique_mapOver_of_lineHom`: such a map of lines comes from
  exactly one map of torsors.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace AlgebraicGeometry.SchemeTorsor

open Scheme.Modules (IsGenerator pullbackPushforwardAdjunction)

variable {k : Type u} [Field k] {Y Y' : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor (multiplicativeGroup k) Y} {Q : SchemeTorsor (multiplicativeGroup k) Y'}
  {f : Y' ⟶ Y}

/-- The comparison of lines takes generators to generators. -/
theorem isGenerator_bundleComparison (m : MapOver f Q P) {U : Y.left.Opens}
    {s : Γ(P.characterLine, U)} (hs : IsGenerator P.characterLine s) :
    IsGenerator Q.characterLine
      ((bundleComparison m (FDComod.character k (1 : ℤ))).app U s) :=
  isGenerator_of_isUnit_lineFun (isUnit_lineFun_bundleComparison m hs)

/-- **The adjoint of the comparison of lines is an isomorphism.** -/
theorem isIso_adjoint_bundleComparison (m : MapOver f Q P) :
    IsIso (((pullbackPushforwardAdjunction f.left).homEquiv P.characterLine Q.characterLine).symm
      (bundleComparison m (FDComod.character k (1 : ℤ)))) :=
  Scheme.Modules.isIso_adjoint_of_isGenerator _ _ (isInvertible_characterLine P) fun z =>
    let ⟨U, e, hz, he, _⟩ := P.exists_isUnit_lineFun (f.left z)
    ⟨U, e, hz, he, isGenerator_bundleComparison m he⟩

/-- Maps of torsors with one map of lines are equal. -/
theorem eq_of_bundleComparison_eq {m m' : MapOver f Q P}
    (h : bundleComparison m (FDComod.character k (1 : ℤ)) =
      bundleComparison m' (FDComod.character k (1 : ℤ))) : m = m' :=
  let ⟨_, _, hU, _, hs⟩ := exists_generators P
  mapOver_ext hU hs fun _ => by rw [h]

/-- **A map of lines with invertible adjoint comes from exactly one map of torsors.** -/
theorem existsUnique_mapOver_of_lineHom
    (φ : P.characterLine ⟶ (Scheme.Modules.pushforward f.left).obj Q.characterLine)
    [IsIso (((pullbackPushforwardAdjunction f.left).homEquiv P.characterLine Q.characterLine).symm
      φ)] :
    ∃! m : MapOver f Q P, bundleComparison m (FDComod.character k (1 : ℤ)) = φ := by
  obtain ⟨U, s, hU, -, hs⟩ := exists_generators P
  have hw : ∀ i, IsGenerator Q.characterLine (φ.app (U i) (s i)) := fun i =>
    Scheme.Modules.isGenerator_app_of_adjoint_isIso f.left φ (isInvertible_characterLine P) (hs i)
  obtain ⟨m, hm, -⟩ := existsUnique_mapOver hU hs _ (fun i => Q.isUnit_lineFun (hw i))
    fun i j V hi hj r hr => by
      refine (Scheme.Modules.res_app_pushforward f.left φ hj (s j)).trans ?_
      rw [hr, Scheme.Modules.app_smul_pushforward, Scheme.Hom.app_eq_appLE]
      exact congrArg (_ • ·) (Scheme.Modules.res_app_pushforward f.left φ hi (s i)).symm
  exact ⟨m, Scheme.Modules.hom_ext_of_generators hU hs hm,
    fun m' hm' => eq_of_bundleComparison_eq
      (hm'.trans (Scheme.Modules.hom_ext_of_generators hU hs hm).symm)⟩

end AlgebraicGeometry.SchemeTorsor

end
