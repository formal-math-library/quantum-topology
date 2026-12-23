import Canon.LanglandsStatement.SatakeFunctor.ChainPoint
import Canon.Lemmas.LanglandsSpectral.HK.DiscGraphs

/-!
# The discs of nodes of a part along an isomorphism of algebras

Along an isomorphism of algebras the punctured disc of a node of a part is that of its lift, so a
morphism of chains on discs identifies their bundles; and a map from such a disc to the curve
given by the inclusion of the disc is unique.

## Main results

* `LanglandsSpectral.isIso_liftDiscHom`, `LanglandsSpectral.isIso_chainTorsor_hom`
* `LanglandsSpectral.discToCurve_eq`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A B : ChainPoint.{u, w} X G}

omit [IsProper X.hom] in
/-- Back along the inverse of the map of algebras a point returns. -/
theorem testHom_inv_comp {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') [IsIso φ]
    (x : testScheme R ⟶ X) : testHom (inv φ) ≫ testHom φ ≫ x = x := by
  rw [← Category.assoc, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id,
    PuncturedDiscData.testHom_id, Category.id_comp]

/-- Along an isomorphism of algebras the disc of a node is that of its lift. -/
theorem isIso_liftDiscHom (f : A.operation ⟶ B.operation) (φ : A.algebra ⟶ B.algebra) [IsIso φ]
    (hp : ∀ i, B.points i = testHom φ ≫ A.points (FactorisationOperation.labelMap f i))
    (n : ChainNode B.operation) : IsIso (ChainPoint.liftDiscHom f φ hp n) := by
  refine ⟨⟨inv φ, fun q hq => ?_, fun p hq => Or.inl ?_⟩, ?_, ?_⟩
  · obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨i, hi, rfl⟩,
      (congrArg (testHom (inv φ) ≫ ·) (hp i)).trans (testHom_inv_comp φ _)⟩
  · obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact (ChainNode.mem_pointsAt _).2 ⟨_, ⟨i, hi, rfl⟩,
      ((congrArg (testHom (inv φ) ≫ ·) (hp i)).trans (testHom_inv_comp φ _)).symm⟩
  · exact PuncturedDiscData.Hom.ext (IsIso.hom_inv_id φ)
  · exact PuncturedDiscData.Hom.ext (IsIso.inv_hom_id φ)

/-- A morphism of chains on discs over an isomorphism of algebras identifies the bundles at a
node of the part and at its lift. -/
theorem isIso_chainTorsor_hom (f : A ⟶ B) [IsIso (ChainPoint.Hom.map f)]
    (n : ChainNode B.operation) : IsIso (ChainPoint.Hom.torsor f n).hom := by
  have := isIso_liftDiscHom (ChainPoint.Hom.operation f) (ChainPoint.Hom.map f)
    (ChainPoint.Hom.points_eq f) n
  have : IsIso (functionsTestHom X (ChainPoint.liftDiscHom (ChainPoint.Hom.operation f)
      (ChainPoint.Hom.map f) (ChainPoint.Hom.points_eq f) n)) :=
    inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map
      ((PuncturedDiscData.functionsFunctor.map _).op)))
  exact (ChainPoint.Hom.torsor f n).isPullback.isIso_fst_of_isIso

/-- Maps given by the inclusion of the disc are equal. -/
theorem discToCurve_eq [IsAlgClosed k] {Y : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve Y.hom] {D : PuncturedDiscData Y} {R : CommAlgCat.{u} k}
    {φ : R ⟶ D.algebra}
    {g g' : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ Y ⊗ testScheme R}
    (h : IsDiscToCurve D φ g) (h' : IsDiscToCurve D φ g') : g = g' := by
  obtain ⟨i, hi, e⟩ := exists_eq_toDisc_comp h
  obtain ⟨i', hi', e'⟩ := exists_eq_toDisc_comp h'
  obtain rfl : i = i' := hi.unique hi'
  exact e.trans e'.symm

end LanglandsSpectral

end
