import Canon.Lemmas.LanglandsSatake.Exact.PairSquares
import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Canon.Lemmas.LanglandsSatake.Fibre.JetMultiplication
import Canon.Lemmas.LanglandsSatake.Fibre.NaturalInvariance
import Canon.Lemmas.LanglandsStatement.Satake.AmbientProjection
import Canon.Lemmas.LanglandsStatement.Satake.JetSpaceSmooth

/-!
# Families of jets acting on a lattice ambient

A family of jets and a family of matrices over an algebra `C` give a map from the ambient over `C`
to the ambient over the jets, whose composites with the action and the projection are those of the
matrices, and which sends the slice at a point where they are trivial to the slice at the jet.
When `C` is a smooth domain, inverse image along the projection is full.

## Main definitions

* `LanglandsSatake.familyJetMap`: the map to the ambient over the jets of a family of jets and
  matrices.

## Main results

* `LanglandsSatake.familyJetMap_ambientAction`, `familyJetMap_ambientProjection`,
  `familySlice_familyJetMap`.
* `LanglandsSatake.surjective_map_transferPullback`,
  `LanglandsSatake.surjective_map_projection_of_smooth`: fullness.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.MatrixRealisation TensorProduct Opposite

namespace LanglandsSatake

/-- **Inverse image along a projection is full.** -/
theorem surjective_map_transferPullback {k : Type u} [Field k] [CharZero k]
    {X Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Z.hom] {p : Z ⟶ X} {s : X ⟶ Z}
    [IsClosedImmersion s.left] (hs : s ≫ p = 𝟙 X) (hp : GeneratesSubmodulesFromBase p)
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
    (hM' : isQuasicoherentDModule X M') :
    Function.Surjective ((transferBimodule p).sheafTensorOnSheaves.map :
      (M ⟶ M') → (transferPullback p M ⟶ transferPullback p M')) := by
  intro g
  obtain ⟨h, hh⟩ := exists_hom_app_eq hs hp hM hM' (isUniversal_transferUnit p hM)
    (isUniversal_transferUnit p hM') g
  exact ⟨h, ((isUniversal_transferUnit p hM) _ (DModuleMap.preHom h (transferUnit p M'))).unique
    (fun U m => map_transferUnit_app p h U m) hh⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) {C : Type u} [CommRing C] [Algebra k C]

/-- The map to the ambient over the jets of a family of jets and a family of matrices. -/
def familyJetMap (ψ : JetAlgebra k H (2 * N) →ₐ[k] C)
    (D : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) C) (hD : ∀ j, ∃ E, D j * E = 1) :
    familySource ρ C N ⟶ familySource ρ (JetAlgebra k H (2 * N)) N :=
  Over.homMk (ρ.ambientMap N ψ.toRingHom D hD) (by
    rw [Over.map_obj_hom, Over.map_obj_hom, ← Category.assoc, ambientMap_hom, Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => _ ≫ Spec.map (CommRingCat.ofHom f)) ψ.comp_algebraMap)

variable {ψ : JetAlgebra k H (2 * N) →ₐ[k] C}
  {D : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) C} (hD : ∀ j, ∃ E, D j * E = 1)

/-- Followed by the action: the matrices times those of the jets. -/
theorem familyJetMap_ambientAction {E : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) C}
    (hE : ∀ j, ∃ F, E j * F = 1) (h : ∀ j, D j * (ρ.jetMatrix j N).map ψ = E j) :
    familyJetMap ρ N ψ D hD ≫ ρ.ambientAction N = ρ.familyAction N E hE := by
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, ambientAction_left_eq_ambientMap]
  change ρ.ambientMap N ψ.toRingHom D hD ≫ _ = ρ.ambientMap N (algebraMap k C) E hE
  rw [ambientMap_comp ρ N _ _ _ _ _ _ fun j =>
    ⟨_, (congrArg (· * _) (h j)).trans (hE j).choose_spec⟩]
  exact ρ.ambientMap_congr N ψ.comp_algebraMap (funext h) _ _

/-- Followed by the projection: the matrices. -/
theorem familyJetMap_ambientProjection :
    familyJetMap ρ N ψ D hD ≫ ρ.ambientProjection N (JetAlgebra k H (2 * N)) =
      ρ.familyAction N D hD := by
  have h (j) : D j * (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) (JetAlgebra k H (2 * N))).map
      ψ.toRingHom = D j := by
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, ambientProjection_left_eq_ambientMap]
  change ρ.ambientMap N ψ.toRingHom D hD ≫ _ = ρ.ambientMap N (algebraMap k C) D hD
  rw [ambientMap_comp ρ N _ _ _ _ _ _ fun j =>
    ⟨_, (congrArg (· * _) (h j)).trans (hD j).choose_spec⟩]
  exact ρ.ambientMap_congr N ψ.comp_algebraMap (funext h) _ _

/-- The family of identity matrices is the projection. -/
theorem familyAction_one :
    ρ.familyAction N (fun _ => (1 : Matrix _ _ C)) (fun _ => ⟨1, one_mul 1⟩) =
      ρ.ambientProjection N C :=
  Over.OverMorphism.ext (ρ.ambientProjection_left_eq_ambientMap N C).symm

/-- On the slice at a point where the matrices are trivial the map is the slice at the jet. -/
theorem familySlice_familyJetMap {ε : C →ₐ[k] k} {φ : JetAlgebra k H (2 * N) →ₐ[k] k}
    (hψ : ε.comp ψ = φ) (h : ∀ j, (D j).map ε = 1) :
    ρ.familySlice N ε ≫ familyJetMap ρ N ψ D hD = ρ.jetSlice N φ := by
  have h' (j) : (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) k) * (D j).map ε.toRingHom = 1 :=
    (one_mul _).trans (h j)
  refine Over.OverMorphism.ext ?_
  change ρ.ambientMap N ε.toRingHom (fun _ => 1) _ ≫ ρ.ambientMap N ψ.toRingHom D hD =
    ρ.ambientMap N φ.toRingHom (fun _ => 1) _
  rw [ambientMap_comp ρ N _ _ _ _ _ _ fun j => ⟨1, by rw [h' j, mul_one]⟩]
  exact ρ.ambientMap_congr N (congrArg AlgHom.toRingHom hψ) (funext h') _ _

/-- A slice of the ambient over an algebra is closed. -/
theorem isClosedImmersion_familySlice (ε : C →ₐ[k] k) :
    IsClosedImmersion (ρ.familySlice N ε).left := by
  let p := ρ.ambientProjection N C
  have hsep : IsSeparated (p.left ≫ (ρ.latticeAmbient N k).hom) := by
    rw [Over.w p, Over.map_obj_hom]
    infer_instance
  have : IsSeparated p.left := IsSeparated.of_comp p.left (ρ.latticeAmbient N k).hom
  have : IsClosedImmersion ((ρ.familySlice N ε).left ≫ p.left) := by
    rw [← Over.comp_left, familySlice_projection, Over.id_left]
    infer_instance
  exact IsClosedImmersion.of_comp _ p.left

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

/-- **Inverse image along the projection from a smooth connected family is full.** -/
theorem surjective_map_projection_of_smooth [CharZero k] [Algebra.Smooth k C] [IsDomain C]
    (ε : C →ₐ[k] k) {M M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : isQuasicoherentDModule (ρ.latticeAmbient N k) M)
    (hM' : isQuasicoherentDModule (ρ.latticeAmbient N k) M') :
    Function.Surjective ((transferBimodule (ρ.ambientProjection N C)).sheafTensorOnSheaves.map :
      (M ⟶ M') → (transferPullback (ρ.ambientProjection N C) M ⟶
        transferPullback (ρ.ambientProjection N C) M')) := by
  have := ρ.smooth_latticeAmbient_of_smooth N C
  have := isClosedImmersion_familySlice ρ N ε
  exact surjective_map_transferPullback (ρ.familySlice_projection N ε)
    (generatesSubmodules_ambientProjection ρ N C ε) hM hM'

end LanglandsSatake

end
