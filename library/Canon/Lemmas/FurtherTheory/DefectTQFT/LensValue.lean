import Canon.Lemmas.DefectTQFT.RelativeStateSum
import Canon.Lemmas.FiniteGauge.LensStateSum
import Canon.Lemmas.StateSum.DijkgraafWitten
import Canon.Lemmas.StateSum.InvariantBridge
import Canon.Lemmas.StateSum.VecGLines
import Canon.Lemmas.Triangulation.LensSingularManifold
import Canon.Lemmas.Triangulation.NegSigns
import Canon.Lemmas.Triangulation.PositiveOrderings

/-!
# The state sum of the lens space `L(3, 1)` for either orientation

* `FurtherTheory.relativeStateSum_lens_of_positive`: with a cocycle of the group of order three and
  the positive orderings of the orientation the state sum is `i / √3`.
* `FurtherTheory.relativeStateSum_congr`: the state sum depends on the orderings of tetrahedra only.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex DefectTQFT
open groupCohomology

universe u v u₁ w'

noncomputable section

namespace FurtherTheory

open Classical in
/-- The state sum depends on the set of positive orderings of the tetrahedra only. -/
theorem relativeStateSum_congr {k : Type u} [Field k] {C : Type u₁} [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {J : Type w'}
    (S : J → {X : C // IsSimpleObject k X}) {V U₀ U₁ : Type} [LinearOrder V] [Fintype V]
    [LinearOrder U₀] [Fintype U₀] [LinearOrder U₁] [Fintype U₁] (J₁ : Finset J)
    {K : PreAbstractSimplicialComplex V} (A : K.OrdEdge → Finset J) {P Q : Set (Fin 4 → V)}
    (h : ∀ σ : K.OrdTetrahedron, σ.toFun ∈ P ↔ σ.toFun ∈ Q) (K₀ : PreAbstractSimplicialComplex U₀)
    (A₀ : K₀.OrdEdge → Finset J) (ι₀ : U₀ → V) (K₁ : PreAbstractSimplicialComplex U₁)
    (A₁ : K₁.OrdEdge → Finset J) (ι₁ : U₁ → V) :
    relativeStateSum k S J₁ K A P K₀ A₀ ι₀ K₁ A₁ ι₁ =
      relativeStateSum k S J₁ K A Q K₀ A₀ ι₀ K₁ A₁ ι₁ := by
  funext c₁ c₀
  refine congrArg _ (Finset.sum_congr rfl fun c _ => if_congr Iff.rfl (congrArg (· * _)
    (finprod_congr fun σ => ?_)) rfl)
  unfold StateSum.Model.tetrahedronWeight
  by_cases hσ : σ.toFun ∈ Q
  · rw [if_pos ((h σ).2 hσ), if_pos hσ]
  · rw [if_neg fun h' => hσ ((h σ).1 h'), if_neg hσ]

/-- The lines of a cocycle of the group of order three. -/
abbrev lensLine (g : Multiplicative (ZMod 3)) : {Y : VecG ℂ (mulCocycles₃.reverseInv
    LensThreeOne.cocycle LensThreeOne.isMulCocycle₃_cocycle) // IsSimpleObject ℂ Y} :=
  ⟨VecG.single ℂ _ g, VecG.isSimpleObject_single g⟩

/-- The invariant of the lines of a group with a cocycle is the one of Dijkgraaf and Witten. -/
theorem invariant_range_single {G : Type} [CommGroup G] [Finite G] {X : Type} [TopologicalSpace X]
    {T : TriangulationB X} (ω : G → G → G → Circle) (hω : IsMulCocycle₃B ω)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) (o : T.Orientation 3)
    (hJ : ∀ Y : VecG ℂ (mulCocycles₃.reverseInv ω hω), IsSimpleObject ℂ Y →
      ∃! a : {Y : VecG ℂ (mulCocycles₃.reverseInv ω hω) // IsSimpleObject ℂ Y},
        a ∈ Set.range (fun g : G =>
          (⟨VecG.single ℂ (mulCocycles₃.reverseInv ω hω) g, VecG.isSimpleObject_single g⟩ :
            {Y : VecG ℂ (mulCocycles₃.reverseInv ω hω) // IsSimpleObject ℂ Y})) ∧
          Nonempty (Y ≅ (a : VecG ℂ (mulCocycles₃.reverseInv ω hω)))) :
    StateSum.invariant ℂ (Set.range fun g : G =>
        (⟨VecG.single ℂ (mulCocycles₃.reverseInv ω hω) g, VecG.isSimpleObject_single g⟩ :
          {Y : VecG ℂ (mulCocycles₃.reverseInv ω hω) // IsSimpleObject ℂ Y}))
      T.complex.toPreAbstractSimplicialComplex o.positiveOrderings = T.dijkgraafWitten o ω := by
  have hfin : ∀ Y Z : VecG ℂ (mulCocycles₃.reverseInv ω hω), Module.Finite ℂ (Y ⟶ Z) :=
    VecG.finite_hom
  have hinj : Function.Injective (fun g : G =>
      (⟨VecG.single ℂ (mulCocycles₃.reverseInv ω hω) g, VecG.isSimpleObject_single g⟩ :
        {Y : VecG ℂ (mulCocycles₃.reverseInv ω hω) // IsSimpleObject ℂ Y})) := fun g g' hgg =>
    VecG.single_iso_iff.1 ⟨eqToIso (congrArg Subtype.val hgg)⟩
  rw [StateSum.invariant_eq_familyInvariant ℂ _ hJ hK (o.isOrientation_positiveOrderings hK),
    ← TriangulationB.familyInvariant_single_eq_dijkgraafWitten ω hω hK o]
  unfold StateSum.familyInvariant
  rw [← finsum_comp_equiv (Equiv.piCongrRight fun _ => Equiv.ofInjective _ hinj),
    PivotalCategoryB.categoryDim, PivotalCategoryB.categoryDim,
    ← finsum_comp_equiv (Equiv.ofInjective _ hinj)]
  rfl

/-- With the positive orderings the state sum of the lens space is `i / √3`. -/
theorem relativeStateSum_lens_of_positive {P : Set (Fin 4 → Fin LensThreeOne.triangulation.numVertices)}
    (hP : ∀ σ : LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      σ.toFun ∈ P ↔ σ.toFun ∈ LensThreeOne.orientation.positiveOrderings)
    (A₀ A₁ : (⊥ : PreAbstractSimplicialComplex (Fin 0)).OrdEdge →
      Finset (Multiplicative (ZMod 3))) (c₀ : Colouring ℂ lensLine ⊥ A₀)
    (c₁ : Colouring ℂ lensLine ⊥ A₁) :
    relativeStateSum ℂ lensLine Finset.univ
        LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ)
        P ⊥ A₀ Fin.elim0 ⊥ A₁ Fin.elim0 c₁ c₀ = Complex.I / (Real.sqrt 3 : ℝ) := by
  have hJ (Y : VecG ℂ (mulCocycles₃.reverseInv LensThreeOne.cocycle
      LensThreeOne.isMulCocycle₃_cocycle)) (hY : IsSimpleObject ℂ Y) :
      ∃! a : {Y : VecG ℂ _ // IsSimpleObject ℂ Y}, a ∈ Set.range lensLine ∧
        Nonempty (Y ≅ (a : VecG ℂ _)) := by
    obtain ⟨g, hg, hu⟩ := VecG.existsUnique_iso_single hY
    refine ⟨lensLine g, ⟨⟨g, rfl⟩, hg⟩, ?_⟩
    rintro _ ⟨⟨g', rfl⟩, hg'⟩
    rw [hu g' hg']
  rw [relativeStateSum_congr _ _ _ hP, relativeStateSum_eq_invariant lensLine
      (fun g g' h => VecG.single_iso_iff.1 ⟨eqToIso (congrArg Subtype.val h)⟩) hJ
      LensThreeOne.isSingularManifold LensThreeOne.triangulation.singleton_mem
      (LensThreeOne.orientation.isOrientation_positiveOrderings LensThreeOne.isSingularManifold),
    invariant_range_single LensThreeOne.cocycle LensThreeOne.isMulCocycle₃_cocycle
      LensThreeOne.isSingularManifold _ hJ, LensThreeOne.dijkgraafWitten_cocycle_eq_I_div_sqrt]

end FurtherTheory

end
