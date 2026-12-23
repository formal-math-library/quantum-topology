/-
Weights of the colourings of a shadow in a multiplicity-free category.
-/
import Canon.Lemmas.FurtherNotions.SymbolWeight.Vectors
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.TensorCat.SimpleDual
import Canon.FurtherNotions.SymbolWeight

/-!
# Weights of colourings without multiplicities

In a multiplicity-free modular category the weight of a colouring of a shadow whose circle edges do
not permute their sheets is the weight by scalar 6j-symbols.

## Main results

* `FurtherNotions.SymbolWeight.finrank_multiplicitySpace_le_one`: the multiplicity spaces.
* `FurtherNotions.SymbolWeight.isSymbolWeight_iff`: the weight of a colouring.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace FurtherNotions.SymbolWeight

open Geometry Geometry.SimplicialComplex FurtherTheory FurtherTheory.ShadowFrames StatementNotions
  StatementNotions.ShadowCircles

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {k : Type w} [Field k] [Linear k C]

/-- In a multiplicity-free fusion category the multiplicity space of three simple objects has
dimension at most one. -/
theorem finrank_multiplicitySpace_le_one [RightRigidCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsFusion k C] (hm : IsMultiplicityFree k C) {ι : Type*} {V : ι → C}
    (hV : ∀ i, Simple (V i)) (x y z : ι × Bool) :
    Module.finrank k (multiplicitySpace V x y z) ≤ 1 := by
  have hd : ∀ X : C, Simple X → Simple (Xᘁ : C) := fun X _ =>
    IsMultitensor.simple_of_exactPairing k X (Xᘁ : C)
  have hs : ∀ x, Simple (legObj V x) := by
    rintro ⟨i, _ | _⟩
    exacts [hd _ (hV i), hV i]
  have e := (Semisimple.tensorLeftHomLinearEquiv (k := k) (𝟙_ C) (legObj V x) ((legObj V x)ᘁ : C)
    (legObj V y ⊗ legObj V z)).finrank_eq
  exact (e.symm.trans (Linear.homCongr k (ρ_ ((legObj V x)ᘁ : C)) (Iso.refl _)).finrank_eq).trans_le
    (hm _ _ _ (hs y) (hs z) (hd _ (hs x)))

variable [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  (hC : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
  {r : TensorCat.SimpleClass C → k} (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out)
  (hr' : haveI := hC.1.1; ∀ a, r (TensorCat.SimpleClass.dual k a) = r a) (ε : T.RegionOrientation)
  (F : T.GermFrame) (g : Regions T.space → ℤ) (φ : Regions T.space → TensorCat.SimpleClass C)
  (hs : KeepsSheets T) (hm : IsMultiplicityFree k C) (hT : T.faces.Finite)

include hS hT

/-- The weight of a colouring is its only weight by 6j-symbols, for complexes that need not be
closed polyhedra: their singular edges pass through vertices of valence two and four. -/
theorem isSymbolWeight_iff_of_valence
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    (hcol : haveI := hC.1.1; ∀ u s t, T.SameCorner u s t →
      faceColour φ (TensorCat.SimpleClass.unit k C) s =
        faceColour φ (TensorCat.SimpleClass.unit k C) t) (z : k) :
    IsSymbolWeight hC r ε F g φ z ↔ z = shadowWeight hC r ε F g φ := by
  have := hC.1.1
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have h := twist_eq_and_root_ne_zero hS hr
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have hd := finrank_multiplicitySpace_le_one (V := TensorCat.SimpleClass.out) hm inferInstance
  have hw : (∃ e : FirstEnds F, Subsingleton (firstSpace TensorCat.SimpleClass.out ε F
      (faceColour φ (TensorCat.SimpleClass.unit k C)) e)) →
        contraction k hC.1.2 TensorCat.SimpleClass.out r ε F
          (faceColour φ (TensorCat.SimpleClass.unit k C)) = 0 := fun ⟨e, he⟩ => by
    have : IsEmpty (EdgeStates k TensorCat.SimpleClass.out ε F
        (faceColour φ (TensorCat.SimpleClass.unit k C))) :=
      ⟨fun s => (Module.Free.chooseBasis k _).ne_zero (s e) (Subsingleton.elim _ _)⟩
    exact finsum_of_isEmpty _
  rw [shadowWeight, mul_assoc, ← contraction_eq_mul_finprod hC.1.2 (fun a => (h a).1)
    (fun a => (h a).2) hT hval hcol F hs]
  constructor
  · rintro (⟨he, rfl⟩ | ⟨⟨u, u', h⟩, hz⟩)
    · rw [hw he, mul_zero]
    · rw [hz u u' h, contraction_eq_finprod hC.1.2 hT hval (fun e => hd _ _ _) h.1 h.2]
  · rintro rfl
    by_cases he : ∃ e : FirstEnds F, Subsingleton (firstSpace TensorCat.SimpleClass.out ε F
        (faceColour φ (TensorCat.SimpleClass.unit k C)) e)
    · exact .inl ⟨he, by rw [hw he, mul_zero]⟩
    · obtain ⟨u, u', hu, hp⟩ := exists_vectors hC.1.2 (fun a => (h a).1) (fun a => (h a).2) hT hval
        hcol hs fun e => (hd _ _ _).antisymm <| Module.finrank_pos_iff.2 <|
          not_subsingleton_iff_nontrivial.1 fun h => he ⟨e, h⟩
      exact .inr ⟨⟨u, u', hu, hp⟩, fun v v' hv => by
        rw [contraction_eq_finprod hC.1.2 hT hval (fun e => hd _ _ _) hv.1 hv.2]⟩

/-- **The weight without multiplicities.**  In a multiplicity-free modular category the weight of a
colouring of a closed shadowed polyhedron is its only weight by 6j-symbols. -/
theorem isSymbolWeight_iff (hX : IsClosedPLSimplePolyhedron T.space) (z : k) :
    IsSymbolWeight hC r ε F g φ z ↔ z = shadowWeight hC r ε F g φ :=
  isSymbolWeight_iff_of_valence hC hS hr hr' ε F g φ hs hm hT
    (fun _ _ => SimpleComplex.ncard_branches hT hX)
    (fun _ _ _ => (colours_faceColour φ _).eq_of_sameCorner hT hX) z

end FurtherNotions.SymbolWeight

end
