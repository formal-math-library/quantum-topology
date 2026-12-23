import Canon.AlgebraicTopology.Spectrum.Symmetric.Permutative
import Canon.Published3.HigherCategory.GammaCategory

/-!
# The Γ-category of a permutative category

The main library has the sum diagrams in a permutative category, with the unions of sets in the
place of other names for them.  They are the official sum diagrams, and the Γ-category of a
permutative category is the official one of its symmetric monoidal category.

## Main results

* `Published3.Links.GammaCategory.sumDiagramEquivalence`: the two categories of sum diagrams.
* `Published3.Links.GammaCategory.map_comp_toLibrary`: the two Γ-categories.
-/

universe v u

open CategoryTheory MonoidalCategory
open PermutativeCategory (Index)

namespace Published3.Links.GammaCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {A : FinitePointed}

/-- Another name for the union changes the isomorphisms of a sum diagram by an identity. -/
theorem sum_eq (X : SumDiagram C A) {S T R R' : UnbasedSet A} (h : Disjoint S.1 T.1)
    (hR : S.1 ∪ T.1 = R.1) (hR' : S.1 ∪ T.1 = R'.1) : (X.sum h hR').hom =
      (X.sum h hR).hom ≫ eqToHom (congrArg X.obj (Subtype.ext (hR.symm.trans hR'))) := by
  obtain rfl : R = R' := Subtype.ext (hR.symm.trans hR')
  simp

/-- Official sum diagrams as sum diagrams of the main library. -/
def toLibrary : SumDiagram C A ⥤ PermutativeCategory.SumDiagram C A where
  obj X :=
    { X := X.obj
      ρ S T h := X.sum (R := Index.union S T) h rfl
      X_empty := X.obj_empty rfl
      ρ_empty S h := by
        have h₁ : S.1 ∪ (Index.empty : UnbasedSet A).1 = S.1 :=
          Set.union_empty S.1
        rw [sum_eq X h h₁ rfl, X.sum_empty rfl h h₁, Category.assoc]
      ρ_comm S T h := by
        rw [X.sum_comm (R := Index.union T S) h (Set.union_comm _ _) rfl,
          sum_eq X (R := Index.union S T) h rfl (Set.union_comm _ _)]
      ρ_assoc S T U h₁ h₂ h₃ h₄ := by
        rw [X.sum_assoc (P := Index.union S T) (Q := Index.union T U)
          (R := Index.union (Index.union S T) U) h₁ rfl h₂ rfl h₃ rfl h₄
          (Set.union_assoc _ _ _).symm,
          sum_eq X (R := Index.union S (Index.union T U)) h₄ rfl (Set.union_assoc _ _ _).symm] }
  map f := ⟨f.app, f.app_empty rfl, fun _ _ h => f.naturality h rfl⟩

/-- Sum diagrams of the main library as official sum diagrams. -/
def ofLibrary : PermutativeCategory.SumDiagram C A ⥤ SumDiagram C A where
  obj X :=
    { obj := X.X
      sum {S T R} h hR := X.ρ S T h ≪≫ eqToIso (congrArg X.X (Subtype.ext hR))
      obj_empty {E} h := (congrArg X.X (Subtype.ext h)).trans X.X_empty
      sum_empty {S E} hE h hR := by
        obtain rfl : E = Index.empty := Subtype.ext hE
        simp [X.ρ_empty]
      sum_comm {S T R} h hR hR' := by
        obtain rfl : Index.union S T = R := Subtype.ext hR
        simp [reassoc_of% X.ρ_comm S T h]
      sum_assoc {S T U P Q R} h₁ hP h₂ hR h₃ hQ h₄ hR' := by
        obtain rfl : Index.union S T = P := Subtype.ext hP
        obtain rfl : Index.union T U = Q := Subtype.ext hQ
        obtain rfl : Index.union (Index.union S T) U = R := Subtype.ext hR
        simpa using X.ρ_assoc S T U h₁ h₂ h₃ h₄ }
  map f :=
    { app := f.f
      app_empty {E} h := by
        obtain rfl : E = Index.empty := Subtype.ext h
        exact f.f_empty
      naturality {S T R} h hR := by
        obtain rfl : Index.union S T = R := Subtype.ext hR
        simpa using f.comm S T h }

variable (C A) in
/-- **Sum diagrams**: the two categories of sum diagrams are equivalent, and the equivalence leaves
the objects at all sets as they are. -/
def sumDiagramEquivalence : SumDiagram C A ≌ PermutativeCategory.SumDiagram C A where
  functor := toLibrary
  inverse := ofLibrary
  unitIso := NatIso.ofComponents (fun X =>
    { hom := ⟨fun S => 𝟙 (X.obj S), fun _ => rfl, fun h hR => by
        simp [toLibrary, ofLibrary, sum_eq X (R := Index.union _ _) h rfl hR]⟩
      inv := ⟨fun S => 𝟙 (X.obj S), fun _ => rfl, fun h hR => by
        simp [toLibrary, ofLibrary, sum_eq X (R := Index.union _ _) h rfl hR]⟩
      hom_inv_id := SumDiagram.Hom.ext (funext fun _ => Category.id_comp _)
      inv_hom_id := SumDiagram.Hom.ext (funext fun _ => Category.id_comp _) })
    fun f => SumDiagram.Hom.ext
      (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun X =>
    { hom := ⟨fun S => 𝟙 (X.X S), rfl, fun S T h => by simp [toLibrary, ofLibrary]⟩
      inv := ⟨fun S => 𝟙 (X.X S), rfl, fun S T h => by simp [toLibrary, ofLibrary]⟩
      hom_inv_id := PermutativeCategory.SumDiagram.Hom.ext (funext fun _ => Category.id_comp _)
      inv_hom_id := PermutativeCategory.SumDiagram.Hom.ext (funext fun _ => Category.id_comp _) })
    fun f => PermutativeCategory.SumDiagram.Hom.ext
      (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp X :=
    PermutativeCategory.SumDiagram.Hom.ext (funext fun _ => Category.id_comp _)

/-- **The Γ-category**: the equivalence is natural in the pointed set. -/
theorem map_comp_toLibrary [PermutativeCategory C] {B : FinitePointed} (f : A ⟶ B) :
    ((gammaCategory C).map f).toFunctor ⋙ (sumDiagramEquivalence C B).functor =
      (sumDiagramEquivalence C A).functor ⋙
        ((PermutativeCategory.gammaCategory C).map f).toFunctor :=
  rfl

end Published3.Links.GammaCategory
