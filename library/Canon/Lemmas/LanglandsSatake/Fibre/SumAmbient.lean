import Canon.Lemmas.LanglandsSatake.Fibre.SumGraph
import Canon.Lemmas.LanglandsSatake.GraphComposition.Laws

/-!
# Sums of windows in the lattice and graph ambient varieties

A splitting of the slots of level `b` as those of levels `a` and `c`, by an invertible matrix in
each representation, gives a closed immersion of `Amb a × Amb c` in `Amb b`, and one of graphs from
the windows of level `a'` to those of level `a`, with a lattice of level `c`, in the graphs from
level `a'` to level `b`.

## Main definitions

* `LanglandsSatake.sumAmbient`, `LanglandsSatake.graphSumAmbient`.

## Main results

* `LanglandsSatake.isClosedImmersion_sumAmbient`,
  `LanglandsSatake.isClosedImmersion_graphSumAmbient`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian

namespace LanglandsSatake

/-- Closed immersions between objects over a base. -/
def closedImmersionOver (S : Scheme.{u}) : MorphismProperty (Over S) :=
  MorphismProperty.inverseImage @IsClosedImmersion (Over.forget S)

instance (S : Scheme.{u}) : (closedImmersionOver S).IsStableUnderBaseChange where
  of_isPullback h hg := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (h.map (Over.forget S)) hg

instance (S : Scheme.{u}) : (closedImmersionOver S).IsMultiplicative where
  id_mem X := inferInstanceAs (IsClosedImmersion (𝟙 X.left))
  comp_mem f g hf hg := by
    have : IsClosedImmersion f.left := hf
    have : IsClosedImmersion g.left := hg
    exact inferInstanceAs (IsClosedImmersion (f.left ≫ g.left))

/-- Factorwise closed immersions of two products give one of their products. -/
theorem closedImmersionOver_pi_lift_prod {S : Scheme.{u}} {J : Type} [Finite J]
    {X Y Z : J → Over S} (f : ∀ j, X j ⨯ Y j ⟶ Z j) (hf : ∀ j, IsClosedImmersion (f j).left) :
    IsClosedImmersion (Pi.lift fun j => prod.map (Pi.π X j) (Pi.π Y j) ≫ f j).left := by
  let e : ∏ᶜ X ⨯ ∏ᶜ Y ≅ ∏ᶜ fun j => X j ⨯ Y j :=
    { hom := Pi.lift fun j => prod.map (Pi.π X j) (Pi.π Y j)
      inv := prod.lift (Limits.Pi.map fun _ => prod.fst) (Limits.Pi.map fun _ => prod.snd)
      hom_inv_id := by
        refine Limits.prod.hom_ext (Pi.hom_ext _ _ fun j => ?_) (Pi.hom_ext _ _ fun j => ?_) <;>
          simp [prod.lift_fst, prod.lift_snd]
      inv_hom_id := by
        refine Pi.hom_ext _ _ fun j => ?_
        refine Limits.prod.hom_ext ?_ ?_ <;> simp [prod.lift_fst, prod.lift_snd] }
  have he : (Pi.lift fun j => prod.map (Pi.π X j) (Pi.π Y j) ≫ f j) =
      e.hom ≫ Limits.Pi.map f :=
    Pi.hom_ext _ _ fun j => by simp [e]
  rw [he]
  have : IsIso e.hom := ⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩
  exact (closedImmersionOver S).comp_mem _ _ (MorphismProperty.of_isIso (closedImmersionOver S) e.hom)
    (prop_pi_map (closedImmersionOver S) f hf)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {a a' b c : ℕ}
  (Q : ∀ j, Matrix (ρ.Slots j a') (ρ.Slots j a') k)
  (hQ : ∀ j, ∃ E : Matrix (ρ.Slots j a') (ρ.Slots j a') k, Q j * E = 1 ∧ E * Q j = 1)
  (P : ∀ j, Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j b) k)
  (hP : ∀ j, ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j a ⊕ ρ.Slots j c) k,
    P j * D = 1 ∧ D * P j = 1)

/-- The direct sum of lattices in the windows of a splitting. -/
def sumAmbient : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ ρ.latticeAmbient b k :=
  Pi.lift fun j => prod.map (latticeProj ρ a j) (latticeProj ρ c j) ≫ splitHom (P j) (hP j)

/-- The factors of the direct sum. -/
@[reassoc]
theorem sumAmbient_proj (j : Fin ρ.count) :
    sumAmbient ρ P hP ≫ latticeProj ρ b j =
      prod.map (latticeProj ρ a j) (latticeProj ρ c j) ≫ splitHom (P j) (hP j) :=
  Pi.lift_π _ j

/-- **The direct sum of lattices is a closed immersion.** -/
theorem isClosedImmersion_sumAmbient : IsClosedImmersion (sumAmbient ρ P hP).left :=
  closedImmersionOver_pi_lift_prod (fun j => splitHom (P j) (hP j))
    fun _ => isClosedImmersion_splitHom _ _

/-- A graph and a lattice as a graph to the windows of a splitting. -/
def graphSumAmbient :
    graphAmbient ρ a' a ⨯ ρ.latticeAmbient c k ⟶ graphAmbient ρ a' b :=
  Pi.lift fun j => prod.map (graphProj ρ a' a j) (latticeProj ρ c j) ≫
    graphSum (Q j) (P j) (hQ j) (hP j)

/-- The factors of the sum of a graph and a lattice. -/
@[reassoc]
theorem graphSumAmbient_proj (j : Fin ρ.count) :
    graphSumAmbient ρ Q hQ P hP ≫ graphProj ρ a' b j =
      prod.map (graphProj ρ a' a j) (latticeProj ρ c j) ≫
        graphSum (Q j) (P j) (hQ j) (hP j) :=
  Pi.lift_π _ j

/-- **Adding a lattice to graphs is a closed immersion.** -/
theorem isClosedImmersion_graphSumAmbient :
    IsClosedImmersion (graphSumAmbient ρ Q hQ P hP).left :=
  closedImmersionOver_pi_lift_prod (fun j => graphSum (Q j) (P j) (hQ j) (hP j))
    fun _ => isClosedImmersion_graphSum _ _ _ _

end LanglandsSatake
