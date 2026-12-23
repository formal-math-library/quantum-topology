import Canon.InfinityCat.CoherentNerve
import Canon.InfinityCat.FinPointed
import Canon.Published2.LittleDiscs.Operators
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.StdSimplex

/-!
# The map of pointed sets of an operation of little discs

The functor from the category of operators of the little discs operad to pointed finite sets.  It is
constant on the edges of the simplicial sets of morphisms.
-/

open CategoryTheory Simplicial MonoidalCategory InfinityCat

noncomputable section

namespace Published2.LittleDiscs

namespace Operators

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G] [TopologicalSpace G]

section

variable (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (hρ : Continuous fun p : G × E => ρ p.1 p.2)

/-- The functor from the category of operators of the little discs operad to pointed finite sets:
the object `n` goes to `⟨n⟩` and an operation to its map of pointed sets. -/
def indexFunctor : Operators ρ hρ ⥤ FinPtd.{0} where
  obj n := FinPtd.of n
  map f := Operation.index f
  map_id _ := rfl
  map_comp f g := funext fun i => Operation.index_comp ρ g f i

end

variable {ρ : G →* (E ≃ₗᵢ[ℝ] E)} {hρ : Continuous fun p : G × E => ρ p.1 p.2} [ContinuousMul G]

/-- A morphism is the vertex at its point of the simplicial set of morphisms. -/
theorem homEquiv'_eq {m n : Operators ρ hρ} (f : m ⟶ n) :
    SimplicialCategory.homEquiv' m n f = TopCat.toSSetObj₀Equiv.symm f := by
  have hs : (Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit =
      TopCat.toSSetObj₀Equiv.symm PUnit.unit :=
    TopCat.toSSetObj₀Equiv.injective (Subsingleton.elim (α := PUnit) _ _)
  change (TopCat.toSSet.map (eHomEquiv TopCat f)).app _
    ((Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit) = _
  rw [hs]
  rfl

/-- A vertex of the simplicial set of morphisms is the morphism at its point. -/
theorem homEquiv'_symm_eq {m n : Operators ρ hρ} (s : (SimplicialCategory.sHom m n) _⦋0⦌) :
    (SimplicialCategory.homEquiv' m n).symm s = TopCat.toSSetObj₀Equiv s :=
  (SimplicialCategory.homEquiv' m n).symm_apply_eq.2
    (by rw [homEquiv'_eq, Equiv.symm_apply_apply])

omit [ContinuousMul G] in
/-- The map of pointed sets of an operation is locally constant. -/
theorem isLocallyConstant_indexFunctor_map {X Y : Operators ρ hρ} :
    IsLocallyConstant fun f : X ⟶ Y => (indexFunctor ρ hρ).map f := by
  have h (m n : ℕ) := Operation.isLocallyConstant_index (E := E) (G := G) (S := Fin m) (T := Fin n)
  exact h X Y

omit [Group G] [ContinuousMul G] in
/-- The two ends of a path of operations have the same map of pointed sets. -/
theorem index_eq_of_edge {m n : ℕ}
    (e : (TopCat.toSSet.obj (TopCat.of (Operation E G (Fin m) (Fin n)))) _⦋1⦌) :
    Operation.index (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of _)).δ 1 e)) =
      Operation.index (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of _)).δ 0 e)) := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  exact (Operation.isLocallyConstant_index.comp_continuous (TopCat.toSSetObjEquiv
    (TopCat.of (Operation E G (Fin m) (Fin n)))
      (Opposite.op ⦋1⦌) e).continuous).apply_eq_of_preconnectedSpace _ _

variable (ρ hρ) in
/-- The map of pointed sets does not change along the edges of the simplicial sets of morphisms. -/
theorem isConstantOnEdges_indexFunctor :
    CoherentNerve.IsConstantOnEdges (indexFunctor ρ hρ) := by
  intro m n e
  rw [homEquiv'_symm_eq, homEquiv'_symm_eq]
  exact index_eq_of_edge (m := m) (n := n) e

end Operators

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The trivial group acts continuously. -/
theorem continuous_one_apply :
    Continuous fun p : Unit × E => (1 : Unit →* (E ≃ₗᵢ[ℝ] E)) p.1 p.2 :=
  continuous_snd

/-- The category of operators of the little discs operad of `E`, without frames. -/
abbrev UnframedOperators : Type :=
  Operators (1 : Unit →* (E ≃ₗᵢ[ℝ] E)) (continuous_one_apply E)

/-- A continuous map between the spaces of endomorphisms that keeps the identity does so on the
singular simplicial sets. -/
theorem toSSet_map_id {A B : TopCat.{0}} {e : 𝟙_ TopCat.{0} ⟶ A} {f : A ⟶ B}
    {e' : 𝟙_ TopCat.{0} ⟶ B} (h : e ≫ f = e') :
    (Functor.LaxMonoidal.ε TopCat.toSSet.{0} ≫ TopCat.toSSet.map e) ≫ TopCat.toSSet.map f =
      Functor.LaxMonoidal.ε TopCat.toSSet.{0} ≫ TopCat.toSSet.map e' := by
  rw [Category.assoc, ← Functor.map_comp, h]

/-- Continuous maps between the spaces of morphisms that respect the composition do so on the
singular simplicial sets. -/
theorem toSSet_map_comp {A B C A' B' C' : TopCat.{0}} {c : A ⊗ B ⟶ C} {c' : A' ⊗ B' ⟶ C'}
    {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'} (hc : c ≫ h = (f ⊗ₘ g) ≫ c') :
    (Functor.LaxMonoidal.μ TopCat.toSSet.{0} A B ≫ TopCat.toSSet.map c) ≫ TopCat.toSSet.map h =
      (TopCat.toSSet.map f ⊗ₘ TopCat.toSSet.map g) ≫
        Functor.LaxMonoidal.μ TopCat.toSSet.{0} A' B' ≫ TopCat.toSSet.map c' := by
  rw [Functor.LaxMonoidal.μ_natural_assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, hc]

end Published2.LittleDiscs
