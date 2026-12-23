import Canon.HigherCat.FibreCategory
import Canon.Lemmas.HigherCat.ComponentCategory
import Canon.Lemmas.HigherCat.VertexFibre

/-!
# The Segal equivalences of categories of simplices

In an (n+2)-fold Segal space a simplex with given vertices is determined, up to a unique
isomorphism in its category, by the isomorphism classes of its consecutive edges, and the
category of one vertex is equivalent to the point.

## Main statements

* `HigherCat.NUpleSimplicialSpace.isEquivalence_twoEdges`, `isEquivalence_threeEdges`,
  `exists_fourEdges_iso`.
* `HigherCat.NUpleSimplicialSpace.vertexHom_unique`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2))

/-- The two edges of a triangle, as a pair. -/
noncomputable def twoEdges (x y z : X.Obj) :
    FibreCat X ![x, y, z] ⥤ ArrowCat X x y × ArrowCat X y z :=
  (X.firstEdge x y z).prod' (X.secondEdge x y z)

/-- The three consecutive edges of a tetrahedron, as a bracketed triple. -/
noncomputable def threeEdges (w x y z : X.Obj) :
    FibreCat X ![w, x, y, z] ⥤ (ArrowCat X w x × ArrowCat X x y) × ArrowCat X y z :=
  ((X.edgeFunctor ![w, x, y, z] 0 1 (by decide)).prod'
    (X.edgeFunctor ![w, x, y, z] 1 2 (by decide))).prod'
      (X.edgeFunctor ![w, x, y, z] 2 3 (by decide))

variable {X}

/-- A pair of consecutive edges is the pair of edges of a triangle, uniquely up to a unique
isomorphism: the Segal equivalence at level `2`. -/
theorem isEquivalence_twoEdges (hX : IsNFoldSegal X) (x y z : X.Obj) :
    (X.twoEdges x y z).IsEquivalence := by
  have hb : ∀ i, (![x, y] : Fin 2 → X.Obj) i =
      ![x, y, z] ((SimplexCategory.mkOfSucc (n := 2) 0).toOrderHom i) :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have hc : ∀ i, (![y, z] : Fin 2 → X.Obj) i =
      ![x, y, z] ((SimplexCategory.δ (n := 1) 0).toOrderHom i) :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have h := isEquivalence_prod'_componentMap (hX.vertexFibre ![x, y, z])
    (hX.vertexFibre ![x, y]) (hX.vertexFibre ![y, z]) _ _
    (hX.isWeakEquivalence_lift_vertexFibreMap (m := 0) hb hc)
  have e₁ : X.faceFunctor _ hb = X.firstEdge x y z := by
    unfold firstEdge edgeFunctor
    congr 1
  have e₂ : X.faceFunctor _ hc = X.secondEdge x y z := by
    unfold secondEdge edgeFunctor
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [twoEdges, ← e₁, ← e₂]
  exact h

/-- A chain of three edges is the chain of a tetrahedron, uniquely up to a unique isomorphism:
the Segal equivalence at level `3`. -/
theorem isEquivalence_threeEdges (hX : IsNFoldSegal X) (w x y z : X.Obj) :
    (X.threeEdges w x y z).IsEquivalence := by
  have hb : ∀ i, (![w, x] : Fin 2 → X.Obj) i =
      ![w, x, y, z] ((SimplexCategory.mkOfSucc (n := 3) 0).toOrderHom i) :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have hc : ∀ i, (![x, y, z] : Fin 3 → X.Obj) i =
      ![w, x, y, z] ((SimplexCategory.δ (n := 2) 0).toOrderHom i) := fun i => by
    fin_cases i <;> rfl
  have h := isEquivalence_prod'_componentMap (hX.vertexFibre ![w, x, y, z])
    (hX.vertexFibre ![w, x]) (hX.vertexFibre ![x, y, z]) _ _
    (hX.isWeakEquivalence_lift_vertexFibreMap (m := 1) hb hc)
  have := isEquivalence_twoEdges hX x y z
  have e₁ : X.faceFunctor _ hb = X.edgeFunctor ![w, x, y, z] 0 1 (by decide) := by
    unfold edgeFunctor
    congr 1
  have e₂ : X.faceFunctor _ hc ⋙ X.firstEdge x y z =
      X.edgeFunctor ![w, x, y, z] 1 2 (by decide) :=
    X.faceFunctor_comp (by ext i; fin_cases i <;> rfl) _ _ _
  have e₃ : X.faceFunctor _ hc ⋙ X.secondEdge x y z =
      X.edgeFunctor ![w, x, y, z] 2 3 (by decide) :=
    X.faceFunctor_comp (by ext i; fin_cases i <;> rfl) _ _ _
  have h' : ((X.faceFunctor _ hb).prod' (X.faceFunctor _ hc) ⋙
      Functor.prod (𝟭 (ArrowCat X w x)) (X.twoEdges x y z) ⋙
      (prod.associativity _ _ _).inverse).IsEquivalence := by
    have : ((X.faceFunctor _ hb).prod' (X.faceFunctor _ hc)).IsEquivalence := h
    have : (Functor.prod (𝟭 (ArrowCat X w x)) (X.twoEdges x y z)).IsEquivalence :=
      ((CategoryTheory.Equivalence.refl (C := ArrowCat X w x)).prod
        (X.twoEdges x y z).asEquivalence).isEquivalence_functor
    have : (Functor.prod (𝟭 (ArrowCat X w x)) (X.twoEdges x y z) ⋙
        (prod.associativity _ _ _).inverse).IsEquivalence := Functor.isEquivalence_trans _ _
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ ‹_› ‹_›
  have e : X.threeEdges w x y z = (X.faceFunctor _ hb).prod' (X.faceFunctor _ hc) ⋙
      Functor.prod (𝟭 (ArrowCat X w x)) (X.twoEdges x y z) ⋙
      (prod.associativity _ _ _).inverse := by
    rw [threeEdges, ← e₁, ← e₂, ← e₃]
    rfl
  rw [e]
  exact h'

/-- The category of a vertex has exactly one morphism between any two objects. -/
theorem vertexHom_unique (hX : IsNFoldSegal X) (x : X.Obj) (p q : FibreCat X ![x]) :
    Subsingleton (p ⟶ q) ∧ Nonempty (p ⟶ q) :=
  componentHom_of_toPoint (hX.vertexFibre ![x]) (isWeakEquivalence_toPoint_vertexFibre hX ![x]) p q

/-- The category of a vertex is equivalent to the point. -/
theorem isEquivalence_star_vertex (hX : IsNFoldSegal X) (x : X.Obj) (p : FibreCat X ![x]) :
    (Functor.star (FibreCat X ![x]) : _ ⥤ Discrete PUnit.{1}).IsEquivalence where
  faithful := ⟨fun {q r} a b _ => (vertexHom_unique hX x q r).1.elim a b⟩
  full := ⟨fun {q r} _ => ⟨(vertexHom_unique hX x q r).2.some, Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun _ => ⟨p, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩

/-- Every chain of four edges is, up to isomorphism, the chain of a simplex with five
vertices. -/
theorem exists_fourEdges_iso (hX : IsNFoldSegal X) (a : Fin 5 → X.Obj)
    (f : ArrowCat X (a 0) (a 1)) (g : ArrowCat X (a 1) (a 2)) (h : ArrowCat X (a 2) (a 3))
    (k : ArrowCat X (a 3) (a 4)) :
    ∃ p : FibreCat X a,
      Nonempty ((X.edgeFunctor a 0 1 (by decide)).obj p ≅ f) ∧
      Nonempty ((X.edgeFunctor a 1 2 (by decide)).obj p ≅ g) ∧
      Nonempty ((X.edgeFunctor a 2 3 (by decide)).obj p ≅ h) ∧
      Nonempty ((X.edgeFunctor a 3 4 (by decide)).obj p ≅ k) := by
  obtain ⟨v, w, x, y, z, rfl⟩ : ∃ v w x y z, a = ![v, w, x, y, z] :=
    ⟨a 0, a 1, a 2, a 3, a 4, funext fun i => by fin_cases i <;> rfl⟩
  have hb : ∀ i, (![v, w] : Fin 2 → X.Obj) i =
      ![v, w, x, y, z] ((SimplexCategory.mkOfSucc (n := 4) 0).toOrderHom i) :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have hc : ∀ i, (![w, x, y, z] : Fin 4 → X.Obj) i =
      ![v, w, x, y, z] ((SimplexCategory.δ (n := 3) 0).toOrderHom i) := fun i => by
    fin_cases i <;> rfl
  have := isEquivalence_prod'_componentMap (hX.vertexFibre ![v, w, x, y, z])
    (hX.vertexFibre ![v, w]) (hX.vertexFibre ![w, x, y, z]) _ _
    (hX.isWeakEquivalence_lift_vertexFibreMap (m := 2) hb hc)
  have := isEquivalence_threeEdges hX w x y z
  obtain ⟨q, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := X.threeEdges w x y z) ((g, h), k)
  obtain ⟨p, ⟨e'⟩⟩ := Functor.EssSurj.mem_essImage
    (F := (componentMap (X.vertexFibreMap _ hb)).prod' (componentMap (X.vertexFibreMap _ hc)))
    (f, q)
  have r : ∀ {l : ℕ} (φ : ⦋1⦌ ⟶ ⦋l⦌) (ψ : ⦋1⦌ ⟶ ⦋4⦌) (χ : ⦋l⦌ ⟶ ⦋4⦌) (_ : φ ≫ χ = ψ)
      {b : Fin (l + 1) → X.Obj} {c : Fin 2 → X.Obj}
      (h₁ : ∀ i, b i = ![v, w, x, y, z] (χ.toOrderHom i))
      (h₂ : ∀ i, c i = b (φ.toOrderHom i)) (h₃ : ∀ i, c i = ![v, w, x, y, z] (ψ.toOrderHom i)),
      (X.faceFunctor φ h₂).obj ((X.faceFunctor χ h₁).obj p) = (X.faceFunctor ψ h₃).obj p :=
    fun φ ψ χ e₀ _ _ h₁ h₂ h₃ => Functor.congr_obj (X.faceFunctor_comp e₀ h₁ h₂ h₃) p
  let e₁ := (CategoryTheory.Prod.fst _ _).mapIso e'
  let e₂ := (X.threeEdges w x y z).mapIso ((CategoryTheory.Prod.snd _ _).mapIso e') ≪≫ e
  let e₂₁ := (CategoryTheory.Prod.fst _ _).mapIso e₂
  refine ⟨p, ⟨eqToIso ?_ ≪≫ e₁⟩, ⟨eqToIso ?_ ≪≫ (CategoryTheory.Prod.fst _ _).mapIso e₂₁⟩,
    ⟨eqToIso ?_ ≪≫ (CategoryTheory.Prod.snd _ _).mapIso e₂₁⟩,
    ⟨eqToIso ?_ ≪≫ (CategoryTheory.Prod.snd _ _).mapIso e₂⟩⟩
  · have : SimplexCategory.mkOfLe (0 : Fin 5) 1 (by decide) =
        SimplexCategory.mkOfSucc (n := 4) 0 := by
      ext i; fin_cases i <;> rfl
    show (X.faceFunctor _ _).obj p = (X.faceFunctor _ hb).obj p
    congr 2
  · exact (r _ _ _ (by ext i; fin_cases i <;> rfl) hc _ _).symm
  · exact (r _ _ _ (by ext i; fin_cases i <;> rfl) hc _ _).symm
  · exact (r _ _ _ (by ext i; fin_cases i <;> rfl) hc _ _).symm

end NUpleSimplicialSpace

end HigherCat
