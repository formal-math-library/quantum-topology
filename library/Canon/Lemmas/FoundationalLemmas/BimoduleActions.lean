import Canon.InfinityCat.BimoduleCategory
import Canon.Lemmas.InfinityCat.BimoduleCategory
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.TruthValuesAlgebra

/-!
# The two actions of an object of a bimodule category

An object of a bimodule category is a map out of the simplices of the interval.  At a simplex
with two intervals it gives a pair, with coCartesian edges to the values at the two short
edges, and an edge to the value at the long edge.  At `0 ≤ 1 ≤ 1` the short edges carry the
object acted on and the algebra of the end `1`, in this order, so that this edge is the right
action.  Units act trivially and actions associate, up to the homotopies that the map gives.

## Main results

* `FoundationalLemmas.BimoduleActions.exists_pair`: the value at a simplex with two intervals.
* `exists_rightAction`: the right action of the second algebra.
* `exists_unit_triangle`: inserting a unit and then acting is homotopic to the identity.
* `exists_assoc_triangles`: the two ways to multiply three factors have a common long edge;
  the left action, the right action and their commutation are the cases of three factors
  `(A, A, M)`, `(M, B, B)` and `(A, M, B)`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Limits Opposite InfinityCat

namespace FoundationalLemmas.BimoduleActions

/-- The interval `[1]`, as a family of one object of the simplex category. -/
abbrev interval : Fin 1 → SimplexCategory := fun _ => ⦋1⦌

/-- A simplex of the interval with a given vertex map. -/
abbrev simplex {k : ℕ} (x : ⦋k⦌ ⟶ ⦋1⦌) : (Over (DeltaN.of.{u} interval))ᵒᵖ :=
  op (Over.mk (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋k⦌) ⟶ DeltaN.of.{u} interval from
    fun _ => x))

/-- The map of simplices of the interval under a map of the simplex category. -/
abbrev face {k l : ℕ} {x : ⦋k⦌ ⟶ ⦋1⦌} {y : ⦋l⦌ ⟶ ⦋1⦌} (g : ⦋l⦌ ⟶ ⦋k⦌) (h : g ≫ x = y) :
    simplex.{u} x ⟶ simplex.{u} y :=
  (Over.homMk (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋l⦌) ⟶ DeltaN.of.{u} (fun _ : Fin 1 => ⦋k⦌)
    from fun _ => g) (funext fun _ => h)).op

variable {S : SymmetricMonoidalInfinityCategory.{u}} (M : NDelta.over.{u} interval ⟶ S.deltaTotal)

/-- The value at a simplex of the interval. -/
noncomputable abbrev value {k : ℕ} (x : ⦋k⦌ ⟶ ⦋1⦌) : S.deltaTotal _⦋0⦌ :=
  M.app _ (ComposableArrows.mk₀ (simplex.{u} x) : (NDelta.over.{u} interval) _⦋0⦌)

/-- The edge over a map of simplices of the interval. -/
noncomputable abbrev edge {X Y : (Over (DeltaN.of.{u} interval))ᵒᵖ} (f : X ⟶ Y) :
    S.deltaTotal _⦋1⦌ :=
  M.app _ (ComposableArrows.mk₁ f : (NDelta.over.{u} interval) _⦋1⦌)

variable {M}

/-- An edge begins at the value at its source. -/
theorem δ_one_edge {k : ℕ} {Y : (Over (DeltaN.of.{u} interval))ᵒᵖ} {x : ⦋k⦌ ⟶ ⦋1⦌}
    (f : simplex.{u} x ⟶ Y) : S.deltaTotal.δ 1 (edge M f) = value M x :=
  (δ_naturality_apply M 1 _).symm.trans (congrArg (M.app _) (ComposableArrows.ext₀ rfl))

/-- An edge ends at the value at its target. -/
theorem δ_zero_edge {k : ℕ} {X : (Over (DeltaN.of.{u} interval))ᵒᵖ} {x : ⦋k⦌ ⟶ ⦋1⦌}
    (f : X ⟶ simplex.{u} x) : S.deltaTotal.δ 0 (edge M f) = value M x :=
  (δ_naturality_apply M 0 _).symm.trans (congrArg (M.app _) (ComposableArrows.ext₀ rfl))

/-- At a simplex with two intervals an algebra over the simplices of the interval gives a pair
of its values at the two short edges and an edge over the multiplication to its value at the
long edge. -/
theorem exists_pair (hM : IsDeltaAlg (NDelta.overProj.{u} interval) S.deltaProj M)
    (x : ⦋2⦌ ⟶ ⦋1⦌) :
    ∃ e e₁ e₂ : S.deltaTotal _⦋1⦌,
      IsCoCartesianEdge S.deltaProj e₁ ∧ IsCoCartesianEdge S.deltaProj e₂ ∧
      S.deltaTotal.δ 1 e₁ = S.deltaTotal.δ 1 e ∧ S.deltaTotal.δ 1 e₂ = S.deltaTotal.δ 1 e ∧
      S.deltaTotal.δ 0 e₁ = value M (SimplexCategory.mkOfSucc 0 ≫ x) ∧
      S.deltaTotal.δ 0 e₂ = value M (SimplexCategory.mkOfSucc 1 ≫ x) ∧
      S.deltaTotal.δ 0 e = value M (SimplexCategory.δ 1 ≫ x) ∧
      S.deltaProj.app _ e₁ = (NDelta.cellEdge.{u} (fun _ => ⦋2⦌) fun _ => 0).edge ∧
      S.deltaProj.app _ e₂ = (NDelta.cellEdge.{u} (fun _ => ⦋2⦌) fun _ => 1).edge ∧
      NDelta.IsActiveEdge (S.deltaProj.app _ e) := by
  have hproj : ∀ e : (NDelta.over.{u} interval) _⦋1⦌,
      S.deltaProj.app _ (M.app _ e) = (NDelta.overProj.{u} interval).app _ e := fun e =>
    congrArg (fun φ => φ.app _ e) hM.1
  have hco : ∀ {Y : (Over (DeltaN.of.{u} interval))ᵒᵖ} (g : simplex.{u} x ⟶ Y),
      DeltaN.IsInert g.unop.left → IsCoCartesianEdge S.deltaProj (edge M g) := fun g hg =>
    hM.2 _ (isCoCartesianEdge_nerveMap_over_forget_op _ g) hg
  refine ⟨edge M (face (x := x) (SimplexCategory.δ 1) rfl),
    edge M (face (x := x) (SimplexCategory.mkOfSucc 0) rfl),
    edge M (face (x := x) (SimplexCategory.mkOfSucc 1) rfl),
        hco _ (DeltaN.isInert_cellHom _ fun _ => 0),
    hco _ (DeltaN.isInert_cellHom _ fun _ => 1), (δ_one_edge _).trans (δ_one_edge _).symm,
    (δ_one_edge _).trans (δ_one_edge _).symm, δ_zero_edge _, δ_zero_edge _, δ_zero_edge _,
    ?_, ?_, ?_⟩
  · exact (hproj _).trans (ComposableArrows.ext₁ rfl rfl rfl)
  · exact (hproj _).trans (ComposableArrows.ext₁ rfl rfl rfl)
  · exact (congrArg NDelta.IsActiveEdge (hproj _)).mpr fun _ => ⟨rfl, rfl⟩

/-- The value at the constant simplex at an end is the value of the restriction to that end. -/
theorem value_const (i : Fin 2) : value M (SimplexCategory.const ⦋1⦌ ⦋1⦌ i) =
    (NDelta.endpoint.{u} i ≫ M).app _ (NDelta.corolla.{u} 1) :=
  congrArg (M.app _)
    (nerveMap_app_mk₀ (DeltaN.endpointFunctor.{u} i).op (op (DeltaN.corolla.{u} 1))).symm

/-- An object of the category of `A`-`B`-bimodules has a right action of `B`: over the simplex
`0 ≤ 1 ≤ 1` it gives an object over two points whose first coordinate is the object `M` acted
on and whose second coordinate is `B`, and an edge from it to `M` over the multiplication. -/
theorem exists_rightAction (A B : S.AssociativeAlgebraObject)
    (hM : homVertexEquiv _ _ M ∈ (S.bimoduleCategory A B).obj (op ⦋0⦌)) :
    ∃ e e₁ e₂ : S.deltaTotal _⦋1⦌,
      IsCoCartesianEdge S.deltaProj e₁ ∧ IsCoCartesianEdge S.deltaProj e₂ ∧
      S.deltaTotal.δ 1 e₁ = S.deltaTotal.δ 1 e ∧ S.deltaTotal.δ 1 e₂ = S.deltaTotal.δ 1 e ∧
      S.deltaTotal.δ 0 e₁ = value M (𝟙 ⦋1⦌) ∧
      S.deltaTotal.δ 0 e₂ = B.1.app _ (NDelta.corolla.{u} 1) ∧
      S.deltaTotal.δ 0 e = value M (𝟙 ⦋1⦌) ∧
      S.deltaProj.app _ e₁ = (NDelta.cellEdge.{u} (fun _ => ⦋2⦌) fun _ => 0).edge ∧
      S.deltaProj.app _ e₂ = (NDelta.cellEdge.{u} (fun _ => ⦋2⦌) fun _ => 1).edge ∧
      NDelta.IsActiveEdge (S.deltaProj.app _ e) := by
  obtain ⟨hA, -, h1⟩ :=
    (SymmetricMonoidalInfinityCategory.homVertexEquiv_mem_bimoduleCategory_iff S A B M).1 hM
  have k₁ : SimplexCategory.mkOfSucc 0 ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
    ext i
    fin_cases i <;> rfl
  have k₂ : SimplexCategory.mkOfSucc 1 ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 := by
    ext i
    fin_cases i <;> rfl
  have k : SimplexCategory.δ 1 ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
    ext i
    fin_cases i <;> rfl
  have := exists_pair hA (SimplexCategory.σ (1 : Fin 2))
  rwa [k₁, k₂, k, value_const, h1] at this

/-- **Units.** For a simplex `x` with two intervals whose long edge is the interval, inserting
the further factor and then multiplying is homotopic to the identity of the object acted on. -/
theorem exists_unit_triangle (x : ⦋2⦌ ⟶ ⦋1⦌) (hx : SimplexCategory.δ 1 ≫ x = 𝟙 ⦋1⦌) :
    ∃ σ : S.deltaTotal _⦋2⦌,
      S.deltaTotal.δ 2 σ = edge M (face (y := x) x (Category.comp_id x)) ∧
      S.deltaTotal.δ 0 σ = edge M (face (SimplexCategory.δ 1) hx) ∧
      S.deltaTotal.δ 1 σ = S.deltaTotal.σ 0 (value M (𝟙 ⦋1⦌)) := by
  let f := face.{u} (y := x) x (Category.comp_id x)
  let g := face.{u} (SimplexCategory.δ 1) hx
  refine ⟨M.app _ (ComposableArrows.mk₂ f g : (NDelta.over.{u} interval) _⦋2⦌),
    (δ_naturality_apply M 2 _).symm.trans (congrArg (M.app _) (nerve.δ₂_mk₂_eq f g)),
    (δ_naturality_apply M 0 _).symm.trans (congrArg (M.app _) (nerve.δ₀_mk₂_eq f g)), ?_⟩
  have hfg : f ≫ g = 𝟙 _ := Quiver.Hom.unop_inj (Over.OverMorphism.ext (funext fun _ => hx))
  refine (δ_naturality_apply M 1 _).symm.trans (Eq.trans ?_ (σ_naturality_apply M 0 _))
  refine congrArg (M.app _) ((nerve.δ₁_mk₂_eq f g).trans ?_)
  rw [hfg]
  exact (nerve.σ₀_mk₀_eq _).symm

/-- **Associativity.** For a simplex with three intervals the two ways to multiply, first at
one of the two inner vertices and then at the other, are filled by two triangles with a common
long edge. -/
theorem exists_assoc_triangles (y : ⦋3⦌ ⟶ ⦋1⦌) :
    ∃ σ τ : S.deltaTotal _⦋2⦌, S.deltaTotal.δ 1 σ = S.deltaTotal.δ 1 τ ∧
      S.deltaTotal.δ 2 σ = edge M (face (x := y) (SimplexCategory.δ 1) rfl) ∧
      S.deltaTotal.δ 0 σ =
        edge M (face (x := SimplexCategory.δ 1 ≫ y) (SimplexCategory.δ 1) rfl) ∧
      S.deltaTotal.δ 2 τ = edge M (face (x := y) (SimplexCategory.δ 2) rfl) ∧
      S.deltaTotal.δ 0 τ =
        edge M (face (x := SimplexCategory.δ 2 ≫ y) (SimplexCategory.δ 1) rfl) := by
  have hδ : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4) =
      SimplexCategory.δ 1 ≫ SimplexCategory.δ 2 := by
    ext i
    fin_cases i <;> rfl
  let f := face.{u} (x := y) (SimplexCategory.δ 1) rfl
  let g := face.{u} (x := SimplexCategory.δ (1 : Fin 4) ≫ y) (SimplexCategory.δ 1) rfl
  let f' := face.{u} (x := y) (SimplexCategory.δ 2) rfl
  let g' := face.{u} (x := SimplexCategory.δ (2 : Fin 4) ≫ y) (SimplexCategory.δ 1) rfl
  refine ⟨M.app _ (ComposableArrows.mk₂ f g : (NDelta.over.{u} interval) _⦋2⦌),
    M.app _ (ComposableArrows.mk₂ f' g' : (NDelta.over.{u} interval) _⦋2⦌), ?_,
    (δ_naturality_apply M 2 _).symm.trans (congrArg (M.app _) (nerve.δ₂_mk₂_eq f g)),
    (δ_naturality_apply M 0 _).symm.trans (congrArg (M.app _) (nerve.δ₀_mk₂_eq f g)),
    (δ_naturality_apply M 2 _).symm.trans (congrArg (M.app _) (nerve.δ₂_mk₂_eq f' g')),
    (δ_naturality_apply M 0 _).symm.trans (congrArg (M.app _) (nerve.δ₀_mk₂_eq f' g'))⟩
  refine (δ_naturality_apply M 1 _).symm.trans (Eq.trans ?_ (δ_naturality_apply M 1 _))
  refine congrArg (M.app _) ((nerve.δ₁_mk₂_eq f g).trans
    (Eq.trans ?_ (nerve.δ₁_mk₂_eq f' g').symm))
  have key : ∀ {X Z Z' : (Over (DeltaN.of.{u} interval))ᵒᵖ} (a : X ⟶ Z) (b : X ⟶ Z'),
      Z.unop = Z'.unop → a.unop.left ≍ b.unop.left →
        ComposableArrows.mk₁ a = ComposableArrows.mk₁ b := by
    intro X Z Z' a b h hab
    obtain rfl : Z = Z' := Opposite.unop_injective h
    rw [Quiver.Hom.unop_inj (Over.OverMorphism.ext (eq_of_heq hab))]
  exact key _ _ (congrArg (fun φ => (simplex.{u} φ).unop) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ y) hδ).trans (Category.assoc _ _ _)))) (heq_of_eq (funext fun _ => hδ))

end FoundationalLemmas.BimoduleActions
