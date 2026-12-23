/-
The operadic nerve of a simplicial coloured operad.
-/
import Canon.AlgebraicTopology.Operad.Colored.Tensor
import Canon.InfinityCat.CoherentNerve
import Canon.InfinityCat.FinPointed

/-!
# The operadic nerve of a simplicial coloured operad

A simplicial coloured operad `O` has a simplicial category of operators `O^⊗`.  Its objects are the
finite sequences of colours, and the simplicial set of maps from `X_1, …, X_m` to `Y_1, …, Y_n` is
the disjoint union over the maps of pointed sets `α` of the products over `j` of the simplicial
sets of operations from the `X_i` with `α i = j` to `Y_j`.  The operadic nerve of `O` is the
homotopy coherent nerve of `O^⊗`, with its map to the nerve of pointed finite sets.

In each dimension the simplices of `O` form a coloured operad, and the maps of `O^⊗` of this
dimension are those of its category of operators.

## Main definitions

* `FurtherNotions.SimplicialOperad.simplices O d`: the coloured operad of simplices of dimension `d`.
* `FurtherNotions.SimplicialOperad.Operators O`: the simplicial category of operators.
* `FurtherNotions.SimplicialOperad.operadicNerve O`, `FurtherNotions.SimplicialOperad.operadicNerveProj O`:
  the operadic nerve.

See more: Lurie, *Higher algebra*, 2.1.1.22 to 2.1.1.24.
-/

universe u v

open CategoryTheory Simplicial Opposite MonoidalCategory InfinityCat

noncomputable section

namespace FurtherNotions.SimplicialOperad

variable (O : SimplicialColoredOperad.{u, v})

/-- The coloured operad of the simplices of dimension `d` of a simplicial coloured operad. -/
abbrev simplices (d : SimplexCategoryᵒᵖ) : ColoredOperad.{u, v} where
  Color := O.Color
  Mul I _ X Y := (O.Mul I X Y).obj d
  str := O.level d

/-- The objects of the simplicial category of operators: the finite sequences of colours.  As a
category it is the category of operators of the coloured operad of vertices. -/
abbrev Operators : Type u :=
  (simplices O (op ⦋0⦌)).Tensor

variable {O}

/-- A sequence of colours as an object of the category of operators of the coloured operad of
simplices of dimension `d`. -/
abbrev atDim (X : Operators O) (d : SimplexCategoryᵒᵖ) : (simplices O d).Tensor :=
  ⟨X.len, X.color⟩

/-- A map of operators of dimension `d`, restricted along a map of simplices. -/
def restrict {X Y : Operators O} {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d')
    (φ : atDim X d ⟶ atDim Y d) : atDim X d' ⟶ atDim Y d' :=
  ColoredOperad.Tensor.Hom.mk φ.base fun j => (O.Mul _ _ _).map f (φ.mul j)

/-- Restriction along the identity of a simplex changes no map of operators. -/
theorem restrict_id {X Y : Operators O} {d : SimplexCategoryᵒᵖ} (φ : atDim X d ⟶ atDim Y d) :
    restrict (𝟙 d) φ = φ := by
  refine ColoredOperad.Tensor.Hom.ext' rfl fun j => heq_of_eq ?_
  change (O.Mul _ _ _).map (𝟙 d) (φ.mul j) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- Restriction along a composite is restriction along the first map of simplices and then along the
second. -/
theorem restrict_comp {X Y : Operators O} {d d' d'' : SimplexCategoryᵒᵖ} (f : d ⟶ d')
    (g : d' ⟶ d'') (φ : atDim X d ⟶ atDim Y d) :
    restrict (f ≫ g) φ = restrict g (restrict f φ) := by
  refine ColoredOperad.Tensor.Hom.ext' rfl fun j => heq_of_eq ?_
  change (O.Mul _ _ _).map (f ≫ g) (φ.mul j) = (O.Mul _ _ _).map g ((O.Mul _ _ _).map f (φ.mul j))
  rw [CategoryTheory.Functor.map_comp]
  rfl

/-- The simplicial set of maps of operators between two sequences of colours. -/
def mapSpace (X Y : Operators O) : SSet.{v} where
  obj d := atDim X d ⟶ atDim Y d
  map f := ↾(restrict f)
  map_id d := by
    ext φ
    exact restrict_id φ
  map_comp f g := by
    ext φ
    exact restrict_comp f g φ

/-- Equal operations over equal sequences of colours have equal restrictions along a map of
simplices. -/
theorem map_heq {I : Type} [Finite I] {X X' : I → O.Color} {Y : O.Color} (hX : X = X')
    {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d') {φ : (O.Mul I X Y).obj d} {φ' : (O.Mul I X' Y).obj d}
    (h : φ ≍ φ') : (O.Mul I X Y).map f φ ≍ (O.Mul I X' Y).map f φ' := by
  subst hX
  cases h
  rfl

/-- The unit operation over a one-point index set is compatible with the restriction of
simplices. -/
theorem map_unitMul {I : Type} [Finite I] (c : I → O.Color) (i₀ : I) (h : ∀ i, i = i₀)
    {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d') :
    (O.Mul I c (c i₀)).map f (ColoredOperad.Tensor.unitMul (O := simplices O d) c i₀ h) =
      ColoredOperad.Tensor.unitMul (O := simplices O d') c i₀ h := by
  let e : I ≃ PUnit := ⟨fun _ => PUnit.unit, fun _ => i₀, fun i => (h i).symm, fun _ => rfl⟩
  refine eq_of_heq ((map_heq (funext fun i => congrArg c (h i)) f
    (ColoredOperad.Tensor.unitMul_heq (O := simplices O d) c i₀ h e)).trans
      ((heq_of_eq ?_).trans (ColoredOperad.Tensor.unitMul_heq (O := simplices O d') c i₀ h e).symm))
  exact (O.map_relabel (X := fun _ => c i₀) f e _).trans (congrArg _ (O.map_id f _))

/-- The identities are compatible with the restriction of simplices. -/
theorem restrict_one (X : Operators O) {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d') :
    restrict f (𝟙 (atDim X d)) = 𝟙 (atDim X d') :=
  ColoredOperad.Tensor.Hom.ext' rfl fun j => heq_of_eq
    (map_unitMul (fun i : ColoredOperad.Tensor.fiber (𝟙 (FinPointed.of X.len)) j => X.color i.1)
      ⟨j, rfl⟩ (fun i => Subtype.ext (Option.some_injective _ i.2)) f)

/-- Composition is compatible with the restriction of simplices. -/
theorem restrict_mul {X Y Z : Operators O} {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d')
    (φ : atDim X d ⟶ atDim Y d) (ψ : atDim Y d ⟶ atDim Z d) :
    restrict f (φ ≫ ψ) = restrict f φ ≫ restrict f ψ :=
  ColoredOperad.Tensor.Hom.ext' rfl fun k => heq_of_eq
    ((O.map_relabel (X := fun p : Σ j : ColoredOperad.Tensor.fiber ψ.base k,
        ColoredOperad.Tensor.fiber φ.base j.1 => X.color p.2.1) f
      (ColoredOperad.Tensor.compFiberEquiv φ.base ψ.base k) _).trans
        (congrArg _ (O.map_comp (X := fun (j : ColoredOperad.Tensor.fiber ψ.base k)
          (i : ColoredOperad.Tensor.fiber φ.base j.1) => X.color i.1)
          (Y := fun j : ColoredOperad.Tensor.fiber ψ.base k => Y.color j.1) f
          (fun j => φ.mul j.1) (ψ.mul k))))

/-- The simplicial category of operators of a simplicial coloured operad. -/
instance instSimplicialCategory : SimplicialCategory (Operators O) where
  Hom := mapSpace
  id X := { app := fun d => ↾fun _ => 𝟙 (atDim X d)
            naturality := fun d d' f => by
              ext u
              exact (restrict_one X f).symm }
  comp X Y Z := { app := fun d => ↾fun p => p.1 ≫ p.2
                  naturality := fun d d' f => by
                    ext p
                    exact (restrict_mul f p.1 p.2).symm }
  id_comp X Y := by
    ext d φ
    exact Category.id_comp (φ : atDim X d ⟶ atDim Y d)
  comp_id X Y := by
    ext d φ
    exact Category.comp_id (φ : atDim X d ⟶ atDim Y d)
  assoc W X Y Z := by
    ext d φ
    exact Category.assoc (φ.1 : atDim W d ⟶ atDim X d) φ.2.1 φ.2.2
  homEquiv {X Y} := (SSet.unitHomEquiv (mapSpace X Y)).symm
  homEquiv_id X := (Equiv.symm_apply_eq _).2 rfl
  homEquiv_comp {X Y Z} f g := by
    refine (Equiv.symm_apply_eq _).2 ?_
    exact congrArg₂ (fun (f : X ⟶ Y) (g : Y ⟶ Z) => f ≫ g)
      ((SSet.unitHomEquiv (mapSpace X Y)).apply_symm_apply f).symm
      ((SSet.unitHomEquiv (mapSpace Y Z)).apply_symm_apply g).symm

/-- A morphism of operators, seen as a vertex of the simplicial set of maps, is the morphism itself.
-/
theorem homEquiv'_eq {X Y : Operators O} (φ : X ⟶ Y) :
    SimplicialCategory.homEquiv' X Y φ = φ :=
  (SSet.unitHomEquiv (mapSpace X Y)).apply_symm_apply φ

/-- A vertex of the simplicial set of maps of operators, seen as a morphism, is the vertex itself.
-/
theorem homEquiv'_symm_eq {X Y : Operators O} (s : (SimplicialCategory.sHom X Y) _⦋0⦌) :
    (SimplicialCategory.homEquiv' X Y).symm s = s :=
  (Equiv.symm_apply_eq _).2 (homEquiv'_eq (X := X) (Y := Y) s).symm

variable (O) in
/-- The functor from the category of operators to pointed finite sets that keeps the number of
colours of a sequence and the map of pointed sets of a map of operators. -/
def indexFunctor : Operators O ⥤ FinPtd.{max u v} where
  obj X := FinPtd.of X.len
  map φ := fun i => φ.base.hom.toFun (some i)
  map_id _ := rfl
  map_comp φ ψ := funext fun i => by
    change ψ.base.hom.toFun (φ.base.hom.toFun (some i)) =
      (φ.base.hom.toFun (some i)).bind fun j => ψ.base.hom.toFun (some j)
    rcases φ.base.hom.toFun (some i) with _ | j
    · exact ψ.base.hom.map_point
    · rfl

/-- The map of pointed sets does not change along an edge of the simplicial set of maps of
operators. -/
theorem isConstantOnEdges_indexFunctor :
    CoherentNerve.IsConstantOnEdges (indexFunctor O) := by
  intro X Y e
  rw [homEquiv'_symm_eq, homEquiv'_symm_eq]
  rfl

variable (O) in
/-- The *operadic nerve* of a simplicial coloured operad: the homotopy coherent nerve of its
simplicial category of operators. -/
def operadicNerve : SSet.{max u v} :=
  SimplicialNerve (Operators O)

variable (O) in
/-- The map of the operadic nerve to the nerve of pointed finite sets, which forgets the colours and
the operations. -/
def operadicNerveProj : operadicNerve O ⟶ NFin.{max u v} where
  app d := ↾fun S => CoherentNerve.toNerveApp isConstantOnEdges_indexFunctor d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality isConstantOnEdges_indexFunctor g.unop S

end FurtherNotions.SimplicialOperad
