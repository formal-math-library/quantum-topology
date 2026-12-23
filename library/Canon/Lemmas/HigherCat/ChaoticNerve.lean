import Canon.HigherCat.HomSpace
import Canon.Lemmas.HigherCat.OneFold
import Canon.Lemmas.HigherCat.DiscreteFibre
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.CodiscreteNerve

/-!
# A 2-uple simplicial space whose spaces of arrows are not constant

For a simplicial set `N`, the 2-uple simplicial space `chaoticNerve.obj N` has as simplices of
shape `(k, b)` the `(b + 1)`-tuples of `k`-simplices of `N` with common vertices, as a discrete
space. For the nerve of a category this is the double nerve of the 2-category with the same
objects and morphisms and exactly one 2-morphism between any two parallel morphisms. It serves
as a test object for notions defined by recursion on the spaces of arrows: its objects are the
vertices of `N`, and its space of arrows between two vertices is not a constant diagram.

## Main definitions and results

* `HigherCat.chaoticNerve`: the functor from simplicial sets to 2-uple simplicial spaces.
* `HigherCat.chaoticNerve.homComparison`: the space of arrows from `x` to `y` is isomorphic to
  the nerve, with discrete levels, of the codiscrete category on the edges of `N` from `x` to
  `y`; `HigherCat.chaoticNerve.homComparison_comp_homSpaceMap`: a map of simplicial sets acts
  on it through its action on edges.
* `HigherCat.chaoticNerve.nonempty_compSpace_obj_iff`: composition witnesses over three objects
  exist exactly when `N` has a triangle with these vertices.
* `HigherCat.chaoticNerve.exists_comp_iff`: up to path components of the level `(0)` of the
  spaces of arrows, composition witnesses are the triangles of `N`;
  `HigherCat.chaoticNerve.exists_π₀_inverse_iff`: for the nerve of a category, two objects have
  arrows in both directions that are inverse up to these path components exactly when they are
  isomorphic in the category.
* `HigherCat.chaoticNerve.isWeakEquivalence_homSpaceMap_app_iff`: on the level `(0)` of the
  spaces of arrows a map of simplicial sets induces a weak homotopy equivalence exactly when it
  is bijective on the edges.
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

/-- Over a base with only constant paths, a map into a homotopy fibre over a point is
determined by its component in the total space. -/
theorem hoPullback.hom_ext_of_hasConstantPaths {K X Z : SSet.{u}} (hZ : HasConstantPaths Z)
    {f : X ⟶ Z} {z : Δ[0] ⟶ Z} {φ ψ : K ⟶ hoPullback f z}
    (h : φ ≫ hoPullback.fst f z = ψ ≫ hoPullback.fst f z) : φ = ψ := by
  apply hoPullback.hom_ext h (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have key : ∀ χ : K ⟶ hoPullback f z, χ ≫ hoPullback.path f z =
      (χ ≫ hoPullback.fst f z) ≫ f ≫ pathSpace.const Z := fun χ => by
    rw [Category.assoc, hoPullback.condition₀_assoc, hZ.ev_comp_const, Category.comp_id]
  rw [key φ, key ψ, h]

/-- Over a base with only constant paths, two maps into homotopy fibres over points are
intertwined by an induced map of homotopy fibres as soon as their components in the total
spaces are. -/
theorem hoPullback.comp_map_of_hasConstantPaths {W W' X X' Z Z' : SSet.{u}}
    (hZ' : HasConstantPaths Z') {f : X ⟶ Z} {z : Δ[0] ⟶ Z} {f' : X' ⟶ Z'} {z' : Δ[0] ⟶ Z'}
    {Φ : W ⟶ hoPullback f z} {Φ' : W' ⟶ hoPullback f' z'} (κ : W ⟶ W') (α : X ⟶ X')
    (β : Δ[0] ⟶ Δ[0]) (γ : Z ⟶ Z') (hf : f ≫ γ = α ≫ f') (hg : z ≫ γ = β ≫ z')
    (h : (Φ ≫ hoPullback.fst f z) ≫ α = κ ≫ Φ' ≫ hoPullback.fst f' z') :
    Φ ≫ hoPullback.map α β γ hf hg = κ ≫ Φ' := by
  apply hoPullback.hom_ext_of_hasConstantPaths hZ'
  rw [Category.assoc, hoPullback.map_fst, ← Category.assoc, h, Category.assoc]

/-- The tuples of simplices of a simplicial set `N` with common vertices, as a functor of two
simplices: at `(k, b)` the `(b + 1)`-tuples of `k`-simplices of `N` all of which have the same
vertices. A pair of maps of simplices acts by restricting each simplex along the first and
reindexing the tuple along the second. -/
def chaoticCells (N : SSet.{u}) : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u where
  obj K := {s : Fin ((K.unop 1).len + 1) → N.obj (op (K.unop 0)) //
    ∀ (i : Fin ((K.unop 1).len + 1)) (j : Fin ((K.unop 0).len + 1)),
      N.map (SimplexCategory.const ⦋0⦌ (K.unop 0) j).op (s i) =
        N.map (SimplexCategory.const ⦋0⦌ (K.unop 0) j).op (s 0)}
  map {K K'} φ := ↾fun s =>
    ⟨fun i => N.map (φ.unop 0).op (s.1 ((φ.unop 1).toOrderHom i)), fun i j => by
      simp only [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
      exact (s.2 _ _).trans (s.2 _ _).symm⟩
  map_id K := by
    ext s i
    simp
  map_comp φ ψ := by
    ext s i
    simp


/-- The map of tuples with common vertices induced by a map of simplicial sets. -/
def chaoticCells.map {N M : SSet.{u}} (φ : N ⟶ M) : chaoticCells N ⟶ chaoticCells M where
  app K := ↾fun s => ⟨fun i => φ.app _ (s.1 i), fun i j => by
    have h := fun t => (NatTrans.naturality_apply φ
      (SimplexCategory.const ⦋0⦌ (K.unop 0) j).op t).symm
    rw [h, h, s.2 i j]⟩
  naturality K K' ψ := by
    ext s
    apply Subtype.ext
    funext i
    exact NatTrans.naturality_apply φ (ψ.unop 0).op _

/-- The 2-uple simplicial space with discrete levels whose simplices of shape `(k, b)` are the
`(b + 1)`-tuples of `k`-simplices of a simplicial set `N` with common vertices. For the nerve
of a category this is the double nerve of the 2-category with the same objects and morphisms
and exactly one 2-morphism between any two parallel morphisms: its objects are the vertices of
`N`, and its space of arrows between two objects is the nerve, with discrete levels, of the
codiscrete category on the edges between them. -/
def chaoticNerve : SSet.{u} ⥤ NUpleSimplicialSpace.{u} 2 where
  obj N := chaoticCells N ⋙ discrete
  map φ := Functor.whiskerRight (chaoticCells.map φ) discrete
  map_id N := by
    ext K : 2
    apply discrete_source_hom_ext
    intro s
    rfl
  map_comp φ ψ := by
    ext K : 2
    apply discrete_source_hom_ext
    intro s
    rfl

namespace chaoticNerve

variable (N : SSet.{u})

/-- The object of the 2-uple simplicial space of tuples given by a vertex. -/
def vertex (x : N _⦋0⦌) : (chaoticNerve.obj N).Obj :=
  ⟨fun _ => x, fun _ _ => rfl⟩

/-- The vertex underlying an object. -/
def objVertex (x : (chaoticNerve.obj N).Obj) : N _⦋0⦌ := x.1 0

/-- Every object is the object given by its underlying vertex. -/
theorem vertex_objVertex (x : (chaoticNerve.obj N).Obj) : vertex N (objVertex N x) = x := by
  apply Subtype.ext
  funext i
  obtain rfl : i = 0 := @Subsingleton.elim (Fin 1) _ _ _
  rfl

/-- The vertex underlying the object given by a vertex is that vertex. -/
theorem objVertex_vertex (x : N _⦋0⦌) : objVertex N (vertex N x) = x := rfl

variable {N} in
/-- A map of simplicial sets acts on objects as on vertices. -/
theorem objMap_vertex {M : SSet.{u}} (φ : N ⟶ M) (x : N _⦋0⦌) :
    objMap (chaoticNerve.map φ) (vertex N x) = vertex M (φ.app _ x) := rfl


section Hom

variable (x y : N _⦋0⦌)

/-- The map sending a tuple of edges to the tuples of their sources and of their targets: the
map whose homotopy fibres are the levels of the spaces of arrows. -/
noncomputable abbrev endsMap (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    discrete.obj ((chaoticCells N).obj (op ((consFunctor 1).obj (⦋1⦌, k.unop)))) ⟶
      discrete.obj ((chaoticCells N).obj (op ((consFunctor 1).obj (⦋0⦌, k.unop)))) ⊗
        discrete.obj ((chaoticCells N).obj (op ((consFunctor 1).obj (⦋0⦌, k.unop)))) :=
  (lift ((chaoticNerve.obj N).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    ((chaoticNerve.obj N).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k

/-- The map from the point picking the constant tuples at two vertices. -/
noncomputable abbrev endsPoint (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    Δ[0] ⟶ discrete.obj ((chaoticCells N).obj (op ((consFunctor 1).obj (⦋0⦌, k.unop)))) ⊗
      discrete.obj ((chaoticCells N).obj (op ((consFunctor 1).obj (⦋0⦌, k.unop)))) :=
  (lift ((chaoticNerve.obj N).objPoint (vertex N x))
    ((chaoticNerve.obj N).objPoint (vertex N y))).app k

/-- The levels of the space of arrows are homotopy fibres of the maps of sources and targets. -/
theorem homSpace_obj (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    ((chaoticNerve.obj N).homSpace (vertex N x) (vertex N y)).obj k =
      hoPullback (endsMap N k) (endsPoint N x y k) :=
  rfl

/-- The sources and targets of a tuple of edges. -/
theorem endsMap_app (k : (Fin 1 → SimplexCategory)ᵒᵖ)
    (a : (chaoticCells N).obj (op ((consFunctor 1).obj (⦋1⦌, k.unop))))
    (i : Fin ((k.unop 0).len + 1)) :
    ((endsMap N k).app (op ⦋0⦌) a).1.1 i = N.δ 1 (a.1 i) ∧
      ((endsMap N k).app (op ⦋0⦌) a).2.1 i = N.δ 0 (a.1 i) := by
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by decide
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by decide
  change N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (a.1 _) = _ ∧
    N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (a.1 _) = _
  rw [e₁, e₀]
  exact ⟨rfl, rfl⟩

/-- The tuples picked by the map from the point are constant. -/
theorem endsPoint_app (k : (Fin 1 → SimplexCategory)ᵒᵖ) (i : Fin ((k.unop 0).len + 1)) :
    ((endsPoint N x y k).app (op ⦋0⦌) pointVertex).1.1 i = x ∧
      ((endsPoint N x y k).app (op ⦋0⦌) pointVertex).2.1 i = y := by
  change N.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x ∧
    N.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [SimplexCategory.const_eq_id]
  simp

/-- Two edges between the same vertices have the same vertices. -/
theorem map_const_edge (e e' : N.Edge x y) (j : Fin 2) :
    N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op e.edge =
      N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op e'.edge := by
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by decide
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by decide
  fin_cases j
  · change N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op _ =
      N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op _
    rw [e₁]
    exact e.src_eq.trans e'.src_eq.symm
  · change N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op _ =
      N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op _
    rw [e₀]
    exact e.tgt_eq.trans e'.tgt_eq.symm

/-- The tuple of edges from `x` to `y` underlying a simplex of the nerve of the codiscrete
category on these edges. -/
def edgeTuple (k : (Fin 1 → SimplexCategory)ᵒᵖ)
    (F : (nerve (Codiscrete (N.Edge x y))).obj (op (k.unop 0))) :
    (chaoticCells N).obj (op ((consFunctor 1).obj (⦋1⦌, k.unop))) :=
  ⟨fun i => (F.obj i).as.edge, fun _ j => map_const_edge N x y _ _ j⟩

/-- The tuple of edges of a simplex lies over the constant tuples at `x` and `y`. -/
theorem endsMap_edgeTuple (k : (Fin 1 → SimplexCategory)ᵒᵖ)
    (F : (nerve (Codiscrete (N.Edge x y))).obj (op (k.unop 0))) :
    (endsMap N k).app (op ⦋0⦌) (edgeTuple N x y k F) =
      (endsPoint N x y k).app (op ⦋0⦌) pointVertex := by
  refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun i => ?_))
  · exact ((endsMap_app N k _ i).1.trans (F.obj i).as.src_eq).trans
      (endsPoint_app N x y k i).1.symm
  · exact ((endsMap_app N k _ i).2.trans (F.obj i).as.tgt_eq).trans
      (endsPoint_app N x y k i).2.symm

/-- The comparison map from the discrete space of simplices of the nerve of the codiscrete
category on the edges from `x` to `y` to a level of the space of arrows from `x` to `y`: a
simplex goes to its tuple of edges, with constant paths. -/
noncomputable def homComparisonApp (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    discrete.obj ((nerve (Codiscrete (N.Edge x y))).obj (op (k.unop 0))) ⟶
      hoPullback (endsMap N k) (endsPoint N x y k) :=
  hoPullback.lift (a := discrete.map (↾(edgeTuple N x y k))) (b := SSet.const pointVertex)
    (discrete_source_hom_ext fun F => (endsMap_edgeTuple N x y k F).trans
      (congrArg ((endsPoint N x y k).app (op ⦋0⦌)) (eq_pointVertex _).symm))

/-- The component of the comparison map in the tuples of edges. -/
theorem homComparisonApp_fst (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    homComparisonApp N x y k ≫ hoPullback.fst (endsMap N k) (endsPoint N x y k) =
      discrete.map (↾(edgeTuple N x y k)) :=
  hoPullback.lift_fst _

/-- The comparison map from the nerve, with discrete levels, of the codiscrete category on the
edges from `x` to `y` to the space of arrows from `x` to `y`. -/
noncomputable def homComparison :
    discreteSpace.obj (nerve (Codiscrete (N.Edge x y))) ⟶
      (chaoticNerve.obj N).homSpace (vertex N x) (vertex N y) where
  app k := homComparisonApp N x y k
  naturality k k' ψ := by
    symm
    refine hoPullback.comp_map_of_hasConstantPaths (discreteSpace.hasConstantPaths₂ _ _)
      ((discreteSpace.obj (nerve (Codiscrete (N.Edge x y)))).map ψ) _ _ _
      (NatTrans.naturality _ ψ).symm (NatTrans.naturality _ ψ).symm ?_
    refine (congrArg (· ≫ _) (homComparisonApp_fst N x y k)).trans
      (Eq.trans ?_ (congrArg (_ ≫ ·) (homComparisonApp_fst N x y k')).symm)
    apply discrete_source_hom_ext
    intro F
    apply Subtype.ext
    funext i
    change N.map (𝟙 ⦋1⦌).op _ = _
    rw [op_id, N.map_id]
    rfl

/-- The tuple of edges underlying a simplex of the nerve of the codiscrete category, as an
element of the fibre of the map of sources and targets over the constant tuples. -/
def edgeTupleFibre (k : (Fin 1 → SimplexCategory)ᵒᵖ)
    (F : (nerve (Codiscrete (N.Edge x y))).obj (op (k.unop 0))) :
    discreteFibre (endsMap N k) (endsPoint N x y k) :=
  ⟨edgeTuple N x y k F, endsMap_edgeTuple N x y k F⟩

/-- The simplices of the nerve of the codiscrete category on the edges from `x` to `y` are the
tuples of edges from `x` to `y`. -/
theorem edgeTupleFibre_bijective (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    Function.Bijective (edgeTupleFibre N x y k) := by
  constructor
  · intro F F' h
    have h' : ∀ i, (F.obj i).as.edge = (F'.obj i).as.edge := fun i =>
      congrFun (congrArg (fun t => t.1.1) h) i
    exact CategoryTheory.Functor.ext (fun i => Codiscrete.ext (SSet.Edge.ext (h' i)))
      (fun _ _ _ => rfl)
  · rintro ⟨a, ha⟩
    have h₁ : ∀ i, N.δ 1 (a.1 i) = x := fun i =>
      ((endsMap_app N k a i).1.symm.trans (congrArg (fun p => p.1.1 i) ha)).trans
        (endsPoint_app N x y k i).1
    have h₂ : ∀ i, N.δ 0 (a.1 i) = y := fun i =>
      ((endsMap_app N k a i).2.symm.trans (congrArg (fun p => p.2.1 i) ha)).trans
        (endsPoint_app N x y k i).2
    exact ⟨Codiscrete.functor fun i => SSet.Edge.mk (a.1 i) (h₁ i) (h₂ i),
      Subtype.ext (Subtype.ext rfl)⟩

/-- The comparison map is, level by level, the bijection onto the fibre followed by the
isomorphism between the discrete space on the fibre and the homotopy fibre. -/
theorem homComparisonApp_eq (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    homComparisonApp N x y k = discrete.map (↾(edgeTupleFibre N x y k)) ≫
      (discreteFibreIso (discreteSpace.hasConstantPaths₂ _ _) (endsMap N k)
        (endsPoint N x y k)).inv := by
  refine hoPullback.hom_ext_of_hasConstantPaths (discreteSpace.hasConstantPaths₂ _ _) ?_
  rw [Category.assoc]
  exact (homComparisonApp_fst N x y k).trans
    (congrArg (discrete.map (↾(edgeTupleFibre N x y k)) ≫ ·)
      (discreteFibre.incl_comp_fst (endsMap N k) (endsPoint N x y k))).symm

/-- The comparison map is an isomorphism at every level. -/
instance isIso_homComparisonApp (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsIso (homComparisonApp N x y k) := by
  rw [homComparisonApp_eq]
  have : IsIso (↾(edgeTupleFibre N x y k)) :=
    (isIso_iff_bijective _).2 (edgeTupleFibre_bijective N x y k)
  infer_instance

/-- The comparison map is an isomorphism: the space of arrows from `x` to `y` is the nerve, with
discrete levels, of the codiscrete category on the edges from `x` to `y`. -/
instance isIso_homComparison : IsIso (homComparison N x y) :=
  have : ∀ k, IsIso ((homComparison N x y).app k) := fun k => isIso_homComparisonApp N x y k
  NatIso.isIso_of_isIso_app _

variable {N} in
/-- The comparison maps are natural in the simplicial set: a map of simplicial sets acts on the
spaces of arrows as the functor between codiscrete categories given by its action on edges. -/
theorem homComparison_comp_homSpaceMap {M : SSet.{u}} (φ : N ⟶ M) (x y : N _⦋0⦌) :
    homComparison N x y ≫ homSpaceMap (chaoticNerve.map φ) (vertex N x) (vertex N y) =
      discreteSpace.map (nerveMap (Codiscrete.functorOfFun fun e : N.Edge x y => e.map φ)) ≫
        homComparison M (φ.app _ x) (φ.app _ y) := by
  ext k : 2
  have hf : lift ((chaoticNerve.obj N).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((chaoticNerve.obj N).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
        ((curryMap (chaoticNerve.map φ)).app (op ⦋0⦌) ⊗ₘ
          (curryMap (chaoticNerve.map φ)).app (op ⦋0⦌)) =
      (curryMap (chaoticNerve.map φ)).app (op ⦋1⦌) ≫
        lift ((chaoticNerve.obj M).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          ((chaoticNerve.obj M).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    ext : 1 <;> simp
  have hg : lift ((chaoticNerve.obj N).objPoint (vertex N x))
        ((chaoticNerve.obj N).objPoint (vertex N y)) ≫
        ((curryMap (chaoticNerve.map φ)).app (op ⦋0⦌) ⊗ₘ
          (curryMap (chaoticNerve.map φ)).app (op ⦋0⦌)) =
      𝟙 _ ≫ lift ((chaoticNerve.obj M).objPoint (objMap (chaoticNerve.map φ) (vertex N x)))
        ((chaoticNerve.obj M).objPoint (objMap (chaoticNerve.map φ) (vertex N y))) := by
    ext : 1 <;> simp [objPoint_comp_curryMap]
  refine hoPullback.comp_map_of_hasConstantPaths (discreteSpace.hasConstantPaths₂ _ _)
    ((discreteSpace.map (nerveMap (Codiscrete.functorOfFun fun e : N.Edge x y => e.map φ))).app k)
    _ _ _ (congrArg (fun t => t.app k) hf) (congrArg (fun t => t.app k) hg) ?_
  refine (congrArg (· ≫ _) (homComparisonApp_fst N x y k)).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) (homComparisonApp_fst M _ _ k)).symm)
  apply discrete_source_hom_ext
  intro F
  rfl

/-- The edge underlying an object of the space of arrows from `x` to `y`. -/
noncomputable def objEdge (p : ((chaoticNerve.obj N).homSpace (vertex N x) (vertex N y)).Obj) :
    N.Edge x y :=
  SSet.Edge.mk (((hoPullback.fst (endsMap N (op (zeroIndex 1)))
      (endsPoint N x y (op (zeroIndex 1)))).app (op ⦋0⦌) p).1 0)
    (((endsMap_app N (op (zeroIndex 1)) _ 0).1.symm.trans
      (congrArg (fun q => q.1.1 0) (discreteFibre.fst_mem (F := endsMap N (op (zeroIndex 1)))
        (g := endsPoint N x y (op (zeroIndex 1))) (discreteSpace.hasConstantPaths₂ _ _) p))).trans
      (endsPoint_app N x y (op (zeroIndex 1)) 0).1)
    (((endsMap_app N (op (zeroIndex 1)) _ 0).2.symm.trans
      (congrArg (fun q => q.2.1 0) (discreteFibre.fst_mem (F := endsMap N (op (zeroIndex 1)))
        (g := endsPoint N x y (op (zeroIndex 1))) (discreteSpace.hasConstantPaths₂ _ _) p))).trans
      (endsPoint_app N x y (op (zeroIndex 1)) 0).2)

/-- Two arrows from `x` to `y` lie in the same path component of the level `(0)` of the space
of arrows exactly when their underlying edges are equal. -/
theorem π₀_mk_eq_iff (p q : ((chaoticNerve.obj N).homSpace (vertex N x) (vertex N y)).Obj) :
    SSet.π₀.mk p = SSet.π₀.mk q ↔ objEdge N x y p = objEdge N x y q := by
  refine (discreteFibre.π₀_mk_eq_iff (discreteSpace.hasConstantPaths₂ _ _)
    (endsMap N (op (zeroIndex 1))) (endsPoint N x y (op (zeroIndex 1))) p q).trans ?_
  constructor
  · intro h
    exact SSet.Edge.ext (congrArg (fun a => a.1 0) h)
  · intro h
    apply Subtype.ext
    funext i
    obtain rfl : i = 0 := @Subsingleton.elim (Fin 1) _ _ _
    exact congrArg SSet.Edge.edge h

/-- The edge underlying the identity arrow of `x` is the degenerate edge on `x`. -/
theorem objEdge_idHom :
    objEdge N x x ((chaoticNerve.obj N).idHom (vertex N x)) = SSet.Edge.id x := by
  have key : (hoPullback.fst (endsMap N (op (zeroIndex 1)))
      (endsPoint N x x (op (zeroIndex 1)))).app (op ⦋0⦌)
        ((chaoticNerve.obj N).idHom (vertex N x)) =
      SSet.yonedaEquiv (((chaoticNerve.obj N).objPoint (vertex N x)).app (op (zeroIndex 1)) ≫
        ((chaoticNerve.obj N).curry.σ 0).app (op (zeroIndex 1))) := by
    unfold idHom
    refine (SSet.yonedaEquiv_comp (hoPullback.lift _) (hoPullback.fst _ _)).symm.trans ?_
    exact congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)
  apply SSet.Edge.ext
  refine (congrArg (fun a => a.1 0) key).trans ?_
  rw [SSet.yonedaEquiv_comp]
  change N.σ 0 (N.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) = N.σ 0 x
  rw [SimplexCategory.const_eq_id]
  simp

end Hom

section Comp

variable (x y z : N _⦋0⦌)

/-- The map sending a triangle to its three vertices, at the level of objects: the map whose
homotopy fibres are the spaces of composition witnesses. -/
noncomputable abbrev verticesMap :
    discrete.obj ((chaoticCells N).obj (op ((consFunctor 1).obj (⦋2⦌, zeroIndex 1)))) ⟶
      discrete.obj ((chaoticCells N).obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)))) ⊗
        (discrete.obj ((chaoticCells N).obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)))) ⊗
          discrete.obj ((chaoticCells N).obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))))) :=
  (lift ((chaoticNerve.obj N).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
    (lift ((chaoticNerve.obj N).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
      ((chaoticNerve.obj N).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))).app
        (op (zeroIndex 1))

/-- The map from the point picking three vertices. -/
noncomputable abbrev verticesPoint :
    Δ[0] ⟶ discrete.obj ((chaoticCells N).obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)))) ⊗
      (discrete.obj ((chaoticCells N).obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)))) ⊗
        discrete.obj ((chaoticCells N).obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))))) :=
  (lift ((chaoticNerve.obj N).objPoint (vertex N x))
    (lift ((chaoticNerve.obj N).objPoint (vertex N y))
      ((chaoticNerve.obj N).objPoint (vertex N z)))).app (op (zeroIndex 1))

/-- The vertices of a triangle. -/
theorem verticesMap_app
    (a : (chaoticCells N).obj (op ((consFunctor 1).obj (⦋2⦌, zeroIndex 1)))) :
    ((verticesMap N).app (op ⦋0⦌) a).1.1 0 =
        N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op (a.1 0) ∧
      ((verticesMap N).app (op ⦋0⦌) a).2.1.1 0 =
        N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op (a.1 0) ∧
      ((verticesMap N).app (op ⦋0⦌) a).2.2.1 0 =
        N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op (a.1 0) :=
  ⟨rfl, rfl, rfl⟩

/-- The three vertices picked by the map from the point. -/
theorem verticesPoint_app :
    ((verticesPoint N x y z).app (op ⦋0⦌) pointVertex).1.1 0 = x ∧
      ((verticesPoint N x y z).app (op ⦋0⦌) pointVertex).2.1.1 0 = y ∧
      ((verticesPoint N x y z).app (op ⦋0⦌) pointVertex).2.2.1 0 = z := by
  change N.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x ∧
    N.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y ∧
    N.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z = z
  rw [SimplexCategory.const_eq_id]
  simp

/-- There is a composition witness over three objects exactly when the simplicial set has a
triangle with these three vertices. -/
theorem nonempty_compSpace_obj_iff :
    Nonempty ((chaoticNerve.obj N).compSpace (vertex N x) (vertex N y) (vertex N z)).Obj ↔
      ∃ σ : N _⦋2⦌, N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op σ = x ∧
        N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op σ = y ∧
        N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op σ = z := by
  constructor
  · rintro ⟨t⟩
    have h := discreteFibre.fst_mem (F := verticesMap N) (g := verticesPoint N x y z)
      (discreteSpace.hasConstantPaths₃ _ _ _) t
    have hm := verticesMap_app N ((hoPullback.fst (verticesMap N) (verticesPoint N x y z)).app
      (op ⦋0⦌) t)
    have hp := verticesPoint_app N x y z
    refine ⟨((hoPullback.fst (verticesMap N) (verticesPoint N x y z)).app (op ⦋0⦌) t).1 0,
      ?_, ?_, ?_⟩
    · exact (hm.1.symm.trans (congrArg (fun p => p.1.1 0) h)).trans hp.1
    · exact (hm.2.1.symm.trans (congrArg (fun p => p.2.1.1 0) h)).trans hp.2.1
    · exact (hm.2.2.symm.trans (congrArg (fun p => p.2.2.1 0) h)).trans hp.2.2
  · rintro ⟨σ, h₀, h₁, h₂⟩
    have hp := verticesPoint_app N x y z
    obtain ⟨t, -⟩ := hoPullback.exists_fst_app_eq (verticesMap N) (verticesPoint N x y z)
      ⟨fun _ => σ, fun _ _ => rfl⟩ (by
        refine Prod.ext (Subtype.ext (funext fun i => ?_))
          (Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun i => ?_)))
        all_goals obtain rfl : i = 0 := @Subsingleton.elim (Fin 1) _ _ _
        · exact h₀.trans hp.1.symm
        · exact h₁.trans hp.2.1.symm
        · exact h₂.trans hp.2.2.symm)
    exact ⟨t⟩

/-- Every edge from `x` to `y` underlies an object of the space of arrows from `x` to `y`. -/
theorem exists_objEdge_eq (e : N.Edge x y) :
    ∃ p : ((chaoticNerve.obj N).homSpace (vertex N x) (vertex N y)).Obj, objEdge N x y p = e := by
  obtain ⟨p, hp⟩ := hoPullback.exists_fst_app_eq (endsMap N (op (zeroIndex 1)))
    (endsPoint N x y (op (zeroIndex 1))) ⟨fun _ => e.edge, fun _ _ => rfl⟩ (by
      refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun i => ?_))
      · exact ((endsMap_app N (op (zeroIndex 1)) _ i).1.trans e.src_eq).trans
          (endsPoint_app N x y (op (zeroIndex 1)) i).1.symm
      · exact ((endsMap_app N (op (zeroIndex 1)) _ i).2.trans e.tgt_eq).trans
          (endsPoint_app N x y (op (zeroIndex 1)) i).2.symm)
  exact ⟨p, SSet.Edge.ext (congrArg (fun a => a.1 0) hp)⟩

/-- The triangle underlying a composition witness. -/
noncomputable def compTriangle
    (t : ((chaoticNerve.obj N).compSpace (vertex N x) (vertex N y) (vertex N z)).Obj) : N _⦋2⦌ :=
  ((hoPullback.fst (verticesMap N) (verticesPoint N x y z)).app (op ⦋0⦌) t).1 0

/-- Every triangle with vertices `x`, `y`, `z` underlies a composition witness. -/
theorem exists_compTriangle_eq (σ : N _⦋2⦌)
    (h₀ : N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op σ = x)
    (h₁ : N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op σ = y)
    (h₂ : N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op σ = z) :
    ∃ t : ((chaoticNerve.obj N).compSpace (vertex N x) (vertex N y) (vertex N z)).Obj,
      compTriangle N x y z t = σ := by
  have hp := verticesPoint_app N x y z
  obtain ⟨t, ht⟩ := hoPullback.exists_fst_app_eq (verticesMap N) (verticesPoint N x y z)
    ⟨fun _ => σ, fun _ _ => rfl⟩ (by
      refine Prod.ext (Subtype.ext (funext fun i => ?_))
        (Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun i => ?_)))
      all_goals obtain rfl : i = 0 := @Subsingleton.elim (Fin 1) _ _ _
      · exact h₀.trans hp.1.symm
      · exact h₁.trans hp.2.1.symm
      · exact h₂.trans hp.2.2.symm)
  exact ⟨t, congrArg (fun a => a.1 0) ht⟩

/-- The first arrow of a composition witness is the face of its triangle opposite to the last
vertex. -/
theorem objEdge_compFirst
    (t : ((chaoticNerve.obj N).compSpace (vertex N x) (vertex N y) (vertex N z)).Obj) :
    (objEdge N x y (objMap ((chaoticNerve.obj N).compFirst _ _ _) t)).edge =
      N.δ 2 (compTriangle N x y z t) := by
  unfold objEdge compTriangle objMap
  dsimp only [compFirst, hoPullbackFunctor.map]
  exact congrArg (fun φ : hoPullback (verticesMap N) (verticesPoint N x y z) ⟶
      discrete.obj ((chaoticCells N).obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) =>
    (φ.app (op ⦋0⦌) t).1 0) (hoPullback.map_fst _ _ _ _ _)

/-- The second arrow of a composition witness is the face of its triangle opposite to the first
vertex. -/
theorem objEdge_compSecond
    (t : ((chaoticNerve.obj N).compSpace (vertex N x) (vertex N y) (vertex N z)).Obj) :
    (objEdge N y z (objMap ((chaoticNerve.obj N).compSecond _ _ _) t)).edge =
      N.δ 0 (compTriangle N x y z t) := by
  unfold objEdge compTriangle objMap
  dsimp only [compSecond, hoPullbackFunctor.map]
  exact congrArg (fun φ : hoPullback (verticesMap N) (verticesPoint N x y z) ⟶
      discrete.obj ((chaoticCells N).obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) =>
    (φ.app (op ⦋0⦌) t).1 0) (hoPullback.map_fst _ _ _ _ _)

/-- The composite arrow of a composition witness is the face of its triangle opposite to the
middle vertex. -/
theorem objEdge_compComposite
    (t : ((chaoticNerve.obj N).compSpace (vertex N x) (vertex N y) (vertex N z)).Obj) :
    (objEdge N x z (objMap ((chaoticNerve.obj N).compComposite _ _ _) t)).edge =
      N.δ 1 (compTriangle N x y z t) := by
  unfold objEdge compTriangle objMap
  dsimp only [compComposite, hoPullbackFunctor.map]
  exact congrArg (fun φ : hoPullback (verticesMap N) (verticesPoint N x y z) ⟶
      discrete.obj ((chaoticCells N).obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) =>
    (φ.app (op ⦋0⦌) t).1 0) (hoPullback.map_fst _ _ _ _ _)

/-- Three arrows `f` from `x` to `y`, `g` from `y` to `z` and `h` from `x` to `z` are, up to path
components of the levels `(0)` of the spaces of arrows, the two sides and the composite of some
composition witness exactly when some triangle of `N` has the edges of `f`, `g` and `h` as its
three faces. -/
theorem exists_comp_iff
    (f : ((chaoticNerve.obj N).homSpace (vertex N x) (vertex N y)).Obj)
    (g : ((chaoticNerve.obj N).homSpace (vertex N y) (vertex N z)).Obj)
    (h : ((chaoticNerve.obj N).homSpace (vertex N x) (vertex N z)).Obj) :
    (∃ t : ((chaoticNerve.obj N).compSpace (vertex N x) (vertex N y) (vertex N z)).Obj,
        SSet.π₀.mk (objMap ((chaoticNerve.obj N).compFirst _ _ _) t) = SSet.π₀.mk f ∧
        SSet.π₀.mk (objMap ((chaoticNerve.obj N).compSecond _ _ _) t) = SSet.π₀.mk g ∧
        SSet.π₀.mk (objMap ((chaoticNerve.obj N).compComposite _ _ _) t) = SSet.π₀.mk h) ↔
      Nonempty (SSet.Edge.CompStruct (objEdge N x y f) (objEdge N y z g) (objEdge N x z h)) := by
  constructor
  · rintro ⟨t, h₁, h₂, h₃⟩
    refine ⟨SSet.Edge.CompStruct.mk (compTriangle N x y z t) ?_ ?_ ?_⟩
    · rw [← objEdge_compFirst]
      exact congrArg SSet.Edge.edge ((π₀_mk_eq_iff N x y _ _).1 h₁)
    · rw [← objEdge_compSecond]
      exact congrArg SSet.Edge.edge ((π₀_mk_eq_iff N y z _ _).1 h₂)
    · rw [← objEdge_compComposite]
      exact congrArg SSet.Edge.edge ((π₀_mk_eq_iff N x z _ _).1 h₃)
  · rintro ⟨c⟩
    have e₀ : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 = SimplexCategory.δ 1 ≫ SimplexCategory.δ 2 := by
      decide
    have e₁ : SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 = SimplexCategory.δ 0 ≫ SimplexCategory.δ 2 := by
      decide
    have e₂ : SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 = SimplexCategory.δ 0 ≫ SimplexCategory.δ 0 := by
      decide
    have v₀ : N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op c.simplex = x := by
      rw [e₀, op_comp, Functor.map_comp_apply]
      exact (congrArg (N.δ 1) c.d₂).trans (objEdge N x y f).src_eq
    have v₁ : N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op c.simplex = y := by
      rw [e₁, op_comp, Functor.map_comp_apply]
      exact (congrArg (N.δ 0) c.d₂).trans (objEdge N x y f).tgt_eq
    have v₂ : N.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op c.simplex = z := by
      rw [e₂, op_comp, Functor.map_comp_apply]
      exact (congrArg (N.δ 0) c.d₀).trans (objEdge N y z g).tgt_eq
    obtain ⟨t, ht⟩ := exists_compTriangle_eq N x y z c.simplex v₀ v₁ v₂
    refine ⟨t, ?_, ?_, ?_⟩
    · refine (π₀_mk_eq_iff N x y _ _).2 (SSet.Edge.ext ?_)
      exact (objEdge_compFirst N x y z t).trans ((congrArg (N.δ 2) ht).trans c.d₂)
    · refine (π₀_mk_eq_iff N y z _ _).2 (SSet.Edge.ext ?_)
      exact (objEdge_compSecond N x y z t).trans ((congrArg (N.δ 0) ht).trans c.d₀)
    · refine (π₀_mk_eq_iff N x z _ _).2 (SSet.Edge.ext ?_)
      exact (objEdge_compComposite N x y z t).trans ((congrArg (N.δ 1) ht).trans c.d₁)

end Comp

section Levelwise

variable {N} {M : SSet.{u}}

/-- The map induced by a map of simplicial sets on the level `(0)` of the spaces of arrows is a
weak homotopy equivalence exactly when the map is bijective on the edges between the two
vertices: the level `(0)` of the space of arrows is the discrete space of these edges. -/
theorem isWeakEquivalence_homSpaceMap_app_iff (φ : N ⟶ M) (x y : N _⦋0⦌) :
    IsWeakEquivalence ((homSpaceMap (chaoticNerve.map φ) (vertex N x) (vertex N y)).app
        (op (zeroIndex 1))) ↔
      Function.Bijective (fun e : N.Edge x y => e.map φ) := by
  have h := congrArg (fun t => t.app (op (zeroIndex 1))) (homComparison_comp_homSpaceMap φ x y)
  have h' : homComparisonApp N x y (op (zeroIndex 1)) ≫
      (homSpaceMap (chaoticNerve.map φ) (vertex N x) (vertex N y)).app (op (zeroIndex 1)) =
      discrete.map ((nerveMap (Codiscrete.functorOfFun fun e : N.Edge x y => e.map φ)).app
        (op ⦋0⦌)) ≫ homComparisonApp M (φ.app _ x) (φ.app _ y) (op (zeroIndex 1)) := h
  have hb : Function.Bijective ((nerveMap (Codiscrete.functorOfFun
      fun e : N.Edge x y => e.map φ)).app (op ⦋0⦌)) ↔
      Function.Bijective (fun e : N.Edge x y => e.map φ) :=
    (Equiv.comp_bijective _ (nerveEquiv.trans codiscreteEquiv)).symm.trans
      (Equiv.bijective_comp (nerveEquiv.trans codiscreteEquiv)
        (fun e : N.Edge x y => e.map φ))
  rw [← hb, ← isIso_iff_bijective, ← isWeakEquivalence_discrete_map_iff_isIso]
  have iN : IsWeakEquivalence (homComparisonApp N x y (op (zeroIndex 1))) :=
    isWeakEquivalence_of_isIso _
  have iM : IsWeakEquivalence (homComparisonApp M (φ.app _ x) (φ.app _ y) (op (zeroIndex 1))) :=
    isWeakEquivalence_of_isIso _
  constructor
  · intro hw
    have h₁ := iN.comp hw
    rw [h'] at h₁
    exact IsWeakEquivalence.of_comp_right iM h₁
  · intro hw
    have h₁ := hw.comp iM
    rw [← h'] at h₁
    exact IsWeakEquivalence.of_comp_left iN h₁

end Levelwise

/-- In the 2-uple simplicial space of tuples of simplices of the nerve of a category, two objects
admit arrows in both directions whose two composites lie in the path components of the identity
arrows exactly when they are isomorphic in the category: up to path components of the spaces
of arrows, composition is the composition of the category. -/
theorem exists_π₀_inverse_iff {C : Type u} [Category.{v} C] (a c : C) :
    (∃ (u : SSet.π₀ (((chaoticNerve.obj (nerve C)).homSpace (vertex _ (nerveEquiv.symm a))
          (vertex _ (nerveEquiv.symm c))).obj (op (zeroIndex 1))))
        (v : SSet.π₀ (((chaoticNerve.obj (nerve C)).homSpace (vertex _ (nerveEquiv.symm c))
          (vertex _ (nerveEquiv.symm a))).obj (op (zeroIndex 1)))),
        (∃ t : ((chaoticNerve.obj (nerve C)).compSpace (vertex _ (nerveEquiv.symm a))
            (vertex _ (nerveEquiv.symm c)) (vertex _ (nerveEquiv.symm a))).Obj,
          SSet.π₀.mk (objMap ((chaoticNerve.obj (nerve C)).compFirst _ _ _) t) = u ∧
          SSet.π₀.mk (objMap ((chaoticNerve.obj (nerve C)).compSecond _ _ _) t) = v ∧
          SSet.π₀.mk (objMap ((chaoticNerve.obj (nerve C)).compComposite _ _ _) t) =
            SSet.π₀.mk ((chaoticNerve.obj (nerve C)).idHom (vertex _ (nerveEquiv.symm a)))) ∧
        ∃ t : ((chaoticNerve.obj (nerve C)).compSpace (vertex _ (nerveEquiv.symm c))
            (vertex _ (nerveEquiv.symm a)) (vertex _ (nerveEquiv.symm c))).Obj,
          SSet.π₀.mk (objMap ((chaoticNerve.obj (nerve C)).compFirst _ _ _) t) = v ∧
          SSet.π₀.mk (objMap ((chaoticNerve.obj (nerve C)).compSecond _ _ _) t) = u ∧
          SSet.π₀.mk (objMap ((chaoticNerve.obj (nerve C)).compComposite _ _ _) t) =
            SSet.π₀.mk ((chaoticNerve.obj (nerve C)).idHom (vertex _ (nerveEquiv.symm c)))) ↔
      Nonempty (a ≅ c) := by
  constructor
  · rintro ⟨u, v, ⟨t, h₁, h₂, h₃⟩, ⟨t', h₁', h₂', h₃'⟩⟩
    obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective u
    obtain ⟨g, rfl⟩ := SSet.π₀.mk_surjective v
    have k₁ := (exists_comp_iff (nerve C) _ _ _ f g _).1 ⟨t, h₁, h₂, h₃⟩
    have k₂ := (exists_comp_iff (nerve C) _ _ _ g f _).1 ⟨t', h₁', h₂', h₃'⟩
    obtain ⟨F, hF⟩ := nerve.edgeMk_surjective (objEdge (nerve C) _ _ f)
    obtain ⟨G, hG⟩ := nerve.edgeMk_surjective (objEdge (nerve C) _ _ g)
    rw [objEdge_idHom (nerve C) (nerveEquiv.symm a), ← nerve.edgeMk_id, ← hF, ← hG,
      nerve.nonempty_compStruct_iff] at k₁
    rw [objEdge_idHom (nerve C) (nerveEquiv.symm c), ← nerve.edgeMk_id, ← hF, ← hG,
      nerve.nonempty_compStruct_iff] at k₂
    exact ⟨⟨F, G, k₁, k₂⟩⟩
  · rintro ⟨e⟩
    obtain ⟨f, hf⟩ := exists_objEdge_eq (nerve C) _ _ (nerve.edgeMk e.hom)
    obtain ⟨g, hg⟩ := exists_objEdge_eq (nerve C) _ _ (nerve.edgeMk e.inv)
    refine ⟨SSet.π₀.mk f, SSet.π₀.mk g, (exists_comp_iff (nerve C) _ _ _ f g _).2 ?_,
      (exists_comp_iff (nerve C) _ _ _ g f _).2 ?_⟩
    · rw [objEdge_idHom (nerve C) (nerveEquiv.symm a), ← nerve.edgeMk_id, hf, hg,
        nerve.nonempty_compStruct_iff]
      exact e.hom_inv_id
    · rw [objEdge_idHom (nerve C) (nerveEquiv.symm c), ← nerve.edgeMk_id, hf, hg,
        nerve.nonempty_compStruct_iff]
      exact e.inv_hom_id

end chaoticNerve


/-- A function induces an equivalence between codiscrete categories exactly when its source is
not empty or its target is empty. -/
theorem isEquivalence_functorOfFun_iff {S T : Type u} (f : S → T) :
    (Codiscrete.functorOfFun f).IsEquivalence ↔ (Nonempty T → Nonempty S) := by
  constructor
  · rintro h ⟨t⟩
    exact ⟨((Codiscrete.functorOfFun f).objPreimage (Codiscrete.mk t)).as⟩
  · intro h
    exact
      { faithful := ⟨fun _ => rfl⟩
        full := ⟨fun _ => ⟨⟨⟩, rfl⟩⟩
        essSurj := ⟨fun t => ⟨Codiscrete.mk (h ⟨t.as⟩).some, ⟨⟨⟨⟩, ⟨⟩, rfl, rfl⟩⟩⟩⟩ }

/-- The nerve of a category has a triangle with three given vertices exactly when there are a
morphism from the first to the second and a morphism from the second to the third. -/
theorem nerve_exists_triangle_iff {C : Type u} [Category.{v} C] (a b c : C) :
    (∃ σ : (nerve C) _⦋2⦌,
        (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op σ = nerveEquiv.symm a ∧
        (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op σ = nerveEquiv.symm b ∧
        (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op σ = nerveEquiv.symm c) ↔
      Nonempty (a ⟶ b) ∧ Nonempty (b ⟶ c) := by
  constructor
  · rintro ⟨σ, h₀, h₁, h₂⟩
    obtain rfl : σ.obj 0 = a := (congrArg nerveEquiv h₀).trans (Equiv.apply_symm_apply _ _)
    obtain rfl : σ.obj 1 = b := (congrArg nerveEquiv h₁).trans (Equiv.apply_symm_apply _ _)
    obtain rfl : σ.obj 2 = c := (congrArg nerveEquiv h₂).trans (Equiv.apply_symm_apply _ _)
    exact ⟨⟨ComposableArrows.map' (n := 2) σ 0 1⟩, ⟨ComposableArrows.map' (n := 2) σ 1 2⟩⟩
  · rintro ⟨⟨f⟩, ⟨g⟩⟩
    exact ⟨ComposableArrows.mk₂ f g, (Equiv.eq_symm_apply _).2 rfl, (Equiv.eq_symm_apply _).2 rfl,
      (Equiv.eq_symm_apply _).2 rfl⟩

end HigherCat
