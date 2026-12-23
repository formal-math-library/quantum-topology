import Canon.InfinityCat.CommutativeModules
import Canon.Lemmas.ChainFactorization.JoinFamiliesMaps
import Canon.Lemmas.InfinityCat.ConstantSections
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Finite families in a join-semilattice: modules over commutative algebras

For a partial order `L` with finite joins, with the join as tensor product, a commutative algebra
is an element `x` and a family of modules over it is a finite family of elements above `x`.
A category of such pairs has a nerve with a map to `Mod(C)^⊗` for `C` the families in `L`: the
value of a family `y` over `x` at a semi-inert map `f` has as member at `j` the join of `x` and
the `y c` with `f c = j`.

## Main definitions

* `InfinityCat.ModFam L`: the category of families over elements.
* `InfinityCat.ModFam.toModules`: the map from its nerve to `Mod(C)^⊗`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open ChainFactorization.JoinFam

namespace InfinityCat

/-- An element `base` of `L` with a finite family of elements above it. -/
structure ModFam (L : Type u) [Preorder L] : Type u where
  /-- The element that acts. -/
  base : L
  /-- The family of elements above `base`. -/
  fam : JoinFam L
  base_le : ∀ a, base ≤ fam.mem a

namespace ModFam

variable {L : Type u}

section Preorder

variable [Preorder L]

/-- A morphism increases the element and is a morphism of families. -/
instance category : Category.{0} (ModFam L) where
  Hom M N := {_g : M.fam ⟶ N.fam // M.base ≤ N.base}
  id _ := ⟨𝟙 _, le_rfl⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.trans g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (L) in
/-- The family of a pair. -/
def family : ModFam L ⥤ JoinFam L where
  obj M := M.fam
  map {_ _} g := g.1

variable (L) in
/-- The pointed finite set of the indices of a pair. -/
def index : ModFam L ⥤ FinPtd.{u} := family L ⋙ JoinFam.index L

instance faithful_index : (index L).Faithful where
  map_injective h := Subtype.ext (Subtype.ext h)

/-- Along a simplex of families the members increase along the pointed maps under it. -/
theorem memOr_le_of_index {m : ℕ} (s : ComposableArrows (JoinFam L) m)
    (z : ComposableArrows FinPtd.{u} m) (h : s ⋙ JoinFam.index L = z) (d : L) {i j : Fin (m + 1)}
    (f : i ⟶ j) (c : Fin (z.obj i).card) (c' : Fin (z.obj j).card) (hc : z.map f c = some c') :
    memOr (s.obj i) d c ≤ memOr (s.obj j) d c' := by
  subst h
  have e1 : memOr (s.obj i) d c = (s.obj i).mem c := dif_pos c.2
  have e2 : memOr (s.obj j) d c' = (s.obj j).mem c' := dif_pos c'.2
  exact le_of_eq_of_le e1 (le_of_le_of_eq ((s.map f).2 c c' hc) e2.symm)

/-- The element of the first vertex. -/
def vertexBase (w : (nerve (ModFam L)) _⦋0⦌) : L :=
  (w : ComposableArrows (ModFam L) 0).left.base

variable (L) in
/-- The constant families at the elements of the pairs. -/
def algebraFamilies : NFin.{u} ⊗ nerve (ModFam L) ⟶ nerve (JoinFam L) :=
  liftMap (fst _ _) (fun w _ => vertexBase w.2) fun p _ _ f _ _ _ =>
    ((p.2 : ComposableArrows (ModFam L) _).map f).2

end Preorder

variable [SemilatticeSup L] [OrderBot L]

omit [OrderBot L] in
/-- The constant families lie over the identity of pointed finite sets. -/
theorem curry_algebraFamilies_comp :
    MonoidalClosed.curry (algebraFamilies L) ≫ (ihom NFin.{u}).map (JoinFam.proj L) =
      SSet.const (homVertexEquiv NFin.{u} NFin.{u} (𝟙 _)) := by
  rw [← MonoidalClosed.curry_natural_right]
  have h : algebraFamilies L ≫ JoinFam.proj L =
      fst NFin.{u} (nerve (ModFam L)) ≫ 𝟙 NFin.{u} := (Category.comp_id _).symm
  rw [h, ← uncurry_const (𝟙 NFin.{u}), MonoidalClosed.curry_uncurry]

omit [OrderBot L] in
/-- The constant families of an element form its section. -/
theorem homVertexEquiv_symm_algebraFamilies (w : (nerve (ModFam L)) _⦋0⦌) :
    (homVertexEquiv _ _).symm ((MonoidalClosed.curry (algebraFamilies L)).app _ w) =
      nerveMap (JoinFam.constSection (vertexBase w)) := by
  refine hom_ext ?_ fun k => ?_
  · refine Eq.trans ?_ (JoinFam.nerveMap_constSection_comp_proj (vertexBase w)).symm
    refine Eq.trans ?_ ((homVertexEquiv NFin.{u} NFin.{u}).symm_apply_apply (𝟙 _))
    refine Eq.trans ?_ (congrArg (homVertexEquiv NFin.{u} NFin.{u}).symm
      ((congrArg (fun φ => φ.app _ w) curry_algebraFamilies_comp).trans (const_app_vertex _ _)))
    rfl
  · rw [ChainFactorization.symm_app_apply, MonoidalClosed.uncurry_curry]
    exact ComposableArrows.ext₀ (vertexFam_liftMap _ _ _ _)

variable (L) in
/-- The commutative algebra of the element of a pair. -/
noncomputable def toAlgebras :
    nerve (ModFam L) ⟶ (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) :=
  Subcomplex.lift (MonoidalClosed.curry (algebraFamilies L)) <| le_inf
    (range_le_fibre _ _ _ curry_algebraFamilies_comp)
    (range_le_fullSubcomplex _ fun w => by
      rw [Set.mem_ofPred_eq, homVertexEquiv_symm_algebraFamilies]
      refine ⟨JoinFam.nerveMap_constSection_comp_proj _, fun e he => ⟨he.1, ?_⟩⟩
      obtain ⟨m, k, α, rfl⟩ := ComposableArrows.mk₁_surjective e
      exact (congrArg (IsCoCartesianEdge (JoinFam.proj L))
        (nerveMap_app_mk₁ (JoinFam.constSection _) α)).mpr
          (JoinFam.isCoCartesianEdge_constSection_of_isInert _ α he.1))

/-- The member at `j` of the value of a pair at a pointed map `f`: the join of the element and
the members sent to `j`. -/
def value (M : ModFam L) (f : Arrow FinPtd.{u}) (j : ℕ) : L :=
  M.base ⊔ (Finset.univ.filter fun c : Fin f.left.card =>
    (f.hom c).map Fin.val = some j).sup fun c => memOr M.fam ⊥ c

/-- A member sent to `j` is below the value at `j`. -/
theorem memOr_le_value (M : ModFam L) (f : Arrow FinPtd.{u}) (c : Fin f.left.card)
    (j : Fin f.right.card) (h : f.hom c = some j) : memOr M.fam ⊥ c ≤ value M f j :=
  le_sup_of_le_right (Finset.le_sup (f := fun c : Fin f.left.card => memOr M.fam ⊥ (c : ℕ))
    (Finset.mem_filter.2 ⟨Finset.mem_univ c, (congrArg (Option.map Fin.val) h).trans rfl⟩))

/-- The value at `j` is below any upper bound of the element and the members sent to `j`. -/
theorem value_le (M : ModFam L) (f : Arrow FinPtd.{u}) (j : Fin f.right.card) {l : L}
    (hb : M.base ≤ l) (h : ∀ c, f.hom c = some j → memOr M.fam ⊥ c ≤ l) : value M f j ≤ l := by
  refine sup_le hb (Finset.sup_le fun c hc => h c ?_)
  obtain ⟨a, ha, ha'⟩ := Option.map_eq_some_iff.1 (Finset.mem_filter.1 hc).2
  exact ha.trans (congrArg some (Fin.ext ha'))

/-- The value at a vertex of the pairs of a simplex of pairs and semi-inert maps. -/
def valueAtVertex (w : (matchedPairs (nerveMap (index L)) semiInertArrows.source : SSet.{u}) _⦋0⦌) :
    ℕ → L :=
  value (w.1.1 : ComposableArrows (ModFam L) 0).left
    (w.1.2 : ComposableArrows FinPtd.SemiInertArrow.{u} 0).left.obj

variable (L) in
/-- The values of all pairs at all semi-inert maps out of their sets of indices. -/
def evalMap : (matchedPairs (nerveMap (index L)) semiInertArrows.source : SSet.{u}) ⟶
    nerve (JoinFam L) :=
  liftMap ((matchedPairs _ _).ι ≫ snd _ _ ≫ semiInertArrows.target) valueAtVertex
    fun {Δ} p i j φ a b hab => by
      let s : ComposableArrows (ModFam L) Δ.unop.len := p.1.1
      let K : ComposableArrows FinPtd.SemiInertArrow.{u} Δ.unop.len := p.1.2
      have hp : (s ⋙ family L) ⋙ JoinFam.index L =
          K ⋙ ObjectProperty.ι _ ⋙ Arrow.leftFunc := p.2
      change value (s.obj i) (K.obj i).obj a ≤ value (s.obj j) (K.obj j).obj b
      refine value_le _ _ _ (le_trans (s.map φ).2 le_sup_left) fun c hc => ?_
      have hw : (K.map φ).hom.left ≫ (K.obj j).obj.hom = (K.obj i).obj.hom ≫ (K.map φ).hom.right :=
        Arrow.w _
      have h1 : ((K.map φ).hom.left c).bind (K.obj j).obj.hom =
          ((K.obj i).obj.hom c).bind (K.map φ).hom.right := congrFun hw c
      obtain ⟨c', hc', hc''⟩ := Option.bind_eq_some_iff.1
        ((h1.trans (congrArg (fun o => Option.bind o (K.map φ).hom.right) hc)).trans hab)
      exact (memOr_le_of_index _ _ hp ⊥ φ c c' hc').trans (memOr_le_value _ _ c' b hc'')

/-- The value at a vertex. -/
theorem vertexFam_evalMap
    (w : (matchedPairs (nerveMap (index L)) semiInertArrows.source : SSet.{u}) _⦋0⦌) :
    vertexFam ((evalMap L).app _ w) =
      ⟨(w.1.2 : ComposableArrows FinPtd.SemiInertArrow.{u} 0).left.obj.right.card,
        fun j => valueAtVertex w j⟩ :=
  vertexFam_liftMap _ _ _ w

omit [OrderBot L] in
/-- Two simplices of families over the same pointed sets with the same members are equal. -/
theorem eq_of_comp_index {m : ℕ} {x y : ComposableArrows (JoinFam L) m}
    (h : x ⋙ JoinFam.index L = y ⋙ JoinFam.index L) (ho : ∀ i, x.obj i = y.obj i) : x = y := by
  refine CategoryTheory.Functor.ext ho fun i j f => (JoinFam.index L).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

omit [SemilatticeSup L] [OrderBot L] in
/-- The pointed map under a degenerate edge is the identity. -/
theorem map_eq_some_of_eq_σ (z : ComposableArrows FinPtd.{u} 1) (v : NFin.{u} _⦋0⦌)
    (h : z = NFin.{u}.σ 0 v) (φ : (0 : Fin 2) ⟶ 1) :
    ∃ e : (z.obj 0).card = (z.obj 1).card, ∀ c, z.map φ c = some (Fin.cast e c) := by
  subst h
  exact ⟨rfl, congrFun ((v : ComposableArrows FinPtd.{u} 0).map_id 0)⟩

/-- At null maps the values are the constant families at the elements. -/
theorem evalMap_null {Δ : SimplexCategoryᵒᵖ}
    (p : (matchedPairs (nerveMap (index L)) semiInertArrows.source : SSet.{u}).obj Δ)
    (hp : p.1.2 ∈ semiInertArrows.null.obj Δ) :
    (evalMap L).app Δ p =
      (algebraFamilies L).app Δ (semiInertArrows.target.app Δ p.1.2, p.1.1) := by
  refine eq_of_comp_index rfl fun i => congrArg (JoinFam.mk _) (funext fun a =>
    le_antisymm (value_le _ _ a le_rfl fun c hc => ?_) le_sup_left)
  exact nomatch (hp i c).symm.trans hc

/-- At a fixed pair inert maps go to coCartesian edges. -/
theorem isCoCartesianEdge_evalMap (v₀ : (nerve (ModFam L)) _⦋0⦌)
    (p : (matchedPairs (nerveMap (index L)) semiInertArrows.source : SSet.{u}) _⦋1⦌)
    (hv : p.1.1 = (nerve (ModFam L)).σ 0 v₀)
    (hp : NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2)) :
    IsCoCartesianEdge (JoinFam.proj L) ((evalMap L).app _ p) := by
  let w : ModFam L := (v₀ : ComposableArrows (ModFam L) 0).left
  let K : ComposableArrows FinPtd.SemiInertArrow.{u} 1 := p.1.2
  have hw : ∀ i, (p.1.1 : ComposableArrows (ModFam L) 1).obj i = w := fun i => by
    rw [hv]
    fin_cases i <;> rfl
  have hK : K ⋙ ObjectProperty.ι _ ⋙ Arrow.leftFunc =
      NFin.{u}.σ 0 ((nerveMap (index L)).app _ v₀) :=
    (p.2.symm.trans (congrArg ((nerveMap (index L)).app _) hv)).trans
      (NatTrans.naturality_apply (nerveMap (index L)) (SimplexCategory.σ 0).op v₀)
  let φ : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  obtain ⟨e, hid⟩ := map_eq_some_of_eq_σ _ _ hK φ
  let y : ComposableArrows (JoinFam L) 1 := (evalMap L).app _ p
  have hmem : ∀ i a, (y.obj i).mem a = value w (K.obj i).obj a := fun i a =>
    congrArg (fun M : ModFam L => value M (K.obj i).obj a) (hw i)
  change IsCoCartesianEdge (JoinFam.proj L) y
  rw [show y = ComposableArrows.mk₁ (y.map φ) from ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm]
  refine JoinFam.isCoCartesianEdge_of_le_sup _ fun b => ?_
  obtain ⟨a, ha, huniq⟩ := hp b
  refine le_trans ?_ (JoinFam.le_push (y.map φ).1 (y.obj 0).mem ha)
  refine le_of_eq_of_le (hmem 1 b) (le_of_le_of_eq ?_ (hmem 0 a).symm)
  refine value_le _ _ b le_sup_left fun c hc => ?_
  have h1 : ((K.map φ).hom.left (Fin.cast e.symm c)).bind (K.obj 1).obj.hom =
      ((K.obj 0).obj.hom (Fin.cast e.symm c)).bind (K.map φ).hom.right := by
    have hsq : (K.map φ).hom.left ≫ (K.obj 1).obj.hom = (K.obj 0).obj.hom ≫ (K.map φ).hom.right :=
      Arrow.w _
    exact congrFun hsq _
  have h2 : ((K.map φ).hom.left (Fin.cast e.symm c)).bind (K.obj 1).obj.hom = some b :=
    (congrArg (fun o => Option.bind o (K.obj 1).obj.hom) (hid (Fin.cast e.symm c))).trans hc
  obtain ⟨a', ha', ha''⟩ := Option.bind_eq_some_iff.1 (h1.symm.trans h2)
  obtain rfl := huniq a' ha''
  exact memOr_le_value w (K.obj 0).obj (Fin.cast e.symm c) a' ha'

/-- The algebra of a pair at a pointed set is the constant family at its element. -/
theorem algebraEval_toAlgebras (Δ : SimplexCategoryᵒᵖ) (k : NFin.{u}.obj Δ)
    (t : (nerve (ModFam L)).obj Δ) :
    (algebraEval (JoinFam.proj L)).app Δ ((toAlgebras L).app Δ t, k) =
      (algebraFamilies L).app Δ (k, t) := by
  rw [← MonoidalClosed.uncurry_curry (algebraFamilies L)]
  rfl

/-- The simplex of `Mod(C)^⊗` of a simplex of pairs, given as a map. -/
noncomputable def moduleSimplexOfMap {n : SimplexCategory}
    (φ : stdSimplex.{u}.obj n ⟶ nerve (ModFam L)) :
    CommutativeModuleSimplex (JoinFam.proj L) n where
  chain := φ ≫ nerveMap (index L)
  algebra := φ ≫ toAlgebras L
  map := matchedPairs.map φ (nerveMap (index L)) semiInertArrows.source ≫ evalMap L
  map_proj := rfl
  map_null Δ p hp :=
    (evalMap_null ((matchedPairs.map φ (nerveMap (index L)) semiInertArrows.source).app Δ p)
      hp).trans (algebraEval_toAlgebras Δ _ (φ.app Δ p.1.1)).symm
  map_inert v p hv hp :=
    isCoCartesianEdge_evalMap (φ.app _ v)
      ((matchedPairs.map φ (nerveMap (index L)) semiInertArrows.source).app _ p)
      ((congrArg (φ.app _) hv).trans (NatTrans.naturality_apply φ (SimplexCategory.σ 0).op v)) hp

/-- The simplex of `Mod(C)^⊗` of a simplex of pairs. -/
noncomputable def moduleSimplex {n : SimplexCategory} (s : (nerve (ModFam L)).obj (op n)) :
    CommutativeModuleSimplex (JoinFam.proj L) n :=
  moduleSimplexOfMap (yonedaEquiv.symm s)

/-- A face of the simplex of a map is the simplex of the face. -/
theorem restrict_moduleSimplexOfMap {m n : SimplexCategory} (α : m ⟶ n)
    (φ : stdSimplex.{u}.obj n ⟶ nerve (ModFam L)) :
    (moduleSimplexOfMap φ).restrict α = moduleSimplexOfMap (stdSimplex.map α ≫ φ) := by
  refine CommutativeModuleSimplex.ext (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
    fun Δ p p' h => ?_
  exact congrArg ((evalMap L).app Δ) (Subtype.ext
    (congrArg (fun z : (stdSimplex.obj m).obj Δ × semiInertArrows.obj Δ =>
      (φ.app Δ ((stdSimplex.map α).app Δ z.1), z.2)) h))

variable (L) in
/-- The map from the nerve of pairs to `Mod(C)^⊗`. -/
noncomputable def toModules : nerve (ModFam L) ⟶ commutativeModules (JoinFam.proj L) where
  app _ := TypeCat.ofHom fun s => moduleSimplex s
  naturality m n α := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    refine Eq.trans ?_ (restrict_moduleSimplexOfMap α.unop (yonedaEquiv.symm s)).symm
    refine congrArg moduleSimplexOfMap (yonedaEquiv.injective ?_)
    rw [Equiv.apply_symm_apply, ← yonedaEquiv_naturality, Equiv.apply_symm_apply]
    rfl

end ModFam

end InfinityCat
