import Canon.HigherCat.AlgUple
import Canon.Lemmas.HigherCat.AlgUpleIso
import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.HigherCat.AlgUpleTruthValues
import Canon.Lemmas.HigherCat.DeltaPowerElements
import Canon.Lemmas.InfinityCat.ElementsTensor
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.TruthValuesComposite

/-!
# Composite algebras of a category of elements

Let `F` be a functor from the opposite of `Δⁿ` to sets.  The nerve of its category of elements
lies over the nerve of the opposite of `Δⁿ`, and over an identity it has no morphisms between
different elements.  An element `x` of `F(I)` gives a section over `Δⁿ_{/I}`, the family of the
restrictions of `x`.  When the nerve is an infinity-category with `n` compatible tensor
products and good relative tensor products, every such section is a composite algebra, and
every composite algebra of shape `I` is the section of exactly one element.  Hence the uple
simplicial space of composite algebras has the discrete levels `(I, [j]) ↦ F(I)`.

## Main definitions and results

* `InfinityCat.elementsAlg F I x`: the algebra of an element `x` of `F(I)`.
* `InfinityCat.isComposite_elementsAlg`: it is a composite algebra.
* `HigherCat.elementsLevels F`: the levels `(I, [j]) ↦ F(I)`.
* `HigherCat.elementsEmbedding F`: their embedding into the spaces of all maps to the nerve.
* `HigherCat.isAlgUple_elementsLevels`: the levels, with discrete spaces, are the uple
  simplicial space of composite algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

section General

variable {J D : Type u} [Category.{0} J] [Category.{0} D]

/-- The map of the identity transformation of a constant functor is constant. -/
theorem nerveHomotopy_id_const (X : D) :
    nerveHomotopy (𝟙 ((Functor.const J).obj X)) = SSet.const (nerveEquiv.symm X) :=
  nerveHomotopy_comp_nerveMap_eq_const (𝟙 ((Functor.const J).obj X)) (𝟭 D) X (by
    refine CategoryTheory.Functor.hext ?_ ?_
    · rintro ⟨i, j⟩
      fin_cases i <;> rfl
    · rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨f, g⟩
      fin_cases i <;> fin_cases i'
      · exact heq_of_eq (Category.comp_id _)
      · exact heq_of_eq (Category.comp_id _)
      · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
      · exact heq_of_eq (Category.comp_id _))

end General

variable {n : ℕ} (F : (DeltaN.{u} n)ᵒᵖ ⥤ Type u)

/-- The projection from the nerve of the category of elements of a functor on the opposite of
`Δⁿ` to the nerve of the opposite of `Δⁿ`. -/
def elementsDeltaProj : nerve F.Elements ⟶ NDelta.{u} n :=
  nerveMap (CategoryOfElements.π F)

/-- The functor from the opposite of `Δⁿ_{/I}` to the category of elements of `F` given by an
element `x` of `F(I)`: a morphism from `J` to `I` goes to the restriction of `x` along it, an
element of `F(J)`. -/
def elementsAlgFunctor (I : Fin n → SimplexCategory) (x : F.obj (op (DeltaN.of I))) :
    (Over (DeltaN.of.{u} I))ᵒᵖ ⥤ F.Elements where
  obj a := ⟨op a.unop.left, F.map a.unop.hom.op x⟩
  map {a b} f := ⟨f.unop.left.op, by
    change F.map f.unop.left.op (F.map a.unop.hom.op x) = F.map b.unop.hom.op x
    rw [← Functor.map_comp_apply, ← op_comp, Over.w]⟩

variable (I : Fin n → SimplexCategory) (x : F.obj (op (DeltaN.of I)))

/-- The algebra of an element `x` of `F(I)`: the map from the nerve of the opposite of
`Δⁿ_{/I}` to the nerve of the category of elements of `F` that sends a morphism to `I` to the
restriction of `x` along it. -/
def elementsAlg : NDelta.over.{u} I ⟶ nerve F.Elements := nerveMap (elementsAlgFunctor F I x)

/-- The algebra of an element lies over the projection from the nerve of the opposite of
`Δⁿ_{/I}`. -/
theorem elementsAlg_comp :
    elementsAlg F I x ≫ elementsDeltaProj F = NDelta.overProj I := rfl

/-- The value of the algebra of `x` at a morphism to `I` is the restriction of `x` along
it. -/
theorem elementsAlg_app_mk₀ (a : (Over (DeltaN.of.{u} I))ᵒᵖ) :
    (elementsAlg F I x).app (op ⦋0⦌) (ComposableArrows.mk₀ a) =
      ComposableArrows.mk₀ (F.elementsMk (op a.unop.left) (F.map a.unop.hom.op x)) :=
  nerveMap_app_mk₀ (elementsAlgFunctor F I x) a

/-- Restricting the algebra of an element `x` of `F(I')` along a morphism `g` from `I` to `I'`
gives the algebra of the restriction of `x` along `g`. -/
theorem nerveMap_over_map_comp_elementsAlg {I I' : Fin n → SimplexCategory}
    (g : DeltaN.of.{u} I ⟶ DeltaN.of I') (x : F.obj (op (DeltaN.of I'))) :
    nerveMap (Over.map g).op ≫ elementsAlg F I' x = elementsAlg F I (F.map g.op x) := by
  refine elements_hom_ext F rfl fun v => ?_
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective v
  refine (congrArg ((elementsAlg F I' x).app (op ⦋0⦌))
    (nerveMap_app_mk₀ (Over.map g).op a)).trans ?_
  refine (elementsAlg_app_mk₀ F I' x _).trans (Eq.trans ?_ (elementsAlg_app_mk₀ F I _ a).symm)
  refine congrArg (fun y => ComposableArrows.mk₀ (F.elementsMk (op a.unop.left) y)) ?_
  exact Functor.map_comp_apply F g.op a.unop.hom.op x

/-- The algebra of an element determines the element. -/
theorem elementsAlg_injective : Function.Injective (elementsAlg F I) := by
  intro x y h
  have h1 := congrArg (fun φ : NDelta.over.{u} I ⟶ nerve F.Elements =>
    φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (op (Over.mk (𝟙 (DeltaN.of.{u} I)))))) h
  simp only [elementsAlg_app_mk₀] at h1
  have h2 : F.elementsMk (op (DeltaN.of I)) (F.map (𝟙 _) x) =
      F.elementsMk (op (DeltaN.of I)) (F.map (𝟙 _) y) :=
    congrArg (fun s : ComposableArrows F.Elements 0 => s.obj 0) h1
  have h3 := eq_of_heq (Sigma.mk.inj h2).2
  simpa using h3

/-- A natural transformation from `F` to `F'` carries the algebra of an element to the algebra
of its image. -/
theorem elementsAlg_comp_mapElements {F' : (DeltaN.{u} n)ᵒᵖ ⥤ Type u} (α : F ⟶ F') :
    elementsAlg F I x ≫ nerveMap (NatTrans.mapElements α) =
      elementsAlg F' I (α.app _ x) := by
  refine elements_hom_ext F' rfl fun v => ?_
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective v
  refine (congrArg ((nerveMap (NatTrans.mapElements α)).app (op ⦋0⦌))
    (elementsAlg_app_mk₀ F I x a)).trans ?_
  refine (nerveMap_app_mk₀ (NatTrans.mapElements α) _).trans
    (Eq.trans ?_ (elementsAlg_app_mk₀ F' I _ a).symm)
  refine congrArg (fun y => ComposableArrows.mk₀ (F'.elementsMk (op a.unop.left) y)) ?_
  exact NatTrans.naturality_apply α a.unop.hom.op x

/-- The algebra of an element is an algebra: a section over `Δⁿ_{/I}`, and all edges of the
nerve of a category of elements are coCartesian. -/
theorem isDeltaAlg_elementsAlg :
    IsDeltaAlg (NDelta.overProj I) (elementsDeltaProj F) (elementsAlg F I x) :=
  ⟨elementsAlg_comp F I x, fun _ _ _ => isCoCartesianEdge_nerveMap_π F _⟩

/-- Let the nerve of the category of elements of `F` be an infinity-category with `n`
compatible tensor products whose underlying monoidal infinity-categories have good relative
tensor products.  Then the algebra of every element of `F(I)` is a composite algebra of shape
`I`: the fibres have no morphisms other than identities, so that every cocone in the
underlying infinity-category is a colimit cocone. -/
theorem isComposite_elementsAlg (hF : IsDeltaMonoidal n (elementsDeltaProj F))
    (hg : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (elementsDeltaProj F) k r → HasGoodRelativeTensorProducts r) :
    DeltaAlg.IsComposite (elementsDeltaProj F) I (elementsAlg F I x) := by
  refine ⟨hF, hg, isDeltaAlg_elementsAlg F I x, fun ξ => ?_⟩
  let c : Cocone ((DeltaN.ActCell.toOver ξ).op ⋙ elementsAlgFunctor F I x) :=
    (elementsAlgFunctor F I x).mapCocone (DeltaN.ActCell.cocone ξ)
  let x' : (deltaUnderlying n (elementsDeltaProj F) : SSet.{u}) _⦋0⦌ :=
    (fibreElementsEquiv F (op (DeltaN.corolla.{u} n)) (op ⦋0⦌)).symm (F.map ξ.op x)
  have hx' : (deltaUnderlying n (elementsDeltaProj F)).ι.app _ x' = nerveEquiv.symm c.pt :=
    fibreElementsEquiv_symm_zero_val F (op (DeltaN.corolla.{u} n)) (F.map ξ.op x)
  refine ⟨nervePrism c.ι (𝟙 _), SSet.const x', x', ?_, ?_, ?_, ?_⟩
  · rw [δ_one_nervePrism, Category.comp_id]
    exact (nerveCocone_comp_nerveMap (DeltaN.ActCell.cocone ξ) (elementsAlgFunctor F I x)).symm
  · rw [δ_two_nervePrism]
    intro k
    obtain ⟨a, rfl⟩ : ∃ a, k = nerveEquiv.symm a :=
      ⟨nerveEquiv k, (nerveEquiv.symm_apply_apply k).symm⟩
    rw [component_nerveHomotopy c.ι a]
    exact ⟨isCoCartesianEdge_nerveMap_π F _, a.unop.2.1⟩
  · rw [δ_zero_nervePrism, nerveHomotopy_id_const, const_comp, hx']
  · exact isColimitCocone_of_forall_edge_loop
      (fun X f g h => fibreElements_hom_ext_of_app_zero F h)
      (fun e => δ_one_eq_δ_zero_fibre_nerveMap_π F _ e)
      (nerveEquiv.symm (op (DeltaN.ActCell.padded ξ))) _ _ (comp_const _ _)

/-- A map to the nerve of a category of elements whose composite with the projection is
constant takes the same value at the two ends of every edge. -/
theorem elements_app_eq_of_comp_eq_const {B : Type u} [Category.{0} B] (F : B ⥤ Type u)
    {X : SSet.{u}} (G : X ⟶ nerve F.Elements) (b : B)
    (hG : G ≫ nerveMap (CategoryOfElements.π F) = SSet.const (nerveEquiv.symm b))
    {x y : X _⦋0⦌} (e : Edge x y) : G.app _ x = G.app _ y := by
  let G' : X ⟶ (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{u}) :=
    Subcomplex.lift G (range_le_fibre _ _ _ hG)
  have h := δ_one_eq_δ_zero_fibre_nerveMap_π F b (e.map G').edge
  rw [(e.map G').src_eq, (e.map G').tgt_eq] at h
  exact congrArg Subtype.val h

end InfinityCat

namespace HigherCat

open InfinityCat

variable {n : ℕ} (F : (DeltaN.{u} n)ᵒᵖ ⥤ Type u)

/-- The levels `(I, [j]) ↦ F(I)` of a functor `F` on the opposite of `Δⁿ`, as a functor on
the multi-indices of length `n + 1`: they do not depend on the last index. -/
def elementsLevels : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ Type u :=
  (initFunctor n ⋙ DeltaN.lift.{u} n).op ⋙ F

/-- The map between the levels induced by a natural transformation. -/
def elementsLevelsMap {F F' : (DeltaN.{u} n)ᵒᵖ ⥤ Type u} (α : F ⟶ F') :
    elementsLevels F ⟶ elementsLevels F' :=
  Functor.whiskerLeft (initFunctor n ⋙ DeltaN.lift.{u} n).op α

/-- The vertex given by an element `x` of `F(I)` in the space, at the multi-index `(I, [j])`,
of all maps to the nerve of the category of elements of `F`: the constant chain of `j` maps at
the algebra of `x`. -/
noncomputable def elementsVertex (K : Fin (n + 1) → SimplexCategory)
    (x : (elementsLevels F).obj (op K)) :
    (((algAmbient n).obj (nerve F.Elements)).obj (op K)) _⦋0⦌ :=
  homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _ (elementsAlg F ((initFunctor n).obj K) x)))

/-- The constant chain at the algebra of an element determines the element. -/
theorem elementsVertex_injective (K : Fin (n + 1) → SimplexCategory) :
    Function.Injective (elementsVertex F K) := by
  intro x y h
  have h1 := (homVertexEquiv _ _).injective h
  have h2 := congrArg (fun φ : stdSimplex.{u}.obj (K (Fin.last n)) ⟶ _ =>
    φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h1
  simp only [const_app_vertex] at h2
  exact elementsAlg_injective F _ ((homVertexEquiv _ _).injective h2)

/-- The maps between the spaces of all maps to the nerve of the category of elements of `F`
carry the vertex of an element to the vertex of its image under the map of the levels. -/
theorem map_elementsVertex {K K' : Fin (n + 1) → SimplexCategory} (f : K ⟶ K')
    (x : (elementsLevels F).obj (op K')) :
    (((algAmbient n).obj (nerve F.Elements)).map f.op).app _ (elementsVertex F K' x) =
      elementsVertex F K ((elementsLevels F).map f.op x) := by
  have h1 : (((algAmbient n).obj (nerve F.Elements)).map f.op).app _ (elementsVertex F K' x) =
      homVertexEquiv _ _ (stdSimplex.{u}.map (f (Fin.last n)) ≫
        SSet.const (homVertexEquiv _ _ (elementsAlg F ((initFunctor n).obj K') x)) ≫
        (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map ((initFunctor n).map f))).app
          (nerve F.Elements)) := rfl
  refine h1.trans (congrArg (homVertexEquiv _ _) ?_)
  refine (congrArg (fun φ => stdSimplex.{u}.map (f (Fin.last n)) ≫ φ) (const_comp _ _)).trans
    ((comp_const _ _).trans (congrArg SSet.const ?_))
  exact (pre_app_homVertexEquiv _ _ _).trans (congrArg (homVertexEquiv _ _)
    (nerveMap_over_map_comp_elementsAlg F ((DeltaN.lift.{u} n).map ((initFunctor n).map f)) x))

/-- The map from the levels of `F`, with discrete spaces, to the uple simplicial space of all
maps to the nerve of the category of elements of `F`: an element goes to the constant chain at
its algebra. -/
noncomputable def elementsEmbedding :
    elementsLevels F ⋙ discrete ⟶ (algAmbient n).obj (nerve F.Elements) where
  app K := discreteVertexMap (elementsVertex F K.unop)
  naturality K K' f := discrete_source_hom_ext fun c => by
    have h1 : (discreteVertexMap (elementsVertex F K'.unop)).app (op ⦋0⦌)
        ((elementsLevels F).map f c) = elementsVertex F K'.unop ((elementsLevels F).map f c) :=
      discreteVertexMap_app_zero _ _
    have h2 : (((algAmbient n).obj (nerve F.Elements)).map f).app (op ⦋0⦌)
        ((discreteVertexMap (elementsVertex F K.unop)).app (op ⦋0⦌) c) =
        elementsVertex F K'.unop ((elementsLevels F).map f c) :=
      (congrArg ((((algAmbient n).obj (nerve F.Elements)).map f).app (op ⦋0⦌))
        (discreteVertexMap_app_zero _ _)).trans (map_elementsVertex F f.unop c)
    exact h1.trans h2.symm

/-! ### The simplicial set of composite algebras -/

section CompositeAlg

variable (I : Fin n → SimplexCategory)

/-- Two maps to the simplicial set of composite algebras of shape `I` in the nerve of a
category of elements that agree on vertices are equal. -/
theorem elements_compositeAlg_hom_ext {Y : SSet.{u}}
    (f g : Y ⟶ (compositeAlg (elementsDeltaProj F) I : SSet.{u}))
    (h : ∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) : f = g := by
  rw [← cancel_mono (compositeAlg (elementsDeltaProj F) I).ι]
  refine ihom_hom_ext_over (elementsDeltaProj F)
    (fun Y f g h hv => elements_hom_ext F h hv) _ _ ?_ fun y => ?_
  · rw [Category.assoc, Category.assoc, compositeAlg_ι_comp, comp_const, comp_const]
  · exact congrArg ((compositeAlg (elementsDeltaProj F) I).ι.app _) (h y)

/-- The map that a vertex of the simplicial set of composite algebras stands for lies over the
projection. -/
theorem homVertexEquiv_symm_compositeAlg_comp {C : SSet.{u}} (p : C ⟶ NDelta.{u} n)
    (z : (compositeAlg p I : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv _ C).symm ((compositeAlg p I).ι.app _ z) ≫ p = NDelta.overProj.{u} I := by
  have hz : (compositeAlg p I).ι.app _ z ∈ (compositeAlg p I).obj (op ⦋0⦌) := z.2
  rw [← (homVertexEquiv _ C).apply_symm_apply ((compositeAlg p I).ι.app _ z)] at hz
  exact ((homVertexEquiv_mem_compositeAlg_iff p I _).1 hz).2.2.1.1

/-- The two ends of an edge of the simplicial set of composite algebras of shape `I` in the
nerve of a category of elements are equal: a map of algebras is an identity. -/
theorem elements_compositeAlg_eq_of_edge
    {x y : (compositeAlg (elementsDeltaProj F) I : SSet.{u}) _⦋0⦌}
    (e : Edge x y) : x = y := by
  have hι : (compositeAlg (elementsDeltaProj F) I).ι.app _ x =
      (compositeAlg (elementsDeltaProj F) I).ι.app _ y := by
    apply (homVertexEquiv _ (nerve F.Elements)).symm.injective
    refine elements_hom_ext F ((homVertexEquiv_symm_compositeAlg_comp I _ x).trans
      (homVertexEquiv_symm_compositeAlg_comp I _ y).symm) fun a => ?_
    let G : (compositeAlg (elementsDeltaProj F) I : SSet.{u}) ⟶ nerve F.Elements :=
      lift (SSet.const a) (𝟙 _) ≫
        MonoidalClosed.uncurry (compositeAlg (elementsDeltaProj F) I).ι
    have hG : G ≫ elementsDeltaProj F =
        SSet.const ((NDelta.overProj.{u} I).app _ a) := by
      rw [Category.assoc, uncurry_comp_of_comp_eq_const _ _ _ (compositeAlg_ι_comp I _),
        lift_fst_assoc, const_comp]
    have key : ∀ z : (compositeAlg (elementsDeltaProj F) I : SSet.{u}) _⦋0⦌,
        G.app _ z = ((homVertexEquiv _ (nerve F.Elements)).symm
          ((compositeAlg (elementsDeltaProj F) I).ι.app _ z)).app _ a := fun z => by
      rw [homVertexEquiv_symm_app]
      exact lift_const_comp_app_comm _ a z
    rw [← key x, ← key y]
    obtain ⟨b, hb⟩ := nerveEquiv.symm.surjective ((NDelta.overProj.{u} I).app _ a)
    exact elements_app_eq_of_comp_eq_const F G b (hb ▸ hG) e
  exact Subtype.ext hι

/-- Every vertex of the simplicial set of composite algebras of shape `I` in the nerve of a
category of elements is the algebra of an element. -/
theorem exists_elementsAlg_eq
    (z : (compositeAlg (elementsDeltaProj F) I : SSet.{u}) _⦋0⦌) :
    ∃ x : F.obj (op (DeltaN.of I)),
      (compositeAlg (elementsDeltaProj F) I).ι.app _ z =
        homVertexEquiv _ _ (elementsAlg F I x) := by
  obtain ⟨M, hM⟩ : ∃ M, homVertexEquiv _ (nerve F.Elements) M =
      (compositeAlg (elementsDeltaProj F) I).ι.app _ z :=
    ⟨_, (homVertexEquiv _ _).apply_symm_apply _⟩
  have hp : M ≫ elementsDeltaProj F = NDelta.overProj.{u} I := by
    have h := homVertexEquiv_symm_compositeAlg_comp I (elementsDeltaProj F) z
    rwa [← hM, Equiv.symm_apply_apply] at h
  obtain ⟨⟨b, x⟩, hbx⟩ := ComposableArrows.mk₀_surjective
    (M.app (op ⦋0⦌) (ComposableArrows.mk₀ (op (Over.mk (𝟙 (DeltaN.of.{u} I))))))
  have hb : b = op (DeltaN.of.{u} I) :=
    (congrArg (fun s : ComposableArrows F.Elements 0 => (s.obj 0).1) hbx).symm.trans
      (congrArg (fun φ : NDelta.over.{u} I ⟶ NDelta.{u} n =>
        (φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (op (Over.mk (𝟙 (DeltaN.of.{u} I)))))).obj 0) hp)
  subst hb
  refine ⟨x, hM.symm.trans (congrArg (homVertexEquiv _ _) ?_)⟩
  refine elements_hom_ext F hp fun v => ?_
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective v
  let φ : op (Over.mk (𝟙 (DeltaN.of.{u} I))) ⟶ a :=
    (Over.homMk a.unop.hom : a.unop ⟶ Over.mk (𝟙 (DeltaN.of.{u} I))).op
  have h0 : M.app (op ⦋0⦌) (ComposableArrows.mk₀ (op (Over.mk (𝟙 (DeltaN.of.{u} I))))) =
      (elementsAlg F I x).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (op (Over.mk (𝟙 (DeltaN.of.{u} I))))) := by
    refine hbx.trans (Eq.trans ?_ (elementsAlg_app_mk₀ F I x _).symm)
    refine congrArg (fun y => ComposableArrows.mk₀ (F.elementsMk (op (DeltaN.of.{u} I)) y)) ?_
    change x = F.map (𝟙 (DeltaN.of.{u} I)).op x
    simp
  have h1 := elements_app_eq_of_edge F (f := M) (g := elementsAlg F I x) hp
    (nerve.edgeMk φ).edge (by rw [(nerve.edgeMk φ).src_eq]; exact h0)
  rw [(nerve.edgeMk φ).tgt_eq] at h1
  exact h1

end CompositeAlg

/-! ### The embedding -/

section Embedding

/-- Every chain of maps of composite algebras in the nerve of a category of elements is the
constant chain at the algebra of an element. -/
theorem exists_elementsVertex_eq (K : Fin (n + 1) → SimplexCategory)
    (v : ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).obj
      (compositeAlg (elementsDeltaProj F) ((initFunctor n).obj K) : SSet.{u})) _⦋0⦌) :
    ∃ x, elementsVertex F K x = ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).map
      (compositeAlg (elementsDeltaProj F) ((initFunctor n).obj K)).ι).app _ v := by
  obtain ⟨g, rfl⟩ := (homVertexEquiv _ _).surjective v
  have hconst : g = SSet.const (g.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
    refine elements_compositeAlg_hom_ext F _ _ _ fun z => ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
    rw [const_app_vertex]
    let E : Edge (stdSimplex.obj₀Equiv.symm 0 : (Δ[(K (Fin.last n)).len] : SSet.{u}) _⦋0⦌)
        (stdSimplex.obj₀Equiv.symm i) :=
      Edge.mk (stdSimplex.edge _ 0 i (Fin.zero_le i))
        (by
          apply stdSimplex.ext
          intro j
          fin_cases j
          rfl)
        (by
          apply stdSimplex.ext
          intro j
          fin_cases j
          rfl)
    exact (elements_compositeAlg_eq_of_edge F _ (E.map g)).symm
  obtain ⟨x, hx⟩ := exists_elementsAlg_eq F _ (g.app _ (stdSimplex.obj₀Equiv.symm 0))
  refine ⟨x, Eq.trans (congrArg (homVertexEquiv _ _) ?_) (homVertexEquiv_comp g _)⟩
  exact ((congrArg (· ≫ (compositeAlg (elementsDeltaProj F) ((initFunctor n).obj K)).ι)
    hconst).trans ((const_comp _ _).trans (congrArg SSet.const hx))).symm

variable (hF : IsDeltaMonoidal n (elementsDeltaProj F))
  (hg : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsUnderlyingMonoidal (elementsDeltaProj F) k r → HasGoodRelativeTensorProducts r)

include hF hg in
/-- The constant map at the algebra of an element lands in the simplicial set of composite
algebras. -/
theorem range_const_elementsAlg_le (I : Fin n → SimplexCategory) (x : F.obj (op (DeltaN.of I)))
    (Z : SSet.{u}) :
    Subcomplex.range (SSet.const (homVertexEquiv _ _ (elementsAlg F I x)) :
      Z ⟶ (ihom (NDelta.over.{u} I)).obj (nerve F.Elements)) ≤
      compositeAlg (elementsDeltaProj F) I := by
  rintro Δ _ ⟨s, rfl⟩
  exact (compositeAlg (elementsDeltaProj F) I).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
    ((homVertexEquiv_mem_compositeAlg_iff _ I _).2 (isComposite_elementsAlg F I x hF hg))

include hF hg in
/-- The embedding of the levels of `F` identifies them with the spaces of chains of maps of
composite algebras: its image at `(I, [j])` is the space of chains of `j` composable maps of
composite algebras of shape `I`, each of which is the constant chain at the algebra of an
element. -/
theorem isAlgEmbedding_elementsEmbedding :
    IsAlgEmbedding (elementsDeltaProj F) (elementsEmbedding F) := by
  intro K
  have hS : ∀ (Y : SSet.{u})
      (f g : Y ⟶ (compositeAlg (elementsDeltaProj F) ((initFunctor n).obj K) : SSet.{u})),
      (∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) → f = g :=
    fun Y f g h => elements_compositeAlg_hom_ext F _ f g h
  refine ⟨mono_discreteVertexMap (elementsVertex_injective F K), le_antisymm ?_ ?_⟩
  · rintro Δ _ ⟨c, rfl⟩
    refine (algLevel (elementsDeltaProj F) ((initFunctor n).obj K) (K (Fin.last n))).map _ ?_
    let g : stdSimplex.{u}.obj (K (Fin.last n)) ⟶
        (compositeAlg (elementsDeltaProj F) ((initFunctor n).obj K) : SSet.{u}) :=
      Subcomplex.lift (SSet.const (homVertexEquiv _ _ (elementsAlg F ((initFunctor n).obj K) c)))
        (range_const_elementsAlg_le F hF hg _ c _)
    exact ⟨⟨homVertexEquiv _ _ g, vertex_mem_core _ _⟩, rfl⟩
  · rintro Δ _ ⟨s, rfl⟩
    have hx := eq_map_const_of_mem_core
      (fun Y f g h => ihom_hom_ext_of_forall_app_eq hS f g h)
      (fun x y e he => eq_of_isInvertibleEdge_ihom hS
        (fun _ _ e _ => elements_compositeAlg_eq_of_edge F _ e) e he) s.1 s.2
    obtain ⟨c, hc⟩ := exists_elementsVertex_eq F K
      (((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).obj
        (compositeAlg (elementsDeltaProj F) ((initFunctor n).obj K) : SSet.{u})).map
          (SimplexCategory.const ⦋0⦌ Δ.unop 0).op s.1)
    refine ⟨c, ?_⟩
    have h1 : ((elementsEmbedding F).app (op K)).app Δ c =
        (((algAmbient n).obj (nerve F.Elements)).obj (op K)).map
          (SimplexCategory.const Δ.unop ⦋0⦌ 0).op (elementsVertex F K c) := rfl
    exact h1.trans ((congrArg _ hc).trans ((NatTrans.naturality_apply
      ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).map
        (compositeAlg (elementsDeltaProj F) ((initFunctor n).obj K)).ι)
      (SimplexCategory.const Δ.unop ⦋0⦌ 0).op _).symm.trans
        (congrArg (((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).map
          (compositeAlg (elementsDeltaProj F) ((initFunctor n).obj K)).ι).app Δ) hx.symm)))

include hF hg in
/-- The levels `(I, [j]) ↦ F(I)`, with discrete spaces, are the uple simplicial space of
composite algebras of the nerve of the category of elements of `F`, when this nerve is an
infinity-category with `n` compatible tensor products and good relative tensor products. -/
theorem isAlgUple_elementsLevels :
    IsAlgUple (elementsDeltaProj F) (elementsLevels F ⋙ discrete) :=
  ⟨elementsEmbedding F, isAlgEmbedding_elementsEmbedding F hF hg⟩

end Embedding

end HigherCat
