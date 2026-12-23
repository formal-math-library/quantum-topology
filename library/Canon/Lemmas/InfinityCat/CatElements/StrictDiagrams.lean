import Canon.Lemmas.InfinityCat.CatElements.Classifier

/-!
# The fibrations classified by strict diagrams

A functor `G` from a category `I` to infinity-categories gives a diagram on the nerve of `I`.
A fibration over this nerve is classified by it as soon as, naturally in `i`, the objects of
`G i` act on the maps out of `i`: a map from `G i ⊗ nerve (Under i)` over the nerve of `I` that
takes invertible edges to coCartesian edges and is an equivalence onto the fibre at the identity
of `i`.

## Main definitions and results

* `InfinityCat.strictDiagram G`: the diagram of a strict functor.
* `InfinityCat.exists_isClassifyingEquivalence_strictDiagram`: the classification, with the
  values at the objects.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve
open InfinityCat.LeftStraighten

noncomputable section

namespace InfinityCat

variable {I : Type u} [Category.{0} I] (G : I ⥤ CatObj.{u})

/-- The diagram in infinity-categories of a strict functor on a small category. -/
def strictDiagram : SSet.uliftFunctor.{u + 1, u}.obj (nerve I : SSet.{u}) ⟶ CatInfty.{u} where
  app d := ↾fun x => ofOrderFunctor
    (down.{u} d.unop.len ⋙ ((x.down : ComposableArrows I d.unop.len) ⋙ G))
  naturality d _ g := ConcreteCategory.hom_ext _ _ fun x =>
    ofOrderFunctor_comp g.unop.toOrderHom.uliftMap
      (down.{u} d.unop.len ⋙ ((x.down : ComposableArrows I d.unop.len) ⋙ G))

/-- The value of a simplex of the strict diagram acts by the map of the functor. -/
theorem act_strictDiagram {e d : SimplexCategoryᵒᵖ} (b : ComposableArrows I e.unop.len)
    {c c' : Idx.{u} e} (h : c.down ≤ c'.down) (w : (Chains c c').obj d)
    (x : (G.obj (b.obj c.down)).carrier.obj d) :
    CatObj.act (((simplexValue (strictDiagram G) (e := e)
      (b : (nerve I : SSet.{u}).obj e)).map ⟨c⟩ ⟨c'⟩).app d w) x =
        (show (G.obj (b.obj c.down)).carrier ⟶ (G.obj (b.obj c'.down)).carrier from
          G.map (b.map (homOfLE h))).app d x := by
  rfl

namespace strictDiagram

variable {n m : ℕ} (b : ComposableArrows I n)

/-- A chain of vertices above `c` as a chain of maps out of the object at `c`. -/
def underChain (c : Fin (n + 1)) (g : Fin (m + 1) →o Fin (n + 1)) (hg : ∀ l, c ≤ g l) :
    ComposableArrows (Under (b.obj c)) m where
  obj l := Under.mk (b.map (homOfLE (hg l)))
  map f := Under.homMk (b.map (homOfLE (g.monotone f.le)))
    ((b.map_comp _ _).symm.trans rfl)
  map_id _ := Under.UnderMorphism.ext ((congrArg b.map (Subsingleton.elim _ _)).trans (b.map_id _))
  map_comp _ _ := Under.UnderMorphism.ext
    ((congrArg b.map (Subsingleton.elim _ _)).trans (b.map_comp _ _))

/-- Chains out of one vertex by equal maps are equal. -/
theorem underChain_congr (c : Fin (n + 1)) {g g' : Fin (m + 1) →o Fin (n + 1)} (h : g = g')
    (hg : ∀ l, c ≤ g l) (hg' : ∀ l, c ≤ g' l) : underChain b c g hg = underChain b c g' hg' := by
  subst h
  rfl

/-- Moving a chain back to an earlier vertex. -/
theorem underChain_map {c c' : Fin (n + 1)} (h : c ≤ c') (g : Fin (m + 1) →o Fin (n + 1))
    (hg : ∀ l, c' ≤ g l) :
    underChain b c' g hg ⋙ Under.map (b.map (homOfLE h)) =
      underChain b c g fun l => h.trans (hg l) := by
  have h₀ : ∀ l, (Under.map (b.map (homOfLE h))).obj ((underChain b c' g hg).obj l) =
      (underChain b c g fun l => h.trans (hg l)).obj l := fun l =>
    congrArg Under.mk ((b.map_comp _ _).symm.trans rfl)
  refine CategoryTheory.Functor.ext h₀ fun l l' f => Under.UnderMorphism.ext ?_
  simp only [Under.comp_right, Under.eqToHom_right]
  simp [underChain]
  exact (Category.id_comp _).symm

end strictDiagram

variable {G} {X : SSet.{u}} {q : X ⟶ (nerve I : SSet.{u})}

open strictDiagram in
/-- The transports of a natural action of the objects of the values on the maps out of the
indices. -/
def strictTransports (τ : ∀ i : I, (G.obj i).carrier ⊗ nerve (Under i) ⟶ X)
    (hτq : ∀ i, τ i ≫ q = snd _ _ ≫ nerveMap (Under.forget i))
    (hτ : ∀ {i j : I} (f : i ⟶ j),
      (show (G.obj i).carrier ⟶ (G.obj j).carrier from G.map f) ▷ nerve (Under j) ≫ τ j =
        (G.obj i).carrier ◁ nerveMap (Under.map f) ≫ τ i) :
    DiagramTransports (strictDiagram G) q where
  map {e} b c {d} x J :=
    (τ ((b : ComposableArrows I e.unop.len).obj c.down)).app d
      (x, underChain (b : ComposableArrows I e.unop.len) c.down (out.maxHom J)
        fun l => out.le_of_mem J (out.maxHom_mem J l))
  map_operator {e} b c {d d'} θ x J :=
    NatTrans.naturality_apply (τ _) θ
      ((x, underChain (b : ComposableArrows I e.unop.len) c.down (out.maxHom J)
        fun l => out.le_of_mem J (out.maxHom_mem J l)) :
          ((G.obj _).carrier ⊗ nerve (Under _) : SSet.{u}).obj d)
  map_proj {e} b c {d} x J :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (hτq _) _) _).trans rfl
  restrict {e e'} φ b c {d} x x' h J := by
    obtain rfl : x = x' := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    refine congrArg (fun C => (τ _).app d (x, C)) (Eq.trans ?_
      (underChain_congr (b : ComposableArrows I e.unop.len) (φ.unop.toOrderHom c.down)
        (g := φ.unop.toOrderHom.comp (out.maxHom J))
        (OrderHom.ext _ _ (funext fun l =>
          (out.maxHom_image φ.unop.toOrderHom c.down J l).symm))
        (fun l => φ.unop.toOrderHom.monotone (out.le_of_mem J (out.maxHom_mem J l))) _))
    rfl
  split {e} b {c c'} h {d} x J hJ := by
    refine (congrArg (fun y => (τ _).app d (y, underChain (b : ComposableArrows I e.unop.len)
      c'.down (out.maxHom ((out.above c.down c'.down).app d J))
      fun l => out.le_of_mem _ (out.maxHom_mem _ l)))
        (act_strictDiagram G (b : ComposableArrows I e.unop.len) h _ x)).trans ?_
    let b' : ComposableArrows I e.unop.len := b
    let x' : (G.obj (b'.obj c.down)).carrier.obj d := x
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hτ (b'.map (homOfLE h))) d)
      ((x', underChain b' c'.down (out.maxHom ((out.above c.down c'.down).app d J))
        fun l => out.le_of_mem _ (out.maxHom_mem _ l)) :
          ((G.obj (b'.obj c.down)).carrier ⊗ nerve (Under (b'.obj c'.down)) : SSet.{u}).obj
            d)).trans ?_
    refine congrArg (fun C => (τ _).app d (x, C)) ((underChain_map _ h _ _).trans ?_)
    exact underChain_congr _ _ (OrderHom.ext _ _ (funext fun l => out.maxHom_above J (hJ l))) _ _

/-- At an object the transports are the action at its identity. -/
theorem vertexMap_strictTransports (τ : ∀ i : I, (G.obj i).carrier ⊗ nerve (Under i) ⟶ X)
    (hτq : ∀ i, τ i ≫ q = snd _ _ ≫ nerveMap (Under.forget i))
    (hτ : ∀ {i j : I} (f : i ⟶ j),
      (show (G.obj i).carrier ⟶ (G.obj j).carrier from G.map f) ▷ nerve (Under j) ≫ τ j =
        (G.obj i).carrier ◁ nerveMap (Under.map f) ≫ τ i) (i : I) :
    (strictTransports τ hτq hτ).vertexMap (nerveEquiv.symm i : (nerve I : SSet.{u}) _⦋0⦌) =
      lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 i)))) ≫ τ i := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine congrArg (fun C : ComposableArrows (Under i) d.unop.len => (τ i).app d (x, C)) ?_
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- **A fibration with a natural action of the values of a strict functor is classified by its
diagram**, compatibly with the actions at the identities. -/
theorem exists_isClassifyingEquivalence_strictDiagram
    (hq : IsCoCartesianFibration q) (τ : ∀ i : I, (G.obj i).carrier ⊗ nerve (Under i) ⟶ X)
    (hτq : ∀ i, τ i ≫ q = snd _ _ ≫ nerveMap (Under.forget i))
    (hτ : ∀ {i j : I} (f : i ⟶ j),
      (show (G.obj i).carrier ⟶ (G.obj j).carrier from G.map f) ▷ nerve (Under j) ≫ τ j =
        (G.obj i).carrier ◁ nerveMap (Under.map f) ≫ τ i)
    (hτc : ∀ (i : I) (x : (G.obj i).carrier _⦋1⦌) (v : (nerve (Under i)) _⦋1⦌),
      (G.obj i).carrier.IsInvertibleEdge x → IsCoCartesianEdge q ((τ i).app _ (x, v)))
    (hτi : ∀ i : I, ∃ J : (G.obj i).carrier ⟶
        (fibre q (nerveEquiv.symm i : (nerve I : SSet.{u}) _⦋0⦌) : SSet.{u}),
      IsEquivalence J ∧ J ≫ (fibre q (nerveEquiv.symm i : (nerve I : SSet.{u}) _⦋0⦌)).ι =
        lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 i)))) ≫ τ i) :
    ∃ f : catElements (strictDiagram G) ⟶ X,
      IsClassifyingEquivalence (strictDiagram G) q f ∧ ∀ i : I,
        AreNaturallyEquivalentOver q
          (lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 i)))) ≫ τ i)
          (catElements.inclusion (strictDiagram G)
            (nerveEquiv.symm i : (nerve I : SSet.{u}) _⦋0⦌) ≫ f) := by
  let T := strictTransports τ hτq hτ
  obtain ⟨f, hf, hfv⟩ := T.exists_isClassifyingEquivalence hq
    (fun b c x J hx => hτc _ x _ hx) fun k => by
      obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective k
      obtain ⟨J, hJ, hJι⟩ := hτi i
      refine (congrArg IsEquivalence ?_).mp hJ
      exact (cancel_mono (fibre q (nerveEquiv.symm i : (nerve I : SSet.{u}) _⦋0⦌)).ι).1
        (hJι.trans ((vertexMap_strictTransports τ hτq hτ i).symm.trans
          (Subcomplex.lift_ι _ _).symm))
  exact ⟨f, hf, fun i => (congrArg (AreNaturallyEquivalentOver q · _)
    (vertexMap_strictTransports τ hτq hτ i)).mp (hfv _)⟩

end InfinityCat
