import Canon.Lemmas.InfinityCat.CatElements.ElementValues
import Canon.Lemmas.InfinityCat.CatLimits.BoundaryLegs
import Canon.Lemmas.InfinityCat.CatElements.TopStages

/-!
# Fillings of elements by a family of transports

A family of transports from a diagram `p` of infinity-categories to a map `q : X ⟶ K` moves the
simplices of the values of `p` at the vertices of a simplex of `K` along the chains of subsets
out of them, to simplices of `X` over the greatest vertices.  It evaluates an element of `p` on
the chains of low stages that share a vertex.  A filling of the element extends this to all
chains of low stages; for an inner fibration `q` forgetting the filling is a trivial fibration,
and a filling gives a simplex of `X` at the singletons of the vertices.

## Main definitions and results

* `InfinityCat.DiagramTransports p q`: the families of transports.
* `InfinityCat.DiagramTransports.fillings`, with `fillings.toElements` and `fillings.toTotal`.
* `InfinityCat.DiagramTransports.trivialFibrations_toElements`.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve
open InfinityCat.LeftStraighten

namespace InfinityCat

variable {K X : SSet.{u}}

/-- A family of transports from a diagram of infinity-categories to a map over its shape. -/
structure DiagramTransports (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) (q : X ⟶ K)
    where
  /-- The transport of a simplex of a value along a chain of subsets out of its vertex. -/
  map {e : SimplexCategoryᵒᵖ} (b : K.obj e) (c : Idx.{u} e) {d : SimplexCategoryᵒᵖ}
    (x : ((simplexValue p b).obj ⟨c⟩).carrier.obj d) (I : (out.{u} c.down).obj d) : X.obj d
  map_operator {e : SimplexCategoryᵒᵖ} (b : K.obj e) (c : Idx.{u} e) {d d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') (x : ((simplexValue p b).obj ⟨c⟩).carrier.obj d) (I : (out.{u} c.down).obj d) :
    map b c (((simplexValue p b).obj ⟨c⟩).carrier.map θ x) ((out.{u} c.down).map θ I) =
      X.map θ (map b c x I)
  map_proj {e : SimplexCategoryᵒᵖ} (b : K.obj e) (c : Idx.{u} e) {d : SimplexCategoryᵒᵖ}
    (x : ((simplexValue p b).obj ⟨c⟩).carrier.obj d) (I : (out.{u} c.down).obj d) :
    q.app d (map b c x I) =
      (SSet.yonedaEquiv.symm b).app d ((out.maxMap c.down).app d I)
  restrict {e e' : SimplexCategoryᵒᵖ} (φ : e ⟶ e') (b : K.obj e) (c : Idx.{u} e')
    {d : SimplexCategoryᵒᵖ} (x : ((simplexValue p (K.map φ b)).obj ⟨c⟩).carrier.obj d)
    (x' : ((simplexValue p b).obj ⟨idxMap φ c⟩).carrier.obj d)
    (h : (⟨_, x⟩ : Σ Y : CatObj.{u}, Y.carrier.obj d) = ⟨_, x'⟩)
    (I : (out.{u} c.down).obj d) :
    map (K.map φ b) c x I =
      map b (idxMap φ c) x' ((out.image φ.unop.toOrderHom c.down).app d I)
  split {e : SimplexCategoryᵒᵖ} (b : K.obj e) {c c' : Idx.{u} e} (h : c.down ≤ c'.down)
    {d : SimplexCategoryᵒᵖ} (x : ((simplexValue p b).obj ⟨c⟩).carrier.obj d)
    (I : (out.{u} c.down).obj d) (hI : ∀ k, c'.down ∈ out.mem I k) :
    map b c' (CatObj.act (((simplexValue p b).map ⟨c⟩ ⟨c'⟩).app d
      ((out.toPath c.down c'.down h).app d I)) x) ((out.above c.down c'.down).app d I) =
      map b c x I

namespace DiagramTransports

variable {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {q : X ⟶ K}
  (T : DiagramTransports p q) {e e' d d' : SimplexCategoryᵒᵖ}

/-- The value forced at a chain of low stages through a vertex. -/
noncomputable def throughValue (x : (catElements p).obj e) {c : Idx.{u} e}
    {v : (TopStages.{u} e).obj d} (h : TopStages.Through c v) : X.obj d :=
  T.map x.1 c (catValue x c (TopStages.left h)) (TopStages.right h)

/-- The forced value depends only on the vertex and the chain. -/
theorem throughValue_congr (x : (catElements p).obj e) {c c' : Idx.{u} e}
    {v v' : (TopStages.{u} e).obj d} (hc : c = c') (hv : v = v') (h : TopStages.Through c v)
    (h' : TopStages.Through c' v') : T.throughValue x h = T.throughValue x h' := by
  subst hc hv
  rfl

/-- The forced values commute with operators. -/
theorem throughValue_map (x : (catElements p).obj e) {c : Idx.{u} e}
    {v : (TopStages.{u} e).obj d} (h : TopStages.Through c v) (θ : d ⟶ d') :
    T.throughValue x (h.map θ) = X.map θ (T.throughValue x h) := by
  rw [throughValue, TopStages.left_map, catValue_map, TopStages.right_map]
  exact T.map_operator _ _ _ _ _

/-- The forced values lie over the greatest vertices. -/
theorem proj_throughValue (x : (catElements p).obj e) {c : Idx.{u} e}
    {v : (TopStages.{u} e).obj d} (h : TopStages.Through c v) :
    q.app d (T.throughValue x h) = K.map (TopStages.maxOperator v) x.1 := by
  refine (T.map_proj _ _ _ _).trans ?_
  rw [TopStages.maxMap_right]
  rfl

/-- The forced values of a face or degeneracy of an element. -/
theorem throughValue_push (φ : e ⟶ e') (x : (catElements p).obj e) {c : Idx.{u} e'}
    {v : (TopStages.{u} e').obj d} (h : TopStages.Through c v) :
    T.throughValue ((catElements p).map φ x) h = T.throughValue x (h.push φ) := by
  rw [throughValue, throughValue, TopStages.left_push, TopStages.right_push]
  exact T.restrict φ x.1 c _ _ (catValue_push φ x c _) _

/-- Two common vertices give the same forced value. -/
theorem throughValue_eq (x : (catElements p).obj e) {c c' : Idx.{u} e}
    {v : (TopStages.{u} e).obj d} (h : TopStages.Through c v) (h' : TopStages.Through c' v) :
    T.throughValue x h = T.throughValue x h' := by
  suffices key : ∀ (a a' : Idx.{u} e) (ha : TopStages.Through a v) (ha' : TopStages.Through a' v),
      a ≤ a' → T.throughValue x ha' = T.throughValue x ha from
    (le_total c c').elim (fun hle => (key c c' h h' hle).symm) (key c' c h' h)
  intro a a' ha ha' hle
  rw [throughValue, throughValue, TopStages.left_comp ha ha' hle, catValue_comp,
    ← TopStages.right_above ha ha' hle]
  exact T.split x.1 hle _ _ (TopStages.mem_right ha ha' hle)

/-- A filling of an element: a map on all chains of low stages with the forced values. -/
@[ext]
structure Filling (e : SimplexCategoryᵒᵖ) : Type u where
  /-- The element. -/
  element : (catElements p).obj e
  /-- The map on the chains of low stages. -/
  hom : TopStages.{u} e ⟶ X
  hom_proj (d : SimplexCategoryᵒᵖ) (v : (TopStages.{u} e).obj d) :
    q.app d (hom.app d v) = K.map (TopStages.maxOperator v) element.1
  hom_through (d : SimplexCategoryᵒᵖ) (v : (TopStages.{u} e).obj d) (c : Idx.{u} e)
    (h : TopStages.Through c v) : hom.app d v = T.throughValue element h

variable {T} in
/-- The image of a filling under a simplicial operator. -/
noncomputable def Filling.map (φ : e ⟶ e') (z : T.Filling e) : T.Filling e' where
  element := (catElements p).map φ z.element
  hom := TopStages.push φ ≫ z.hom
  hom_proj d v := by
    exact (z.hom_proj d _).trans ((congrArg (fun ψ => K.map ψ z.element.1)
      (TopStages.maxOperator_push φ v)).trans (Functor.map_comp_apply K _ _ _))
  hom_through d v c h := (z.hom_through d _ _ (h.push φ)).trans
    (T.throughValue_push φ z.element h).symm

/-- The simplicial set of fillings. -/
noncomputable def fillings : SSet.{u} where
  obj e := T.Filling e
  map φ := ↾(Filling.map φ)
  map_id e := ConcreteCategory.hom_ext _ _ fun z => Filling.ext
    (Functor.map_id_apply (catElements p) e z.element) (SSet.hom_ext fun d =>
      ConcreteCategory.hom_ext _ _ fun v =>
        congrArg (z.hom.app d) (TopStages.push_eq _ v fun _ _ => rfl))
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun z => Filling.ext
    (Functor.map_comp_apply (catElements p) φ ψ z.element) (SSet.hom_ext fun d =>
      ConcreteCategory.hom_ext _ _ fun v =>
        congrArg (z.hom.app d) (TopStages.push_push φ ψ v).symm)

namespace fillings

/-- Forgetting the filling. -/
noncomputable def toElements : T.fillings ⟶ catElements p where
  app _ := ↾fun z : T.Filling _ => z.element
  naturality _ _ _ := rfl

/-- The simplex of a filling at the singletons of the vertices. -/
noncomputable def toTotal : T.fillings ⟶ X where
  app e := ↾fun z : T.Filling e => z.hom.app e (TopStages.vertices e)
  naturality e e' φ := ConcreteCategory.hom_ext _ _ fun z =>
    (congrArg (z.hom.app e') (TopStages.push_vertices φ)).trans
      (NatTrans.naturality_apply z.hom φ (TopStages.vertices e))

/-- The simplex of a filling lies over the simplex of its element. -/
theorem toTotal_proj : toTotal T ≫ q = toElements T ≫ catElements.proj p := by
  ext e z
  refine ((z : T.Filling e).hom_proj e _).trans ?_
  rw [TopStages.maxOperator_vertices, Functor.map_id_apply]
  rfl

end fillings

/-! ### Forgetting fillings is a trivial fibration -/

namespace BoundaryFilling

variable {T} {n : ℕ} (U : (∂Δ[n] : SSet.{u}) ⟶ T.fillings)

/-- The filling of the boundary at an operator that omits a vertex. -/
noncomputable abbrev filling {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m)
    (h : ¬Function.Surjective (idxMap.{u} φ)) : T.Filling m :=
  U.app m (bdSimplex φ h)

/-- The value forced by the boundary at a chain that misses a vertex. -/
noncomputable def value (v : (TopStages.{u} (op ⦋n⦌)).obj d) (hv : TopStages.Small v) : X.obj d :=
  (filling U (TopStages.retraction v) (TopStages.not_surjective_retraction hv)).hom.app d v

/-- Equal chains have equal forced values. -/
theorem value_congr {v v' : (TopStages.{u} (op ⦋n⦌)).obj d} (h : v = v') (hv : TopStages.Small v)
    (hv' : TopStages.Small v') : value U v hv = value U v' hv' := by
  subst h
  rfl

/-- Every value of the boundary is forced. -/
theorem filling_eq_value {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m)
    (h : ¬Function.Surjective (idxMap.{u} φ)) (v : (TopStages.{u} m).obj d) :
    (filling U φ h).hom.app d v =
      value U ((TopStages.push φ).app d v) (TopStages.small_push h v) := by
  let w := (TopStages.push φ).app d v
  let ρ := TopStages.retraction w
  have hρ : ¬Function.Surjective (idxMap.{u} ρ) :=
    TopStages.not_surjective_retraction (TopStages.small_push h v)
  let θ := TopStages.retraction v
  have key : ∀ C : T.Filling m, (C.map θ).hom.app d v = C.hom.app d v := fun C =>
    congrArg (C.hom.app d) (TopStages.push_eq θ v (TopStages.retraction_fix v))
  have hθ : (filling U φ h).map θ = ((filling U ρ hρ).map φ).map θ := by
    refine ((NatTrans.naturality_apply U θ (bdSimplex φ h)).symm.trans ?_).trans
      ((NatTrans.naturality_apply U θ ((∂Δ[n] : SSet.{u}).map φ (bdSimplex ρ hρ))).trans
        (congrArg (Filling.map θ) (NatTrans.naturality_apply U φ (bdSimplex ρ hρ))))
    refine congrArg (U.app _) (Subtype.ext ?_)
    apply SSet.stdSimplex.objEquiv.injective
    ext a
    exact congrArg (fun z : Idx.{u} (op ⦋n⦌) => (z.down : ℕ))
      (TopStages.retraction_fix w _
        (TopStages.mem_support_push.2 ⟨_, TopStages.retraction_mem v ⟨a⟩, rfl⟩)).symm
  exact (key _).symm.trans ((congrArg (fun C : T.Filling m => C.hom.app d v) hθ).trans (key _))

/-- The forced values commute with operators. -/
theorem value_map (θ : d ⟶ d') (v : (TopStages.{u} (op ⦋n⦌)).obj d) (hv : TopStages.Small v) :
    value U ((TopStages (op ⦋n⦌)).map θ v) (hv.map θ) = X.map θ (value U v hv) := by
  refine Eq.trans ?_ (NatTrans.naturality_apply (filling U (TopStages.retraction v)
    (TopStages.not_surjective_retraction hv)).hom θ v)
  refine Eq.trans ?_ (filling_eq_value U _ _ _).symm
  exact value_congr U (TopStages.push_eq _ _ fun x hx =>
    TopStages.retraction_fix v x (TopStages.support_map_subset θ v hx)).symm _ _

variable {x : (catElements p).obj (op ⦋n⦌)}
  (hx : ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x = U ≫ fillings.toElements T)

include hx in
/-- The elements of the boundary are the faces of the element. -/
theorem element_filling {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m)
    (h : ¬Function.Surjective (idxMap.{u} φ)) :
    (filling U φ h).element = (catElements p).map φ x :=
  (congrArg (fun ψ : (∂Δ[n] : SSet.{u}) ⟶ catElements p => ψ.app m (bdSimplex φ h)) hx).symm

include hx in
/-- The forced values lie over the greatest vertices. -/
theorem proj_value (v : (TopStages.{u} (op ⦋n⦌)).obj d) (hv : TopStages.Small v) :
    q.app d (value U v hv) = K.map (TopStages.maxOperator v) x.1 := by
  refine ((filling U _ _).hom_proj d v).trans ?_
  rw [element_filling U hx]
  refine Eq.trans (Functor.map_comp_apply K _ _ _).symm ?_
  rw [← TopStages.maxOperator_push, TopStages.push_eq _ v (TopStages.retraction_fix v)]

include hx in
/-- At a chain through a vertex the forced value is that of the transports. -/
theorem value_through (v : (TopStages.{u} (op ⦋n⦌)).obj d) (hv : TopStages.Small v)
    {c : Idx.{u} (op ⦋n⦌)} (h : TopStages.Through c v) :
    value U v hv = T.throughValue x h := by
  refine ((filling U _ _).hom_through d v c h).trans ?_
  rw [element_filling U hx, throughValue_push]
  exact T.throughValue_congr x (TopStages.retraction_fix v c ⟨0, h 0⟩)
    (TopStages.push_eq _ v (TopStages.retraction_fix v)) _ _

/-- The vertices before the greatest element. -/
abbrev vertexSet (e : SimplexCategoryᵒᵖ) : Set (WithTop (Idx.{u} e)) :=
  {c | c ≠ ⊤}

/-- The low chains that omit a vertex or pass through one. -/
abbrev ForcedSet (e : SimplexCategoryᵒᵖ) (A : Set (Stage (topVertex.{u} e))) : Prop :=
  Stage.ProperSet (vertexSet e) A ∧ Stage.LowSet A

/-- Forced sets are closed under subsets. -/
theorem forcedSet_mono (e : SimplexCategoryᵒᵖ) ⦃A B : Set (Stage (topVertex.{u} e))⦄ (h : A ⊆ B)
    (hB : ForcedSet e B) : ForcedSet e A :=
  ⟨Stage.properSet_mono _ h hB.1, Stage.lowSet_mono h hB.2⟩

open scoped Classical in
/-- The pairing of the low chains that are not forced. -/
noncomputable def forcedToggle (e : SimplexCategoryᵒᵖ) :
    NerveToggle (ForcedSet.{u} e) (Stage.LowSet (j := topVertex.{u} e)) :=
  have : Finite (WithTop (Idx.{u} e)) := inferInstanceAs (Finite (Option (Idx.{u} e)))
  let t := Stage.lowToggle (j := topVertex.{u} e) (vertexSet e)
  { pivot := t.pivot
    rank := t.rank
    comparable := fun hs hR hQ => t.comparable hs (Or.inr hR) fun h => hQ ⟨h, hR⟩
    exists_lt := fun hs hR hQ => t.exists_lt hs (Or.inr hR) fun h => hQ ⟨h, hR⟩
    exists_gt := fun hs hR hQ => t.exists_gt hs (Or.inr hR) fun h => hQ ⟨h, hR⟩
    insert_mem := fun hs hR hQ hp =>
      have h := t.insert_mem hs (Or.inr hR) (fun h => hQ ⟨h, hR⟩) hp
      ⟨h.1.resolve_left fun h' => hQ ⟨Stage.properSet_mono _
        (Finset.coe_subset.2 (Finset.subset_insert _ _)) h', hR⟩, h.2⟩
    erase_mem := fun hs hR hQ hp =>
      have h := t.erase_mem hs (Or.inr hR) (fun h => hQ ⟨h, hR⟩) hp
      ⟨fun h' => h.1 h'.1, h.2⟩
    rank_lt := fun ht htR htQ htp hs hsR hsQ hsp => t.rank_lt ht (Or.inr htR)
      (fun h => htQ ⟨h, htR⟩) htp hs (Or.inr hsR) (fun h => hsQ ⟨h, hsR⟩) hsp }

/-- A chain that misses a vertex is forced. -/
theorem forcedSet_of_small {v : (TopStages.{u} e).obj d} (h : TopStages.Small v) :
    ForcedSet e (Set.range v.1.obj) :=
  let ⟨c, hc⟩ := h
  ⟨Or.inl ⟨c, WithTop.coe_ne_top, fun _ ⟨k, hk⟩ hm => hc ⟨k, hk ▸ hm⟩⟩, v.2⟩

/-- A chain through a vertex is forced. -/
theorem forcedSet_of_through {c : Idx.{u} e} {v : (TopStages.{u} e).obj d}
    (h : TopStages.Through c v) : ForcedSet e (Set.range v.1.obj) :=
  ⟨Or.inr ⟨c, fun _ ⟨k, hk⟩ => hk ▸ ⟨WithTop.coe_lt_top c, h k⟩⟩, v.2⟩

/-- A forced chain misses a vertex or passes through one. -/
theorem small_or_through {v : (TopStages.{u} e).obj d} (h : ForcedSet e (Set.range v.1.obj)) :
    TopStages.Small v ∨ ∃ c, TopStages.Through c v := by
  rcases h.1 with ⟨c, hc, h'⟩ | ⟨c, h'⟩
  · obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.1 hc
    exact Or.inl ⟨c, fun ⟨k, hk⟩ => h' _ ⟨k, rfl⟩ hk⟩
  · obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.1 (h' _ ⟨0, rfl⟩).1.ne
    exact Or.inr ⟨c, fun k => (h' _ ⟨k, rfl⟩).2⟩

include hx in
/-- A boundary of fillings over an element extends. -/
theorem exists_extension [InnerFibration q] :
    ∃ z : T.Filling (op ⦋n⦌), z.element = x ∧
      ∀ (m : SimplexCategoryᵒᵖ) (φ : op ⦋n⦌ ⟶ m) (h : ¬Function.Surjective (idxMap.{u} φ)),
        z.map φ = filling U φ h := by
  classical
  let Q := chainsWith (ForcedSet.{u} (op ⦋n⦌)) (forcedSet_mono _)
  let R := chainsWith (Stage.LowSet (j := topVertex.{u} (op ⦋n⦌))) Stage.lowSet_mono
  let val (d : SimplexCategoryᵒᵖ) (v : (TopStages.{u} (op ⦋n⦌)).obj d)
      (hv : ForcedSet _ (Set.range v.1.obj)) : X.obj d :=
    if h : TopStages.Small v then value U v h
    else T.throughValue x ((small_or_through hv).resolve_left h).choose_spec
  have hsmall : ∀ d v hv (h : TopStages.Small v), val d v hv = value U v h := fun d v hv h =>
    dif_pos h
  have hthrough : ∀ d v hv c (h : TopStages.Through c v),
      val d v hv = T.throughValue x h := fun d v hv c h => by
    by_cases hs : TopStages.Small v
    · rw [hsmall d v hv hs, value_through U hx v hs h]
    · exact (dif_neg hs).trans (T.throughValue_eq x _ h)
  let f : ((NerveToggle.base (forcedSet_mono (op ⦋n⦌))
      (Stage.lowSet_mono (j := topVertex.{u} (op ⦋n⦌))) : (R : SSet.{u}).Subcomplex) : SSet.{u}) ⟶
        X :=
    { app := fun d => ↾fun v => val d v.1 v.2
      naturality := fun d d' θ => by
        ext ⟨v, hv⟩
        have hv' : ForcedSet _ (Set.range ((TopStages.{u} (op ⦋n⦌)).map θ v).1.obj) :=
          forcedSet_mono _ (Set.range_comp_subset_range θ.unop.toOrderHom _) hv
        change val d' ((TopStages _).map θ v) hv' = X.map θ (val d v hv)
        rcases small_or_through hv with hs | ⟨c, h⟩
        · refine (hsmall d' _ hv' (hs.map θ)).trans ?_
          rw [hsmall d v hv hs, value_map]
        · refine (hthrough d' _ hv' c (h.map θ)).trans ?_
          rw [hthrough d v hv c h, throughValue_map] }
  let m : TopStages.{u} (op ⦋n⦌) ⟶ K :=
    { app := fun d => ↾fun v => K.map (TopStages.maxOperator v) x.1
      naturality := fun d d' θ => by
        ext v
        change K.map (TopStages.maxOperator ((TopStages _).map θ v)) x.1 = _
        rw [TopStages.maxOperator_map, Functor.map_comp_apply]
        rfl }
  have sq : CommSq f (NerveToggle.base (forcedSet_mono (op ⦋n⦌))
      (Stage.lowSet_mono (j := topVertex.{u} (op ⦋n⦌)))).ι q m := ⟨by
    ext d ⟨v, hv⟩
    change q.app d (val d v hv) = K.map (TopStages.maxOperator v) x.1
    rcases small_or_through hv with hs | ⟨c, h⟩
    · rw [hsmall d v hv hs, proj_value U hx v hs]
    · rw [hthrough d v hv c h, proj_throughValue]⟩
  have := (forcedToggle (op ⦋n⦌)).innerAnodyneExtensions (forcedSet_mono _)
    (Stage.lowSet_mono (j := topVertex.{u} (op ⦋n⦌))) q (mem_innerFibrations q)
  have hG : ∀ d v (hv : ForcedSet _ (Set.range v.1.obj)), sq.lift.app d v = val d v hv :=
    fun d v hv => congrArg (fun ψ => ψ.app d ⟨v, hv⟩) sq.fac_left
  let z : T.Filling (op ⦋n⦌) :=
    { element := x
      hom := sq.lift
      hom_proj := fun d v => congrArg (fun ψ => ψ.app d v) sq.fac_right
      hom_through := fun d v c h =>
        (hG d v (forcedSet_of_through h)).trans (hthrough d v (forcedSet_of_through h) c h) }
  refine ⟨z, rfl, fun k φ h => Filling.ext (element_filling U hx φ h).symm
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun v => ?_)⟩
  exact (hG d _ (forcedSet_of_small (TopStages.small_push h v))).trans
    ((hsmall d _ (forcedSet_of_small (TopStages.small_push h v)) (TopStages.small_push h v)).trans (filling_eq_value U φ h v).symm)

end BoundaryFilling

/-- **Forgetting fillings is a trivial fibration.** -/
theorem trivialFibrations_toElements [InnerFibration q] :
    SSet.trivialFibrations (fillings.toElements T) := by
  change (MorphismProperty.monomorphisms SSet.{u}).rlp _
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {U τ} sq => ?_⟩
  obtain ⟨z, hzx, hz⟩ := BoundaryFilling.exists_extension U (x := SSet.yonedaEquiv τ)
    (by rw [Equiv.symm_apply_apply]; exact sq.w.symm)
  refine ⟨⟨⟨SSet.yonedaEquiv.symm (show T.fillings.obj (op ⦋n⦌) from z), ?_, ?_⟩⟩⟩
  · ext m s
    obtain ⟨φ, hφ, rfl⟩ : ∃ (φ : op ⦋n⦌ ⟶ m) (h : ¬Function.Surjective (idxMap.{u} φ)),
        bdSimplex φ h = s := by
      refine ⟨(SSet.stdSimplex.objEquiv s.1).op, fun hs => s.2 fun y => ?_, Subtype.ext ?_⟩
      · obtain ⟨a, ha⟩ := hs ⟨y⟩
        exact ⟨a.down, congrArg ULift.down ha⟩
      · exact SSet.stdSimplex.objEquiv.symm_apply_apply s.1
    exact hz m φ hφ
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hzx

end DiagramTransports

end InfinityCat
