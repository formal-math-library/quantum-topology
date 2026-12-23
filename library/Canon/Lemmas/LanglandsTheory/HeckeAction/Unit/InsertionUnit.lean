import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertedParts
import Canon.Lemmas.LanglandsSpectral.HK.Family.LastVertexExtension

/-!
# The section at the inserted position of a unit

Let a value at the position inserted be given whose pull-back along the trivial modification has
an arrow from the empty tuple with all edges coCartesian.  Then the points over parts of the lower
stages with the inserted output have a section with all edges coCartesian, with the given value
at all parts that are not empty.

## Main results

* `LanglandsTheory.InsertionData.SingleInsertion.exists_unitSection`
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory LanglandsSpectral

noncomputable section

namespace LanglandsTheory.InsertionData

open InsertionStage

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {D : InsertionData π}

/-- The larger of two points of an interval. -/
def intervalMax : (Δ[1] ⊗ Δ[1] : SSet.{w}) ⟶ Δ[1] where
  app _ := ↾fun t => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => max (stdSimplex.asOrderHom t.1 i) (stdSimplex.asOrderHom t.2 i),
      fun _ _ h => max_le_max ((stdSimplex.asOrderHom t.1).monotone h)
        ((stdSimplex.asOrderHom t.2).monotone h)⟩)
  naturality _ _ _ := rfl

/-- The empty pointed set and one point. -/
def emptyToOne : (Δ[1] : SSet.{w}) ⟶ NFin.{w} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (X₀ := FinPtd.of.{w} 0) (X₁ := FinPtd.of.{w} 1)
    (fun i => Fin.elim0 i))

/-- One point. -/
def onePoint : NFin.{w} _⦋0⦌ :=
  nerveEquiv.symm (FinPtd.of.{w} 1)

namespace SingleInsertion

variable (I : SingleInsertion D) {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} (hW : leftFibrations (lift ω β)) (u : D.forgetPoints ω ⟶ W)
  (hu : u ≫ ω = pullback.fst _ _ ≫ nerveMap (D.AvoidsInsertion.ι ⋙ D.toBaseOperation))
  (hub : u ≫ β = pullback.snd _ _ ≫ β)

open scoped Classical in
/-- Whether the parts of a point are not empty. -/
def nonemptyIndex :
    (D.droppedPoints (n := 1) OrderHom.id (I.toStages hW u hu hub) : SSet.{w}) ⟶ Δ[1] where
  app d := ↾fun z => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => if IsEmptyPart (partAt _ _ z.1 i) then 0 else 1, fun i j h => by
      dsimp only
      split_ifs with hi hj
      · exact le_rfl
      · exact Fin.zero_le _
      · rename_i hj'
        exact absurd (isEmptyPart_of_hom (((pullback.fst (nerveMap (SubOperation.toOperation
          (π := D.positions) (lowerChain (n := 1) OrderHom.id))) (I.toStages hW u hu hub)).app d
            z.1).map (homOfLE h)) hj') hi
      · exact le_rfl⟩)
  naturality {d d'} φ := by
    refine ConcreteCategory.hom_ext _ _ fun z => SSet.stdSimplex.ext _ _ fun i => ?_
    exact congrArg (fun x => if IsEmptyPart x then (0 : Fin 2) else 1) (partAt_map _ _ φ z.1 i)

/-- An empty part has nothing at its level. -/
theorem leaves_eq_empty (I : SingleInsertion D)
    {x : SubOperation D.positions (lowerChain (n := 1) OrderHom.id)}
    (hx : ¬ D.IsKept x) (he : IsEmptyPart x) : x.leaves = ∅ := by
  obtain ⟨f, l, la, h₁, h₂, r⟩ := x
  obtain ⟨rfl : l = 0, rfl : la = 1⟩ := he
  refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
  have hr : r = I.inserted := I.root_eq_inserted hx
  have h : D.drop a = some r := SubOperation.mem_leaves.1 ha
  obtain rfl := D.drop_some h
  exact Option.some_ne_none _ (h.symm.trans (hr ▸ I.drop_inserted))

/-- A part that is not empty has its output alone at its level. -/
theorem leaves_eq_singleton {x : SubOperation D.positions (lowerChain (n := 1) OrderHom.id)}
    (he : ¬ IsEmptyPart x) : x.leaves.card = 1 := by
  obtain ⟨f, l, la, h₁, h₂, r⟩ := x
  obtain rfl : l = la := level_eq_last_of_not_isEmptyPart he
  refine Finset.card_eq_one.2 ⟨r, Finset.ext fun a => SubOperation.mem_leaves.trans
    (Iff.trans ?_ Finset.mem_singleton.symm)⟩
  exact (iff_of_eq (congrArg (fun g : Fin _ → Option _ => g a = some r)
    (D.positions.map_id _))).trans
      ⟨fun h => Option.some_injective _ h, fun h => congrArg some h⟩

/-- Between parts with their output as level every position is kept. -/
theorem isSome_leavesMap {x y : SubOperation D.positions (lowerChain (n := 1) OrderHom.id)}
    (f : x ⟶ y) (hx : x.level = x.last) (hy : y.level = y.last) (hlev : x.level = y.level)
    (a : Fin x.leaves.card) : (SubOperation.leavesMap f a).isSome := by
  have hroot := D.root_eq f
  obtain ⟨fx, lx, lax, h₁, h₂, rx⟩ := x
  obtain ⟨fy, ly, lay, h₃, h₄, ry⟩ := y
  obtain rfl : lx = lax := hx
  obtain rfl : ly = lay := hy
  obtain rfl : lx = ly := hlev
  obtain rfl : ry = rx := hroot
  rw [SubOperation.leavesMap, show (lowerChain (n := 1) OrderHom.id).map (homOfLE f.level_le) = 𝟙 _
    from CategoryTheory.Functor.map_id _ _, positionMap_id, Option.bind_some, dif_pos]
  · rfl
  · exact SubOperation.mem_leaves.2 (SubOperation.mem_leaves.1
      (Finset.orderEmbOfFin_mem _ rfl a))

variable {V : I.colourPoints ω ⟶ E}
  (hV : V ≫ p = lift (pullback.snd _ _ ≫ β) (SSet.const onePoint))
  (hVc : ∀ e, IsCoCartesianEdge p (V.app (op ⦋1⦌) e))
  {Θ : Δ[1] ⊗ I.dropFibre ω ⟶ E}
  (hΘ : Θ ≫ p = lift (snd _ _ ≫ pullback.snd _ _ ≫ β) (fst _ _ ≫ emptyToOne))
  (hΘ₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫ Θ =
    I.unitMap hW u hu hub ≫ V)
  (hΘc : ∀ e, IsCoCartesianEdge p (Θ.app (op ⦋1⦌) e))

/-- The tuples of the points with the inserted output. -/
theorem toFinPtd_eq (d : SimplexCategoryᵒᵖ)
    (z : (D.droppedPoints (n := 1) OrderHom.id (I.toStages hW u hu hub) : SSet.{w}).obj d) :
    (pullback.fst _ _ ≫ nerveMap (SubOperation.toFinPtd _) : _ ⟶ NFin.{w}).app d z.1 =
      emptyToOne.app d ((I.nonemptyIndex hW u hu hub).app d z) := by
  classical
  let c : ComposableArrows FinPtd.{w} 1 := ComposableArrows.mk₁ (X₀ := FinPtd.of.{w} 0)
    (X₁ := FinPtd.of.{w} 1) (fun i => Fin.elim0 i)
  let G := (pullback.fst (nerveMap (SubOperation.toOperation
    (lowerChain (n := 1) OrderHom.id))) (I.toStages hW u hu hub)).app d z.1
  have hcard : ∀ i, (SubOperation.toFinPtd _).obj (G.obj i) =
      c.obj (stdSimplex.asOrderHom ((I.nonemptyIndex hW u hu hub).app d z) i) := fun i => by
    change FinPtd.of (G.obj i).leaves.card = c.obj (if IsEmptyPart (G.obj i) then 0 else 1)
    split_ifs with he
    · exact congrArg FinPtd.of ((congrArg Finset.card (I.leaves_eq_empty (z.2 i) he)).trans
        Finset.card_empty)
    · exact congrArg FinPtd.of (leaves_eq_singleton he)
  refine CategoryTheory.Functor.hext hcard fun i j f => ?_
  change HEq (SubOperation.leavesMap (G.map f))
    (c.map (homOfLE ((stdSimplex.asOrderHom ((I.nonemptyIndex hW u hu hub).app d z)).monotone
      f.le)))
  by_cases hi : IsEmptyPart (G.obj i)
  · have hsub : ∀ {a a' b b' : FinPtd.{w}} (g : a ⟶ b) (g' : a' ⟶ b'), a = a' → b = b' →
        a = FinPtd.of 0 → HEq g g' := by
      rintro a a' b b' g g' rfl rfl rfl
      exact heq_of_eq (funext fun x : Fin 0 => x.elim0)
    refine hsub (SubOperation.leavesMap (G.map f)) _ (hcard i) (hcard j) ?_
    exact congrArg FinPtd.of ((congrArg Finset.card (I.leaves_eq_empty (z.2 i) hi)).trans
      Finset.card_empty)
  · have hj : ¬ IsEmptyPart (G.obj j) := fun hj => hi (isEmptyPart_of_hom (G.map f) hj)
    have hlev : (G.obj i).level = (G.obj j).level :=
      le_antisymm (G.map f).level_le ((level_eq_last_of_not_isEmptyPart hj).le.trans
        ((G.map f).last_le.trans (level_eq_last_of_not_isEmptyPart hi).ge))
    have hone : ∀ {a a' b b' : FinPtd.{w}} (g : a ⟶ b) (g' : a' ⟶ b'), a = a' → b = b' →
        a = FinPtd.of 1 → b = FinPtd.of 1 → (∀ x, (g x).isSome) → (∀ x, (g' x).isSome) →
          HEq g g' := by
      rintro a a' b b' g g' rfl rfl rfl rfl h h'
      refine heq_of_eq (funext fun x => ?_)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h x)
      obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 (h' x)
      rw [hy, hy', Subsingleton.elim (α := Fin 1) y y']
    refine hone (SubOperation.leavesMap (G.map f)) _ (hcard i) (hcard j)
      (congrArg FinPtd.of (leaves_eq_singleton hi)) (congrArg FinPtd.of (leaves_eq_singleton hj))
      (isSome_leavesMap (G.map f) (level_eq_last_of_not_isEmptyPart hi)
        (level_eq_last_of_not_isEmptyPart hj) hlev) ?_
    have key : ∀ (a b : Fin 2) (hab : a ≤ b), a = 1 → b = 1 →
        ∀ x, (c.map (homOfLE hab) x).isSome := by
      rintro _ _ hab rfl rfl x
      rw [show c.map (homOfLE hab) = 𝟙 _ from c.map_id _]
      rfl
    exact key _ _ _ (if_neg hi) (if_neg hj)

include hV hVc hΘ hΘ₁ hΘc in
/-- **The section at the inserted position of a unit.** -/
theorem exists_unitSection [Quasicategory B] (hp : InnerFibration p) :
    ∃ s₀ : (D.droppedPoints (n := 1) OrderHom.id (I.toStages hW u hu hub) : SSet.{w}) ⟶ E,
      s₀ ≫ p = (D.droppedPoints OrderHom.id _).ι ≫
        partPoints.base (I.toStages hW u hu hub) (I.toPoints hW u hu hub ≫ β) _ ∧
      (∀ e, IsCoCartesianEdge p (s₀.app (op ⦋1⦌) e)) ∧
      ∀ (d : SimplexCategoryᵒᵖ) z, (∀ i, ¬ IsEmptyPart (partAt _ _ z.1 i)) →
        s₀.app d z = (I.toColour (I.toPoints_ω hW u hu hub) ≫ V).app d z := by
  have := quasicategory_tensor_NFin B
  have := hp
  let Y : SSet.{w} := (D.droppedPoints (n := 1) OrderHom.id (I.toStages hW u hu hub) : SSet.{w})
  let R : Y ⟶ I.colourPoints ω := I.toColour (I.toPoints_ω hW u hu hub)
  let lam : Y ⟶ Δ[1] := I.nonemptyIndex hW u hu hub
  let Z : Y.Subcomplex := I.emptyPartPoints hW u hu hub
  let Y₁ : Y.Subcomplex :=
    { obj := fun d => {z | ∀ i, ¬ IsEmptyPart (partAt _ _ z.1 i)}
      map := fun {d d'} φ z hz i =>
        (congrArg (fun x => ¬ IsEmptyPart x) (partAt_map _ _ φ z.1 i)).mpr (hz _) }
  let w₁ : Y ⟶ E := R ≫ V
  let v : Δ[1] ⊗ Y ⟶ B ⊗ NFin.{w} := lift (snd _ _ ≫ R ≫ pullback.snd _ _ ≫ β)
    (lift (fst _ _) (snd _ _ ≫ lam) ≫ intervalMax ≫ emptyToOne)
  have hlam : ∀ {d : SimplexCategoryᵒᵖ} (z : Y.obj d) i,
      (IsEmptyPart (partAt _ _ z.1 i) → stdSimplex.asOrderHom (lam.app d z) i = (0 : Fin 2)) ∧
        (¬ IsEmptyPart (partAt _ _ z.1 i) →
          stdSimplex.asOrderHom (lam.app d z) i = (1 : Fin 2)) := fun z i =>
    ⟨fun h => if_pos h, fun h => if_neg h⟩
  have hone : ∀ {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{w}).obj d),
      (∀ i, stdSimplex.asOrderHom t i = 1) →
      emptyToOne.app d t = (SSet.const onePoint : Δ[1] ⟶ NFin.{w}).app d t := fun {d} t ht => by
    have et : t = (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
      (Δ[1] : SSet.{w}) ⟶ Δ[1]).app d t := SSet.stdSimplex.ext _ _ fun i => ht i
    refine (congrArg (emptyToOne.app d) et).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (show
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[1] : SSet.{w}) ⟶ Δ[1]) ≫
        emptyToOne = SSet.const _ from SSet.const_comp _ _) d) t).trans ?_
    exact congrArg (fun x : NFin.{w} _⦋0⦌ => (SSet.const x : Δ[1] ⟶ NFin.{w}).app d t)
      (ComposableArrows.ext₀ rfl)
  have hw : ∀ {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{w}).obj d) (z : Y.obj d),
      (∀ i, stdSimplex.asOrderHom t i = 1 ∨ ¬ IsEmptyPart (partAt _ _ z.1 i)) →
      p.app d (w₁.app d z) = v.app d (t, z) := fun {d} t z h => by
    have hwp : w₁ ≫ p = R ≫ lift (pullback.snd _ _ ≫ β) (SSet.const onePoint) :=
      (Category.assoc _ _ _).trans (congrArg (R ≫ ·) hV)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hwp d) z).trans ?_
    refine Prod.ext rfl ?_
    exact (hone (intervalMax.app d (t, lam.app d z)) fun i => le_antisymm (Fin.le_last (n := 1) _)
      ((h i).elim (fun h => le_max_of_le_left h.ge)
        fun h => le_max_of_le_right ((hlam z i).2 h).ge)).symm
  have hbase : I.toDropFibre hW u hu hub ≫ pullback.snd _ _ ≫ β =
      (I.emptyPartPoints hW u hu hub).ι ≫ R ≫ pullback.snd _ _ ≫ β := by
    rw [← Category.assoc _ R, ← toDropFibre_unitMap, Category.assoc, unitMap,
      pullback.lift_snd_assoc, Category.assoc, I.carry_β, SSet.ι₁_fst_assoc]
  obtain ⟨K, hKZ, hKY⟩ := exists_desc_sup (Z.preimage (snd (Δ[1] : SSet.{w}) Y))
    (Y₁.preimage (snd (Δ[1] : SSet.{w}) Y))
    (lift (Subfunctor.ι _ ≫ fst _ _)
      (Subcomplex.lift (Subfunctor.ι _ ≫ snd _ _) (B := Z) (by
        rintro d _ ⟨z, rfl⟩; exact z.2) ≫ I.toDropFibre hW u hu hub) ≫ Θ)
    (Subfunctor.ι _ ≫ snd _ _ ≫ w₁)
    fun d z h h' => absurd (h 0) (h' 0)
  let A : Y.Subcomplex := Z ⊔ Y₁
  have hA : ∀ b : Y _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    by_cases h : IsEmptyPart (partAt _ _ b.1 0)
    · exact Or.inl fun i => by rwa [Subsingleton.elim (α := Fin 1) i 0]
    · exact Or.inr fun i => by rwa [Subsingleton.elim (α := Fin 1) i 0]
  let g : Δ[1] ⊗ (A : SSet.{w}) ⟶ E := Subcomplex.lift (Δ[1] ◁ A.ι)
    (B := Z.preimage (snd (Δ[1] : SSet.{w}) Y) ⊔ Y₁.preimage (snd (Δ[1] : SSet.{w}) Y))
    (by rintro d _ ⟨x, rfl⟩; exact x.2.2) ≫ K
  have hgY : ∀ {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{w}).obj d) (z : (A : SSet.{w}).obj d),
      z.1 ∈ Y₁.obj d → g.app d (t, z) = w₁.app d z.1 := fun {d} t z h => hKY d (t, z.1) h
  have hgZ : ∀ {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{w}).obj d) (z : (A : SSet.{w}).obj d)
      (h : z.1 ∈ Z.obj d), g.app d (t, z) =
        Θ.app d (t, (I.toDropFibre hW u hu hub).app d ⟨z.1, h⟩) :=
    fun {d} t z h => hKZ d (t, z.1) h
  obtain ⟨l, hlA, hl₁, hlv⟩ := exists_lift_homotopy_one (p := p) A hA g w₁ v (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
      rcases z.2 with hz | hz
      · refine (hgZ _ z hz).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hΘ₁ d)
          ((I.toDropFibre hW u hu hub).app d ⟨z.1, hz⟩)).trans ?_
        exact congrArg (V.app d) (ConcreteCategory.congr_hom (NatTrans.congr_app
          (I.toDropFibre_unitMap hW u hu hub) d) ⟨z.1, hz⟩)
      · exact hgY _ z hz)
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨t, z⟩ => ?_
      rcases z.2 with hz | hz
      · refine (congrArg (p.app d) (hgZ t z hz)).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hΘ d) _).trans ?_
        refine Prod.ext ?_ (congrArg (emptyToOne.app d) (SSet.stdSimplex.ext _ _ fun i => ?_))
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app hbase d) ⟨z.1, hz⟩
        · exact (max_eq_left (((hlam z.1 i).1 (hz i)).le.trans (Fin.zero_le _))).symm
      · exact (congrArg (p.app d) (hgY t z hz)).trans (hw t z.1 fun i => Or.inr (hz i)))
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z =>
      hw _ z fun i => Or.inl rfl)
    (fun m b _ hbA => by
      let b₀ : Y _⦋0⦌ := Y.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b
      have hb₀ : b₀ ∈ Y₁.obj _ := fun i hi => hbA (Or.inl fun j => isEmptyPart_of_hom
        (((pullback.fst (nerveMap (SubOperation.toOperation (π := D.positions)
          (lowerChain (n := 1) OrderHom.id))) (I.toStages hW u hu hub)).app _ b.1).map
            (homOfLE (Fin.le_last j)))
        ((congrArg IsEmptyPart (partAt_map _ _ _ b.1 i)).mp hi))
      refine ⟨(Edge.InvStruct.invStructId (w₁.app _ b₀)).ofEq ?_⟩
      refine Eq.symm ((SSet.yonedaEquiv_comp _ g).trans ((congrArg (fun z => g.app _ z)
        (yonedaEquiv_lift_id_const _)).trans ?_))
      exact (hgY _ ((A : SSet.{w}).σ 0 ⟨b₀, hA b₀⟩) (Y₁.map (SimplexCategory.σ 0).op hb₀)).trans (σ_naturality_apply w₁ 0 b₀))
  have hlA' : ∀ {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{w}).obj d) (z : Y.obj d)
      (h : z ∈ A.obj d), l.app d (t, z) = g.app d (t, ⟨z, h⟩) := fun {d} t z h =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hlA d)
      ((t, ⟨z, h⟩) : (Δ[1] ⊗ (A : SSet.{w})).obj d)
  let t₀ : (Δ[1] : SSet.{w}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
  refine ⟨lift (SSet.const t₀) (𝟙 Y) ≫ l, ?_, fun e => ?_, fun d z hz => ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hlv d) _).trans (Prod.ext ?_ ?_)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (· ≫ β)
        (I.toColour_snd (θ := OrderHom.id) (I.toPoints_ω hW u hu hub))) d) z
    · refine Eq.trans ?_ (I.toFinPtd_eq hW u hu hub d z).symm
      exact congrArg (emptyToOne.app d) (SSet.stdSimplex.ext _ _ fun i =>
        max_eq_right (Fin.zero_le _))
  · have hvert : ∀ u₀ : Y _⦋0⦌, l.app _ (stdSimplex.objEquiv.symm (𝟙 _), Y.σ 0 u₀) =
        g.app _ (stdSimplex.objEquiv.symm (𝟙 _), (A : SSet.{w}).σ 0 ⟨u₀, hA u₀⟩) := fun u₀ =>
      hlA' _ _ _
    have htop : ∀ e' : Y _⦋1⦌, IsCoCartesianEdge p
        (l.app _ ((Δ[1] : SSet.{w}).σ 0 (stdSimplex.obj₀Equiv.symm (1 : Fin 2)), e')) := fun e' => by
      rw [show l.app _ ((Δ[1] : SSet.{w}).σ 0 (stdSimplex.obj₀Equiv.symm (1 : Fin 2)), e') =
        w₁.app _ e' from (congrArg (fun t => l.app _ (t, e')) (InfinityCat.const_app_one
          _ e').symm).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hl₁ (op ⦋1⦌)) e')]
      exact hVc _
    rw [show (lift (SSet.const t₀) (𝟙 Y) ≫ l).app _ e =
      l.app _ ((Δ[1] : SSet.{w}).σ 0 t₀, e) from
        congrArg (fun t => l.app _ (t, e)) (InfinityCat.const_app_one (A := Y) t₀ e)]
    by_cases he : IsEmptyPart (partAt _ _ e.1 1)
    · have hz : e ∈ Z.obj _ := fun i => isEmptyPart_of_hom
        (((pullback.fst (nerveMap (SubOperation.toOperation (π := D.positions)
          (lowerChain (n := 1) OrderHom.id))) (I.toStages hW u hu hub)).app _ e.1).map
            (homOfLE (Fin.le_last (n := 1) i))) he
      rw [hlA' _ e (Or.inl hz), hgZ _ ⟨e, Or.inl hz⟩ hz]
      exact hΘc _
    refine isCoCartesianEdge_end_zero hp l e ?_ ?_ (htop e)
    · rw [hvert]
      rcases hA (Y.δ 1 e) with h | h
      · exact (congrArg (IsCoCartesianEdge p) (hgZ (stdSimplex.objEquiv.symm (𝟙 _))
          ((A : SSet.{w}).σ 0 ⟨Y.δ 1 e, hA _⟩) (Z.map (SimplexCategory.σ 0).op h))).mpr (hΘc _)
      · exact (congrArg (IsCoCartesianEdge p) (hgY (stdSimplex.objEquiv.symm (𝟙 _))
          ((A : SSet.{w}).σ 0 ⟨Y.δ 1 e, hA _⟩) (Y₁.map (SimplexCategory.σ 0).op h))).mpr (hVc _)
    · rw [hvert]
      have h : Y.δ 0 e ∈ Y₁.obj _ := fun i hi => he (by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact (congrArg IsEmptyPart (partAt_map _ _ _ e.1 0)).mp hi)
      refine (congrArg E.IsInvertibleEdge ((hgY (stdSimplex.objEquiv.symm (𝟙 _))
        ((A : SSet.{w}).σ 0 ⟨Y.δ 0 e, hA _⟩) (Y₁.map (SimplexCategory.σ 0).op h)).trans
          (σ_naturality_apply w₁ 0 (Y.δ 0 e)))).mpr ?_
      exact ⟨(Edge.InvStruct.invStructId (w₁.app _ (Y.δ 0 e))).ofEq rfl⟩
  · refine (hlA' _ z (Or.inr hz)).trans ?_
    exact hgY _ _ hz

end SingleInsertion

end LanglandsTheory.InsertionData

end
