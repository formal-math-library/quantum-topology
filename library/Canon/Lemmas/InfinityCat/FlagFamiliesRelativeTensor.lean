import Canon.Lemmas.InfinityCat.FlagFamiliesColimits
import Canon.Lemmas.InfinityCat.GoodOfCompatible
import Canon.Lemmas.InfinityCat.PluralFamilies

/-!
# A bar construction whose colimit a tensor product does not preserve

In the flagged sets with one tensor product the two points of `Bool`, with its diagonal as
comultiplication, form an algebra, and each of the two points is a module over it.  All values of
the bar construction of this pair are inhabited unflagged types, and its colimit, the type of
the points on which the faces agree, is empty.  Tensoring with the flagged point keeps only
whether a type is inhabited, so it sends the colimit cocone to a cocone that is not a colimit
cocone: these relative tensor products are not good, though the colimits of all bar
constructions exist.

## Main results

* `InfinityCat.FlagFam.pairAlg`: the pair of modules.
* `InfinityCat.FlagFam.not_hasGoodRelativeTensorProducts_deltaProj`: the flagged sets with one
  tensor product do not have good relative tensor products.
-/

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- In a pullback square, let `s`, `c` be vertices of the base of the left-hand map with images
`v`, `w`.  Isomorphisms of the fibres induced by the top map turn every functor associated to
the image of an edge from `s` to `c` into one associated to the edge. -/
theorem exists_fibre_isos_isAssociatedFunctor {X' X S' S : SSet.{1}} {t : X' ⟶ X} {p' : X' ⟶ S'}
    {p : X ⟶ S} {g : S' ⟶ S} (sq : IsPullback t p' p g) {s c : S' _⦋0⦌} {v w : S _⦋0⦌}
    (hs : g.app _ s = v) (hc : g.app _ c = w) :
    ∃ (e₂ : (fibre p' s : SSet.{1}) ≅ (fibre p v : SSet.{1}))
      (e₁ : (fibre p' c : SSet.{1}) ≅ (fibre p w : SSet.{1})),
      e₁.hom ≫ (fibre p w).ι = (fibre p' c).ι ≫ t ∧
        ∀ (f : Edge s c) (f' : Edge v w), g.app _ f.edge = f'.edge →
          ∀ F, IsAssociatedFunctor p f' F →
            IsAssociatedFunctor p' f (e₂.hom ≫ F ≫ e₁.inv) := by
  subst hs hc
  refine ⟨fibreIsoOfIsPullback sq s, fibreIsoOfIsPullback sq c,
    fibreIsoOfIsPullback_hom_ι sq c, fun f f' hf F hF => ?_⟩
  obtain rfl : f' = f.map g := Edge.ext hf.symm
  exact hF.of_isPullback sq f

namespace FlagFam

open PluralFam (lower upper cellAt le_of_cut_eq_some lower_upper_eq_of_cut_eq_some
  isActive_barOver_map)

/-! ### Tensoring with the flagged point -/

/-- The product of two flagged sets. -/
noncomputable def prodFunctor : (Fin 2 → FlagType) ⥤ FlagType where
  obj A := ⟨∃ i, (A i).flag, ∀ i, (A i).mem⟩
  map {A B} φ := show (⟨∃ i, (A i).flag, ∀ i, (A i).mem⟩ : FlagType) ⟶
      ⟨∃ i, (B i).flag, ∀ i, (B i).mem⟩ from
    ⟨exists_congr fun i => (φ i).flag_iff,
      fun b => Squash.pi fun i => Squash.cast (fun h => ⟨i, h⟩) ((φ i).map (b i))⟩
  map_id A := FlagType.hom_ext fun b => Squash.pi_mk b
  map_comp {A B C} φ ψ := FlagType.hom_ext fun c => by
    choose b hb using fun i => Squash.exists_eq_mk ((ψ i).map (c i))
    choose a ha using fun i => Squash.exists_eq_mk ((φ i).map (b i))
    have h₁ : ∀ i, (φ i ≫ ψ i).map (c i) = Squash.mk (a i) := fun i => by
      rw [FlagType.comp_map, hb i, Squash.bind_mk, ha i]
      rfl
    rw [FlagType.comp_map]
    change Squash.pi (fun i => Squash.cast _ ((φ i ≫ ψ i).map (c i))) =
      Squash.bind _ _ (Squash.pi fun i => Squash.cast _ ((ψ i).map (c i)))
    simp only [h₁, hb, Squash.cast_mk, Squash.pi_mk, Squash.bind_mk, ha]

/-- The morphism from a pair to its product. -/
noncomputable def prodHom (A : Fin 2 → FlagType) : (fam 2).obj A ⟶ single.obj (prodFunctor.obj A) :=
  ⟨FinPtd.fold.{1} 2,
    fun _ => ⟨fun ⟨i, hi⟩ => ⟨i, congrArg some (Subsingleton.elim (α := Fin 1) _ _), hi⟩,
      fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩,
    fun i _ _ y => Squash.mk (y i)⟩

/-- The morphisms from the pairs to their products. -/
noncomputable def prodTransformation : fam 2 ⟶ prodFunctor ⋙ single where
  app := prodHom
  naturality A B φ := by
    refine hom_ext (funext fun j => (Option.bind_fun_some _).symm) fun i j h h' y => ?_
    refine (compMap_eq ((fam 2).map φ) (prodHom B) h rfl h y).trans
      ((compMap_eq (prodHom A) (single.map (prodFunctor.map φ)) h' h rfl y).trans ?_).symm
    choose a ha using fun k : Fin 2 => Squash.exists_eq_mk ((φ k).map (y k))
    have hpi : (prodFunctor.map φ).map y = Squash.mk a := by
      change Squash.pi (fun k : Fin 2 =>
        Squash.cast (Q := ∃ l, (B l).flag) (fun h => ⟨k, h⟩) ((φ k).map (y k))) = _
      simp only [ha, Squash.cast_mk, Squash.pi_mk]
      rfl
    change Squash.bind (P := ∃ l, (B l).flag) (fun h => h) (fun v : ∀ k : Fin 2, (A k).mem =>
      (Squash.mk (v i) : Squash (∃ l, (B l).flag) (A i).mem)) ((prodFunctor.map φ).map y) =
        Squash.cast (Q := ∃ l, (B l).flag) (fun h => ⟨i, h⟩) ((φ i).map (y i))
    rw [hpi]
    erw [ha i]
    rfl

/-- The morphisms to the products lie over the map that keeps both points. -/
theorem transformationFunctor_prodTransformation_comp_index :
    transformationFunctor prodTransformation ⋙ index =
      CategoryTheory.Prod.fst (Fin 2) (Fin 2 → FlagType) ⋙
        ComposableArrows.mk₁ (FinPtd.fold.{1} 2) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨k, X⟩
    fin_cases k <;> rfl
  · rintro ⟨k, X⟩ ⟨l, Y⟩ ⟨f, g⟩
    fin_cases k <;> fin_cases l
    · exact heq_of_eq rfl
    · exact heq_of_eq (funext fun a => Option.bind_fun_some (FinPtd.fold.{1} 2 a))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq rfl

/-- Taking the product of a pair is a functor associated to the edge that keeps both points. -/
theorem isAssociatedFunctor_prodFunctor :
    IsAssociatedFunctor proj (NFin.fold 2)
      ((fibreIso 2).inv ≫ nerveMap prodFunctor ≫ underlyingIso.hom) :=
  isAssociatedFunctor_of_transformation index (FinPtd.fold.{1} 2) prodFunctor prodTransformation
    (fibreIso 2) (fibreIso_hom_ι 2) underlyingIso underlyingIso_hom_ι
    transformationFunctor_prodTransformation_comp_index fun _ =>
      isCoCartesianEdge_of_bijective _ (fun _ y i => y i.1) (fun _ _ _ _ => rfl) fun _ =>
        ⟨fun _ _ h => funext fun i =>
          congrFun h ⟨i, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩,
        fun x => ⟨fun i => x ⟨i, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩,
          funext fun _ => rfl⟩⟩

/-- The flagged point. -/
def flagPoint : FlagType :=
  ⟨True, PUnit⟩

/-- The pairs with the flagged point in the second place. -/
def withPoint : FlagType ⥤ (Fin 2 → FlagType) where
  obj A i := if i = 0 then A else flagPoint
  map {A B} φ i := if h : i = 0 then
    eqToHom (if_pos h) ≫ φ ≫ eqToHom (if_pos h).symm else eqToHom ((if_neg h).trans (if_neg h).symm)
  map_id A := funext fun i => by
    by_cases h : i = 0 <;> simp [h]
  map_comp φ ψ := funext fun i => by
    by_cases h : i = 0 <;> simp [h]

/-- Tensoring with the flagged point on the right. -/
noncomputable abbrev tensorPoint : FlagType ⥤ FlagType :=
  withPoint ⋙ prodFunctor

/-! ### The pair of modules -/

/-- The points of `Bool` allowed on the interval `[a, b]` of `[2]`: none is needed unless the
interval contains `1`; at an interval that begins at `0` the point is `true`, at one that ends
at `2` it is `false`. -/
def Val (a b : Fin 3) : Type :=
  {x : PLift (a ≤ 1 ∧ 1 ≤ b) → Bool //
    (a = 0 → ∀ h, x h = true) ∧ (b = 2 → ∀ h, x h = false)}

/-- The restriction to a smaller interval. -/
def Val.res {a b a' b' : Fin 3} (ha : a' ≤ a) (hb : b ≤ b') (x : Val a' b') : Val a b :=
  ⟨fun h => x.1 ⟨ha.trans h.down.1, h.down.2.trans hb⟩,
    fun h0 _ => x.2.1 (le_antisymm (ha.trans h0.le) (Fin.zero_le _)) _,
    fun h2 _ => x.2.2 (le_antisymm (Fin.le_last _) (h2.ge.trans hb)) _⟩

/-- The restriction to an equal interval is a bijection. -/
theorem Val.res_bijective {a b a' b' : Fin 3} (ha : a' = a) (hb : b = b') :
    Function.Bijective (Val.res ha.le hb.le) := by
  subst ha hb
  exact Function.bijective_id

/-- The values at an interval with at most two vertices are inhabited. -/
theorem nonempty_val {a b : Fin 3} (h : (b : ℕ) ≤ a + 1) : Nonempty (Val a b) :=
  ⟨⟨fun _ => decide (a = 0), fun h0 _ => decide_eq_true h0,
    fun h2 _ => decide_eq_false fun h0 => by simp [h0, h2] at h⟩⟩

/-- The unflagged type at a cell of an object over `[2]`. -/
abbrev valType (X : Over (DeltaN.of.{1} DeltaN.two))
    (i : Fin (DeltaN.numCells X.left.shape)) : FlagType :=
  ⟨False, Val (lower X i) (upper X i)⟩

/-- The unflagged types at the cells, with the restrictions. -/
def pairFam : (Over (DeltaN.of.{1} DeltaN.two))ᵒᵖ ⥤ FlagFam where
  obj X := ⟨DeltaN.numCells X.unop.left.shape, valType X.unop⟩
  map {X Y} g := ⟨(DeltaN.cut 1).map g.unop.left.op, fun _ => ⟨False.elim, fun ⟨_, _, h⟩ => h⟩,
    fun _ _ h y => Squash.mk
      (Val.res (le_of_cut_eq_some g.unop h).1 (le_of_cut_eq_some g.unop h).2 y)⟩
  map_id X := hom_ext ((DeltaN.cut 1).map_id (op X.unop.left)) fun i j h h' y => by
    cases h'
    rfl
  map_comp {X Y Z} g g' := hom_ext ((DeltaN.cut 1).map_comp g.unop.left.op g'.unop.left.op)
    fun i k h h' y => by
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (exists_of_bind_eq_some h')
      have hjk : (DeltaN.cut 1).map g'.unop.left.op j = some k := by
        have := h'
        change ((DeltaN.cut 1).map g.unop.left.op i).bind _ = some k at this
        rw [show (DeltaN.cut 1).map g.unop.left.op i = some j from hj] at this
        exact this
      exact (compMap_eq _ _ h' hj hjk y).symm

/-- The pair of modules as a functor on the cellular objects over `[2]`. -/
def pairCell : (DeltaN.CellOver.{1} DeltaN.two)ᵒᵖ ⥤ FlagFam :=
  (DeltaN.cellular DeltaN.two).ι.op ⋙ pairFam

/-- The two points of `Bool` as a pair of modules over `Bool`. -/
noncomputable def pairAlg :
    NDelta.cellOver.{1} DeltaN.two ⟶ pullback proj (NDelta.cut.{1} 1) :=
  isPullback_deltaProj.lift (nerveMap pairCell) (NDelta.cellOverProj DeltaN.two) rfl

/-- The families of the pair of modules. -/
theorem pairAlg_fst : pairAlg ≫ pullback.fst proj (NDelta.cut.{1} 1) = nerveMap pairCell :=
  isPullback_deltaProj.lift_fst _ _ _

/-- The pair of modules lies over the base. -/
theorem pairAlg_snd : pairAlg ≫ deltaProj = NDelta.cellOverProj DeltaN.two :=
  isPullback_deltaProj.lift_snd _ _ _

/-- The pair of modules is an algebra. -/
theorem isDeltaAlg_pairAlg : IsDeltaAlg (NDelta.cellOverProj DeltaN.two) deltaProj pairAlg := by
  refine ⟨pairAlg_snd, fun e _ hin => ?_⟩
  obtain ⟨c, c', g, rfl⟩ := ComposableArrows.mk₁_surjective e
  apply IsCoCartesianEdge.of_isPullback isPullback_deltaProj
  have h1 : (pullback.fst proj (NDelta.cut.{1} 1)).app _
      (pairAlg.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
      ComposableArrows.mk₁ (pairCell.map g) :=
    (congrArg (fun φ : NDelta.cellOver.{1} DeltaN.two ⟶ nerve FlagFam =>
      φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) pairAlg_fst).trans (nerveMap_app_mk₁ pairCell g)
  rw [h1]
  let w := (DeltaN.cellular DeltaN.two).ι.map g.unop
  have hw : DeltaN.IsInert w.left := hin
  refine isCoCartesianEdge_of_bijective _
    (fun _ y i => Val.res (le_of_cut_eq_some w i.2).1 (le_of_cut_eq_some w i.2).2 y)
    (fun _ _ _ _ => rfl) fun j => ?_
  change Fin (DeltaN.numCells c'.unop.obj.left.shape) at j
  obtain ⟨i, hi, hi'⟩ := DeltaN.existsUnique_cut_map_eq_some_of_isInert hw j
  have heq := lower_upper_eq_of_cut_eq_some w hw hi
  have hbij := Val.res_bijective heq.1 heq.2
  refine ⟨fun y y' h => hbij.1 (congrFun h ⟨i, hi⟩), fun x => ?_⟩
  obtain ⟨y, hy⟩ := hbij.2 (x ⟨i, hi⟩)
  refine ⟨y, funext fun k => ?_⟩
  obtain ⟨k, hk⟩ := k
  obtain rfl : k = i := hi' k hk
  exact hy

/-! ### The bar construction -/

/-- The cell of the target over a cell, for a morphism of the bar construction. -/
def barCellMap {X Y : (DeltaN.{1} 1)ᵒᵖ} (f : X ⟶ Y)
    (i : Fin (DeltaN.numCells (DeltaN.barOverObj X.unop).left.shape)) :
    {j // (DeltaN.cut 1).map (DeltaN.barOver.map f.unop).left.op i = some j} :=
  ⟨_, (Option.some_get (Option.ne_none_iff_isSome.1
    (DeltaN.cut_map_ne_none_of_isActive (isActive_barOver_map f.unop) i))).symm⟩

/-- The map of the products over the cells of the bar construction. -/
def pushedMap {X Y : (DeltaN.{1} 1)ᵒᵖ} (f : X ⟶ Y)
    (y : ∀ j, (valType (DeltaN.barOverObj Y.unop) j).mem)
    (i : Fin (DeltaN.numCells (DeltaN.barOverObj X.unop).left.shape)) :
    (valType (DeltaN.barOverObj X.unop) i).mem :=
  Val.res (le_of_cut_eq_some (DeltaN.barOver.map f.unop) (barCellMap f i).2).1
    (le_of_cut_eq_some (DeltaN.barOver.map f.unop) (barCellMap f i).2).2 (y (barCellMap f i).1)

/-- The map of the products at a cell, computed at the cell over it. -/
theorem pushedMap_eq {X Y : (DeltaN.{1} 1)ᵒᵖ} (f : X ⟶ Y)
    (y : ∀ j, (valType (DeltaN.barOverObj Y.unop) j).mem)
    {i : Fin (DeltaN.numCells (DeltaN.barOverObj X.unop).left.shape)}
    {j : Fin (DeltaN.numCells (DeltaN.barOverObj Y.unop).left.shape)}
    (h : (DeltaN.cut 1).map (DeltaN.barOver.map f.unop).left.op i = some j) :
    pushedMap f y i = Val.res (le_of_cut_eq_some (DeltaN.barOver.map f.unop) h).1
      (le_of_cut_eq_some (DeltaN.barOver.map f.unop) h).2 (y j) := by
  obtain rfl : (barCellMap f i).1 = j := Option.some.inj ((barCellMap f i).2.symm.trans h)
  rfl

/-- The simplicial flagged set of the bar construction: at `[a]` the product of the types at
the cells of `[a + 2]`. -/
def pushed : (DeltaN.{1} 1)ᵒᵖ ⥤ FlagType where
  obj X := ⟨False, ∀ i, (valType (DeltaN.barOverObj X.unop) i).mem⟩
  map {X Y} f := show (⟨False, _⟩ : FlagType) ⟶ ⟨False, _⟩ from
    ⟨Iff.rfl, fun y => Squash.mk (pushedMap f y)⟩
  map_id X := FlagType.hom_ext fun y => congrArg Squash.mk (funext fun i => by
    refine (pushedMap_eq (𝟙 X) y ?_).trans (Subtype.ext rfl)
    have h : DeltaN.barOver.map (𝟙 X : X ⟶ X).unop = 𝟙 _ := DeltaN.barOver.map_id _
    rw [h]
    exact congrFun ((DeltaN.cut 1).map_id (op (DeltaN.barOverObj X.unop).left)) i)
  map_comp {X Y Z} f g := FlagType.hom_ext fun z => congrArg Squash.mk (funext fun i => by
    obtain ⟨j, hj⟩ := barCellMap f i
    obtain ⟨k, hk⟩ := barCellMap g j
    refine (pushedMap_eq (f ≫ g) z (j := k) ?_).trans ?_
    · have h : DeltaN.barOver.map (f ≫ g).unop =
          DeltaN.barOver.map g.unop ≫ DeltaN.barOver.map f.unop :=
        DeltaN.barOver.map_comp _ _
      rw [h]
      refine (congrFun ((DeltaN.cut 1).map_comp (DeltaN.barOver.map f.unop).left.op
        (DeltaN.barOver.map g.unop).left.op) i).trans ?_
      change ((DeltaN.cut 1).map (DeltaN.barOver.map f.unop).left.op i).bind _ = _
      rw [hj]
      exact hk
    · exact ((pushedMap_eq f _ hj).trans (congrArg _ (pushedMap_eq g z hk))).symm)

/-- The morphism from a value of the bar construction to its product. -/
def pushHomApp (X : (DeltaN.{1} 1)ᵒᵖ) :
    pairFam.obj (op (DeltaN.barOverObj X.unop)) ⟶ single.obj (pushed.obj X) :=
  ⟨fun _ => some (0 : Fin 1), fun _ => ⟨False.elim, fun ⟨_, _, h⟩ => h⟩,
    fun i _ _ y => Squash.mk (y i)⟩

/-- The morphisms from the values of the bar construction to their products. -/
def pushHom : DeltaN.bar.{1}.op ⋙ pairCell ⟶ pushed ⋙ single where
  app := pushHomApp
  naturality X Y f := by
    refine hom_ext (funext fun i => ?_) fun i j h h' y => ?_
    · change ((DeltaN.cut 1).map (DeltaN.barOver.map f.unop).left.op i).bind
        (fun _ => some (0 : Fin 1)) = some (0 : Fin 1)
      rw [(barCellMap f i).2]
      rfl
    · refine (compMap_eq ((DeltaN.bar.{1}.op ⋙ pairCell).map f) (pushHomApp Y) h (barCellMap f i).2
        (congrArg some (Subsingleton.elim (α := Fin 1) _ _)) y).trans
          ((compMap_eq (pushHomApp X) (single.map (pushed.map f)) h'
            (congrArg some (Subsingleton.elim (α := Fin 1) _ _)) rfl y).trans ?_).symm
      exact congrArg Squash.mk (pushedMap_eq f y (barCellMap f i).2).symm

/-- The morphisms to the products lie over the active morphisms from `[1]`. -/
theorem transformationFunctor_pushHom_comp_index :
    transformationFunctor pushHom ⋙ index =
      transformationFunctor PropFam.barEnds.{1} ⋙ DeltaN.cut 1 := by
  have hends : ∀ (X : (DeltaN.{1} 1)ᵒᵖ)
      (i : Fin (DeltaN.numCells (DeltaN.barOverObj X.unop).left.shape)),
      (DeltaN.cut 1).map (PropFam.barEnds.app X) i = some (0 : Fin 1) := fun X i => by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1
      (DeltaN.cut_map_ne_none_of_isActive (f := (PropFam.barEnds.app X).unop)
        (fun _ => ⟨rfl, rfl⟩) i)
    exact hj.trans (congrArg some (Fin.ext (Nat.lt_one_iff.1
      (j.isLt.trans_eq (DeltaN.numCells_corolla.{1} 1)))))
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨k, X⟩
    fin_cases k <;> rfl
  · rintro ⟨k, X⟩ ⟨l, Y⟩ ⟨f, g⟩
    fin_cases k <;> fin_cases l
    · exact heq_of_eq rfl
    · refine heq_of_eq (funext fun i => ?_)
      refine Eq.trans ?_ ((congrFun ((DeltaN.cut 1).map_comp (PropFam.barEnds.app X) (𝟙 _)) i).trans
        ((congrArg (fun o : Option _ => o.bind ((DeltaN.cut 1).map (𝟙 _))) (hends X i)).trans
          (congrFun ((DeltaN.cut 1).map_id (op (DeltaN.corolla.{1} 1))) _))).symm
      rfl
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · refine heq_of_eq ?_
      change _ = (DeltaN.cut 1).map (𝟙 (op (DeltaN.corolla.{1} 1)))
      refine Eq.trans ?_ ((DeltaN.cut 1).map_id (op (DeltaN.corolla.{1} 1))).symm
      funext a
      rfl

/-- Every value of the bar construction is inhabited. -/
theorem nonempty_pushed (X : (DeltaN.{1} 1)ᵒᵖ) : Nonempty (pushed.obj X).mem :=
  ⟨fun _ => (nonempty_val ((DeltaN.bar.obj X.unop).property 0 _)).some⟩

/-- The vertex of a cocone under the bar construction has an empty type. -/
theorem isEmpty_of_cocone (c : Cocone pushed) : IsEmpty c.pt.mem := by
  refine ⟨fun y => ?_⟩
  let o : (DeltaN.{1} 1)ᵒᵖ := op (DeltaN.of.{1} fun _ => ⦋0⦌)
  let one : DeltaN.{1} 1 := DeltaN.of fun _ => ⦋1⦌
  obtain ⟨r, hr⟩ := Squash.exists_eq_mk ((c.ι.app o).map y)
  have hmap : ∀ v : ∀ k, Fin ((one.shape k).len + 1), (c.ι.app (op one)).map y =
      Squash.cast (fun h => ((c.ι.app o).flag_iff).2 h)
        (Squash.mk (pushedMap (TypeFam.vert one v).op r)) := fun v => by
    have h := congrArg (fun φ : pushed.obj (op one) ⟶ c.pt => φ.map y)
      (c.w (TypeFam.vert one v).op)
    refine h.symm.trans ?_
    rw [FlagType.comp_map, hr]
    rfl
  have key := (hmap fun _ => (1 : Fin 2)).symm.trans (hmap fun _ => (0 : Fin 2))
  have hnf : ¬ c.pt.flag := fun h => (c.ι.app o).flag_iff.1 h
  have hval := ((Squash.mk_eq_mk_iff _ _).1 key).resolve_right hnf
  have h₁ := pushedMap_eq (TypeFam.vert one fun _ => (1 : Fin 2)).op r
    (TypeFam.cut_map_barOver_vert one (fun _ => (1 : Fin 2)) (1 : Fin 3) 0
      (Or.inl ⟨rfl, le_refl _⟩))
  have h₀ := pushedMap_eq (TypeFam.vert one fun _ => (0 : Fin 2)).op r
    (TypeFam.cut_map_barOver_vert one (fun _ => (0 : Fin 2)) (1 : Fin 3) 1
      (Or.inr ⟨rfl, Nat.zero_lt_one⟩))
  have hmid : lower (DeltaN.barOverObj one) (DeltaN.cellEquiv _ fun _ => (1 : Fin 3)) ≤ 1 ∧
      1 ≤ upper (DeltaN.barOverObj one) (DeltaN.cellEquiv _ fun _ => (1 : Fin 3)) := by
    simp only [lower, upper, cellAt]
    exact ⟨by decide, by decide⟩
  have hne := congrFun (congrArg Subtype.val ((h₁.symm.trans (congrFun hval _)).trans h₀)) ⟨hmid⟩
  have htrue : ∀ h, (r (DeltaN.cellEquiv _ fun _ => (0 : Fin 2))).1 h = true :=
    (r _).2.1 (by unfold lower cellAt; erw [Equiv.symm_apply_apply]; rfl)
  have hfalse : ∀ h, (r (DeltaN.cellEquiv _ fun _ => (1 : Fin 2))).1 h = false :=
    (r _).2.2 (by unfold upper cellAt; erw [Equiv.symm_apply_apply]; rfl)
  exact Bool.noConfusion ((htrue _).symm.trans (hne.trans (hfalse _)))

/-- The flagged point is the vertex of a cocone under the bar construction tensored with it. -/
noncomputable def pointCocone : Cocone (pushed ⋙ tensorPoint) where
  pt := flagPoint
  ι :=
    { app := fun X =>
        show tensorPoint.obj (pushed.obj X) ⟶ flagPoint from
        ⟨⟨fun _ => ⟨1, trivial⟩, fun _ => trivial⟩, fun _ => Squash.mk fun i =>
          if h : i = 0 then cast (congrArg FlagType.mem (if_pos h)).symm (nonempty_pushed X).some
          else cast (congrArg FlagType.mem (if_neg h)).symm PUnit.unit⟩
      naturality := fun _ _ _ => FlagType.hom_ext fun _ => Squash.eq_of_prop trivial _ _ }

/-- The colimit of the bar construction is not preserved by tensoring with the flagged
point. -/
theorem isEmpty_isColimit_mapCocone (c : Cocone pushed) :
    IsEmpty (IsColimit (tensorPoint.mapCocone c)) := by
  refine ⟨fun hc => ?_⟩
  obtain ⟨z, -⟩ := Squash.exists_eq_mk ((hc.desc pointCocone).map PUnit.unit)
  exact (isEmpty_of_cocone c).false (cast (congrArg FlagType.mem (if_pos rfl)) (z 0))

/-- The flagged sets with one tensor product do not have good relative tensor products. -/
theorem not_hasGoodRelativeTensorProducts_deltaProj :
    ¬ HasGoodRelativeTensorProducts deltaProj := by
  intro hgood
  have sq := isPullback_deltaProj
  obtain ⟨e₂, e, he, hassoc⟩ := exists_fibre_isos_isAssociatedFunctor sq
    (s := NDelta.pt DeltaN.two) (c := NDelta.corolla 1) (v := NFin.pt 2) (w := NFin.pt 1)
    (NDelta.cut_pt DeltaN.two) (NDelta.cut_corolla 1)
  let d : NDelta.{1} 1 ⟶ (deltaUnderlying 1 deltaProj : SSet.{1}) :=
    nerveMap pushed ≫ underlyingIso.hom ≫ e.inv
  let G : NDelta.{1} 1 ⊗ Δ[1] ⟶ pullback proj (NDelta.cut.{1} 1) :=
    sq.lift (nerveHomotopy pushHom) (nerveHomotopy PropFam.barEnds.{1})
      (congrArg (fun X => prismMap (DeltaN.{1} 1)ᵒᵖ 1 ≫ nerveMap X)
        transformationFunctor_pushHom_comp_index)
  have hGt : G ≫ pullback.fst proj (NDelta.cut.{1} 1) = nerveHomotopy pushHom :=
    sq.lift_fst _ _ _
  have hGp : G ≫ deltaProj = nerveHomotopy PropFam.barEnds.{1} := sq.lift_snd _ _ _
  have hact : IsActivePushforward deltaProj G := by
    intro k
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective k
    have ht : (pullback.fst proj (NDelta.cut.{1} 1)).app (op ⦋1⦌)
        (SSet.yonedaEquiv (lift (const (nerveEquiv.symm X)) (𝟙 Δ[1]) ≫ G)) =
        ComposableArrows.mk₁ (pushHom.app X) := by
      rw [← component_nerveHomotopy pushHom X, ← hGt]
      rfl
    have hp : deltaProj.app (op ⦋1⦌)
        (SSet.yonedaEquiv (lift (const (nerveEquiv.symm X)) (𝟙 Δ[1]) ≫ G)) =
        ComposableArrows.mk₁ (PropFam.barEnds.app X) := by
      rw [← component_nerveHomotopy PropFam.barEnds.{1} X, ← hGp]
      rfl
    refine ⟨IsCoCartesianEdge.of_isPullback sq ?_,
      (congrArg NDelta.IsActiveEdge hp).mpr fun _ => ⟨rfl, rfl⟩⟩
    rw [ht]
    refine isCoCartesianEdge_of_bijective _ (fun _ y i => y i.1) (fun _ _ _ _ => rfl) fun _ =>
      ⟨fun _ _ h => funext fun i =>
          congrFun h ⟨i, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩,
        fun x => ⟨fun i => x ⟨i, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩,
          funext fun _ => rfl⟩⟩
  have h0 : ι₀ ≫ G = NDelta.bar ≫ pairAlg := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, hGt]
      refine (ι₀_nerveHomotopy _).trans ?_
      rw [Category.assoc]
      exact (congrArg (NDelta.bar ≫ ·) pairAlg_fst).symm
    · rw [Category.assoc, hGp]
      refine (ι₀_nerveHomotopy _).trans ?_
      rw [Category.assoc]
      exact (congrArg (NDelta.bar ≫ ·) pairAlg_snd).symm
  have h1 : ι₁ ≫ G = d ≫ (deltaUnderlying 1 deltaProj).ι := by
    have he' : e.inv ≫ (deltaUnderlying 1 deltaProj).ι ≫
        pullback.fst proj (NDelta.cut.{1} 1) = (underlying proj).ι := by
      rw [← he, e.inv_hom_id_assoc]
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, hGt]
      refine (ι₁_nerveHomotopy _).trans ?_
      refine (nerveMap_comp' _ _).trans ((congrArg (nerveMap pushed ≫ ·)
        (underlyingIso_hom_ι.symm.trans (congrArg (underlyingIso.hom ≫ ·) he'.symm))).trans ?_)
      exact ((Category.assoc _ _ _).trans
        (congrArg (nerveMap pushed ≫ ·) (Category.assoc _ _ _))).symm
    · rw [Category.assoc, hGp]
      refine (ι₁_nerveHomotopy _).trans ?_
      rw [Category.assoc]
      refine (nerveMap_const (op (DeltaN.corolla.{1} 1))).trans ?_
      exact ((congrArg (d ≫ ·) (fibre_ι_comp deltaProj (NDelta.corolla 1))).trans
        (comp_const _ _)).symm
  have := hasColimitsOfShape_flagType
  let u : nerve FlagType ≅ (deltaUnderlying 1 deltaProj : SSet.{1}) := underlyingIso ≪≫ e.symm
  let c := colimit.cocone pushed
  have hd : ι₀ ≫ nerveCocone c ≫ u.hom = d :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ u.hom) (ι₀_nerveCocone c))
  have hcol : IsColimitCocone (nerveCocone c ≫ u.hom) (u.hom.app _ (nerveEquiv.symm c.pt)) :=
    ((isColimitCocone_nerveCocone_iff c).2 ⟨colimit.isColimit pushed⟩).comp_iso u
  let T : (deltaUnderlying 1 deltaProj : SSet.{1}) ⟶ deltaUnderlying 1 deltaProj :=
    u.inv ≫ nerveMap tensorPoint ≫ u.hom
  let L : (deltaUnderlying 1 deltaProj : SSet.{1}) ⟶ fibre deltaProj (NDelta.pt DeltaN.two) :=
    u.inv ≫ nerveMap withPoint ≫ (fibreIso 2).hom ≫ e₂.inv
  let y : (deltaUnderlying 1 deltaProj : SSet.{1}) _⦋0⦌ :=
    u.hom.app _ (nerveEquiv.symm flagPoint)
  have hT : IsBinaryTensor deltaProj (𝟙 _) (SSet.const y) T := by
    refine ⟨fun i => e₂.hom ≫ ((fibreIso 2).inv ≫
        nerveMap (Pi.eval (fun _ : Fin 2 => FlagType) i) ≫ underlyingIso.hom) ≫ e.inv,
      e₂.hom ≫ ((fibreIso 2).inv ≫ nerveMap prodFunctor ≫ underlyingIso.hom) ≫ e.inv, L,
      fun i => hassoc _ (NFin.rho 2 i) ?_ _ (isAssociatedFunctor_rho 2 i),
      hassoc _ (NFin.fold 2) NDelta.cut_edgeMk_δ_one _ isAssociatedFunctor_prodFunctor,
      ?_, ?_, ?_⟩
    · exact (NDelta.cut_cellEdge_edge DeltaN.two fun _ => i).trans
        (congrArg (fun c => (NFin.rho.{1} 2 c).edge) (DeltaN.cellEquiv_two_apply i))
    · simp only [T, L, u, tensorPoint, Category.assoc, Iso.inv_hom_id_assoc,
        Iso.hom_inv_id_assoc, nerveMap_comp', Iso.trans_hom, Iso.symm_hom]
    · have h : withPoint ⋙ Pi.eval (fun _ : Fin 2 => FlagType) 0 = 𝟭 FlagType :=
        CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => rfl
      refine (congrArg (AreNaturallyEquivalent · (𝟙 _)) ?_).mpr (areNaturallyEquivalent_refl _)
      simp only [L, u, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc (nerveMap withPoint), ← nerveMap_comp', h]
      exact u.inv_hom_id
    · have h : withPoint ⋙ Pi.eval (fun _ : Fin 2 => FlagType) 1 =
          (Functor.const _).obj flagPoint :=
        CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => rfl
      refine (congrArg (AreNaturallyEquivalent · (SSet.const y)) ?_).mpr
        (areNaturallyEquivalent_refl _)
      simp only [L, u, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc (nerveMap withPoint), ← nerveMap_comp', h, nerveMap_const]
      exact (congrArg (_ ≫ ·) (const_comp _ _)).trans (comp_const _ _)
  have himg := (hgood.2 pairAlg d G isDeltaAlg_pairAlg hact h0 h1).2 _ _ y T hd hcol (Or.inl hT)
  have himg' := himg.comp_iso u.symm
  have e1 : ((nerveCocone c ≫ u.hom) ≫ T) ≫ u.symm.hom = nerveCocone (tensorPoint.mapCocone c) := by
    rw [← nerveCocone_comp_nerveMap]
    simp [T]
  have e2 : u.symm.hom.app (op ⦋0⦌) (T.app (op ⦋0⦌)
      (u.hom.app (op ⦋0⦌) (nerveEquiv.symm c.pt))) =
        nerveEquiv.symm (tensorPoint.mapCocone c).pt := by
    refine (congrFun (congrArg (fun φ : nerve FlagType ⟶ nerve FlagType =>
      (φ.app (op ⦋0⦌) : _ → _)) (show u.hom ≫ T ≫ u.inv = nerveMap tensorPoint by simp [T]))
        (nerveEquiv.symm c.pt)).trans (nerveEquiv.injective rfl)
  have himg'' := (congrArg₂ IsColimitCocone e1 e2).mp himg'
  obtain ⟨hc⟩ := (isColimitCocone_nerveCocone_iff _).1 himg''
  exact (isEmpty_isColimit_mapCocone c).false hc

end FlagFam

end InfinityCat
