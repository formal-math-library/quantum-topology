import Canon.Lemmas.InfinityCat.MarkedDescent.ArrowsLocality
import Canon.Lemmas.InfinityCat.MarkedDescent.RelativeNerveLevelwise
import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasDescent

/-!
# Maps between crystals are computed on an atlas with affine fibres

Let `a₀` be a point of a prestack in groupoids from which every point receives a map and which
has a coproduct with every point `a`, along a map in a class `Q` out of `a`.  Then the levels of
the Čech nerve of the atlas of `a₀` are the points over coproducts of copies of `a₀`, so maps
between two sheaves on the de Rham prestack are those on the atlas as soon as restriction along
the maps of `Q` out of points of a class `R` that the coproducts stay in does not change them.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_coproduct_of_pairs`: the coproducts of copies;
* `DerivedGeometry.ClassicalPrestack.isLocalAlong_slicePoints`: the reduction to `Q`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat
open InfinityCat.RelativeNerveShift (desc)

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- The map of slices of a map of points. -/
def sliceMap {a b : X.obj} (m : a ⟶ b) :
    nerveElements (classicalPoints X) (X.mapsFrom b) ⟶
      nerveElements (classicalPoints X) (X.mapsFrom a) :=
  elementsOverMap _ (Functor.whiskerRight (coyoneda.map m.op) _)

variable {X} {a₀ : X.obj} (R : ObjectProperty X.obj) (ha₀ : R a₀) (Q : MorphismProperty X.obj)
  (hpairs : ∀ a : X.obj, R a → ∃ (b : X.obj) (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b), R b ∧ Q m₁ ∧
    ∀ {y : X.obj} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y), ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀)

omit ha₀ hpairs in
/-- A coproduct of copies with one more copy. -/
theorem existsUnique_cons {n : ℕ} {a b : X.obj} {ι : Fin (n + 1) → (a₀ ⟶ a)}
    (hι : ∀ {y : X.obj} (f : Fin (n + 1) → (a₀ ⟶ y)), ∃! t : a ⟶ y, ∀ i, ι i ≫ t = f i)
    {m₁ : a ⟶ b} {m₀ : a₀ ⟶ b}
    (hb : ∀ {y : X.obj} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y), ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀)
    {y : X.obj} (f : Fin (n + 1 + 1) → (a₀ ⟶ y)) :
    ∃! t : b ⟶ y, ∀ i, (Fin.cons m₀ fun j => ι j ≫ m₁ : Fin (n + 1 + 1) → (a₀ ⟶ b)) i ≫ t =
      f i := by
  obtain ⟨t₁, ht₁, ht₁'⟩ := hι fun i => f i.succ
  obtain ⟨t, ⟨h₁, h₀⟩, ht'⟩ := hb t₁ (f 0)
  refine ⟨t, fun i => ?_, fun t' h' => ht' t' ⟨ht₁' _ fun j => ?_, h' 0⟩⟩
  · induction i using Fin.cases with
    | zero => exact h₀
    | succ j => rw [Fin.cons_succ, Category.assoc, h₁, ht₁]
  · exact (Category.assoc _ _ _).symm.trans (h' j.succ)

include ha₀ hpairs in
/-- The coproducts of copies of `a₀`. -/
theorem exists_coproduct_of_pairs (n : ℕ) : ∃ (a : X.obj) (ι : Fin (n + 1) → (a₀ ⟶ a)), R a ∧
    ∀ {y : X.obj} (f : Fin (n + 1) → (a₀ ⟶ y)), ∃! t : a ⟶ y, ∀ i, ι i ≫ t = f i := by
  induction n with
  | zero =>
    exact ⟨a₀, fun _ => 𝟙 a₀, ha₀, fun f => ⟨f 0, fun i => (Category.id_comp _).trans
      (congrArg f (Subsingleton.elim (α := Fin 1) 0 i)),
      fun t ht => (Category.id_comp t).symm.trans (ht 0)⟩⟩
  | succ n ih =>
    obtain ⟨a, ι, ha, hι⟩ := ih
    obtain ⟨b, m₁, m₀, hRb, -, hb⟩ := hpairs a ha
    exact ⟨b, Fin.cons m₀ fun i => ι i ≫ m₁, hRb, fun f => existsUnique_cons hι hb f⟩

variable (X) in
/-- The points over `a` as tuples of points over `a₀`, along maps `ι`. -/
def sliceTuples (a₀ : X.obj) {a : X.obj} {m : SimplexCategory}
    (ι : Fin (m.len + 1) → (a₀ ⟶ a)) :
    (nerveElements (classicalPoints X) (X.mapsFrom a)).left ⟶
      fibrePowerObj (slicePoints X a₀) m where
  app d := ↾fun z => ⟨((nerveElements (classicalPoints X) (X.mapsFrom a)).hom.app d z,
      fun i => (sliceMap X (ι i)).left.app d z),
    fun i => ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w (sliceMap X (ι i))) d) z⟩
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (Prod.ext ?_ (funext fun i => ?_))
    · exact NatTrans.naturality_apply (nerveElements (classicalPoints X) (X.mapsFrom a)).hom φ z
    · exact NatTrans.naturality_apply (sliceMap X (ι i)).left φ z

/-- The points over a coproduct of copies of `a₀` are all the tuples. -/
theorem isIso_sliceTuples {a : X.obj} {m : SimplexCategory} (ι : Fin (m.len + 1) → (a₀ ⟶ a))
    (hι : ∀ {y : X.obj} (f : Fin (m.len + 1) → (a₀ ⟶ y)), ∃! t : a ⟶ y, ∀ i, ι i ≫ t = f i) :
    IsIso (sliceTuples X a₀ ι) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  all_goals obtain ⟨d⟩ := d
  · intro z z' h
    obtain ⟨σ, x, rfl⟩ := exists_elementsOverMk (classicalPoints X) z
    obtain ⟨σ', x', rfl⟩ := exists_elementsOverMk (classicalPoints X) z'
    have h₁ := congrArg (fun p => p.1.1) h
    obtain rfl : σ = σ' := (fst_elementsOverMk _ σ x).symm.trans
      (h₁.trans (fst_elementsOverMk _ σ' x'))
    refine congrArg (elementsOverMk _ _ σ) (ULift.ext _ _ ?_)
    refine ((hι fun i => ι i ≫ x.down).unique (fun _ => rfl) fun i => ?_)
    have h₂ : (sliceMap X (ι i)).left.app (op d) (elementsOverMk _ _ σ x) =
        (sliceMap X (ι i)).left.app (op d) (elementsOverMk _ _ σ x') :=
      congrArg (fun p => p.1.2 i) h
    rw [sliceMap, elementsOverMap_mk, elementsOverMap_mk] at h₂
    exact (congrArg ULift.down (elementsOverMk_injective _ h₂)).symm
  · rintro ⟨⟨σ, p⟩, hp⟩
    choose σi xi hxi using fun i => exists_elementsOverMk (classicalPoints X) (p i)
    have hσi : ∀ i, σi i = σ := fun i => (fst_elementsOverMk _ _ (xi i)).symm.trans
      ((congrArg ((nerveElements (classicalPoints X) (X.mapsFrom a₀)).hom.app (op d))
        (hxi i).symm).trans (hp i))
    obtain ⟨x, hx⟩ : ∃ x : Fin (m.len + 1) →
        (X.mapsFrom a₀).obj (((classicalPoints X).app (op d) σ).obj 0),
        ∀ i, p i = elementsOverMk (classicalPoints X) _ σ (x i) := by
      have : ∀ i, ∃ x, p i = elementsOverMk (classicalPoints X) (X.mapsFrom a₀) σ x := fun i => by
        obtain rfl := hσi i
        exact ⟨xi i, hxi i⟩
      exact ⟨fun i => (this i).choose, fun i => (this i).choose_spec⟩
    obtain ⟨t, ht, -⟩ := hι fun i => (x i).down
    refine ⟨elementsOverMk _ _ σ (ULift.up t), Subtype.ext (Prod.ext (fst_elementsOverMk _ _ _)
      (funext fun i => ?_))⟩
    refine (elementsOverMap_mk _ _ σ _).trans ((congrArg (elementsOverMk _ _ σ) ?_).trans
      (hx i).symm)
    exact ULift.ext _ _ (ht i)

variable {M S : SSet.{u + 1}} [Quasicategory S] {q : M ⟶ S}
  [Quasicategory (Prestack.dgPoints X.deRham : SSet.{u + 1})]

include ha₀ hpairs in
/-- **Maps between sheaves are computed on the atlas.**  If every dg point receives a map from
`a₀` and the left fibration of maps from `A` to `A'` is local along the maps of `Q`, it is local
along the atlas. -/
theorem isLocalAlong_slicePoints (hq : IsCoCartesianFibration q)
    {A A' : (Prestack.dgPoints X.deRham : SSet.{u + 1}) ⟶ M} (hA : A ≫ q = A' ≫ q)
    (hc : ∀ e, IsCoCartesianEdge q (A.app _ e)) (hc' : ∀ e, IsCoCartesianEdge q (A'.app _ e))
    (ha : ∀ y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌,
      Nonempty (a₀ ⟶ ((classicalPoints X).app _ y : ComposableArrows X.obj 0).obj 0))
    (hQ : ∀ {a b : X.obj} (m : a ⟶ b), R a → Q m →
      IsLocalAlong (sliceMap X m) (Over.mk (sectionArrows.proj q A A'))) :
    IsLocalAlong (Over.homMk (slicePoints X a₀) (Category.comp_id _) :
        Over.mk (slicePoints X a₀) ⟶ Over.mk (𝟙 _))
      (Over.mk (sectionArrows.proj q A A')) := by
  let K : SSet.{u + 1} := Prestack.dgPoints X.deRham
  let W : Over K := Over.mk (sectionArrows.proj q A A')
  have hW : SSet.leftFibrations W.hom := sectionArrows.leftFibrations_proj hq hA hc hc'
  let f := slicePoints X a₀
  let P := strictFibrePower f
  let ε := fibrePowerImage f
  let D : AsSmall.{u + 1} SimplexCategoryᵒᵖ ⥤ AsSmall.{u + 1} SimplexCategoryᵒᵖ :=
    AsSmall.down ⋙ shiftSimplex.op ⋙ AsSmall.up
  let η : D ⟶ 𝟭 _ :=
    { app := fun i => AsSmall.up.map (shiftSimplexSucc.app (AsSmall.down.obj i).unop).op
      naturality := fun i j φ => ULift.ext _ _ (Quiver.Hom.unop_inj
        (shiftSimplexSucc.naturality (AsSmall.down.map φ).unop).symm) }
  let α : D ⋙ P ⟶ P := Functor.whiskerRight η P
  let ε' : D ⋙ P ⟶ (Functor.const _).obj (nerveElements (classicalPoints X) (X.mapsFrom a₀)).left :=
    { app := fun i => { app := fun d => ↾fun p => p.1.2 0, naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  -- the shifted nerve descends to the atlas
  have hshift : MarkedPair.Descends q (f ≫ A ≫ q) (desc ε') := by
    refine RelativeNerveShift.descends_of_shift hq.1 _ ε' D η
      (i₀ := AsSmall.up.obj (op ⦋0⦌))
      { app := fun i => AsSmall.up.map (shiftSimplexZero.app (AsSmall.down.obj i).unop).op
        naturality := fun i j φ => ULift.ext _ _ (Quiver.Hom.unop_inj
          (shiftSimplexZero.naturality (AsSmall.down.map φ).unop).symm) }
      { app := fun i => P.map (AsSmall.up.map (SimplexCategory.σ
          (0 : Fin ((AsSmall.down.obj i).unop.len + 1 + 1))).op)
        naturality := fun i j φ => ?_ }
      { app := fun d => ↾fun z => ⟨((Over.mk f).hom.app d z, fun _ => z), fun _ => rfl⟩
        naturality := fun d d' φ => by
          refine ConcreteCategory.hom_ext _ _ fun z => ?_
          apply Subtype.ext
          refine Prod.ext ?_ ?_
          · exact NatTrans.naturality_apply f φ z
          · rfl }
      ?_ (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · ext d p
      refine Subtype.ext (Prod.ext rfl (funext fun a => ?_))
      change p.1.2 _ = p.1.2 _
      induction a using Fin.cases with
      | zero => rfl
      | succ a => induction a using Fin.cases <;> rfl
    · rfl
    · ext d p
      refine Subtype.ext (Prod.ext rfl (funext fun a => ?_))
      change p.1.2 _ = p.1.2 a
      induction a using Fin.cases with
      | zero => rfl
      | succ a => rfl
    · ext d p
      refine Subtype.ext (Prod.ext (p.2 0).symm (funext fun a => ?_))
      change p.1.2 _ = p.1.2 0
      induction a using Fin.cases <;> rfl
    · rfl
  have h₁ : IsLocalAlong (Over.homMk (desc ε') rfl : Over.mk (desc ε' ≫ f) ⟶ Over.mk f) W :=
    MarkedPair.isLocalAlong_sectionArrows_of_descends hq hA hc hc' _ f hshift
  -- the nerve descends to the dg points
  have h₂ : IsLocalAlong (Over.homMk (desc ε) rfl : Over.mk (desc ε ≫ 𝟙 K) ⟶ Over.mk (𝟙 K)) W := by
    refine MarkedPair.isLocalAlong_sectionArrows_of_descends hq hA hc hc' _ (𝟙 K) ?_
    rw [Category.id_comp, show desc ε = strictCechNerve.augmentation f from desc_fibrePowerImage f]
    exact descends_cechNerve_slicePoints X hq (A ≫ q) a₀ ha
  -- the levels are points over coproducts of copies
  have h₃ := RelativeNerveShift.isLocalAlong_map_of_forall hW α ε (𝟙 K) fun i => ?_
  swap
  · obtain ⟨a, ι, hRa, hι⟩ := exists_coproduct_of_pairs R ha₀ Q hpairs (AsSmall.down.obj i).unop.len
    obtain ⟨b, m₁, m₀, -, hm, hb⟩ := hpairs a hRa
    let m := (AsSmall.down.obj i).unop
    let ι' : Fin ((shiftSimplex.obj m).len + 1) → (a₀ ⟶ b) := Fin.cons m₀ fun j => ι j ≫ m₁
    have hι' : ∀ {y : X.obj} (g : Fin ((shiftSimplex.obj m).len + 1) → (a₀ ⟶ y)),
        ∃! t : b ⟶ y, ∀ j, ι' j ≫ t = g j := fun g => existsUnique_cons hι hb g
    have := isIso_sliceTuples ι hι
    have := isIso_sliceTuples ι' hι'
    let Φ : nerveElements (classicalPoints X) (X.mapsFrom a) ⟶ Over.mk (ε.app i ≫ 𝟙 K) :=
      Over.homMk (sliceTuples X a₀ ι) (by ext d z; rfl)
    let Φ' : nerveElements (classicalPoints X) (X.mapsFrom b) ⟶ Over.mk ((α ≫ ε).app i ≫ 𝟙 K) :=
      Over.homMk (sliceTuples X a₀ ι') (by ext d z; rfl)
    have : IsIso Φ :=
      have : IsIso ((Over.forget K).map Φ) := inferInstanceAs (IsIso (sliceTuples X a₀ ι))
      isIso_of_reflects_iso Φ (Over.forget K)
    have : IsIso Φ' :=
      have : IsIso ((Over.forget K).map Φ') := inferInstanceAs (IsIso (sliceTuples X a₀ ι'))
      isIso_of_reflects_iso Φ' (Over.forget K)
    refine (isLocalAlong_of_isIso hW Φ').of_comp_left ?_
    convert (hQ m₁ hRa hm).comp (isLocalAlong_of_isIso hW Φ) using 1
    ext d z
    refine Subtype.ext (Prod.ext ?_ (funext fun j => ?_))
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w (sliceMap X m₁)) d) z).symm
    · change (sliceMap X (ι j ≫ m₁)).left.app d z =
        (sliceMap X (ι j)).left.app d ((sliceMap X m₁).left.app d z)
      rw [sliceMap, sliceMap, sliceMap, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        ← Over.comp_left, ← elementsOverMap_comp]
      simp only [op_comp, Functor.map_comp, Functor.whiskerRight_comp]
  -- the square
  have e : desc (α ≫ ε) = desc ε' ≫ f := by
    ext d s
    exact ((show Export.RelativeNerveSimplex (D ⋙ P) d.unop from s).family d.unop (𝟙 _)).2 0 |>.symm
  let g : Over.mk (desc ε' ≫ f) ⟶ Over.mk (desc (α ≫ ε) ≫ 𝟙 K) :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans ((Category.comp_id _).trans e))
  have : IsIso g :=
    have : IsIso ((Over.forget K).map g) :=
      inferInstanceAs (IsIso (𝟙 (Export.relativeNerve (D ⋙ P))))
    isIso_of_reflects_iso g (Over.forget K)
  refine h₁.of_comp_left ?_
  convert ((isLocalAlong_of_isIso hW g).comp h₃).comp h₂ using 1
  ext : 1
  change desc ε' ≫ f = (𝟙 _ ≫ RelativeNerveShift.map (𝟭 _) α) ≫ desc ε
  rw [Category.id_comp, RelativeNerveShift.map_desc (𝟭 _) α ε (α ≫ ε) fun _ => rfl, e]

end DerivedGeometry.ClassicalPrestack

end
