import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorSlice
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorPairs
import Canon.Lemmas.HigherCat.LoopCriterion
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.SlicePairsInitial
import Canon.Lemmas.InfinityCat.PathFibreProduct.Invariance
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# Maps that are equivalences on the component of a point over an initial vertex

Let `f : X ⟶ Y` be a map of left fibrations over `B` and `v` a point of `X` over a strongly
initial vertex.  The arrows out of `v` are contractible over `B` and end in the component of `v`.
If `f` carries an initial pair of such arrows with a common end to an initial one, it is a weak
equivalence on the loops at the transports of `v`, hence an equivalence over `B` on components.

See more: Lurie, *Higher topos theory*, 2.2.3.

## Main definitions and results

* `LanglandsSpectral.LineBundleMaps.componentOver`, `componentMap`: the component and the map.
* `LanglandsSpectral.LineBundleMaps.isEquivalenceOver_componentMap`: the criterion.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet.modelCategoryQuillen
open SSet InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace LanglandsSpectral.LineBundleMaps

/-- A left fibration followed into a monomorphism is one before it. -/
theorem leftFibrations_of_comp_mono {X Y Z : SSet.{u}} (l : X ⟶ Y) (i : Y ⟶ Z) [Mono i]
    (h : SSet.leftFibrations (l ≫ i)) : SSet.leftFibrations l := by
  intro A B g hg
  refine ⟨fun {a b} sq => ?_⟩
  have := h g hg
  have sq' : CommSq a g (l ≫ i) (b ≫ i) := ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
  exact ⟨⟨⟨sq'.lift, sq'.fac_left,
    (cancel_mono i).1 ((Category.assoc _ _ _).trans sq'.fac_right)⟩⟩⟩

variable {B : SSet.{u}}

section Component

variable (X : Over B) (v : X.left _⦋0⦌)

/-- The points with an edge from `v`. -/
def componentSet : Set (X.left _⦋0⦌) := {x | Nonempty (Edge v x)}

/-- The component of `v`, over the base. -/
abbrev componentOver : Over B :=
  Over.mk ((InfinityCat.fullSubcomplex X.left (componentSet X v)).ι ≫ X.hom)

/-- Its inclusion. -/
abbrev componentIncl : componentOver X v ⟶ X :=
  Over.homMk (InfinityCat.fullSubcomplex X.left (componentSet X v)).ι rfl

/-- The component is upward closed, so it is a left fibration. -/
theorem leftFibrations_componentOver [Quasicategory B] (hX : SSet.leftFibrations X.hom) :
    SSet.leftFibrations (componentOver X v).hom := by
  have := hX.innerFibration
  have : Quasicategory X.left := quasicategory_of_innerFibration X.hom
  refine MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
    (InfinityCat.leftFibrations_fullSubcomplex_ι _ fun x y e hx => ?_) hX
  obtain ⟨a⟩ := hx
  obtain ⟨c, -⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk a.toTruncated ≫
      Truncated.HomotopyCategory.homMk e.toTruncated)
  exact ⟨c⟩

/-- The end of an arrow out of `v` has an edge from it. -/
theorem sliceEnd_mem_componentSet (a : (slice v) _⦋0⦌) :
    (sliceEnd v).app _ a ∈ componentSet X v :=
  ⟨sliceEdge a⟩

/-- The arrows out of `v`, ending in its component. -/
def toComponent : slice v ⟶ (componentOver X v).left :=
  Subcomplex.lift (sliceEnd v)
    (InfinityCat.range_le_fullSubcomplex _ (sliceEnd_mem_componentSet X v))

/-- They end at their ends. -/
theorem toComponent_ι :
    toComponent X v ≫ (InfinityCat.fullSubcomplex X.left (componentSet X v)).ι = sliceEnd v :=
  Subcomplex.lift_ι _ _

/-- They form a left fibration over the component. -/
theorem leftFibrations_toComponent [Quasicategory X.left] :
    SSet.leftFibrations (toComponent X v) :=
  leftFibrations_of_comp_mono _ _ ((toComponent_ι X v).symm ▸ leftFibrations_sliceEnd v)

/-- Over an initial vertex the arrows out of `v` are trivial over the base. -/
theorem rlp_toComponent_hom (hX : SSet.leftFibrations X.hom)
    (hv : IsStronglyInitial (X.hom.app _ v)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (toComponent X v ≫ (componentOver X v).hom) := by
  change (MorphismProperty.monomorphisms SSet.{u}).rlp (toComponent X v ≫ _ ≫ X.hom)
  rw [← Category.assoc, toComponent_ι, ← sliceMap_sliceEnd]
  exact MorphismProperty.comp_mem _ _ _ (rlp_sliceMap hX v)
    (rlp_sliceEnd_of_isStronglyInitial hv)

end Component

variable {X Y : Over B} (f : X ⟶ Y) (v : X.left _⦋0⦌)

/-- A map of left fibrations carries the component of `v` into that of its image. -/
def componentMap : componentOver X v ⟶ componentOver Y (f.left.app _ v) :=
  Over.homMk
    (Subcomplex.lift ((InfinityCat.fullSubcomplex X.left (componentSet X v)).ι ≫ f.left)
      (InfinityCat.range_le_fullSubcomplex _ fun x =>
        ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 x.2).map fun e => e.map f.left))
    (by
      change Subcomplex.lift _ _ ≫ _ ≫ Y.hom = _ ≫ X.hom
      rw [Subcomplex.lift_ι_assoc, Category.assoc, Over.w f])

/-- Followed by the inclusion it is the map on the component. -/
theorem componentMap_left_ι : (componentMap f v).left ≫
    (InfinityCat.fullSubcomplex Y.left (componentSet Y (f.left.app _ v))).ι =
      (InfinityCat.fullSubcomplex X.left (componentSet X v)).ι ≫ f.left := by
  simp [componentMap]

/-- Followed by the inclusion it is the map, over the base. -/
theorem componentMap_incl :
    componentMap f v ≫ componentIncl Y (f.left.app _ v) = componentIncl X v ≫ f :=
  Over.OverMorphism.ext (componentMap_left_ι f v)

/-- It commutes with the arrows out of `v`. -/
theorem toComponent_componentMap :
    toComponent X v ≫ (componentMap f v).left =
      sliceMap f.left v ≫ toComponent Y (f.left.app _ v) := by
  rw [← cancel_mono (InfinityCat.fullSubcomplex Y.left (componentSet Y (f.left.app _ v))).ι,
    Category.assoc, Category.assoc, toComponent_ι, sliceMap_sliceEnd]
  rw [componentMap_left_ι, ← Category.assoc, toComponent_ι]

/-- The map of pairs of arrows with a common end. -/
def pairsMap : pullback (sliceEnd v) (sliceEnd v) ⟶
    pullback (sliceEnd (f.left.app _ v)) (sliceEnd (f.left.app _ v)) :=
  pullback.map _ _ _ _ (sliceMap f.left v) (sliceMap f.left v) f.left
    (sliceMap_sliceEnd _ _).symm (sliceMap_sliceEnd _ _).symm

/-- It commutes with pairs among all pairs. -/
theorem pairsMap_pairsToArrows :
    pairsMap f v ≫ pairsToArrows _ _ = pairsToArrows v v ≫ slicePairsMap f.left v := by
  refine pullback.hom_ext ?_ ?_
  · simp only [pairsMap, pairsToArrows, slicePairsMap, pullback.map, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [pairsMap, pairsToArrows, slicePairsMap, pullback.map, Category.assoc,
      pullback.lift_snd, pullback.lift_snd_assoc]
    exact congrArg (pullback.snd _ _ ≫ ·) (pullback.lift_snd _ _ _)

/-- The second arrow of a pair has the same end over the base. -/
theorem pairs_snd_hom (Z : Over B) (z : Z.left _⦋0⦌) :
    pullback.snd (sliceEnd z) (sliceEnd z) ≫ toComponent Z z ≫ (componentOver Z z).hom =
      pullback.fst (sliceEnd z) (sliceEnd z) ≫ toComponent Z z ≫ (componentOver Z z).hom := by
  change _ ≫ toComponent Z z ≫ _ ≫ Z.hom = _ ≫ toComponent Z z ≫ _ ≫ Z.hom
  simp only [← Category.assoc]
  simp only [Category.assoc]
  rw [reassoc_of% (toComponent_ι Z z), reassoc_of% (pullback.condition
    (f := sliceEnd z) (g := sliceEnd z))]

/-- Pairs of arrows with a common end are pairs over the component. -/
theorem isPullback_pairs_toComponent (Z : Over B) (z : Z.left _⦋0⦌) :
    IsPullback (pullback.fst (sliceEnd z) (sliceEnd z)) (pullback.snd _ _)
      (toComponent Z z) (toComponent Z z) := by
  let ι := (InfinityCat.fullSubcomplex Z.left (componentSet Z z)).ι
  refine IsPullback.mk' ?_ (fun _ _ _ => pullback.hom_ext) fun _ s t h => ?_
  · rw [← cancel_mono ι, Category.assoc, Category.assoc, toComponent_ι, pullback.condition]
  · have e : s ≫ sliceEnd z = t ≫ sliceEnd z := by
      rw [← toComponent_ι, ← Category.assoc, h, Category.assoc]
    exact ⟨pullback.lift s t e, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

/-- The map of fibres, followed into the total space. -/
theorem overFibreMap_fst {P S : Over B} (a : P ⟶ S) (b : B _⦋0⦌) :
    SSet.overFibreMap a b ≫ pullback.fst S.hom (SSet.const b) = pullback.fst _ _ ≫ a.left :=
  pullback.lift_fst _ _ _

/-- Fibres of a fibre product are fibre products of the fibres. -/
theorem isPullback_overFibreMap {P S S' F : Over B} {a : P ⟶ S} {a' : P ⟶ S'} {p : S ⟶ F}
    {p' : S' ⟶ F} (h : IsPullback a.left a'.left p.left p'.left) (b : B _⦋0⦌) :
    IsPullback (SSet.overFibreMap a b) (SSet.overFibreMap a' b) (SSet.overFibreMap p b)
      (SSet.overFibreMap p' b) := by
  refine IsPullback.mk' ?_ (fun K φ ψ h₁ h₂ => ?_) fun _ s t hst => ?_
  · refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, Category.assoc, overFibreMap_fst, overFibreMap_fst,
      reassoc_of% (overFibreMap_fst a b), reassoc_of% (overFibreMap_fst a' b), h.w]
  · refine pullback.hom_ext (h.hom_ext ?_ ?_) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · simpa only [Category.assoc, overFibreMap_fst] using h₁ =≫ pullback.fst _ _
    · simpa only [Category.assoc, overFibreMap_fst] using h₂ =≫ pullback.fst _ _
  · have e : (s ≫ pullback.fst _ _) ≫ p.left = (t ≫ pullback.fst _ _) ≫ p'.left := by
      simpa only [Category.assoc, overFibreMap_fst] using hst =≫ pullback.fst _ _
    refine ⟨pullback.lift (h.lift _ _ e) (s ≫ pullback.snd _ _) ?_,
      pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
      pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    · rw [← Over.w a, h.lift_fst_assoc, Category.assoc, Category.assoc, pullback.condition]
    · rw [Category.assoc, overFibreMap_fst, pullback.lift_fst_assoc, h.lift_fst]
    · rw [Category.assoc, overFibreMap_fst, pullback.lift_fst_assoc, h.lift_snd]

/-- A map that keeps strongly initial points is a weak equivalence on fibres. -/
theorem isWeakEquivalence_overFibreMap_of_isStronglyInitial [Quasicategory B] {P Q : Over B}
    (hP : SSet.leftFibrations P.hom) (hQ : SSet.leftFibrations Q.hom) (ω : P ⟶ Q)
    {x : P.left _⦋0⦌} (hx : IsStronglyInitial x) (hx' : IsStronglyInitial (ω.left.app _ x))
    (b : B _⦋0⦌) : HigherCat.IsWeakEquivalence (SSet.overFibreMap ω b) := by
  have := hP.innerFibration
  have := hQ.innerFibration
  have h := InfinityCat.IsEquivalence.isEquivalenceOver
    (SSet.leftFibrations.isEquivalence_of_isStronglyInitial hP hQ ω.left (Over.w ω) hx hx')
    (leftFibrations.isCoCartesianFibration hP) (leftFibrations.isCoCartesianFibration hQ)
    (Over.w ω)
  have := kanComplex_fibre_of_leftFibration hP b
  have := kanComplex_fibre_of_leftFibration hQ b
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  exact (SSet.isEquivalence_iff_isWeakEquivalence _).1 (h.isEquivalence_baseChange
    (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _) (pullback.lift_fst _ _ _)
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))

variable [Quasicategory B] (hX : SSet.leftFibrations X.hom) (hY : SSet.leftFibrations Y.hom)
  (hv : IsStronglyInitial (X.hom.app _ v))
  {w : (pullback (sliceEnd v) (sliceEnd v)) _⦋0⦌} (hw : IsStronglyInitial w)
  (hw' : IsStronglyInitial ((pairsMap f v).app _ w))

include hX hY hv hw hw'

/-- **A map that keeps the initial pair is an equivalence on the component.** -/
theorem isEquivalenceOver_componentMap :
    IsEquivalenceOver (componentOver X v).hom (componentOver Y (f.left.app _ v)).hom
      (componentMap f v).left := by
  have := hX.innerFibration
  have := hY.innerFibration
  have : Quasicategory X.left := quasicategory_of_innerFibration X.hom
  have : Quasicategory Y.left := quasicategory_of_innerFibration Y.hom
  have hv' : IsStronglyInitial (Y.hom.app _ (f.left.app _ v)) := by
    rwa [← NatTrans.comp_app_apply, Over.w f]
  let v' := f.left.app _ v
  refine isEquivalenceOver_of_isWeakEquivalence_fibres (leftFibrations_componentOver X v hX)
    (leftFibrations_componentOver Y v' hY) (componentMap f v) fun b => ?_
  let c : (Δ[0] : SSet.{u}) ⟶ B := SSet.const b
  -- the arrows and their pairs over the base
  let SX : Over B := Over.mk (toComponent X v ≫ (componentOver X v).hom)
  let SY : Over B := Over.mk (toComponent Y v' ≫ (componentOver Y v').hom)
  let πX : SX ⟶ componentOver X v := Over.homMk (toComponent X v) rfl
  let πY : SY ⟶ componentOver Y v' := Over.homMk (toComponent Y v') rfl
  let σ : SX ⟶ SY := Over.homMk (sliceMap f.left v) (by
    change sliceMap f.left v ≫ toComponent Y v' ≫ _ = toComponent X v ≫ _
    rw [← Category.assoc, ← toComponent_componentMap, Category.assoc, Over.w (componentMap f v)])
  let PX : Over B := Over.mk (pullback.fst (sliceEnd v) (sliceEnd v) ≫ SX.hom)
  let PY : Over B := Over.mk (pullback.fst (sliceEnd v') (sliceEnd v') ≫ SY.hom)
  let ω : PX ⟶ PY := Over.homMk (pairsMap f v) (by
    change pairsMap f v ≫ pullback.fst _ _ ≫ SY.hom = pullback.fst _ _ ≫ SX.hom
    rw [pairsMap, pullback.map, pullback.lift_fst_assoc]
    exact congrArg (pullback.fst _ _ ≫ ·) (Over.w σ))
  -- the fibres
  let EX := pullback SX.hom c
  let EY := pullback SY.hom c
  let FX := pullback (componentOver X v).hom c
  let FY := pullback (componentOver Y v').hom c
  have hlfX : SSet.leftFibrations SX.hom :=
    SSet.leftFibrations.of_rlp_monomorphisms (rlp_toComponent_hom X v hX hv)
  have hlfY : SSet.leftFibrations SY.hom :=
    SSet.leftFibrations.of_rlp_monomorphisms (rlp_toComponent_hom Y v' hY hv')
  have := InfinityCat.kanComplex_fibre_of_leftFibration hlfX b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hlfY b
  have := InfinityCat.kanComplex_fibre_of_leftFibration (leftFibrations_componentOver X v hX) b
  have := InfinityCat.kanComplex_fibre_of_leftFibration (leftFibrations_componentOver Y v' hY) b
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  let pX : EX ⟶ FX := SSet.overFibreMap πX b
  let pY : EY ⟶ FY := SSet.overFibreMap πY b
  have hlf : ∀ {S : Over B} {T : Over B} (π : S ⟶ T), SSet.leftFibrations π.left →
      SSet.leftFibrations (SSet.overFibreMap π b) := fun {S T} π hπ => by
    refine MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_right ?_ (overFibreMap_fst π b)
        (IsPullback.of_hasPullback T.hom (SSet.const b)).flip).flip hπ
    have e : SSet.overFibreMap π b ≫ pullback.snd T.hom c = pullback.snd S.hom c :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    rw [e, Over.w π]
    exact (IsPullback.of_hasPullback S.hom (SSet.const b)).flip
  have : Fibration pX := (hlf πX (leftFibrations_toComponent X v)).fibration_of_kanComplex
  have : Fibration pY := (hlf πY (leftFibrations_toComponent Y v')).fibration_of_kanComplex
  have hcontr : ∀ {S : SSet.{u}} {s : S ⟶ B},
      (MorphismProperty.monomorphisms SSet.{u}).rlp s →
      HigherCat.IsWeakEquivalence (toUnit (pullback s c)) := fun {S s} hs => by
    have h : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd s c) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback s c) hs
    rw [toUnit_unique (toUnit _) (pullback.snd s c ≫ toUnit _)]
    exact (HigherCat.isWeakEquivalence_of_rlp_monomorphisms h).comp
      HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero
  have hEX := hcontr (rlp_toComponent_hom X v hX hv)
  have hEY := hcontr (rlp_toComponent_hom Y v' hY hv')
  -- the components are connected
  have hsurj : ∀ (Z : Over B) (z : Z.left _⦋0⦌) (_ : SSet.leftFibrations Z.hom)
      (x : (pullback (componentOver Z z).hom c) _⦋0⦌),
      ∃ e : (pullback (toComponent Z z ≫ (componentOver Z z).hom) c) _⦋0⦌,
        (SSet.overFibreMap (Over.homMk (toComponent Z z) rfl :
          Over.mk (toComponent Z z ≫ (componentOver Z z).hom) ⟶ componentOver Z z) b).app _ e =
            x := fun Z z _ x => by
    obtain ⟨g⟩ := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1
      ((pullback.fst (componentOver Z z).hom c).app _ x).2
    obtain ⟨a, ha, -⟩ := exists_sliceEdge_eq g
    have hx : (toComponent Z z).app _ a = (pullback.fst (componentOver Z z).hom c).app _ x :=
      Subtype.ext ha
    let l : (Δ[0] : SSet.{u}) ⟶ pullback (toComponent Z z ≫ (componentOver Z z).hom) c :=
      pullback.lift (SSet.const a) (𝟙 _) (by
        rw [Category.id_comp, SSet.const_comp, NatTrans.comp_app_apply, hx,
          ← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply,
          SSet.const_app_vertex])
    refine ⟨SSet.yonedaEquiv l, ?_⟩
    rw [← SSet.yonedaEquiv_comp, ← Equiv.eq_symm_apply]
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, overFibreMap_fst]
    refine (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ toComponent Z z) (pullback.lift_fst (SSet.const a) (𝟙 _) _)))).trans ?_
    rw [SSet.const_comp, hx, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  have hconn : ∀ {E F : SSet.{u}} (p : E ⟶ F), HigherCat.IsWeakEquivalence (toUnit E) →
      (∀ x : F _⦋0⦌, ∃ e, p.app _ e = x) → Subsingleton (SSet.π₀ F) := fun {E F} p hE hp => by
    refine ⟨fun x y => ?_⟩
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
    obtain ⟨e, rfl⟩ := hp x
    obtain ⟨e', rfl⟩ := hp y
    rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, hE.bijective_mapπ₀.1
      (a₁ := SSet.π₀.mk e) (a₂ := SSet.π₀.mk e') ?_]
    simp only [SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective
      (CartesianMonoidalCategory.toUnit_unique _ _))
  have := hconn pX hEX (hsurj X v hX)
  have := hconn pY hEY (hsurj Y v' hY)
  -- pairs are fibre products of contractible spaces
  let aX : PX ⟶ SX := Over.homMk (pullback.fst _ _) rfl
  let bX : PX ⟶ SX := Over.homMk (pullback.snd _ _) (pairs_snd_hom X v)
  let aY : PY ⟶ SY := Over.homMk (pullback.fst _ _) rfl
  let bY : PY ⟶ SY := Over.homMk (pullback.snd _ _) (pairs_snd_hom Y v')
  have sqX := isPullback_overFibreMap (a := aX) (a' := bX) (p := πX) (p' := πX)
    (isPullback_pairs_toComponent X v) b
  have sqY := isPullback_overFibreMap (a := aY) (a' := bY) (p := πY) (p' := πY)
    (isPullback_pairs_toComponent Y v') b
  -- the pairs correspond
  have hPX : SSet.leftFibrations PX.hom :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
        (IsPullback.of_hasPullback _ _).flip (leftFibrations_sliceEnd v)) hlfX
  have hPY : SSet.leftFibrations PY.hom :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
        (IsPullback.of_hasPullback _ _).flip (leftFibrations_sliceEnd v')) hlfY
  have hω : HigherCat.IsWeakEquivalence (SSet.overFibreMap ω b) :=
    isWeakEquivalence_overFibreMap_of_isStronglyInitial hPX hPY ω hw hw' b
  have hcomm : ∀ {P₁ S₁ P₂ S₂ : Over B} (a₁ : P₁ ⟶ S₁) (a₂ : P₂ ⟶ S₂) (ω' : P₁ ⟶ P₂)
      (σ' : S₁ ⟶ S₂), a₁.left ≫ σ'.left = ω'.left ≫ a₂.left →
      SSet.overFibreMap a₁ b ≫ SSet.overFibreMap σ' b =
        SSet.overFibreMap ω' b ≫ SSet.overFibreMap a₂ b := fun {_ _ _ _} a₁ a₂ ω' σ' h => by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc, overFibreMap_fst]
    rw [reassoc_of% (overFibreMap_fst a₁ b), reassoc_of% (overFibreMap_fst ω' b), h]
  obtain ⟨t⟩ := HigherCat.nonempty_fibreProduct sqX hEX hEX
  refine HigherCat.isWeakEquivalence_of_connected_of_loops (SSet.overFibreMap (componentMap f v) b)
    ((HigherCat.isWeakEquivalence_fibreProduct_iff sqX hEX hEX sqY hEY hEY
      (hcomm aX aY ω σ (pullback.lift_fst _ _ _).symm).symm
      (hcomm bX bY ω σ (pullback.lift_snd _ _ _).symm).symm
      (hcomm πX πY σ (componentMap f v) (toComponent_componentMap f v))
      (hcomm πX πY σ (componentMap f v) (toComponent_componentMap f v)) t).1 hω)

end LanglandsSpectral.LineBundleMaps

end
