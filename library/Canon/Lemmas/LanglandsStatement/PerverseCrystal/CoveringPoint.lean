import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.EtaleCover
import Canon.Lemmas.DerivedGeometry.ShiftInverse
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DetectedBaseChange
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.CorepresentedPoints
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.EtaleCharts
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.EtaleEdge
import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasDescent
import Canon.Lemmas.SatakeTheory.Existence.ElementFamilies
import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced

/-!
# A point that covers a prestack

Let `a` be a point of a classical prestack `Y`, étale over an affine space, such that every point
étale over `a` has a coproduct with it, étale over the point.  Then sections of left fibrations over
the dg points of the de Rham prestack of `Y` can be found over those whose point receives a map from
`a`, as soon as they exist at the dg points that are flat over one above `a`.

The families of `m + 1` maps from `a` to a varying point are corepresented by the coproduct of
`m + 1` copies of `a`, so that the dg points with such a family are those of the coproduct, which is
étale over an affine space.

## Main results

* `exists_isInitial_elementFamilies`: families of maps from `a` are the maps from a coproduct.
* `exists_flat_edge_of_etale`: points étale over that of a dg point are those of dg points.
* `detectsSections_coveredPoints`: the dg points flat over a covering point detect sections.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat
open SatakeTheory (elementFamilies familiesComparison isIso_familiesComparison)

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

section Coproducts

variable {k : Type u} [CommRing k] {Y : ClassicalPrestack k} {a : Y.obj}

/-- **Families of maps from a point** are the maps from a coproduct, which is étale over the
point. -/
theorem exists_isInitial_elementFamilies
    (ha : Y.CoversReduced a) (m : ℕ) :
    ∃ x : (elementFamilies (Y.mapsFrom a) (Fin (m + 1))).Elements, Nonempty (IsInitial x) ∧
      (Y.p.map (x.2 (Fin.last m)).down).hom.toRingHom.Etale := by
  induction m with
  | zero =>
    refine ⟨⟨a, fun _ => ⟨𝟙 a⟩⟩, ⟨@IsInitial.ofUnique _ _ _ fun y => ⟨⟨CategoryOfElements.homMk _ _
      (y.2 0).down (funext fun i => ?_)⟩, fun f => CategoryOfElements.ext _ _ _ ?_⟩⟩, ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact congrArg ULift.up (Category.id_comp _)
    · have := congrArg (fun z => (z 0).down) f.2
      exact (Category.id_comp _).symm.trans this
    · rw [Y.p.map_id]
      exact RingHom.Etale.of_bijective Function.bijective_id
  | succ m ih =>
    obtain ⟨x, ⟨hx⟩, hE⟩ := ih
    obtain ⟨c, i, j, ⟨hc⟩, hj⟩ := ha.exists_isColimit x.1 _ hE
    refine ⟨⟨c, Fin.cons ⟨i⟩ fun r => ⟨(x.2 r).down ≫ j⟩⟩,
      ⟨@IsInitial.ofUnique _ _ _ fun y => ?_⟩, ?_⟩
    · let y' : (elementFamilies (Y.mapsFrom a) (Fin (m + 1))).Elements := ⟨y.1, fun r => y.2 r.succ⟩
      have hd : ∀ r, (x.2 r).down ≫ (hx.to y').1 = (y.2 r.succ).down := fun r =>
        congrArg (fun z => (z r).down) (hx.to y').2
      obtain ⟨l, hl₁, hl₂⟩ := BinaryCofan.IsColimit.desc' hc (y.2 0).down (hx.to y').1
      change i ≫ l = _ at hl₁
      change j ≫ l = _ at hl₂
      refine ⟨⟨CategoryOfElements.homMk _ _ l (funext fun r => ?_)⟩, fun f =>
        CategoryOfElements.ext _ _ _ ?_⟩
      · cases r using Fin.cases with
        | zero => exact congrArg ULift.up hl₁
        | succ r =>
          exact congrArg ULift.up ((Category.assoc _ _ _).trans
            ((congrArg ((x.2 r).down ≫ ·) hl₂).trans (hd r)))
      · have hf : ∀ r, _ := fun r => congrArg (fun z => (z r).down) f.2
        refine BinaryCofan.IsColimit.hom_ext hc ((hf 0).trans hl₁.symm) (Eq.trans ?_ hl₂.symm)
        let g : x ⟶ y' := CategoryOfElements.homMk _ _ (j ≫ f.1) (funext fun r =>
          congrArg ULift.up ((Category.assoc _ _ _).symm.trans (hf r.succ)))
        exact congrArg Subtype.val (hx.hom_ext g (hx.to y'))
    · change (Y.p.map ((x.2 (Fin.last m)).down ≫ j)).hom.toRingHom.Etale
      rw [Y.p.map_comp]
      exact RingHom.Etale.stableUnderComposition _ _ hE hj

end Coproducts

section Covered

variable {k : Type u} [CommRing k] {Y : ClassicalPrestack k} (a : Y.obj)

/-- The dg points whose point receives a map from a given one. -/
abbrev coveredPart : (Prestack.dgPoints Y.deRham : SSet.{u + 1}).Subcomplex :=
  InfinityCat.fullSubcomplex _ {y | Nonempty (a ⟶ classicalPointAt y)}

/-- The points under the covered dg points. -/
abbrev coveredClassicalPoints : (coveredPart a : SSet.{u + 1}) ⟶ nerve Y.obj :=
  (coveredPart a).ι ≫ classicalPoints Y

variable (F : Y.obj ⥤ Type (u + 1))

/-- Elements over the covered dg points are elements over dg points. -/
def coveredElements : (nerveElements (coveredClassicalPoints a) F).left ⟶
    (nerveElements (classicalPoints Y) F).left :=
  pullback.lift (pullback.fst _ _ ≫ (coveredPart a).ι) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

variable {a F}

/-- If all elements are over points that receive a map, these are all elements. -/
theorem isIso_coveredElements (hF : ∀ y, F.obj y → Nonempty (a ⟶ y)) :
    IsIso (coveredElements a F) := by
  have sq : IsPullback (coveredElements a F) (nerveElements (coveredClassicalPoints a) F).hom
      (nerveElements (classicalPoints Y) F).hom (coveredPart a).ι := by
    refine IsPullback.of_right (h₁₂ := pullback.snd _ _) ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (classicalPoints Y) (nerveMap (CategoryOfElements.π F))).flip
    rw [coveredElements, pullback.lift_snd]
    exact (IsPullback.of_hasPullback _ _).flip
  have : Mono (coveredElements a F) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms _) sq.flip
      (MorphismProperty.monomorphisms.infer_property (coveredPart a).ι)
  let l := Subcomplex.lift (nerveElements (classicalPoints Y) F).hom
    (range_le_fullSubcomplex (P := {y | Nonempty (a ⟶ classicalPointAt y)}) _ fun z => by
      obtain ⟨σ, x, rfl⟩ := exists_elementsOverMk (classicalPoints Y) z
      exact (congrArg (fun y => Nonempty (a ⟶ classicalPointAt y))
        (fst_elementsOverMk (classicalPoints Y) σ x)).mpr (hF _ x))
  have : IsSplitEpi (coveredElements a F) := ⟨⟨⟨sq.lift (𝟙 _) l (Category.id_comp _),
    sq.lift_fst _ _ _⟩⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

end Covered

section Detection

open SpacePoints

variable {k : Type u} [Field k] [CharZero k] {Y : ClassicalPrestack k} {a : Y.obj}

/-- **A point étale over that of a dg point** is that of a dg point flat over it. -/
theorem exists_flat_edge_of_etale {c : Y.obj} (g : a ⟶ c) (hg : (Y.p.map g).hom.toRingHom.Etale)
    {R : (semifreeAlgebras k).Obj} (hR : ∀ q ≠ 0, Subsingleton (R.1.homologyModule q))
    [IsReduced R.1.zeroHomology] {w : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌}
    (hw : (Prestack.dgPoints.algebra _).app _ w = algebraVertex R)
    (hwa : Nonempty (a ≅ classicalPointAt w)) :
    ∃ (R' : (semifreeAlgebras k).Obj) (φ : R.1 ⟶ R'.1)
      (y : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌) (ε : Edge w y),
      CommDGAlgCat.IsFlatMap φ ∧ (∀ q ≠ 0, Subsingleton (R'.1.homologyModule q)) ∧
        IsReduced R'.1.zeroHomology ∧
        (Prestack.dgPoints.algebra _).app _ ε.edge = (algebraEdge φ).edge ∧
        Nonempty (c ≅ classicalPointAt y) := by
  obtain ⟨i⟩ := hwa
  have : IsReduced R.1.homologyZero :=
    isReduced_of_injective (CommDGAlgCat.zeroClassEquiv R.1).symm
      (CommDGAlgCat.zeroClassEquiv R.1).symm.injective
  let m := i.inv ≫ g
  have hm : (Y.p.map m).hom.toRingHom.Etale := by
    rw [Y.p.map_comp]
    exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective
      (ConcreteCategory.bijective_of_isIso (Y.p.map i.inv))) hg
  have : IsReduced (Y.p.obj (classicalPointAt w)) :=
    isReduced_of_injective (LanglandsStatement.toPointAlgebraEquiv hw).symm
      (LanglandsStatement.toPointAlgebraEquiv hw).symm.injective
  have : IsReduced (Y.p.obj c) := by
    algebraize [(Y.p.map m).hom.toRingHom]
    exact SatakeTheory.isReduced_of_smooth (Y.p.obj (classicalPointAt w)) (Y.p.obj c)
  obtain ⟨S, φ, y, e, j, -, he, -, hφ, hS, hq⟩ :=
    LanglandsStatement.exists_edge_of_etale hw m hm
  exact ⟨S, φ, y, e, hφ, fun q h => hq q (hR q h),
    isReduced_of_injective (CommDGAlgCat.zeroClassEquiv S.1)
      (CommDGAlgCat.zeroClassEquiv S.1).injective, he, ⟨j⟩⟩

/-- **The dg points that are flat over a covering point** detect sections. -/
theorem detectsSections_coveredPoints {n : ℕ} {f : MvPolynomial (Fin n) k →ₐ[k] Y.p.obj a}
    (hf : f.Etale) (ha : Y.CoversReduced a)
    {R : (semifreeAlgebras k).Obj} (hR : ∀ q ≠ 0, Subsingleton (R.1.homologyModule q))
    [IsReduced R.1.zeroHomology] {w : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌}
    (hw : (Prestack.dgPoints.algebra _).app _ w = algebraVertex R)
    (hwa : Nonempty (a ≅ classicalPointAt w)) :
    DetectsSections {y : (coveredPart a : SSet.{u + 1}) _⦋0⦌ | y.1 ∈ flatPointsOver R w} := by
  intro W hW h
  have := quasicategory_dgAlgebra k
  have := (Prestack.leftFibrations_dgPointsAlgebra Y.deRham).innerFibration
  have := SSet.quasicategory_of_innerFibration (Prestack.dgPoints.algebra Y.deRham)
  let r := coveredClassicalPoints a
  refine hasContractibleSections_of_fibrePower hW (leftFibrations_elementsOver r (Y.mapsFrom a))
    (fun y => ?_) fun m => ?_
  · obtain ⟨g⟩ := (vertex_mem_fullSubcomplex_iff y.1).1 y.2
    exact ⟨elementsOverMk r _ y ⟨g⟩, fst_elementsOverMk r y _⟩
  let F := elementFamilies (Y.mapsFrom a) (Fin (m.len + 1))
  have := isIso_familiesComparison r (Y.mapsFrom a) m
  have := isIso_coveredElements (F := F) fun y x => ⟨(x 0).down⟩
  obtain ⟨c, ⟨hc⟩, hE⟩ := exists_isInitial_elementFamilies ha m.len
  obtain ⟨R', φ, y, ε, hφ, hR', hred, hε, ⟨e⟩⟩ := exists_flat_edge_of_etale _ hE hR hw hwa
  let t := coveredElements a F ≫ Y.corepresentedPoints hc
  have ht : SSet.trivialFibrations t := (MorphismProperty.monomorphisms _).rlp.comp_mem _ _
    (MorphismProperty.rlp_of_isIso _ _) (Y.trivialFibrations_corepresentedPoints hc)
  have hta : t ≫ Prestack.dgPoints.algebra _ = (nerveElements r F).hom ≫ (coveredPart a).ι ≫
      Prestack.dgPoints.algebra Y.deRham := by
    refine (Category.assoc _ _ _).trans ((congrArg (coveredElements a F ≫ ·)
      (Y.corepresentedPoints_algebra hc)).trans ((Category.assoc _ _ _).symm.trans ?_))
    exact (congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _)
  let y' : (coveredPart a : SSet.{u + 1}) _⦋0⦌ :=
    ⟨y, (vertex_mem_fullSubcomplex_iff _).2 ⟨(c.2 0).down ≫ e.hom⟩⟩
  let z := elementsOverMk r F y' (F.map e.hom c.2)
  have hz : (nerveElements r F).hom.app _ z = y' := fst_elementsOverMk r y' _
  have hw' : (Prestack.dgPoints.algebra _).app _ (t.app _ z) = algebraVertex R' := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hta (op ⦋0⦌)) z).trans ?_
    refine (congrArg (fun x => (Prestack.dgPoints.algebra Y.deRham).app _ x.1) hz).trans ?_
    change (Prestack.dgPoints.algebra Y.deRham).app _ y = _
    rw [← ε.tgt_eq, SSet.δ_naturality_apply, hε]
    exact (algebraEdge φ).tgt_eq
  have hi : IsIso (classicalPointAt (t.app _ z)).2 := by
    have h₁ : classicalPointAt (t.app _ z) =
        (Y.corepresentedElements hc).obj ⟨classicalPointAt y, F.map e.hom c.2⟩ := by
      have h₂ : t ≫ classicalPoints _ = pullback.snd _ _ ≫ nerveMap (Y.corepresentedElements hc) :=
        (Category.assoc _ _ _).trans ((congrArg (coveredElements a F ≫ ·)
          (Y.corepresentedPoints_classicalPoints hc)).trans ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (pullback.lift_snd _ _ _))))
      refine (congrArg nerveEquiv ((ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌))
        z).trans (congrArg ((nerveMap (Y.corepresentedElements hc)).app _)
          (snd_elementsOverMk r y' _)))).trans ?_
      exact congrArg (Y.corepresentedElements hc).obj (liftElements_obj_zero F _ _)
    rw [h₁]
    have h₂ : hc.to ⟨classicalPointAt y, F.map e.hom c.2⟩ =
      CategoryOfElements.homMk c ⟨classicalPointAt y, F.map e.hom c.2⟩ e.hom rfl := hc.hom_ext _ _
    have h₃ : IsIso (Y.p.map (hc.to ⟨classicalPointAt y, F.map e.hom c.2⟩).1) := by
      rw [h₂]
      exact inferInstanceAs (IsIso (Y.p.map e.hom))
    exact h₃
  have hdet := detectsSections_of_etale
    (f := (Y.p.map (c.2 (Fin.last m.len)).down).hom.comp f)
    (RingHom.Etale.stableUnderComposition _ _ hf hE) hR' hw'
  have := (Prestack.leftFibrations_dgPointsAlgebra
    (ofFunctor (coyoneda.obj (op (Y.p.obj c.1)))).deRham).innerFibration
  have := SSet.quasicategory_of_innerFibration
    (Prestack.dgPoints.algebra (ofFunctor (coyoneda.obj (op (Y.p.obj c.1)))).deRham)
  have := (leftFibrations_elementsOver r F).innerFibration
  have := SSet.quasicategory_of_innerFibration (nerveElements r F).hom
  let q : Over.mk (nerveElements r F).hom ⟶
      Over.mk (fibrePowerObj.image (nerveElements r (Y.mapsFrom a)).hom m) :=
    Over.homMk (familiesComparison r (Y.mapsFrom a) m) rfl
  have : IsIso ((Over.forget _).map q) := isIso_familiesComparison r (Y.mapsFrom a) m
  have : IsIso q := isIso_of_reflects_iso q (Over.forget _)
  refine HasContractibleSections.of_isLocalAlong hW q (isLocalAlong_of_isIso hW q)
    (hdet.hasContractibleSections_of_trivialFibrations hW ht fun x hx => h _ ?_)
  obtain ⟨S, g, e₁, hg, he₁⟩ := hx
  obtain ⟨e₂, he₂⟩ := exists_edge_lift_of_rlp ht e₁
  let e₃ := (e₂.map ((nerveElements r F).hom ≫ (coveredPart a).ι)).ofEq
    (congrArg Subtype.val hz) rfl
  obtain ⟨e₄, he₄⟩ := Prestack.exists_edge_comp ε e₃ hε
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hta (op ⦋1⦌)) e₂.edge).symm.trans
      ((congrArg ((Prestack.dgPoints.algebra _).app _) he₂).trans he₁))
  exact ⟨S, φ ≫ g, e₄, hφ.comp hg, he₄⟩

end Detection

end DerivedGeometry.ClassicalPrestack
