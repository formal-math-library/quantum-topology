import Canon.Lemmas.InfinityCat.CommutativeModule.Proofs.AbsorbedTransport
import Canon.Lemmas.InfinityCat.Straightening.ConsequenceFibres

/-!
# The objects of a left-tensored infinity-category, absorbed

Let `M` be left tensored over the monoidal infinity-category underlying `q : V ⟶ N(Fin_*)`.  An
object of `M` over the first interval of a chain has an image over the last vertices.  With the
family of objects of `V` that it comes with this image is an absorbed object, and over each chain
the objects of `M` are the absorbed objects.

## Main definitions and results

* `InfinityCat.ModuleExistence.toAbsorbedObjects`
* `InfinityCat.ModuleExistence.isCoCartesianEdge_toAbsorbedObjects`
* `InfinityCat.ModuleExistence.isEquivalence_toAbsorbedObjects`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CobordismGeneral.FirstVertex MonoidalClosed FurtherNotions

noncomputable section

namespace InfinityCat

open coCartesianArrowsOver in
/-- A coCartesian arrow of a left-tensored infinity-category over an edge that keeps the last vertex
has the same last entry at its ends. -/
theorem IsLeftTensored.exists_entries_arrows {A M W : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
    (hM : IsLeftTensored p r) {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1)} (w : W _⦋0⦌)
    {m n : ℕ} {φ : ⦋m⦌ ⟶ ⦋n⦌} (hg : ihomEdge (g.app _ w) = (NDelta.edgeOf.{u} φ).edge)
    (hφ : φ.toOrderHom (Fin.last m) = Fin.last n) {b : (NDelta.{u} 1) _⦋0⦌}
    (hb : (g ≫ arrowEnd _ 1).app _ w = b)
    {y : (fibre (proj (r ≫ p) g) w : SSet.{u}) ⟶ fibre (r ≫ p) b}
    (hy : y ≫ (fibre (r ≫ p) b).ι = (fibre (proj (r ≫ p) g) w).ι ≫ finish (r ≫ p) g) :
    ∃ (F : (fibre (r ≫ p) ((g ≫ arrowEnd _ 0).app _ w) : SSet.{u}) ⟶ tensoredUnderlying p r)
      (G : (fibre (r ≫ p) b : SSet.{u}) ⟶ tensoredUnderlying p r),
        IsEquivalence (lift (fibreMap (p := r ≫ p) (q := p) r rfl _) F) ∧
        IsEquivalence (lift (fibreMap (p := r ≫ p) (q := p) r rfl b) G) ∧
          AreNaturallyEquivalent (startAt (r ≫ p) g w ≫ F) (y ≫ G) := by
  subst hb
  obtain rfl : y = finishAt (r ≫ p) g w :=
    (cancel_mono (fibre (r ≫ p) _).ι).1 (hy.trans (Subcomplex.lift_ι _ _).symm)
  have hs := hM.isCoCartesianFibration
  obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hs (edgeAt g w)
  obtain ⟨F, G, hF, hG, hFG⟩ := hM.exists_entries (edgeAt g w) hg hφ hH
  have := hs.1
  have := quasicategory_fibre (r ≫ p) (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌)
  refine ⟨F, G, hF, hG, (hFG.comp_left _).symm.trans ?_⟩
  rw [← Category.assoc]
  exact (areNaturallyEquivalent_start_comp hs w hH).comp_right G

namespace ModuleExistence

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {r : M ⟶ associativeMonoidalTotal q}

/-- The map to the algebra of a left-tensored infinity-category keeps coCartesian edges. -/
theorem isCoCartesianEdge_algebra (hq : IsSymmetricMonoidal q)
    (hr : IsLeftTensored (associativeMonoidal q) r) {e : M _⦋1⦌}
    (he : IsCoCartesianEdge (r ≫ associativeMonoidal q) e) :
    IsCoCartesianEdge q ((r ≫ pullback.fst _ _).app _ e) :=
  (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq.1
    (IsPullback.of_hasPullback q (NDelta.cut 1)) _).2 (hr.isCoCartesianEdge_map e he)

/-- The family of objects of a coCartesian arrow over the last vertices. -/
def restrictedFamily (hq : IsSymmetricMonoidal q) (hr : IsLeftTensored (associativeMonoidal q) r) :
    coCartesianArrowsOver (r ≫ associativeMonoidal q) lastVerticesArrows ⟶
      coCartesianArrowsOver q pointedAbsorption :=
  pullback.lift
    (Subcomplex.lift (coCartesianArrowsOver.arrow (r ≫ associativeMonoidal q) lastVerticesArrows ≫
        (ihom (Δ[1] : SSet.{u})).map (r ≫ pullback.fst _ _))
      (range_le_fullSubcomplex _ fun x => by
        change IsCoCartesianEdge q (ihomEdge (((ihom (Δ[1] : SSet.{u})).map _).app _ _))
        rw [ihomEdge_ihomMap]
        exact isCoCartesianEdge_algebra hq hr (coCartesianArrowsOver.isCoCartesianEdge_arrow x)))
    (coCartesianArrowsOver.proj _ _ ≫ elementsMap NMarked.cut) (by
      rw [← Category.assoc]
      refine (congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans ?_
      have h : (r ≫ pullback.fst q (NDelta.cut 1)) ≫ q =
          (r ≫ associativeMonoidal q) ≫ NMarked.cut ≫ NMarked.collapse := by
        rw [NMarked.cut_collapse, Category.assoc, pullback.condition, associativeMonoidal,
          Category.assoc]
      rw [Category.assoc, ← (ihom Δ[1]).map_comp, h, (ihom Δ[1]).map_comp]
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) coCartesianArrowsOver.arrow_map).trans ?_)
      rw [(ihom Δ[1]).map_comp, Category.assoc, reassoc_of% lastVerticesArrows_map, Category.assoc])

/-- The family lies over the marked sets of the intervals. -/
theorem restrictedFamily_proj (hq : IsSymmetricMonoidal q)
    (hr : IsLeftTensored (associativeMonoidal q) r) :
    restrictedFamily hq hr ≫ coCartesianArrowsOver.proj q pointedAbsorption =
      coCartesianArrowsOver.proj _ _ ≫ elementsMap NMarked.cut :=
  pullback.lift_snd _ _ _

/-- The arrows of the family. -/
theorem restrictedFamily_arrow (hq : IsSymmetricMonoidal q)
    (hr : IsLeftTensored (associativeMonoidal q) r) :
    restrictedFamily hq hr ≫ coCartesianArrowsOver.arrow q pointedAbsorption =
      coCartesianArrowsOver.arrow _ _ ≫ (ihom (Δ[1] : SSet.{u})).map (r ≫ pullback.fst _ _) := by
  rw [coCartesianArrowsOver.arrow, ← Category.assoc, restrictedFamily, pullback.lift_fst]
  exact Subcomplex.lift_ι _ _

/-- An object of `M` over an interval and its image over the last vertices, as a family with an
object over the products. -/
def toAbsorbedObjects (hq : IsSymmetricMonoidal q)
    (hr : IsLeftTensored (associativeMonoidal q) r) :
    coCartesianArrowsOver (r ≫ associativeMonoidal q) lastVerticesArrows ⟶ absorbedObjects q r :=
  pullback.lift (restrictedFamily hq hr) (coCartesianArrowsOver.finish _ _) (by
    refine pullback.hom_ext ?_ ?_
    · rw [absorbedProducts, Category.assoc, pullback.lift_fst, coCartesianArrowsOver.finish,
        ← Category.assoc, restrictedFamily_arrow, Category.assoc, map_arrowEnd]
      simp only [Category.assoc]
    · rw [absorbedProducts, Category.assoc, pullback.lift_snd, ← Category.assoc,
        restrictedFamily_proj, Category.assoc, elementsMap_reversedShapes,
        ← lastVerticesArrows_finish]
      exact coCartesianArrowsOver.finish_comp.symm)

/-- The absorbed objects lie over the marked sets of the intervals. -/
theorem toAbsorbedObjects_proj (hq : IsSymmetricMonoidal q)
    (hr : IsLeftTensored (associativeMonoidal q) r) :
    toAbsorbedObjects hq hr ≫ absorbedObjects.proj q r =
      coCartesianArrowsOver.proj _ _ ≫ elementsMap NMarked.cut := by
  rw [toAbsorbedObjects, pullback.lift_fst_assoc, restrictedFamily_proj]

/-- The family of objects that act is the image of the object. -/
theorem toAbsorbedObjects_family (hq : IsSymmetricMonoidal q)
    (hr : IsLeftTensored (associativeMonoidal q) r) :
    toAbsorbedObjects hq hr ≫ absorbedObjects.family q r =
      coCartesianArrowsOver.start _ _ ≫ r ≫ pullback.fst _ _ := by
  rw [toAbsorbedObjects, pullback.lift_fst_assoc, coCartesianArrowsOver.start, ← Category.assoc,
    restrictedFamily_arrow, Category.assoc, map_arrowEnd, ← Category.assoc]

/-- The object over the products is the image over the last vertices. -/
theorem toAbsorbedObjects_object (hq : IsSymmetricMonoidal q)
    (hr : IsLeftTensored (associativeMonoidal q) r) :
    toAbsorbedObjects hq hr ≫ absorbedObjects.object q r = coCartesianArrowsOver.finish _ _ :=
  pullback.lift_snd _ _ _

/-- Absorption keeps coCartesian edges. -/
theorem isCoCartesianEdge_toAbsorbedObjects (hq : IsSymmetricMonoidal q)
    (hr : IsLeftTensored (associativeMonoidal q) r)
    {e : coCartesianArrowsOver (r ≫ associativeMonoidal q) lastVerticesArrows _⦋1⦌}
    (he : IsCoCartesianEdge (coCartesianArrowsOver.proj _ _) e) :
    IsCoCartesianEdge (absorbedObjects.proj q r) ((toAbsorbedObjects hq hr).app _ e) := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have h := (coCartesianArrowsOver.isCoCartesianEdge_proj_iff hr.isCoCartesianFibration e).1 he
  rw [absorbedObjects.isCoCartesianEdge_proj_iff hq hr, ← NatTrans.comp_app_apply,
    ← NatTrans.comp_app_apply, toAbsorbedObjects_family, toAbsorbedObjects_object]
  exact ⟨isCoCartesianEdge_algebra hq hr h,
    coCartesianArrowsOver.isCoCartesianEdge_finish hr.isCoCartesianFibration h⟩

/-- The products lie over the intervals of the dimensions. -/
theorem absorbedProducts_comp : absorbedProducts q ≫ associativeMonoidal q =
    coCartesianArrowsOver.proj q pointedAbsorption ≫ reversedShapes _ :=
  pullback.lift_snd _ _ _

/-- The objects over the products lie over the intervals of the dimensions. -/
theorem absorbedObjects.object_comp : object q r ≫ r ≫ associativeMonoidal q =
    proj q r ≫ reversedShapes _ := by
  rw [← pullback.condition_assoc, absorbedProducts_comp, Category.assoc]

/-- The arrows to the first interval of a chain keep the last vertex. -/
theorem exists_lastVerticesArrows (c : (nerve (NDelta.{u} 1).Elements) _⦋0⦌) :
    ∃ (m n : ℕ) (φ : ⦋m⦌ ⟶ ⦋n⦌),
      ihomEdge (lastVerticesArrows.app _ c) = (NDelta.edgeOf.{u} φ).edge ∧
        φ.toOrderHom (Fin.last m) = Fin.last n := by
  have key : ∀ {X : (DeltaN.{u} 1)ᵒᵖ} {m : ℕ} (g : X ⟶ op (DeltaN.of fun _ => ⦋m⦌)),
      (g.unop 0).toOrderHom (Fin.last m) = Fin.last _ → ∃ (n : ℕ) (φ : ⦋m⦌ ⟶ ⦋n⦌),
        ComposableArrows.mk₁ g = (NDelta.edgeOf φ).edge ∧
          φ.toOrderHom (Fin.last m) = Fin.last n := by
    rintro ⟨⟨X⟩⟩ m g hg
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, X = fun _ => ⦋n⦌ :=
      ⟨(X 0).len, funext fun k => congrArg X (Subsingleton.elim k 0)⟩
    refine ⟨n, g.unop 0, congrArg ComposableArrows.mk₁ (Quiver.Hom.unop_inj (funext fun k => ?_)),
      hg⟩
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rfl
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective c
  obtain ⟨n, φ, h, hφ⟩ := key (lastVertices.app c) (Fin.ext (congrArg Fin.val
    ((congrArg (lastVertex c.2) (Fin.rev_last c.1.unop.len)).trans
      (congrArg (fun f => (Quiver.Hom.unop f 0).toOrderHom (Fin.last _)) (c.2.map_id 0)))))
  exact ⟨_, n, φ, (ihomEdge_curry_nerveHomotopy lastVertices c).trans h, hφ⟩

/-- **Over each interval an equivalence.** -/
theorem isEquivalence_toAbsorbedObjects (hq : IsSymmetricMonoidal q)
    (hr : IsLeftTensored (associativeMonoidal q) r)
    (c : (nerve (NDelta.{u} 1).Elements) _⦋0⦌) :
    IsEquivalence (fibreMapOver (elementsMap NMarked.cut) (toAbsorbedObjects hq hr)
      (toAbsorbedObjects_proj hq hr) c) := by
  have hs := hr.isCoCartesianFibration
  have hp := hr.isDeltaMonoidal.isCoCartesianFibration
  have := hs.1
  have := hp.1
  have := hq.isCoCartesianFibration.1
  have := quasicategory_fibre (r ≫ associativeMonoidal q) (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌)
  let d := (elementsMap NMarked.cut.{u}).app _ c
  have := quasicategory_fibre (associativeMonoidal q)
    ((lastVerticesArrows.{u} ≫ arrowEnd _ 0).app _ c)
  have := (coCartesianArrowsOver.isCoCartesianFibration_proj (g := pointedAbsorption)
    hq.isCoCartesianFibration).1
  have := quasicategory_fibre (coCartesianArrowsOver.proj q pointedAbsorption) d
  let T := fibreMapOver (elementsMap NMarked.cut) (toAbsorbedObjects hq hr)
      (toAbsorbedObjects_proj hq hr) c
  let S := fibreMapOver (reversedShapes _) _ (absorbedObjects.object_comp (q := q) (r := r)) d
  have hT : T ≫ (fibre (absorbedObjects.proj q r) d).ι = _ := Subcomplex.lift_ι _ _
  have hS : S ≫ (fibre (r ≫ associativeMonoidal q) _).ι = _ := Subcomplex.lift_ι _ _
  obtain ⟨m, n, φ, hg, hφ⟩ := exists_lastVerticesArrows c
  obtain ⟨F, G, hF, hG, hFG⟩ := hr.exists_entries_arrows c hg hφ (b := (reversedShapes _).app _ d)
    (y := T ≫ S) (by
      rw [lastVerticesArrows_finish, ← elementsMap_reversedShapes NMarked.cut]
      rfl) (by rw [Category.assoc, hS, reassoc_of% hT, toAbsorbedObjects_object])
  have hd := hG.of_isPullback_lift (isIsofibration_fibreMap _ _ hr.isIsofibration _)
    (isPullback_fibreMapOver
      (IsPullback.of_hasPullback (absorbedProducts q) r).flip (reversedShapes _)
        absorbedObjects.object_comp absorbedProducts_comp d)
  have hd' := hd.comp ((coCartesianArrowsOver.isEquivalence_startFibre
    hq.isCoCartesianFibration d).whiskerRight _)
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback (p' := associativeMonoidal q)
    (IsPullback.of_hasPullback q (NDelta.cut.{u} 1))
    (s := (lastVerticesArrows.{u} ≫ arrowEnd _ 0).app _ c)
    (v := (pointedAbsorption.{u} ≫ arrowEnd _ 0).app _ d) (by
      have h : (lastVerticesArrows.{u} ≫ arrowEnd _ 0) ≫ NDelta.cut 1 =
          elementsMap NMarked.cut ≫ pointedAbsorption ≫ arrowEnd _ 0 := by
        rw [lastVerticesArrows_start, Category.assoc, map_arrowEnd,
          reassoc_of% absorptionArrows_start, ← Category.assoc, firstVertex_naturality,
          Category.assoc, NMarked.cut_collapse]
      rw [← NatTrans.comp_app_apply, h, NatTrans.comp_app_apply])
  refine hd'.of_comp_right (IsEquivalence.of_areNaturallyEquivalent
    (((coCartesianArrowsOver.isEquivalence_startFibre hs c).comp hF).comp
      ((isEquivalence_of_isIso e.hom).whiskerRight _)) ?_)
  have hx : coCartesianArrowsOver.startAt (r ≫ associativeMonoidal q) lastVerticesArrows c ≫
      (fibre (r ≫ associativeMonoidal q) _).ι = _ := Subcomplex.lift_ι _ _
  have hy : coCartesianArrowsOver.startAt q pointedAbsorption d ≫ (fibre q _).ι = _ :=
    Subcomplex.lift_ι _ _
  have h : (coCartesianArrowsOver.startAt (r ≫ associativeMonoidal q) lastVerticesArrows c ≫
      fibreMap (p := r ≫ associativeMonoidal q) (q := associativeMonoidal q) r rfl _) ≫ e.hom =
    T ≫ fibreMap (p := absorbedObjects.proj q r) (q := coCartesianArrowsOver.proj q _)
      (pullback.fst _ _) rfl d ≫ coCartesianArrowsOver.startAt q pointedAbsorption d := by
    rw [← cancel_mono (fibre q _).ι]
    simp only [Category.assoc]
    rw [he, hy, Straightening.fibreMap_ι_assoc, Straightening.fibreMap_ι_assoc, reassoc_of% hx,
      reassoc_of% hT]
    exact congrArg (_ ≫ ·) (toAbsorbedObjects_family hq hr).symm
  rw [comp_lift, lift_whiskerRight, lift_whiskerRight, comp_lift, h]
  exact ((congrArg (AreNaturallyEquivalent _) (Category.assoc _ _ _)).mp hFG).lift _

end ModuleExistence

end InfinityCat
