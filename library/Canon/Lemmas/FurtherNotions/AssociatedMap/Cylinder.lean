import Canon.Lemmas.InfinityCat.Straightening.CylinderEnds
import Canon.Lemmas.InfinityCat.Straightening.Extension
import Canon.Lemmas.FurtherNotions.AssociatedMap.Arrows

/-!
# The cylinder of a map of coCartesian fibrations

A map `r : X ⟶ Y` of coCartesian fibrations over `K` that preserves coCartesian edges is associated
to its cylinder, a coCartesian fibration over `K × Δ¹` whose ends are `X` and `Y`.

## Main definitions and results

* `FurtherNotions.AssociatedMap.mapCylinder q r`, with `fromSource` and `fromTarget`.
* `FurtherNotions.AssociatedMap.isCoCartesianFibration_mapCylinder`
* `FurtherNotions.AssociatedMap.isPullback_fromSource`, `isPullback_fromTarget`: its ends.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.LeftStraighten InfinityCat.LeftStraighten.Family

namespace FurtherNotions.AssociatedMap

variable {K X Y : SSet.{u}} (q : Y ⟶ K) (r : X ⟶ Y)

/-- The family of the source over the first end. -/
abbrev sourceFamily : Family (zeroPart (snd K Δ[1]) : SSet.{u}) :=
  (ofMap (r ≫ q)).pull ((zeroPart (snd K Δ[1])).ι ≫ fst K Δ[1])

/-- The family of the target over the cylinder of the base. -/
abbrev targetFamily : Family (K ⊗ Δ[1] : SSet.{u}) :=
  (ofMap q).pull (fst K Δ[1])

/-- The map of families over the first end. -/
def familyMap :
    Family.Hom (sourceFamily q r) ((targetFamily q).pull (zeroPart (snd K Δ[1])).ι) where
  app _ v := ⟨r.app _ v.1, v.2⟩
  app_act θ _ v := Subtype.ext (NatTrans.naturality_apply r θ v.1)

/-- The family of the cylinder of a map. -/
abbrev cylinderFamily : Family (K ⊗ Δ[1] : SSet.{u}) :=
  cylinder (familyMap q r)

/-- The cylinder of a map over a base. -/
abbrev mapCylinder : SSet.{u} :=
  (cylinderFamily q r).total

/-- The cylinder lies over the cylinder of the base. -/
abbrev mapCylinder.proj : mapCylinder q r ⟶ K ⊗ Δ[1] :=
  (cylinderFamily q r).proj

/-- The map of families from the source, at all places of the cylinder. -/
def fromSourceHom : Family.Hom (ofMap ((r ≫ q) ▷ (Δ[1] : SSet.{u}))) (cylinderFamily q r) :=
  cylinderLift (familyMap q r)
    { app := fun _ v => ⟨r.app _ v.1.1, congrArg Prod.fst v.2⟩
      app_act := fun θ _ v => Subtype.ext (NatTrans.naturality_apply r θ v.1.1) }
    { app := fun _ v => ⟨v.1.1, congrArg Prod.fst v.2⟩
      app_act := fun _ _ _ => rfl }
    fun _ _ => rfl

/-- The objects of the source, at all places of the cylinder. -/
def fromSource : X ⊗ Δ[1] ⟶ mapCylinder q r :=
  (ofMapIso _).inv ≫ (fromSourceHom q r).totalMap

/-- The last end does not lie in the first part. -/
theorem notMem_zeroPart {d : SimplexCategoryᵒᵖ} {k : K.obj d} {t : (K ⊗ Δ[1] : SSet.{u}).obj d}
    (h : (ι₁ : K ⟶ K ⊗ Δ[1]).app d k = t) : t ∉ (zeroPart (snd K Δ[1])).obj d := by
  subst h
  exact fun h => Fin.zero_ne_one (show (0 : Fin 2) = 1 from (h 0).symm)

/-- The map of families from the target, over the last end. -/
noncomputable def fromTargetHom :
    Family.Hom (ofMap (q ≫ (ι₁ : K ⟶ K ⊗ Δ[1]))) (cylinderFamily q r) :=
  cylinderLift (familyMap q r)
    { app := fun _ v => ⟨v.1, congrArg Prod.fst v.2⟩
      app_act := fun _ _ _ => rfl }
    { app := fun b v => absurd b.2 (notMem_zeroPart (k := q.app _ v.1) v.2)
      app_act := fun {_ _ b _} _ _ v => absurd b.2 (notMem_zeroPart (k := q.app _ v.1) v.2) }
    fun w v => absurd w.2 (notMem_zeroPart (k := q.app _ v.1) v.2)

/-- The objects of the target, in the last end of the cylinder. -/
noncomputable def fromTarget : Y ⟶ mapCylinder q r :=
  (ofMapIso _).inv ≫ (fromTargetHom q r).totalMap

/-- The source lies over the places of the cylinder. -/
@[reassoc]
theorem fromSource_proj : fromSource q r ≫ mapCylinder.proj q r = (r ≫ q) ▷ Δ[1] := rfl

/-- The target lies over the last end. -/
@[reassoc]
theorem fromTarget_proj : fromTarget q r ≫ mapCylinder.proj q r = q ≫ ι₁ := rfl

/-- In the last end the objects of the source are their images. -/
@[reassoc]
theorem ι₁_fromSource : ι₁ ≫ fromSource q r = r ≫ fromTarget q r := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine cylinder_total_ext rfl (Subtype.ext ?_) fun {d'} θ w h => absurd w.2 ?_
  · exact Functor.map_id_apply Y d _
  · exact notMem_zeroPart (k := (r ≫ q).app d' (X.map θ x))
      ((NatTrans.naturality_apply ((r ≫ q) ≫ (ι₁ : K ⟶ K ⊗ Δ[1])) θ x).trans h)

/-- An isomorphism from the fibres of a map to a restricted family gives a pullback square. -/
theorem isPullback_ofMapIso {X' B B' : SSet.{u}} {p : X' ⟶ B'} {E : Family B} {g : B' ⟶ B}
    (φ : Family.Iso (ofMap p) (E.pull g)) :
    IsPullback ((ofMapIso p).inv ≫ φ.totalMap ≫ E.pullMap g) p E.proj g := by
  have : IsIso φ.totalMap := inferInstanceAs (IsIso φ.totalIso.hom)
  have h := (IsPullback.of_horiz_isIso (⟨by
    rw [Category.assoc, Family.Iso.totalMap_proj, ← ofMapIso_hom_comp, Iso.inv_hom_id_assoc,
      Category.comp_id]⟩ : CommSq ((ofMapIso p).inv ≫ φ.totalMap) p (E.pull g).proj
        (𝟙 B'))).paste_horiz (Straightening.isPullback_pullMap E g)
  rwa [Category.id_comp, Category.assoc] at h

/-- The source is the first end of the cylinder. -/
theorem isPullback_fromSource :
    IsPullback (ι₀ ≫ fromSource q r) (r ≫ q) (mapCylinder.proj q r) ι₀ := by
  let c₀ : K ⟶ (zeroPart (snd K Δ[1]) : SSet.{u}) := Subcomplex.lift ι₀ (by
    rintro d _ ⟨b, rfl⟩ i
    rfl)
  let φ₀ : Family.Iso (ofMap (r ≫ q)) ((cylinderFamily q r).pull ι₀) :=
    ((cylinderZeroIso (familyMap q r)).pull c₀).symm
  exact isPullback_ofMapIso φ₀

/-- The target is the last end of the cylinder. -/
theorem isPullback_fromTarget :
    IsPullback (fromTarget q r) q (mapCylinder.proj q r) ι₁ := by
  have hne : ∀ {d : SimplexCategoryᵒᵖ} (b : K.obj d),
      stdSimplex.asOrderHom ((snd K Δ[1]).app d ((ι₁ : K ⟶ K ⊗ Δ[1]).app d b)) 0 ≠ 0 :=
    fun b h => Fin.zero_ne_one (show (0 : Fin 2) = 1 from h.symm)
  let φ₁ : Family.Iso ((cylinderFamily q r).pull ι₁) (ofMap q) :=
    { equiv := fun {d} b => Equiv.ofBijective
        ((cylinderToTarget (familyMap q r)).app ((ι₁ : K ⟶ K ⊗ Δ[1]).app d b))
        (cylinderTargetBijective _ _ (hne b))
      equiv_act := fun θ h v => (cylinderToTarget (familyMap q r)).app_act θ
        ((NatTrans.naturality_apply (ι₁ : K ⟶ K ⊗ Δ[1]) θ _).symm.trans (congrArg _ h)) v }
  have h : fromTarget q r =
      (ofMapIso q).inv ≫ φ₁.symm.totalMap ≫ (cylinderFamily q r).pullMap ι₁ := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
    refine congrArg (Sigma.mk ((ι₁ : K ⟶ K ⊗ Δ[1]).app d (q.app d y))) ?_
    exact ((φ₁.equiv (q.app d y)).symm_apply_apply
      ((fromTargetHom q r).app ((ι₁ : K ⟶ K ⊗ Δ[1]).app d (q.app d y)) ⟨y, rfl⟩)).symm
  rw [h]
  exact isPullback_ofMapIso φ₁.symm

variable {q r} (hq : IsCoCartesianFibration q) (hs : IsCoCartesianFibration (r ≫ q))
  (hr : ∀ e, IsCoCartesianEdge (r ≫ q) e → IsCoCartesianEdge q (r.app _ e))

/-- An edge of a restricted family of fibres is coCartesian when it is coCartesian in the source of
the map. -/
theorem isCoCartesianEdge_ofMap_pull {B B' Z : SSet.{u}} {p : Z ⟶ B} (hp : IsCoCartesianFibration p)
    {g : B' ⟶ B} {t : ((ofMap p).pull g).total _⦋1⦌} (ht : IsCoCartesianEdge p t.2.1) :
    IsCoCartesianEdge ((ofMap p).pull g).proj t := by
  have hE := Straightening.isCoCartesianFamily_ofMap hp
  refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hE
    (Straightening.isPullback_pullMap _ g) t).1 ?_
  exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp
    (IsPullback.of_horiz_isIso (⟨(ofMapIso_hom_comp p).trans (Category.comp_id _).symm⟩ :
      CommSq (ofMapIso p).hom (ofMap p).proj p (𝟙 B))) _).1 ht

include hq in
/-- The objects of the source move along coCartesian edges. -/
theorem isCoCartesianEdge_fromSource (hs : IsCoCartesianFibration (r ≫ q)) (e : X _⦋1⦌)
    (t : (Δ[1] : SSet.{u}) _⦋1⦌) (he : IsCoCartesianEdge (r ≫ q) e)
    (hre : IsCoCartesianEdge q (r.app _ e)) :
    IsCoCartesianEdge (mapCylinder.proj q r) ((fromSource q r).app _ (e, t)) := by
  refine Straightening.isCoCartesianEdge_cylinder_of (isCoCartesianEdge_ofMap_pull hq hre)
    fun a ha => isCoCartesianEdge_ofMap_pull hs ?_
  have key := cylinder_base_eq ha (rfl : 𝟙 (op ⦋1⦌) = 𝟙 (op ⦋1⦌)) a.1 (Functor.map_id_apply _ _ _)
  have he' : X.map (𝟙 (op ⦋1⦌)) e = ((cylinderZeroIso (familyMap q r)).totalMap.app _ a).2.1 :=
    (congrArg Subtype.val key).symm
  rw [← he', Functor.map_id_apply]
  exact he

include hq hs hr in
/-- The cylinder is a coCartesian fibration. -/
theorem isCoCartesianFibration_mapCylinder : IsCoCartesianFibration (mapCylinder.proj q r) := by
  have hs' := Straightening.isCoCartesianFamily_ofMap hs
  refine Straightening.isCoCartesianFamily_cylinder (hs'.pull _)
    ((Straightening.isCoCartesianFamily_ofMap hq).pull _) fun a ha =>
      isCoCartesianEdge_ofMap_pull (g := (zeroPart (snd K Δ[1])).ι ≫ fst K Δ[1]) hq (hr _ ?_)
  refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hs
    (IsPullback.of_horiz_isIso (⟨(ofMapIso_hom_comp _).trans (Category.comp_id _).symm⟩ :
      CommSq (ofMapIso (r ≫ q)).hom (ofMap (r ≫ q)).proj (r ≫ q) (𝟙 K)))
    (((ofMap (r ≫ q)).pullMap _).app _ a)).2 ?_
  exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hs'
    (Straightening.isPullback_pullMap _ _) a).2 ha

/-- In a pullback square, an equivalence over the base of the right-hand map gives equivalences of
the fibres of the left-hand map. -/
theorem isEquivalence_fibreMapOver_of_isPullback {A B C S T : SSet.{u}} {a : A ⟶ S} {b : B ⟶ T}
    {c : C ⟶ T} [InnerFibration b] [InnerFibration c] {g : S ⟶ T} {t : A ⟶ B}
    (sq : IsPullback t a b g) {e : B ⟶ C} (he : IsEquivalenceOver b c e) {h : (t ≫ e) ≫ c = a ≫ g}
    (s : S _⦋0⦌) : IsEquivalence (fibreMapOver g (t ≫ e) h s) := by
  have : InnerFibration a := ⟨MorphismProperty.of_isPullback sq InnerFibration.mem⟩
  have : Quasicategory (fibre a s : SSet.{u}) := quasicategory_fibre a s
  refine (congrArg IsEquivalence ((cancel_mono (fibre c _).ι).1 ?_)).mp
    ((isEquivalence_of_isIso (fibreIsoOfIsPullback sq s).hom).comp (he.isEquivalence_fibreMap _))
  rw [fibreMapOver_ι, Category.assoc, Straightening.fibreMap_ι, ← Category.assoc,
    fibreIsoOfIsPullback_hom_ι, Category.assoc]

include hq hs hr in
/-- **A map of coCartesian fibrations is associated to every fibration equivalent to its
cylinder.** -/
theorem isAssociatedMap_of_isEquivalenceOver [Quasicategory K] {E : SSet.{u}} {P : E ⟶ K ⊗ Δ[1]}
    (hP : IsCoCartesianFibration P) {e : mapCylinder q r ⟶ E}
    (he : IsEquivalenceOver (mapCylinder.proj q r) P e) : IsAssociatedMap P q r := by
  have hC := isCoCartesianFibration_mapCylinder hq hs hr
  obtain ⟨hep, hec, -⟩ := CatTransfer.exists_inverse_preserving hC hP he
  have := hP.1
  have := hC.1
  refine isAssociatedMap_of_arrows hP hq hs (κ := fromSource q r ≫ e) (h := fromTarget q r ≫ e)
    (by rw [Category.assoc, hep]; rfl)
    (fun a t ha => hec _ (isCoCartesianEdge_fromSource hq hs a t ha (hr _ ha)))
    (fun k => ?_) (by rw [Category.assoc, hep]; rfl)
    (fun a ha => hec _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hC
      (isPullback_fromTarget q r) a).2 ha))
    (isEquivalence_fibreMapOver_of_isPullback (isPullback_fromTarget q r) he) ?_
  · exact isEquivalence_fibreMapOver_of_isPullback (isPullback_fromSource q r) he k
  · rw [ι₁_fromSource_assoc]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _

end FurtherNotions.AssociatedMap
