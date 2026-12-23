import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ProjectiveLineAdjointable
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.LineAtlasPush
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.LineInfinity
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.LineOperations
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.LineTransport

/-!
# The bound on pushes from the projective line over a field

Over a point with values in a field the union of the two charts is an atlas shaped like a line,
with the point at infinity as the origin of the second chart, and on each chart every sheaf is the
cofibre of an endomorphism of the universal object of its values.  So the push of a sheaf on the
de Rham projective line that is bounded by `m` at field points and vanishes at infinity is bounded
by `m + 2`.

## Main results

* `LanglandsTheory.fieldBound_push_union`: the bound for the union of the charts over the point;
* `LanglandsTheory.lineBound_add_two`: the bound for the projective line.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite
open SSet InfinityCat InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
open CategoryTheory.Triangulated CommDGAlgCat AlgebraicGeometry

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The path replacement maps to itself by the identity. -/
theorem toPathReplacement_id {U V : Prestack k} (g : U ⟶ V) :
    fibreProduct.toPathReplacement (𝟙 V) g = 𝟙 (pathReplacement g) :=
  fibreProduct.hom_ext ((fibreProduct.toPathReplacement_fst _ _).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
    ((fibreProduct.toPathReplacement_snd _ _).trans (Category.id_comp _).symm)
    ((fibreProduct.toPathReplacement_path _ _).trans (Category.id_comp _).symm)

/-- A pullback without homology at a strongly initial point is zero. -/
theorem isZero_sheafPullback_of_forall_homologyVanishes {Z : Prestack k}
    [iS : HasShift (qcohHo.obj (op Z)) ℤ]
    [iP : Preadditive (qcohHo.obj (op Z))] [HasZeroObject (qcohHo.obj (op Z))]
    [∀ n : ℤ, (shiftFunctor (qcohHo.obj (op Z)) n).Additive]
    [Pretriangulated (qcohHo.obj (op Z))]
    (hψ : letI : HasShift (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ := iS
      ∃ ψ : SuspensionIso (QCoh Z : SSet.{u + 1})
        (shiftFunctor (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ)),
        ∀ K : Triangle (qcohHo.obj (op Z)),
          K ∈ (distTriang (qcohHo.obj (op Z))) ↔ IsCofiberTriangle ψ K)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {a : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    (ha : (dgPoints.algebra Z).app _ a = algebraVertex R) (hai : InfinityCat.IsStronglyInitial a)
    {U : qcohHo.obj (op Z)} (hU : HasUnitValue ha U) {W : Prestack k} (c : Z ⟶ W)
    {M : qcohHo.obj (op W)}
    (h : ∀ p : (dgPoints W : SSet.{u + 1}) _⦋0⦌, (dgPoints.algebra W).app _ p = algebraVertex R →
      (∀ {T : Prestack k} (g : W ⟶ T),
        (Hom.points g).app _ p.1.1 = (Hom.points (c ≫ g)).app _ a.1.1) →
      ∀ n a', ((valueTuple W M.as.as p).obj a').toDGModule.HomologyVanishes n) :
    IsZero ((sheafPullback c).obj M) := by
  obtain ⟨G, rfl⟩ : ∃ G : (QCoh W : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj G : SSet.hoFunctor.obj (QCoh W : SSet.{u + 1})) = M :=
    SSet.Truncated.HomotopyCategory.mk_surjective M
  refine isZero_of_forall_hom_shift_eq_zero hψ ha hai hU fun n f => ?_
  let _ : HasShift (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ := iS
  let _ : Preadditive (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) := iP
  obtain ⟨φ, -⟩ := hψ
  have hv := forall_homologyVanishes_pullback c G a (-n)
    (h _ ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (dgPointsMap_algebra c) (op ⦋0⦌)) a).trans ha) (fun g => rfl) (-n))
  rw [valueTuple_eq_pointValue ha] at hv
  have hG := (forall_hom_shift_eq_zero_iff ha hai φ hU
    (SSet.hoObj ((underlyingPullback c).app _ G)) n).2 (hv 0)
  exact hG f

omit [CharZero k] in
/-- Pullback in three steps is zero where pullback along the composite is. -/
theorem isZero_sheafPullback₃ [Algebra ℚ k] {A B C W : Prestack k} (f : A ⟶ B) (g : B ⟶ C)
    (h : C ⟶ W) {M : qcohHo.obj (op W)} (hz : IsZero ((sheafPullback (f ≫ g ≫ h)).obj M)) :
    IsZero ((sheafPullback f).obj ((sheafPullback g).obj ((sheafPullback h).obj M))) := by
  rwa [sheafPullback_obj_eq rfl, sheafPullback_obj_eq rfl]

/-- At a dg point where the coordinate has class zero it pulls back to zero. -/
theorem map_pullEnd_eq_zero_of_section [∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
    {V S : Prestack k} {r : V ⟶ point k} {s : S ⟶ point k} {o : point k ⟶ V}
    (h : o ≫ r = 𝟙 (point k)) {P R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {x : (dgPoints V : SSet.{u + 1}) _⦋0⦌} {hx : (dgPoints.algebra V).app _ x = algebraVertex P}
    {y : (dgPoints (pathReplacement s) : SSet.{u + 1}) _⦋0⦌}
    (hy : (dgPoints.algebra (pathReplacement s)).app _ y = algebraVertex R)
    (hyi : InfinityCat.IsStronglyInitial y) {M : qcohHo.obj (op V)} (hM : HasUnitValue hx M)
    {c : zeroCycles P.1} {τ : End M}
    (hτ : (valueFunctor hx).map τ = scalarEnd (toZeroHomology P.1 c) _) {φ : P.1 ⟶ R.1}
    (e : SSet.Edge x ((dgPointsMap (fibreProduct.fst (𝟙 (point k)) s ≫ o)).app _ y))
    (he : (dgPoints.algebra V).app _ e.edge = (algebraEdge φ).edge)
    (hc : toZeroHomology R.1 (zeroCyclesMap φ c) = 0) :
    (sheafPullback (fibreProduct.mapLeft (g := s) o h)).map
      (pullEnd (fibreProduct.fst r s) rfl τ) = 0 := by
  rw [map_pullEnd _ rfl τ (fibreProduct.mapLeft_fst o h) rfl
    (sheafPullback_obj_eq (fibreProduct.mapLeft_fst o h) M)]
  suffices h₀ : (pullEnd (fibreProduct.fst (𝟙 (point k)) s ≫ o) rfl τ : _ ⟶ _) = 0 by
    rw [h₀, zero_comp, comp_zero]
  have := isEquivalence_valueFunctor hy hyi
  let := hoPreadditive (isStableCategory_moduleCategory R)
  have := hasBinaryBiproducts_hoModule R
  have := additive_valueFunctor hy hyi
  refine (valueFunctor hy).map_injective ((valueFunctor_map_pullEnd rfl he hM c hτ).trans ?_)
  rw [hc, Functor.map_zero]
  exact congrArg (fun z : CatCenter _ => z.app _) (map_zero (scalarCenter R))

/-- **The values at the origin of the second chart**: they vanish when those of field points off
the first chart do. -/
theorem isZero_pullback_origin [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
    [∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
    [∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
    [∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
    [∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
    (hψ : ∀ T : Prestack k,
      letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
      ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
        (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
        ∀ K : Triangle (qcohHo.obj (op T)),
          K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
    {Y : Prestack k} {p : Y ⟶ point k} (L : LineAtlas p) {S : Prestack k} (s : S ⟶ point k)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {y : (dgPoints (pathReplacement s) : SSet.{u + 1}) _⦋0⦌}
    (hy : (dgPoints.algebra (pathReplacement s)).app _ y = algebraVertex R)
    (hyi : InfinityCat.IsStronglyInitial y) {U : qcohHo.obj (op (pathReplacement s))}
    (hU : HasUnitValue hy U) (o : pathReplacement s ⟶ fibreProduct L.r₁ s)
    (hrange : ∀ y', (Hom.points L.i).app (op ⦋0⦌) y' ≠
      (Hom.points (o ≫ fibreProduct.fst L.r₁ s ≫ L.q₁ ≫ L.j)).app (op ⦋0⦌) y.1.1)
    {M : qcohHo.obj (op (fibreProduct p s))}
    (hoff : ∀ q : (dgPoints (fibreProduct p s) : SSet.{u + 1}) _⦋0⦌,
      (dgPoints.algebra _).app _ q = algebraVertex R →
      (Hom.points (fibreProduct.fst p s)).app _ q.1.1 ∉
        Set.range ((Hom.points L.i).app (op ⦋0⦌)) →
      ∀ d a, ((valueTuple _ M.as.as q).obj a).toDGModule.HomologyVanishes d) :
    IsZero ((sheafPullback o).obj ((sheafPullback (fibreProduct.mapLeft L.q₁ L.hq₁)).obj
      ((sheafPullback (fibreProduct.mapLeft L.j L.hj)).obj M))) := by
  refine isZero_sheafPullback₃ _ _ _
    (isZero_sheafPullback_of_forall_homologyVanishes (hψ _) hy hyi hU _ fun q hq hpts =>
      hoff q hq fun ⟨y', hy'⟩ => hrange y' (hy'.trans ((hpts (fibreProduct.fst p s)).trans ?_)))
  simp only [Category.assoc, fibreProduct.mapLeft_fst, fibreProduct.mapLeft_fst_assoc]

set_option maxHeartbeats 600000 in
/-- **The bound for the union of the two charts over a point with values in a field.** -/
theorem fieldBound_push_union (m : ℤ) (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (hR : IsFieldAlgebra R) (s : Prestack.Spec ((toAnimated k).app _ (algebraVertex R)) ⟶ point k)
    (M : qcohHo.obj (op (fibreProduct
      (toPoint (deRhamOfFunctor.obj (⨆ j, LineCover.chartImage k j).toFunctor)) s)))
    (hM : fieldBound _ m M)
    (hoff : ∀ (R' : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (p : (dgPoints (fibreProduct
        (toPoint (deRhamOfFunctor.obj (⨆ j, LineCover.chartImage k j).toFunctor)) s) :
          SSet.{u + 1}) _⦋0⦌),
      (dgPoints.algebra _).app _ p = algebraVertex R' → IsFieldAlgebra R' →
      (Hom.points (fibreProduct.fst
        (toPoint (deRhamOfFunctor.obj (⨆ j, LineCover.chartImage k j).toFunctor)) s)).app _
          p.1.1 ∉
        Set.range ((Hom.points (deRhamOfFunctor.map (LineCover.toUnion k 0))).app (op ⦋0⦌)) →
      ∀ d a, ((valueTuple _ M.as.as p).obj a).toDGModule.HomologyVanishes d)
    (N : qcohHo.obj (op (pathReplacement s)))
    (η : M ⟶ (sheafPullback (fibreProduct.toPathReplacement _ s)).obj N)
    (hη : (sheafPullback (fibreProduct.toPathReplacement _ s)).IsUniversalArrowTo η) :
    fieldBound _ (m + 2) N := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hψ⟩ := exists_triangulated_qcohHo (k := k)
  have hT := isEquivalence_toAnimated (k := k)
  obtain ⟨O, hO⟩ := exists_sheaf_hasUnitValue (k := k)
  obtain ⟨B, ψ₀, ψ₁, t, q, v₀, v₁, q₀₁, hf₀, hf₁, hl₀, hl₁, ⟨htX, hmul⟩, hq, hbij, ⟨η₀, hη₀⟩,
    ⟨η₁, hη₁⟩, w₀, w₁, hp₀, hp₁⟩ := exists_lineChartMaps (k := k)
  let P := polynomialDGAlgebra k 1
  let V := Spec ((toAnimated k).app _ (algebraVertex P))
  let W := Spec ((toAnimated k).app _ (algebraVertex B))
  let F := forget (CommAlgCat.{u} k)
  let qL : V ⟶ (deRhamOfFunctor (k := k)).obj F := q
  have hmono : ∀ {F' G : CommAlgCat.{u} k ⥤ Type u} (α : F' ⟶ G),
      (∀ R, Function.Injective (α.app R)) → Mono (Hom.points ((deRhamOfFunctor (k := k)).map α)) :=
    fun α hα => mono_deRhamMap_ofFunctorMap α hα
  let L : LineAtlas
      (toPoint ((deRhamOfFunctor (k := k)).obj (⨆ j, LineCover.chartImage k j).toFunctor)) :=
    { p₀ := toPoint ((deRhamOfFunctor (k := k)).obj F)
      p₁ := toPoint ((deRhamOfFunctor (k := k)).obj F)
      p₀₁ := toPoint ((deRhamOfFunctor (k := k)).obj (LineCover.unitPoints k).toFunctor)
      r₀ := toPoint V
      r₁ := toPoint V
      r₀₁ := toPoint W
      i := (deRhamOfFunctor (k := k)).map (LineCover.toUnion k 0)
      j := (deRhamOfFunctor (k := k)).map (LineCover.toUnion k 1)
      a := (deRhamOfFunctor (k := k)).map (LineCover.unitPoints k).ι
      b := (deRhamOfFunctor (k := k)).map (LineCover.inverseCoordinate k)
      q₀ := qL
      q₁ := qL
      q₀₁ := q₀₁
      α := v₀
      β := v₁
      hi := hom_eq_toPoint _
      hj := hom_eq_toPoint _
      ha := hom_eq_toPoint _
      hb := hom_eq_toPoint _
      hq₀ := hom_eq_toPoint _
      hq₁ := hom_eq_toPoint _
      hq₀₁ := hom_eq_toPoint _
      hα := hom_eq_toPoint _
      hβ := hom_eq_toPoint _
      w := by rw [← Functor.map_comp, ← Functor.map_comp, LineCover.toUnion_square]
      w₀ := w₀
      w₁ := w₁
      mono_i := hmono _ (LineCover.injective_toUnion k 0)
      mono_j := hmono _ (LineCover.injective_toUnion k 1)
      mono_b := hmono _ (LineCover.injective_inverseCoordinate k)
      cover := LineCover.exists_points_eq k
      inter := LineCover.exists_points_inter k
      preimage₀ := hp₀
      preimage₁ := hp₁ }
  let x := Spec.dgIdentityPoint (algebraVertex P)
  have hxi : InfinityCat.IsStronglyInitial x :=
    isStronglyInitial_dgPoint_of_point hT V (InfinityCat.HomInitial.isStronglyInitial_identity _)
  let w := Spec.dgIdentityPoint (algebraVertex B)
  have hwi : InfinityCat.IsStronglyInitial w :=
    isStronglyInitial_dgPoint_of_point hT W (InfinityCat.HomInitial.isStronglyInitial_identity _)
  have hx : (dgPoints.algebra V).app _ x = algebraVertex P := rfl
  have hw : (dgPoints.algebra W).app _ w = algebraVertex B := rfl
  have hMx : HasUnitValue hx ((sheafPullback (toPoint V)).obj O) := hO (toPoint V) hx
  obtain ⟨τ, hτ, -⟩ := exists_scalarEndomorphism hxi hMx t
  obtain ⟨ηp, a, haX, hηp, hpoly⟩ := exists_polynomialDGAlgebra_coordinate (k := k)
  obtain rfl : a = t := Subtype.ext (haX.trans htX.symm)
  have hline := isUniversallyLeftAdjointable_lineToDeRham q a hq hbij
  have := isIso_dgPointsMap_snd_point s
  let u' := inv (dgPointsMap (fibreProduct.snd (𝟙 (point k)) s))
  obtain ⟨y, hy, hyi⟩ : ∃ y : (dgPoints (pathReplacement s) : SSet.{u + 1}) _⦋0⦌,
      (dgPoints.algebra (pathReplacement s)).app _ y = algebraVertex R ∧
        InfinityCat.IsStronglyInitial y := by
    refine ⟨u'.app _ (Spec.dgIdentityPoint (algebraVertex R)), ?_,
      (isStronglyInitial_app_iff_of_isIso u' _).2 (isStronglyInitial_dgPoint_of_point hT _
        (InfinityCat.HomInitial.isStronglyInitial_identity _))⟩
    have e : u' ≫ dgPoints.algebra (pathReplacement s) = dgPoints.algebra _ :=
      (IsIso.inv_comp_eq _).2 (dgPointsMap_algebra (fibreProduct.snd (𝟙 (point k)) s)).symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌))
      (Spec.dgIdentityPoint (algebraVertex R))
  obtain ⟨z, hz, hzi, -, -⟩ := exists_dgPoint_fibreProduct_point (toPoint V) s hx hxi hy hyi
  obtain ⟨z', hz', hzi', -, -⟩ := exists_dgPoint_fibreProduct_point (toPoint W) s hw hwi hy hyi
  obtain ⟨hnoeth, hdisc⟩ := noetherian_discrete_tensorSemifree hR
  have hU : HasUnitValue hy ((sheafPullback (pathReplacement.proj s)).obj O) :=
    hO (pathReplacement.proj s) hy
  have hVz : HasUnitValue hz
      ((sheafPullback (fibreProduct.fst (toPoint V) s)).obj
        ((sheafPullback (toPoint V)).obj O)) :=
    (sheafPullback_obj_eq rfl O).symm ▸ hO (fibreProduct.fst (toPoint V) s ≫ toPoint V) hz
  have hWz : HasUnitValue hz'
      ((sheafPullback (fibreProduct.fst (toPoint W) s)).obj
        ((sheafPullback (toPoint W)).obj O)) :=
    (sheafPullback_obj_eq rfl O).symm ▸ hO (fibreProduct.fst (toPoint W) s ≫ toPoint W) hz'
  have hcons : ∀ (r : V ⟶ point k) (h : qL ≫ toPoint ((deRhamOfFunctor (k := k)).obj F) = r) (M),
      IsZero ((sheafPullback (fibreProduct.mapLeft (g := s) qL h)).obj M) → IsZero M := by
    rintro r rfl M hM'
    exact isZero_of_pullback_mapLeft_line q a hq hbij (toPoint ((deRhamOfFunctor (k := k)).obj F)) s
      (fun T => isStableCategory_qcoh T)
      (fun T => (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
        exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
        exists_adjunction_baseChange T).2.2) M hM'
  have hv : L.Values τ τ s :=
    { poly₀ := polynomialAt_pullEnd_fst hy hxi hyi hMx hτ hηp hpoly hU _
      poly₁ := polynomialAt_pullEnd_fst hy hxi hyi hMx hτ hηp hpoly hU _
      localizes₀ := localizesAt_pullEnd_fst hy hxi hyi hMx hτ L.hα hw hwi hf₀ hl₀ η₀ hη₀ rfl
      localizes₁ := localizesAt_pullEnd_fst hy hxi hyi hMx hτ L.hβ hw hwi hf₁ hl₁ η₁ hη₁ rfl
      compact₀ := factorsFiniteSums_of_hasUnitValue hz hzi hVz
      compact₁ := factorsFiniteSums_of_hasUnitValue hz hzi hVz
      compact₀₁ := factorsFiniteSums_of_hasUnitValue hz' hzi' hWz
      small₀ := locallySmall_qcohHo_of_isStronglyInitial hz hzi
      small₁ := locallySmall_qcohHo_of_isStronglyInitial hz hzi
      small₀₁ := locallySmall_qcohHo_of_isStronglyInitial hz' hzi'
      detect₀ := fun X h => isZero_of_forall_hom_shift_eq_zero (hψ _) hz hzi hVz h
      detect₁ := fun X h => isZero_of_forall_hom_shift_eq_zero (hψ _) hz hzi hVz h
      conservative₀ := fun M h => hcons _ L.hq₀ M h
      conservative₁ := fun M h => hcons _ L.hq₁ M h }
  obtain ⟨o, ho⟩ := exists_lineOrigin a q htX hq
  obtain ⟨⟨φ, e, he, hφ⟩, hrange⟩ := ho (pathReplacement.proj s) y hy hR
  refine fieldBound_push_of_lineAtlas hψ L hR s hy hyi hO rfl ?_ (hline.isLeftAdjointableAt_field _)
    (hline.isLeftAdjointableAt_field _) hv hdisc hz hzi hdisc hz hzi
    (fibreProduct.mapLeft (g := s) o
      ((hom_eq_toPoint (o ≫ toPoint V)).trans (hom_eq_toPoint (𝟙 _)).symm))
    ((mapLeft_comp_toPathReplacement _).trans (toPathReplacement_id s))
    (map_pullEnd_eq_zero_of_section _ hy hyi hMx hτ e he hφ) hM
    (isZero_pullback_origin hψ L s hy hyi hU _ (fun y' hy' => hrange y' (hy'.trans (congrArg
      (fun g => (Hom.points g).app (op ⦋0⦌) y.1.1) (fibreProduct.mapLeft_fst_assoc _ _ _))))
      (fun q hq => hoff R q hq hR)) ?_ ?_ hη
  · exact pullEnd_comp_pullEnd_eq_id hw hwi _ _ hη₀ hη₁ hMx hτ hmul
  · intro L₀ adj₀ X
    obtain ⟨f, δ, hf⟩ := exists_line_spencer_triangle hψ q a htX hq hbij L.hq₀ hy hyi hMx hτ rfl
      adj₀ hR X
    exact ⟨f, _, δ, hf⟩
  · exact fun L₁ adj₁ n x => exists_line_iterate_eq_zero hψ q a htX hq hbij L.hq₁ hy hyi hMx hτ
      _ adj₁ hR n x

/-- **The bound for the projective line over a point with values in a field.** -/
theorem lineBound_add_two (m : ℤ) : lineBound (k := k) m (m + 2) :=
  lineBound_of_union (fieldBound_push_union m)

end LanglandsTheory

end
