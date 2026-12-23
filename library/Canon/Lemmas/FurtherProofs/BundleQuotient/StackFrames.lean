import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaLocus
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaCharts

/-!
# Frames of semistable families of bundles

If determinants of values of sections detect which bundles are semistable, then families with an
invertible determinant are semistable, and a family has a frame of sections with an invertible
determinant near each semistable member. So semistability is open.

## Main results

* `BundleQuotient.Setting.hasSemistableAdjoint_of_isThetaFrame`
* `BundleQuotient.Setting.exists_isThetaFrame`: frames near semistable members.
* `BundleQuotient.Setting.exists_opens`: semistability is open.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands CategoryTheory.Functor
open ClassicalLanglands.BunG (TwoChartTorsor Model exists_algebra_hom exists_model_hom
  exists_isRealisation_family nonempty_model)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)

/-- A geometric point of an open subscheme. -/
theorem AlgebraicGeometry.IsOpenImmersion.exists_comp_eq {S : Scheme.{u}} {Y Z : Over S} (j : Y ⟶ Z)
    [IsOpenImmersion j.left] {K : Type u} [Field K] {b : Spec (.of K) ⟶ S} (s : Over.mk b ⟶ Z)
    {p : Y.left} (hp : j.left p = s.left (IsLocalRing.closedPoint K)) :
    ∃ s' : Over.mk b ⟶ Y, s' ≫ j = s := by
  have h : Set.range s.left ⊆ Set.range j.left := by
    rintro _ ⟨q, rfl⟩
    rw [Subsingleton.elim (α := Spec (.of K)) q (IsLocalRing.closedPoint K)]
    exact ⟨p, hp⟩
  have hs := IsOpenImmersion.lift_fac j.left s.left h
  exact ⟨Over.homMk (IsOpenImmersion.lift j.left s.left h)
    (by rw [← Over.w j, reassoc_of% hs, Over.w s]), Over.OverMorphism.ext hs⟩

/-- Every point of a scheme is the image of a geometric point. -/
theorem CategoryTheory.Over.exists_geometricPoint {S : Scheme.{u}} (Z : Over S) (t : Z.left) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (b : Spec (.of K) ⟶ S) (s : Over.mk b ⟶ Z),
      s.left (IsLocalRing.closedPoint K) = t :=
  let i : Spec (.of (AlgebraicClosure (Z.left.residueField t))) ⟶ Z.left :=
    Spec.map (CommRingCat.ofHom (algebraMap (Z.left.residueField t) _)) ≫
      Z.left.fromSpecResidueField t
  ⟨_, inferInstance, inferInstance, i ≫ Z.hom, Over.homMk i rfl,
    Scheme.fromSpecResidueField_apply t _⟩

namespace BundleQuotient.Setting

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {D : Setting C.toTwoChartCurve H}

/-- The member of a family at a geometric point is semistable exactly if it has a frame with an
invertible determinant. -/
theorem DetectsSemistable.pullback_iff (hD : D.DetectsSemistable) {K : Type u} [Field K]
    [IsAlgClosed K] [Algebra k K] {T : TwoChartTorsor H C.toTwoChartCurve K} (M : Model T)
    {y : Bun X ((Spec (.of H)).asOver (Spec (.of k)))} (u : M.obj ⟶ y) :
    (y.torsor.pullback (X ◁ u.base)).HasSemistableAdjoint
        (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left ↔ ∃ l w, D.IsThetaFrame l T w := by
  obtain ⟨T', q₀, q₁, hq⟩ := exists_isRealisation_family C (y.torsor.pullback (X ◁ u.base))
  let M' : Model T' := ⟨_, q₀, q₁, hq⟩
  let u' : M'.obj ⟶ y := { base := u.base, map := .ofPullback _ _ }
  obtain ⟨v, -, -⟩ := IsFiberedInGroupoids.existsUnique_lift (p := Bun.toBase) u' u (𝟙 M.obj.base)
    (Category.id_comp _)
  obtain ⟨v', -, -⟩ := IsFiberedInGroupoids.existsUnique_lift (p := Bun.toBase) u u' (𝟙 M.obj.base)
    (Category.id_comp _)
  obtain ⟨f, φ, -⟩ := M'.exists_map M v
  obtain ⟨f', φ', -⟩ := M.exists_map M' v'
  exact (hD.2 T' M').trans ⟨fun ⟨l, w, h⟩ ↦ ⟨l, _, h.map φ⟩, fun ⟨l, w, h⟩ ↦ ⟨l, _, h.map φ'⟩⟩

/-- Maps of families keep the semistability of members at geometric points. -/
theorem DetectsSemistable.pullback_comp_iff (hD : D.DetectsSemistable)
    {y z : Bun X ((Spec (.of H)).asOver (Spec (.of k)))} (f : z ⟶ y) {K : Type u} [Field K]
    [IsAlgClosed K] {b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)}
    (s : Over.mk b ⟶ z.base) :
    (y.torsor.pullback (X ◁ (s ≫ f.base))).HasSemistableAdjoint (snd X (Over.mk b)).left ↔
      (z.torsor.pullback (X ◁ s)).HasSemistableAdjoint (snd X (Over.mk b)).left := by
  obtain ⟨g, rfl⟩ := Spec.map_surjective b
  let : Algebra k K := g.hom.toAlgebra
  obtain ⟨T', M', u, rfl⟩ := exists_model_hom C z (R := K) s
  exact (hD.pullback_iff M' (u ≫ f)).trans (hD.pullback_iff M' u).symm

/-- Families with an invertible determinant are semistable. -/
theorem hasSemistableAdjoint_of_isThetaFrame (hD : D.DetectsSemistable) {R : Type u} [CommRing R]
    [Algebra k R] {T : TwoChartTorsor H C.toTwoChartCurve R} (M : Model T) {l w}
    (h : D.IsThetaFrame l T w) : Bun.HasSemistableAdjoint M.obj := by
  intro K _ _ b s _
  obtain ⟨f, rfl⟩ := Spec.map_surjective b
  let : Algebra k K := f.hom.toAlgebra
  obtain ⟨T', M', u, rfl⟩ := exists_model_hom C M.obj (R := K) s
  obtain ⟨g, φ, -⟩ := M.exists_map M' u
  exact (hD.pullback_iff M' u).2 ⟨l, _, h.map φ⟩

omit [CharZero k] in
/-- If the member of a family at a point with values in a field has a frame with an invertible
determinant, so has the family near the point. -/
theorem IsThetaFrame.exists_isOpenImmersion {K : Type u} [Field K] [Algebra k K]
    {T' : TwoChartTorsor H C.toTwoChartCurve K} {l w} (hw : D.IsThetaFrame l T' w) (M' : Model T')
    {y : Bun X ((Spec (.of H)).asOver (Spec (.of k)))} (u' : M'.obj ⟶ y) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (T : TwoChartTorsor H C.toTwoChartCurve R)
      (M : Model T) (u : M.obj ⟶ y) (s : M'.obj.base ⟶ M.obj.base),
      IsOpenImmersion u.base.left ∧ s ≫ u.base = u'.base ∧ ∃ v, D.IsThetaFrame l T v := by
  obtain ⟨R₀, j, hj, p, hp⟩ :=
    Scheme.exists_Spec_apply_eq (u'.base.left (IsLocalRing.closedPoint K))
  obtain ⟨_, i, rfl⟩ := exists_algebra_hom (A := R₀) j
  obtain ⟨T₀, M₀, u₀, rfl⟩ := exists_model_hom C y i
  have : IsOpenImmersion u₀.base.left := hj
  obtain ⟨s₀, hs₀⟩ := IsOpenImmersion.exists_comp_eq u₀.base (K := K) u'.base hp
  obtain ⟨v, ⟨hv, -⟩, -⟩ := IsFiberedInGroupoids.existsUnique_lift (p := Bun.toBase) u₀ u' s₀ hs₀
  obtain ⟨f, φ, rfl⟩ := M₀.exists_map M' v
  obtain ⟨g, hg, hgood⟩ := hw.exists_locus φ
  obtain ⟨T, ⟨j⟩⟩ := T₀.exists_hom (IsScalarTower.toAlgHom k R₀ (Localization.Away g))
  obtain ⟨M⟩ := nonempty_model T
  let e : Localization.Away g →ₐ[k] K :=
    IsLocalization.liftAlgHom (M := Submonoid.powers g) (f := f) fun y ↦ by
      obtain ⟨i, hi⟩ := y.2
      rw [← hi, map_pow]
      exact (isUnit_iff_ne_zero.2 hg).pow i
  have he : e.comp (IsScalarTower.toAlgHom k R₀ (Localization.Away g)) = f :=
    AlgHom.ext fun r ↦ by simp [e]
  refine ⟨_, inferInstance, inferInstance, T, M, M₀.map M j ≫ u₀, algHomEquivSpec e, ?_, ?_,
    hgood _ _ T j (IsLocalization.Away.algebraMap_isUnit g)⟩
  · have : IsOpenImmersion (algHomEquivSpec
        (IsScalarTower.toAlgHom k R₀ (Localization.Away g))).left :=
      inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (algebraMap R₀ (Localization.Away g)))))
    exact inferInstanceAs (IsOpenImmersion ((algHomEquivSpec
      (IsScalarTower.toAlgHom k R₀ (Localization.Away g))).left ≫ u₀.base.left))
  · have h : algHomEquivSpec e ≫ algHomEquivSpec (IsScalarTower.toAlgHom k R₀ _) =
        algHomEquivSpec f := by rw [← algHomEquivSpec_comp, he]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u₀.base) (h.trans hv)).trans hs₀)

/-- **Near a semistable member a family has a frame with an invertible determinant.** -/
theorem exists_isThetaFrame (hD : D.DetectsSemistable)
    (y : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) {K : Type u} [Field K] [IsAlgClosed K]
    {b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)} (s : Over.mk b ⟶ y.base)
    (hs : (y.torsor.pullback (X ◁ s)).HasSemistableAdjoint (snd X (Over.mk b)).left) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (T : TwoChartTorsor H C.toTwoChartCurve R)
      (M : Model T) (u : M.obj ⟶ y) (s' : Over.mk b ⟶ M.obj.base),
      IsOpenImmersion u.base.left ∧ s' ≫ u.base = s ∧ ∃ l w, D.IsThetaFrame l T w := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective b
  let : Algebra k K := f.hom.toAlgebra
  obtain ⟨T', M', u', rfl⟩ := exists_model_hom C y (R := K) s
  obtain ⟨l, w, hw⟩ := (hD.pullback_iff M' u').1 hs
  obtain ⟨R, _, _, T, M, u, s', hu, hs', hT⟩ := hw.exists_isOpenImmersion M' u'
  exact ⟨R, _, _, T, M, u, s', hu, hs', l, hT⟩

/-- **Semistability is open.** -/
theorem exists_opens (hD : D.DetectsSemistable)
    (y : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) :
    ∃ U : y.base.left.Opens, ∀ {z} (f : z ⟶ y),
      Bun.HasSemistableAdjoint z ↔ f.base.left ⁻¹ᵁ U = ⊤ := by
  refine ⟨sSup {V | ∃ z, Bun.HasSemistableAdjoint z ∧
      ∃ (u : z ⟶ y) (_ : IsOpenImmersion u.base.left),
    V = u.base.left.opensRange}, fun {z} f ↦ ⟨fun hz ↦ ?_, fun h K _ _ b s _ ↦ ?_⟩⟩
  · refine top_le_iff.1 fun t _ ↦ ?_
    obtain ⟨K, _, _, b, s, rfl⟩ := z.base.exists_geometricPoint t
    obtain ⟨R, _, _, T, M, u, s', hu, hs', l, w, hw⟩ := exists_isThetaFrame hD y (s ≫ f.base)
      ((hD.pullback_comp_iff f s).2 (hz K b s))
    refine TopologicalSpace.Opens.mem_sSup.2
      ⟨_, ⟨_, hasSemistableAdjoint_of_isThetaFrame hD M hw, u, hu, rfl⟩, ?_⟩
    exact ⟨s'.left (IsLocalRing.closedPoint K),
      congr($(congrArg Over.Hom.left hs') (IsLocalRing.closedPoint K))⟩
  · have ht : s.left (IsLocalRing.closedPoint K) ∈ f.base.left ⁻¹ᵁ _ := h.ge (Set.mem_univ _)
    obtain ⟨_, ⟨z', hz', u, hu, rfl⟩, p, hp⟩ := TopologicalSpace.Opens.mem_sSup.1 ht
    obtain ⟨s', hs'⟩ := IsOpenImmersion.exists_comp_eq u.base (s ≫ f.base) hp
    exact (hD.pullback_comp_iff f s).1 (hs' ▸ (hD.pullback_comp_iff u s').2 (hz' K b s'))

end BundleQuotient.Setting
