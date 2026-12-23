/-
Lemmas only: the greatest degrees of the hat homologies for the two basepoints of a knot.
-/
import Canon.Lemmas.FloerAnalysis.INV.Proofs.TowerHomology
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PointSystems
import Canon.Lemmas.Manifold.NoncriticalFunction
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkHomology.Proofs.PointDegrees
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.AgreeingTop
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.SpinSystem

/-!
# The greatest degrees for the two basepoints of a knot

The hat homologies of a diagram of a knot for its two basepoints have greatest degrees of the same
parity.  A diffeomorphism isotopic to the identity moves the first basepoint to the second one and
fixes the surface near the upper circles.  The lower circles and their images bound discs in one
handlebody, so they are joined off the second basepoint, and the generators keep their signs.

## Main results

* `FurtherNotions.KnotFloer.exists_isGreatest_second`: the greatest degrees.
-/

open Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
  FloerTheory.AbsoluteGrading FloerAnalysis.FlavourLevels FurtherProofs.FloerNaturality
  FurtherNotions.LinkKnotFloer Manifold3
open FloerTheory.GradingAgreement (exists_dual_system)
open HeegaardFloer.MaslovParity (torusSign)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower isDiagramFamily_upper)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KnotFloer

section Pointed

variable {D : PointedDiagram}

/-- **Moving a point** off the upper circles: a diffeomorphism isotopic to the identity that fixes
the surface near the circles. -/
theorem exists_moving_diffeomorph (hk : D.k = 1) {p q : D.Surface} (hp : p ∉ circleSet D.upper)
    (hq : q ∉ circleSet D.upper) :
    ∃ φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface, φ p = q ∧
      Manifold.IsSmoothlyIsotopicRefl φ ∧ ∀ x ∈ circleSet D.upper, ∀ᶠ y in 𝓝 x, φ y = y := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hU : IsClosed (circleSet D.upper) := (BP.PairData.isClosed_circleSet D).2
  obtain ⟨W, hWo, hWc, hWK, -, hWU⟩ := Manifold.exists_isCompact_isPreconnected_superset_of_isOpen
    hU.isOpen_compl
    ((isDiagramFamily_iff_isSystem hk).1 (isDiagramFamily_upper D)).isPreconnected_compl
    (K := {p, q}) (toFinite _).isCompact (by rintro _ (rfl | rfl) <;> assumption) hp
  obtain ⟨φ, hφ, hφW, -, hφi⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) hWo hWc (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (hWK (mem_insert _ _)) (hWK (mem_insert_of_mem _ rfl))
  refine ⟨φ, hφ, hφi, fun x hx => ?_⟩
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hWU h hx] with y hy
  exact hφW y fun h => hy (subset_closure h)

/-- The images of circles agree with them where the diffeomorphism fixes the surface. -/
theorem agreeNear_comp {φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} {U : Set D.Surface}
    (h : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, φ y = y) {n : ℕ} {b : Fin n → Circle → D.Surface}
    (hb : ∀ i, Continuous (b i)) : AgreeNear U b fun i => φ ∘ b i := fun i t ht => by
  have hx : b i t ∈ U := ht.elim id fun h' => φ.injective (h _ h').self_of_nhds ▸ h'
  exact ((hb i).tendsto t).eventually (h _ hx)

/-- **Test maps.**  For every lower circle some map to the circle winds along it alone, and along
the images of the circles under a diffeomorphism isotopic to the identity as along the circles. -/
theorem exists_testMap (hk : D.k = 1) {φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
    (hφ : Manifold.IsSmoothlyIsotopicRefl φ) (i : Fin D.d) :
    ∃ u : C(D.Surface, Circle),
      (∀ j, Circle.degree (u.comp ⟨φ ∘ D.lower j,
          φ.continuous.comp (D.lower_isSmoothEmbedding j).isEmbedding.continuous⟩) =
        Circle.degree (u.comp ⟨D.lower j, (D.lower_isSmoothEmbedding j).isEmbedding.continuous⟩)) ∧
      ∀ j, Circle.degree
        (u.comp ⟨D.lower j, (D.lower_isSmoothEmbedding j).isEmbedding.continuous⟩) ≠ 0 ↔ j = i := by
  have hS : _root_.Surface.IsOfType D.Surface D.d 0 0 := by
    have := D.d_add_one
    rw [show D.d = D.genus by omega]
    exact D.isOfType
  have ha := isAttachingFamily_of_isDiagramFamily hk (isDiagramFamily_lower D) ⟨0, by omega⟩
  obtain ⟨c, hc, hac⟩ := exists_dual_system hS ha
  obtain ⟨v, hv, -⟩ := hac.exists_dual_classes ha hc
  obtain ⟨u, hu⟩ := cls_surjective (v i)
  obtain ⟨Ψ, hΨ, h0, h1⟩ := hφ.exists_family
  refine ⟨u, fun j => ?_, fun j => ?_⟩
  · have hc := (D.lower_isSmoothEmbedding j).isEmbedding.continuous
    have hh : ContinuousMap.Homotopic (⟨D.lower j, hc⟩ : C(Circle, D.Surface))
        ⟨φ ∘ D.lower j, φ.continuous.comp hc⟩ :=
      ⟨{ toFun := fun s => Ψ s.1 (D.lower j s.2)
         continuous_toFun := hΨ.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk (hc.comp continuous_snd))
         map_zero_left := fun _ => h0 _
         map_one_left := fun _ => h1 _ }⟩
    exact (Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl u).comp hh)).symm
  · have := hv j i
    rw [← hu, degree_cls] at this
    rw [this]
    simp

variable {δ : PointedDegree}

/-- **Equivalent sets of torsion generators** have homology in the same absolute degrees. -/
theorem hasHat_iff_of_areDegreeKeptEquivalentOn (hδ : IsMoveDegree δ) {E : PointedDiagram}
    (hk : D.k = 1) (hk' : E.k = 1) {S : Set D.Generator} {S' : Set E.Generator} {r : ℚ}
    (ht : ∀ x ∈ S, IsTorsionAt D x) (ht' : ∀ x ∈ S', IsTorsionAt E x)
    (h : AreDegreeKeptEquivalentOn δ D S E S') : HasHat δ D S r ↔ HasHat δ E S' r := by
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  obtain ⟨J, hJ⟩ := exists_isPlusRegular A
  obtain ⟨A'⟩ := Diag.nonempty_analyticData E
  obtain ⟨J', hJ'⟩ := exists_isPlusRegular A'
  exact ⟨fun hS => hasHat_of_areDegreeKeptEquivalentOn hδ hk ht hk' ht' h hJ
      (hS A J hJ ⟨0, by omega⟩),
    fun hS => hasHat_of_areDegreeKeptEquivalentOn hδ hk' ht' hk ht h.symm hJ'
      (hS A' J' hJ' ⟨0, by omega⟩)⟩

/-- **The hat homologies for two basepoints** have the same signs in the same absolute degrees, when
all generators have one relative degree and the lower circles are joined to their images. -/
theorem hasHat_signSet_atPoint_iff (hδ : IsMoveDegree δ) (hp : HasProductDegree δ) (hk : D.k = 1)
    (hD : D.IsAdmissible) (hgr : IsGradedSet D univ) {p : D.Surface}
    (hp' : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hE : (D.atPoint hk hp').IsAdmissible)
    (hj : ∀ φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface, Manifold.IsSmoothlyIsotopicRefl φ →
      MOV.IsSystem {p} (fun i => φ ∘ D.lower i) →
        MOV.SystemsJoined {p} D.lower fun i => φ ∘ D.lower i) (q r : ℚ) (η : ℤˣ) :
    HasHat δ (D.atPoint hk hp') (signSet δ (D.atPoint hk hp') q η) r ↔
      HasHat δ D (signSet δ D q η) r := by
  let m : Fin D.k := ⟨0, by omega⟩
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : Nonempty (Fin D.k) := ⟨m⟩
  let E := D.atPoint hk hp'
  have hEw : range E.w = {p} := range_const
  obtain ⟨φ, hφm, hφ, hφU⟩ := exists_moving_diffeomorph hk (p := D.w m) (q := p)
    (fun h => D.w_notMem m (Or.inr h)) fun h => hp' (Or.inr h)
  have hDw : φ '' range D.w = {p} := by
    rw [← range_comp]
    refine (congrArg range (funext fun i => ?_)).trans (range_const (ι := Fin D.k))
    rw [Function.comp_apply, Subsingleton.elim i m, hφm]
  have hsys : MOV.IsSystem {p} fun i => φ ∘ D.lower i :=
    hDw ▸ ((isDiagramFamily_iff_isSystem hk).1 (isDiagramFamily_lower D)).map φ
  have hb : IsDiagramFamily E fun i => φ ∘ D.lower i :=
    (isDiagramFamily_iff_isSystem (D := E) hk).2 (hEw ▸ hsys)
  have hag : AgreeNear (circleSet E.upper) E.lower fun i => φ ∘ D.lower i :=
    agreeNear_comp hφU fun i => (D.lower_isSmoothEmbedding i).isEmbedding.continuous
  let Q := withLower hb hag
  have hfix : ∀ x ∈ circleSet D.upper, φ x = x := fun x hx => (hφU x hx).self_of_nhds
  have he : D.IsPointedDiffeomorphism Q φ := by
    obtain ⟨Ψ, hΨ, h0, h1⟩ := hφ.exists_family
    refine ⟨?_, rfl, congrArg range (funext fun i => congrArg range (funext fun t => ?_)),
      hDw.trans hEw.symm⟩
    · have h := FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy Ψ hΨ h0 1
      rwa [show (⇑(Ψ 1) : D.Surface → D.Surface) = φ from funext h1] at h
    · exact hfix _ (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hQ : Q.IsAdmissible := INV.isAdmissible_of_areDiffeomorphic (z := ∅) ⟨φ, he, rfl⟩ hD
  -- from the second basepoint to the moved diagram
  refine (changesSigns_one (E := E) hδ hp hk (isDiagramFamily_lower E) hb (hEw ▸ hj φ hφ hsys)
    (fun i => Or.inr (exists_testMap hk hφ i)) (isDiagramFamily_upper E) E.crosses
    (hag.crosses E.crosses) hE hQ (isDiagramFamily_lower E) hb (isDiagramFamily_upper E) E.crosses
    (hag.crosses E.crosses) q r η).trans ?_
  rw [one_mul]
  -- the generators of the moved diagram are those of the first one
  have hfixes : ∀ (x : D.Generator) (y : Q.Generator) (t : Fin D.d → D.Surface),
      x.1 = SymmetricProductSpace.mk t → y.1 = SymmetricProductSpace.mk (fun i => φ (t i)) →
        y.1 = x.1 := by
    intro x y t hx hy
    obtain ⟨s, hs, hsx⟩ := x.2.2
    obtain ⟨ρ, hρ⟩ := (SymmetricProductSpace.mk_eq_mk_iff s t).1 (hsx.trans hx)
    rw [hx, hy]
    exact congrArg _ (funext fun i => hfix _ (mem_iUnion.2 ⟨ρ i, hρ ▸ hs (ρ i)⟩))
  have hcl : ∀ {F : PointedDiagram}, F.IsAdmissible → HasDomainAntichain F univ :=
    fun hF => hasDomainAntichain_of_isAdmissible hF _
  have hgrQ : IsGradedSet Q univ := hgr.of_matched m.pos m.pos
    ((isStepRelation_areMatchedEquivalentUpTo 0).holdsAtRegularPaths_of_isPointedDiffeomorphism
      (D' := Q) hasPlusPersistence hk φ he ⟨hk, hcl hD, isClassClosed_univ D⟩
      ⟨hk, hcl hQ, isClassClosed_univ Q⟩ fun _ _ _ _ _ _ => iff_of_true trivial trivial)
  have himg : IsImageSet (D' := Q) φ (signSet δ D q η) (signSet δ Q q η) := by
    intro h x y t hx hy
    have hxy := hfixes x y t hx hy
    have hs : torusSign Q.lower Q.upper y.1 = torusSign D.lower D.upper x.1 := by
      rw [hxy]
      exact hag.torusSign_eq D.isCurveFamily_upper D.isCurveFamily_lower Q.isCurveFamily_lower x.2
    have ht := hgr.isTorsionAt (mem_univ x)
    have hdeg := hδ.diffeomorphism D Q φ hk he h x y t hx hy ht
    exact and_congr (iff_of_true ht (hgrQ.isTorsionAt (mem_univ y))) (by rw [hs, hdeg])
  have heq := areDegreeKeptEquivalentOn_of_isPointedDiffeomorphism (D' := Q) hδ hk φ he
    (isClassClosed_signSet hδ hk) (isClassClosed_signSet hδ hk)
    (hasDomainAntichain_of_isAdmissible hD _) (hasDomainAntichain_of_isAdmissible hQ _) himg
    fun x _ y _ => hgr x trivial y trivial
  exact (hasHat_iff_of_areDegreeKeptEquivalentOn (E := Q) (S := signSet δ D q η)
    (S' := signSet δ Q q η) hδ hk hk (fun x hx => hx.1) (fun x hx => hx.1) heq).symm

end Pointed

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} (hd : 0 < D.genus + 1 - 1)

include hd in
/-- **The lower circles and their images** under a diffeomorphism isotopic to the identity are
joined off every point that they avoid. -/
theorem systemsJoined_comp {φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
    (hφ : Manifold.IsSmoothlyIsotopicRefl φ) {p : D.Surface} (h : MOV.IsSystem {p} D.lower)
    (h' : MOV.IsSystem {p} fun i => φ ∘ D.lower i) :
    MOV.SystemsJoined {p} D.lower fun i => φ ∘ D.lower i := by
  let X : BasedThreeManifold :=
    { carrier := Y, orientation := o, basepoint := D.inclusion D.basepoint }
  have hA := (diagramStage (X := X) D hd).placed
  have hS : _root_.Surface.IsOfType D.Surface (D.genus + 1 - 1) 0 0 :=
    (AnalyticBridge.pointed D hd).isOfType
  have := hS.compactSpace
  have := hS.connectedSpace
  have he : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ D.inclusion := hA.contMDiff
  have hde : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.inclusion x) := hA.injective_mfderiv
  have hlow : ∀ i, MOV.BoundsDiscIn (closure (diagramStage (X := X) D hd).side)
      (D.inclusion ∘ D.lower i) :=
    fun i => (hA.lower_null i).imp fun F hF => ⟨hF.1.trans sdiff_subset, hF.2⟩
  obtain ⟨Ψ, hΨ, h0, h1⟩ := hφ.exists_family
  refine MOV.systemsJoined_of_boundsDiscIn (M := X.toClosed) (isSide_diagramStage (hd := hd)) hS he
    hA.isEmbedding.injective hde hA.range_eq h h' hlow fun i => ?_
  obtain ⟨F, hF, hFc⟩ := MOV.exists_disc_of_homotopy
    (G := fun s : ℝ × Circle => D.inclusion (Ψ s.1 (D.lower i s.2)))
    (he.continuous.comp (hΨ.continuous.comp (continuous_fst.prodMk
      ((h.isSmoothEmbedding i).isEmbedding.continuous.comp continuous_snd))))
    (fun t _ u => (diagramStage (X := X) D hd).map_mem_sides.1 _)
    ((hlow i).imp fun F hF => ⟨hF.1, fun ζ u hu =>
      (hF.2 ζ u hu).trans (congrArg D.inclusion (h0 _).symm)⟩)
  exact ⟨F, hF, fun ζ u hu => (hFc ζ u hu).trans (congrArg D.inclusion (h1 _))⟩

/-- **The greatest degrees.**  For generic paths the homologies for the two basepoints have greatest
degrees of the same parity. -/
theorem exists_isGreatest_second {z : D.Surface}
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hF : BP.IsFiltered ⟨AnalyticBridge.pointed D hd, {z}⟩) {M A : D.Generator → ℤ}
    (h : IsBigraded (AnalyticBridge.pointed D hd) {z} M A) :
    D.HoldsForGenericPath fun J => ∀ c,
      IsGreatest (classDegrees (IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) D.basepoint J) M) c →
      ∃ c', IsGreatest (classDegrees (IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) z J) fun x => M x - 2 * A x) c' ∧ Even (c' - c) := by
  obtain ⟨δ, hδ, hp⟩ := exists_hasProductDegree
  let P := AnalyticBridge.pointed D hd
  let 𝒜 := AnalyticBridge.data D hd
  -- the second basepoint moved to a marked point of its region
  let E₀ := P.atPoint rfl hz
  obtain ⟨w, hw, hwz⟩ := Grid.exists_marked_mem_region E₀
    ⟨𝒜.marked, 𝒜.nearDiagonal, 𝒜.metric, 𝒜.isData, 𝒜.meetsEveryRegion⟩
  obtain ⟨p, rfl⟩ : ∃ p, w = fun _ => p :=
    ⟨w (0 : Fin 1), funext fun i => congrArg w (Subsingleton.elim (α := Fin 1) i 0)⟩
  have hpm : p ∈ 𝒜.marked := hw (0 : Fin 1)
  have hpo := 𝒜.mem_offCurves_of_mem_marked hpm
  let E := P.atPoint rfl hpo
  have hE : E.IsAdmissible :=
    (Grid.isAdmissible_moveBasepoints E₀ _ hwz).2 (isAdmissible_atPoint rfl hz hF)
  have hEJ : ∀ J : D.StructurePath, E.hatDifferential J = hatAt D J z := fun J =>
    (Grid.hatDifferential_moveBasepoints E₀ _ hwz J).trans (hatDifferential_atPoint D hd hz J)
  -- its gradings
  have h₀ : IsBigraded E₀ {D.basepoint} (fun x => M x - 2 * A x) fun x => -A x :=
    ⟨h.joined, fun x y φ μ f hμ hf => by
      have hw : ∑ i, f (P.w i) = f D.basepoint := Fin.sum_univ_one _
      have hz : ∑ i, f (E₀.w i) = f z := Fin.sum_univ_one _
      have := h.eq_sub x y φ μ f hμ hf
      rw [hw, finsum_mem_singleton] at this
      rw [hz, finsum_mem_singleton]
      omega⟩
  have hdeg := Grid.hasDegreeDifference_moveBasepoints E₀ _ hwz
  have hgr : IsGradedSet P univ := fun x _ y _ => by
    obtain ⟨m, hm⟩ := exists_hasDegreeDifference h x y
    exact ⟨m, hm, fun m' hm' => (sub_eq_of_isBigraded h hm').symm.trans (sub_eq_of_isBigraded h hm)⟩
  have hlow : MOV.IsSystem {p} D.lower := by
    rw [← show range E.w = {p} from range_const]
    exact (isDiagramFamily_iff_isSystem (D := E) rfl).1 (isDiagramFamily_lower E)
  have hcast : ∀ {d d' : (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator →₀ ZMod 2)}
      {N : D.Generator → ℤ} {c : ℤ}, d = d' → IsGreatest (classDegrees d N) c →
        IsGreatest (classDegrees d' N) c := fun h h' => h ▸ h'
  obtain ⟨U, hU, hUd, hUP⟩ := holdsForGenericPath_isPlusRegular 𝒜
  refine AnalyticBridge.holdsForGenericPath_of_data D hd ⟨U, hU, hUd, fun J hJ c hc => ?_⟩
  obtain ⟨c', hc', he⟩ := exists_isGreatest_classDegrees (D := E) (D' := P) (M' := M)
    (𝒜 := 𝒜.atPoint rfl hpm) hδ rfl rfl hE hF.1
    (hasHat_signSet_atPoint_iff hδ hp rfl hF.1 hgr hpo hE fun φ hφ => systemsJoined_comp hd hφ hlow)
    (Equiv.refl _) (fun _ => rfl) (M := fun x => M x - 2 * A x) (fun x => ⟨A x, by
      rw [Equiv.refl_apply]
      ring⟩)
    (fun x y m hm => sub_eq_of_isBigraded h₀ (hdeg ▸ hm)) (fun x y m => sub_eq_of_isBigraded h)
    (fun x y => (exists_hasDegreeDifference h₀ x y).imp fun m hm => hdeg ▸ hm)
    (exists_hasDegreeDifference h) (hUP J hJ) (hUP J hJ)
    (hcast (hatDifferential_pointed (J := J.1) hd).symm hc)
  exact ⟨c', hcast (hEJ J.1) hc', (Int.negOnePow_eq_iff _ _).1 he⟩

end FurtherNotions.KnotFloer
