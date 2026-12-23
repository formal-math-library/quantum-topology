/-
Thin slides keep the groups of twisted systems.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.Slide.Proofs.OuterThinSlide
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.BandModel
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.TripleGroups

/-!
# Thin slides and twisted groups

The signed triangle maps of a thin slide exist for twists of the systems by weights on the lower
circles, and they have units on the translates.  Cut down along two sets of generators that no hat
class leaves and that correspond under translation, such a map is bijective in homology.  So the
twisted groups before and after a thin slide of the upper circles are the same.

## Main results

* `FurtherNotions.SuturedTransfer.nonempty_equiv_of_criterion`: the groups of systems with a near map.
* `FurtherNotions.SuturedTransfer.exists_shiftKeepsGroups_thinSlide`: thin slides.
-/

open Set Function Filter Topology Finsupp HeegaardFloer Manifold3 FloerAnalysis.HS
open FloerAnalysis hiding MultiDiagram MultiAnalyticData AnalyticData
open FloerAnalysis.Isotopy (IsCircleWitness)
open FarFloer.Based FarFloer.Sutured
open FarFloer.Based.Isotopy (IsDiagramFamily isDiagramFamily_lower withCircles withTriple
  isAdmissible_withCircles eventually_isAdmissible_thinTriple)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam IsTranslateBy exists_matchedSlide
  thinCorners crosses_core_thinFamily exists_sum_degree_thinFamily exists_sum_degree_coreCurve
  nonempty_whitneyClass_thinFamily)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.SuturedTransfer

/-- **The middle pairs of thin slides** have cycles. -/
theorem hasThinMiddleCycles [Fact ((1 : ℝ≥0∞) ≤ 4)] : HasThinMiddleCycles := by
  have hR := isMoveRelation_hasSameHatGroups (hasSameHatGroups_of_isPointedDiffeomorphism
    (fun _ hP => hasSameHatGroups_self hP)
    fun _ _ F hD t₀ => Beltrami.Deformation.eventually_hasSameHatGroups F t₀ hD)
  have hbase : ∀ {N : MultiDiagram 3} (Δ : MultiAnalyticData N),
      N.IsAdmissible → HasTamedTriangleBase Δ 0 1 2 := fun Δ _ =>
    hasTamedTriangleBase_of_tamed FarFloer.Signs.hasTamedTriangleSystems Δ (by decide) (by decide)
      (by decide)
  refine hasThinMiddleCycles_of_invariance hR
    (Isotopy.isTranslateInvariant_hasSameHatGroups hR (fun _ hP => hasHatSquareZero hP) fun _ _ =>
      Isotopy.hasHatTranslateMaps_of_signedEnds hasHatSignedEnds fun _ Δ _ =>
        hasTamedTriangleBase_of_tamed FarFloer.Signs.hasTamedTriangleSystems Δ (by decide)
          (by decide) (by decide))
    (isFingerInvariant_hasSameHatGroups (fun _ hP => hasSameHatGroups_self hP)
      (fun _ hP => hasHatSquareZero hP) fun _ _ _ _ _ _ _ _ _ hQ hwit hG W =>
        hasHatFingerMaps_of_signedEnds hbase hasHatSignedEnds hQ hwit hG W)

/-- **Groups from a criterion.**  Systems with a signed map near the complex structure have the same
groups on closed sets that correspond, when all chain maps with its units and supports are bijective
in homology. -/
theorem nonempty_equiv_of_criterion {D : BasedDiagram} {a b c : Fin D.d → Circle → D.Surface}
    {ha : IsDiagramFamily D a} {hb : IsDiagramFamily D b} {hc : IsDiagramFamily D c}
    {hab : CurveFamily.Crosses a b} {hac : CurveFamily.Crosses a c} {E : Type*}
    {θ : SymmetricProductSpace D.Surface D.d}
    {R : SymmetricProductSpace D.Surface D.d → SymmetricProductSpace D.Surface D.d → Prop}
    {e : (withCircles ha hb hab).Generator → (withCircles ha hc hac).Generator}
    {e₀ e₁ : E → (withCircles ha hc hac).Generator}
    (hcrit : ∀ (dX : ((withCircles ha hb hab).Generator →₀ ℤ) →ₗ[ℤ] _)
      (dY : ((withCircles ha hc hac).Generator →₀ ℤ) →ₗ[ℤ] _) (F : _ →ₗ[ℤ] _),
      dX ∘ₗ dX = 0 → dY ∘ₗ dY = 0 → F ∘ₗ dX = dY ∘ₗ F → (∀ x, IsUnit (F (single x 1) (e x))) →
      (∀ m, IsUnit (dY (single (e₀ m) 1) (e₁ m))) →
      (∀ x y, F (single x 1) y ≠ 0 → ∃ f, IsTriangleDomain a b c x.1 θ y.1 f ∧
        (∀ v ∈ range D.w, f v = 0) ∧
        ∀ v ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f v) →
      (∀ y y', dY (single y 1) y' ≠ 0 →
        ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y.1 y'.1) (f : D.Surface → ℤ),
          IsDomain (range ∘ a) (range ∘ c) φ f ∧ (∀ v ∈ range D.w, f v = 0) ∧
          ∀ v ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f v) →
      (∀ u, dX u = 0 → F u ∈ LinearMap.range dY → u ∈ LinearMap.range dX) ∧
        ∀ u, dY u = 0 → ∃ u', dX u' = 0 ∧ u - F u' ∈ LinearMap.range dY)
    (hP : (withCircles ha hc hac).IsAdmissible) (hadm : (withCircles ha hb hab).IsAdmissible)
    {S : Set (withCircles ha hc hac).Generator} {S' : Set (withCircles ha hb hab).Generator}
    (hS : IsClassClosed S) (hS' : IsClassClosed S') (he : ∀ x, R x.1 (e x).1)
    (hcompat : ∀ x v, R x.1 v.1 → (x ∈ S' ↔ v ∈ S))
    {A : AnalyticData (withCircles ha hc hac)} {A' : AnalyticData (withCircles ha hb hab)}
    {o : Systems A} {o' : Systems A'}
    (hpair : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      HasOrbitSigns A K → ∀ m, IsUnit
        (hatSigned o K (single ⟨e₀ m, mem_univ _⟩ 1) ⟨e₁ m, mem_univ _⟩))
    (hmap : HasNearHatMaps o o' θ R)
    (Good Good' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop)
    (hG : A.HoldsForGenericPath Good) (hG' : A'.HoldsForGenericPath Good') :
    ∃ J J', Good J ∧ Good' J' ∧ Nonempty (hatGroupOn o' J' S' ≃+ hatGroupOn o J S) := by
  set LQ := Finsupp.domLCongr (R := ℤ) (M := ℤ)
    (Equiv.Set.univ (withCircles ha hb hab).Generator) with hLQ
  set LP := Finsupp.domLCongr (R := ℤ) (M := ℤ)
    (Equiv.Set.univ (withCircles ha hc hac).Generator) with hLP
  have hLQs : ∀ x, LQ.symm (single x 1) = single ⟨x, mem_univ x⟩ 1 := fun x => by
    simp [hLQ, Finsupp.domLCongr_symm]
  have hLPs : ∀ x, LP.symm (single x 1) = single ⟨x, mem_univ x⟩ 1 := fun x => by
    simp [hLP, Finsupp.domLCongr_symm]
  have hLPa : ∀ f y, LP f y = f ⟨y, mem_univ y⟩ := fun f y => by
    simp [hLP, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]
  obtain ⟨J, J', hJ, -, ⟨hgJ, hsJ, hdJ⟩, ⟨hgJ', -, hdJ'⟩, hnJ, -, F, hFsupp, hcomm, hFunit⟩ :=
    hmap _ _ (holdsForGenericPath_orbitSigns_square (hasHatSquareZero hP) A hG)
      (holdsForGenericPath_orbitSigns_square (hasHatSquareZero hadm) A' hG') _ (fun _ => True) hpair
      (Eventually.of_forall fun _ => trivial)
  obtain ⟨F', hF', hkeep, hsub, hiso⟩ := exists_hatTruncation o o' hcomm hS hS'
  obtain ⟨hi', hs'⟩ := hcrit (LQ.toLinearMap ∘ₗ hatSigned o' J' ∘ₗ LQ.symm.toLinearMap)
    (LP.toLinearMap ∘ₗ hatSigned o J ∘ₗ LP.symm.toLinearMap)
    (LP.toLinearMap ∘ₗ F' ∘ₗ LQ.symm.toLinearMap)
    (LinearMap.ext fun v => by
      simpa using congrArg LQ (LinearMap.congr_fun (hdJ' o') (LQ.symm v)))
    (LinearMap.ext fun v => by
      simpa using congrArg LP (LinearMap.congr_fun (hdJ o) (LP.symm v)))
    (LinearMap.ext fun v => by
      simpa using congrArg LP (LinearMap.congr_fun hF' (LQ.symm v)))
    (fun x => by
      have hu := hFunit ⟨x, mem_univ x⟩ ⟨e x, mem_univ _⟩ (he x)
      rw [← hkeep _ _ (hcompat x _ (he x))] at hu
      simpa [hLQs, hLPa] using hu)
    (fun m => by simpa [hLPs, hLPa] using hnJ hsJ m)
    (fun x y h => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hLQs, hLPa] at h
      exact hFsupp _ _ (hsub _ _ h))
    fun y y' h => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hLPs, hLPa] at h
      obtain ⟨φ, f, hf, hfw, hnn⟩ := exists_domain_of_hatSigned_ne_zero A hJ o h
      exact ⟨φ, f, hf, hfw, fun v hv => hnn v fun hv' =>
        hv'.elim (fun h' => hv.1.2 (Or.inl h')) hv.2⟩
  refine ⟨J, J', hgJ, hgJ', hiso ⟨fun v hv hFv => ?_, fun v hv => ?_⟩⟩
  · obtain ⟨u, hu⟩ := hFv
    obtain ⟨u', hu'⟩ := hi' (LQ v) (by simp [hv]) ⟨LP u, by simp [hu]⟩
    exact ⟨LQ.symm u', LQ.injective (by simpa using hu')⟩
  · obtain ⟨u', hu', w, hw⟩ := hs' (LP v) (by simp [hv])
    refine ⟨LQ.symm u', by simpa using hu', LP.symm w, LP.injective ?_⟩
    simpa [map_sub] using hw

/-- **A thin slide keeps twisted groups.**  Its translates may be asked to lie in given
neighbourhoods of the crossings, and its parameters to have any property that holds for small
ones. -/
theorem exists_shiftKeepsGroups_thinSlide (Λ : Type*) {D : BasedDiagram} {K : Set D.Surface}
    (B : SlideFrame D.Surface D.d K) (hcore : IsDiagramFamily D B.coreCurve)
    (hx : CurveFamily.Crosses D.lower B.coreCurve) {Tw : Set D.Surface} (hk : D.k = 1)
    (hwK : range D.w ⊆ K) (hTK : Tw ⊆ K)
    (harc : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft)
      (circleSet D.lower))
    (hcorners : Disjoint (thinCorners B) (circleSet D.lower))
    (hthin : ∀ ν η, IsThinParam B ν η → IsDiagramFamily D (thinFamily B ν η))
    (hwit : ∀ c, IsDiagramFamily D c → Disjoint K (circleSet c) →
      IsCircleWitness (range D.w) Tw D.lower c)
    (N : D.Surface → Set D.Surface)
    (hN : ∀ p ∈ circleSet D.lower ∩ circleSet B.coreCurve, N p ∈ 𝓝 p) {Small : ℝ → ℝ → Prop}
    (hSmall : ∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, ∀ᶠ η in 𝓝[>] (0 : ℝ), Small ν η) :
    ∃ (ν η : ℝ) (_ : IsThinParam B ν η) (_ : IsDiagramFamily D (thinFamily B ν η))
      (_ : CurveFamily.Crosses D.lower (thinFamily B ν η)) (T : D.Surface → D.Surface),
      Small ν η ∧ (∀ p ∈ circleSet D.lower ∩ circleSet B.coreCurve, T p ∈ N p) ∧
      ShiftKeepsGroups Λ B.coreCurve (thinFamily B ν η) T := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have ha := isDiagramFamily_lower D
  have hseg : segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ B.window :=
    FarFloer.Signs.segment_subset_window B
  have hcoreK : Disjoint K (circleSet B.coreCurve) := disjoint_iUnion_right.2 fun l => by
    rw [B.range_coreCurve l]
    refine disjoint_left.2 ?_
    rintro x hxK ⟨θ, rfl⟩
    exact B.isBandFamily_shell.notMem l (θ, 0) (by simp) hxK
  have hw₀ := hwit _ hcore hcoreK
  have hR : (withCircles ha hcore hx).IsAdmissible := isAdmissible_withCircles ha hcore hx hw₀
  obtain ⟨N₁, before, hN₁, htotal, hunits⟩ :=
    hasThinSlidePairs D K B D.lower ha Tw hcore hx hwK hTK hw₀ harc hcorners
  obtain ⟨N₂, hN₂, hcounts⟩ :=
    hasThinSlideCounts D K B D.lower ha hcore hx Tw hk hwK hTK hw₀ harc hcorners
  have hwoff : range D.w ⊆ (univ \ (circleSet D.lower ∪ circleSet B.coreCurve)) \
      B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨trivial, (withCircles ha hcore hx).w_notMem i⟩, fun hc =>
      disjoint_left.1 B.disjoint_avoid (image_mono hseg hc) (hwK (mem_range_self i))⟩
  obtain ⟨Q, Kw, circ, lo, hi, ch, q, -, -, hfar, -, -, -, -, hmatched⟩ :=
    exists_matchedSlide (B := B) (withCircles ha hcore hx).isCurveFamily_lower
      ha.isSmoothEmbedding (withCircles ha hcore hx).isCurveFamily_upper hx harc
      (finite_range D.w) hwoff hR (N := fun p => N p ∩ (N₁ p ∩ N₂ p))
      (fun p hp => inter_mem (hN p hp) (inter_mem (hN₁ p hp) (hN₂ p hp))) before htotal
  -- small parameters
  have hev : ∀ {P : ℝ → Prop}, (∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, P ν) → ∀ᶠ ν in 𝓝[>] (0 : ℝ), P ν :=
    fun ⟨_, h₀, h⟩ => mem_of_superset (Ioo_mem_nhdsGT h₀) h
  obtain ⟨ν, ⟨⟨hν, hmatched⟩, hunits, hcounts⟩, hsmall, hcycles⟩ :=
    ((((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and (hev hmatched)).and
      ((hev (hunits Q Kw circ lo hi ch q hfar)).and
        (hev (hcounts Q Kw circ lo hi ch q hfar)))).and
      ((hev hSmall).and (hev (hasThinMiddleCycles D K B hcore hk hwK)))).exists
  obtain ⟨η, ⟨⟨P, T, T', H, E, _, pos, j₀, j₁, e, hpos, hposx, hpair, hel, her₀, her₁, hcrit⟩,
    hunit, hcount⟩, hηsmall, hcycle, hadm⟩ :=
    ((hmatched.and (hunits.and hcounts)).and (hsmall.and (hcycles.and
      (eventually_isAdmissible_thinTriple ha hcore hx hwK hTK hw₀ hcorners hν)))).exists
  have hc : IsDiagramFamily D (thinFamily B ν η) := hthin ν η P
  have hcK : Disjoint K (circleSet (thinFamily B ν η)) := disjoint_iUnion_right.2 fun l =>
    ((FarFloer.Signs.thinFamilyAt_spec P (right_mem_Icc.2 zero_le_one)).1 l).2.symm
  have hw₁ := hwit _ hc hcK
  have hac := H.crosses
  have hRc : (withCircles ha hc hac).IsAdmissible := isAdmissible_withCircles ha hc hac hw₁
  refine ⟨ν, η, P, hc, hac, T, hηsmall, fun p hp => (H.near p hp).1.1,
    fun _ _ _ _ S' S hS' hS hST n G => ?_⟩
  -- the triple of the slide
  have hbc := crosses_core_thinFamily P
  obtain ⟨h3, hadm⟩ := hadm P hc hac
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (withTriple ha hcore hc hx hbc hac h3)
  obtain ⟨θ, hcount⟩ := hcount T T' (H.mono fun _ => inter_subset_right.trans inter_subset_right)
    hc hac hbc h3 hadm Δ
  obtain ⟨obc, hzero⟩ := hcycle D.lower ha hc hx hbc hac h3 hadm Δ
  have hθ : HasNearCycle Δ (show (1 : Fin 3) ≠ 2 by decide) obc θ := fun O hO => by
    obtain ⟨J, hJ, hgood, h0⟩ := hzero O hO
    exact ⟨J, hJ, hgood, by rw [h0, LinearMap.zero_apply]⟩
  have hd : 2 ≤ D.d := by
    have h : 1 < Fintype.card (Fin D.d) := Fintype.one_lt_card_iff.2 ⟨_, _, B.kept_ne⟩
    rwa [Fintype.card_fin] at h
  have hcont : ∀ l, Continuous (thinFamily B ν η l) := fun l =>
    (hc.isSmoothEmbedding l).isEmbedding.continuous
  refine hasTwistedGroups_iff_of_triple (Δ := Δ) (i := 0) (j := 1) (l := 2) (hij := by decide)
    (hil := by decide) hadm (fun y y' => nonempty_whitneyClass_thinFamily P D.isOfType y.2 y'.2)
    hθ (Or.inl hd) (exists_sum_degree_thinFamily P hcont) (exists_sum_degree_coreCurve P hcont)
    hS' hS (fun o' o hm => ?_) n G
  refine nonempty_equiv_of_criterion (ha := ha) (hb := hcore) (hc := hc) (hab := hx) (hac := hac)
    (θ := θ.1) (R := IsTranslateBy D.lower T) (e := fun x => e (.inl x))
    (e₀ := fun m => e (.inr (.inl m))) (e₁ := fun m => e (.inr (.inr m)))
    (fun dX dY F h₁ h₂ h₃ u u' t => hcrit ℤ dX dY F h₁ h₂ h₃ u u' fun x y h => ?_) hRc hR hS hS'
    (fun x => ⟨pos (.inl x), fun k => (hpos _ k).1, hposx x, (hel x).symm⟩) hST ?_
    (hm.hasNearHatMaps hcount)
  · obtain ⟨f, hdom, hfw, hnn⟩ := t x y h
    exact ⟨θ.1, f, hdom, θ.2.1, hfw, hnn⟩
  · filter_upwards [hunit T T' (H.mono fun _ => inter_subset_right.trans inter_subset_left) hc hac
      hw₁ (Δ.pairData 0 2 (by decide))] with J hJ hs m
    obtain ⟨hne, h₀, h₁, hbefore⟩ := hpair m
    exact hJ hs o _ _ _ (hpos _) hne h₀ h₁ hbefore _ _ (her₀ m) (her₁ m)

end FurtherNotions.SuturedTransfer

end
