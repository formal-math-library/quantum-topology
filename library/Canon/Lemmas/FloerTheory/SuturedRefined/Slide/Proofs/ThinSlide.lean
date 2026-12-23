/-
Thin slides keep the groups of chosen generators.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.ThinSlidePairs
import Canon.Lemmas.FloerTheory.SuturedRefined.Proofs.SamePaths
import Canon.Lemmas.FloerTheory.SuturedRefined.SelectedPart
import Canon.Lemmas.FloerTheory.SuturedRefined.Translate.Proofs.HatTruncation

/-!
# Thin slides and chosen generators

For small parameters a thin slide has translates of the generators in given neighbourhoods and
signed triangle maps with units on them.  Two sets of generators that no hat class leaves and that
correspond under translation cut such a map down to one that is still bijective in homology, by
the same matching by units.  So they are selected partners in both directions.

## Main results

* `FarFloer.Sutured.exists_thinSlide_selected`: thin slides.
-/

open Set Function Filter Topology Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy (IsCircleWitness)
open FarFloer.Based (BasedDiagram AnalyticData IsHatClass Systems hatSigned HasNearHatMaps
  HasThinSlidePairs
  HasThinSlideMaps HasHatSquareZero)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isAdmissible_withCircles)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam IsTranslateBy exists_matchedSlide
  thinCorners)
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Sutured

/-- **A thin slide keeps the groups of chosen generators.**  Its translates may be asked to lie in
given neighbourhoods of the crossings, and its parameters to have any property that holds for
small ones. -/
theorem exists_thinSlide_selected (hsq : ∀ P : BasedDiagram, P.IsAdmissible → HasHatSquareZero P)
    (hpairs : HasThinSlidePairs) (hmaps : HasThinSlideMaps)
    {D : BasedDiagram} {K : Set D.Surface} (B : SlideFrame D.Surface D.d K)
    {a : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (hcore : IsDiagramFamily D B.coreCurve) (hx : CurveFamily.Crosses a B.coreCurve)
    {Tw : Set D.Surface} (hk : D.k = 1) (hwK : range D.w ⊆ K) (hTK : Tw ⊆ K)
    (harc : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a))
    (hcorners : Disjoint (thinCorners B) (circleSet a))
    (hthin : ∀ ν η, IsThinParam B ν η → IsDiagramFamily D (thinFamily B ν η))
    (hwit : ∀ c, IsDiagramFamily D c → Disjoint K (circleSet c) →
      IsCircleWitness (range D.w) Tw a c)
    (N : D.Surface → Set D.Surface)
    (hN : ∀ p ∈ circleSet a ∩ circleSet B.coreCurve, N p ∈ 𝓝 p) {Small : ℝ → ℝ → Prop}
    (hSmall : ∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, ∀ᶠ η in 𝓝[>] (0 : ℝ), Small ν η) :
    ∃ (ν η : ℝ) (_ : IsThinParam B ν η) (hc : IsDiagramFamily D (thinFamily B ν η))
      (hac : CurveFamily.Crosses a (thinFamily B ν η)) (T : D.Surface → D.Surface),
      Small ν η ∧ (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, T p ∈ N p) ∧
      ∀ (S : Set (withCircles ha hc hac).Generator) (S' : Set (withCircles ha hcore hx).Generator),
        IsClassClosed S → IsClassClosed S' →
        (∀ x v, IsTranslateBy a T x.1 v.1 → (x ∈ S' ↔ v ∈ S)) →
        HasSelectedPartners (withCircles ha hc hac) (withCircles ha hcore hx) S S' ∧
          HasSelectedPartners (withCircles ha hcore hx) (withCircles ha hc hac) S' S := by
  classical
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
    hpairs D K B a ha Tw hcore hx hwK hTK hw₀ harc hcorners
  obtain ⟨N₂, hN₂, htriangles⟩ := hmaps D K B a ha hcore hx Tw hk hwK hTK hw₀ harc hcorners
  have hwoff : range D.w ⊆ (univ \ (circleSet a ∪ circleSet B.coreCurve)) \
      B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨trivial, (withCircles ha hcore hx).w_notMem i⟩, fun hc =>
      disjoint_left.1 B.disjoint_avoid (image_mono hseg hc) (hwK (mem_range_self i))⟩
  obtain ⟨Q, Kw, circ, lo, hi, ch, q, -, -, hfar, -, -, -, -, ν₀, hν₀, hmatched⟩ :=
    exists_matchedSlide (B := B) (withCircles ha hcore hx).isCurveFamily_lower
      ha.isSmoothEmbedding (withCircles ha hcore hx).isCurveFamily_upper hx harc
      (finite_range D.w) hwoff hR (N := fun p => N p ∩ (N₁ p ∩ N₂ p))
      (fun p hp => inter_mem (hN p hp) (inter_mem (hN₁ p hp) (hN₂ p hp))) before htotal
  obtain ⟨ν₁, hν₁, hunits⟩ := hunits Q Kw circ lo hi ch q hfar
  obtain ⟨ν₂, hν₂, htriangles⟩ := htriangles Q Kw circ lo hi ch q hfar
  obtain ⟨ν₃, hν₃, hsmall⟩ := hSmall
  obtain ⟨ν, hν, hν'⟩ := exists_between (lt_min (lt_min hν₀ (lt_min hν₁ hν₂)) hν₃)
  obtain ⟨η, ⟨⟨⟨P, T, T', H, E, _, pos, j₀, j₁, e, hpos, hposx, hpair, hel, her₀, her₁, hcrit⟩,
    hunit⟩, hmap⟩, hηsmall⟩ :=
    ((((hmatched ν ⟨hν, hν'.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩).and
      (hunits ν ⟨hν, hν'.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))⟩)).and
      (htriangles ν ⟨hν, hν'.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))⟩)).and (hsmall ν ⟨hν, hν'.trans_le (min_le_right _ _)⟩)).exists
  have hc : IsDiagramFamily D (thinFamily B ν η) := hthin ν η P
  have hcK : Disjoint K (circleSet (thinFamily B ν η)) := disjoint_iUnion_right.2 fun l =>
    ((FarFloer.Signs.thinFamilyAt_spec P (right_mem_Icc.2 zero_le_one)).1 l).2.symm
  have hw₁ := hwit _ hc hcK
  have hRc : (withCircles ha hc H.crosses).IsAdmissible :=
    isAdmissible_withCircles ha hc H.crosses hw₁
  obtain ⟨θ, hθb, -, A, A', hforth, hback⟩ :=
    hmap T T' (H.mono fun _ => inter_subset_right.trans inter_subset_right) hc H.crosses hw₁
  refine ⟨ν, η, P, hc, H.crosses, T, hηsmall, fun p hp => (H.near p hp).1.1,
    fun S S' hS hS' hST => ?_⟩
  set LQ := Finsupp.domLCongr (R := ℤ) (M := ℤ)
    (Equiv.Set.univ (withCircles ha hcore hx).Generator) with hLQ
  set LP := Finsupp.domLCongr (R := ℤ) (M := ℤ)
    (Equiv.Set.univ (withCircles ha hc H.crosses).Generator) with hLP
  have hLQs : ∀ x, LQ.symm (single x 1) = single ⟨x, mem_univ x⟩ 1 := fun x => by
    simp [hLQ, Finsupp.domLCongr_symm]
  have hLPs : ∀ x, LP.symm (single x 1) = single ⟨x, mem_univ x⟩ 1 := fun x => by
    simp [hLP, Finsupp.domLCongr_symm]
  have hLPa : ∀ f y, LP f y = f ⟨y, mem_univ y⟩ := fun f y => by
    simp [hLP, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]
  have hkey : ∀ (o : Systems A) (o' : Systems A'), HasNearHatMaps o o' θ (IsTranslateBy a T) →
      ∀ Good Good', A.HoldsForGenericPath Good → A'.HoldsForGenericPath Good' →
        ∃ J J', Good J ∧ Good' J' ∧ Nonempty (hatGroupOn o' J' S' ≃+ hatGroupOn o J S) := by
    intro o o' hnear Good Good' hG hG'
    obtain ⟨J, J', hJ, -, ⟨hgJ, hsJ, hdJ⟩, ⟨hgJ', -, hdJ'⟩, hnJ, -, F, hFsupp, hcomm, hFunit⟩ :=
      hnear _ _ (Based.holdsForGenericPath_orbitSigns_square (hsq _ hRc) A hG)
        (Based.holdsForGenericPath_orbitSigns_square (hsq _ hR) A' hG') _ (fun _ => True)
        (hunit T T' (H.mono fun _ => inter_subset_right.trans inter_subset_left) hc H.crosses hw₁
          A)
        (Eventually.of_forall fun _ => trivial)
    obtain ⟨F', hF', hkeep, hsub, hiso⟩ := exists_hatTruncation o o' hcomm hS hS'
    obtain ⟨hi', hs'⟩ := hcrit ℤ (LQ.toLinearMap ∘ₗ hatSigned o' J' ∘ₗ LQ.symm.toLinearMap)
      (LP.toLinearMap ∘ₗ hatSigned o J ∘ₗ LP.symm.toLinearMap)
      (LP.toLinearMap ∘ₗ F' ∘ₗ LQ.symm.toLinearMap)
      (LinearMap.ext fun v => by
        simpa using congrArg LQ (LinearMap.congr_fun (hdJ' o') (LQ.symm v)))
      (LinearMap.ext fun v => by
        simpa using congrArg LP (LinearMap.congr_fun (hdJ o) (LP.symm v)))
      (LinearMap.ext fun v => by
        simpa using congrArg LP (LinearMap.congr_fun hF' (LQ.symm v)))
      (fun x => by
        have htr : IsTranslateBy a T x.1 (e (.inl x)).1 :=
          ⟨pos (.inl x), fun k => (hpos _ k).1, hposx x, (hel x).symm⟩
        have hu := hFunit ⟨x, mem_univ x⟩ ⟨e (.inl x), mem_univ _⟩ htr
        rw [← hkeep _ _ (hST x _ htr)] at hu
        simpa [hLQs, hLPa] using hu)
      (fun m => by
        obtain ⟨hne, h₀, h₁, hbefore⟩ := hpair m
        simpa [hLPs, hLPa] using hnJ hsJ o _ _ _ (hpos _) hne h₀ h₁ hbefore
          ⟨e (.inr (.inl m)), mem_univ _⟩ ⟨e (.inr (.inr m)), mem_univ _⟩ (her₀ m) (her₁ m))
      (fun x y h => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hLQs, hLPa] at h
        obtain ⟨f, hdom, hfw, hnn⟩ := hFsupp _ _ (hsub _ _ h)
        exact ⟨θ, f, hdom, hθb, hfw, hnn⟩)
      fun y y' h => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hLPs, hLPa] at h
        obtain ⟨φ, f, hf, hfw, hnn⟩ := Based.exists_domain_of_hatSigned_ne_zero A hJ o h
        exact ⟨φ, f, hf, hfw, fun v hv => hnn v fun hv' =>
          hv'.elim (fun h' => hv.1.2 (Or.inl h')) hv.2⟩
    refine ⟨J, J', hgJ, hgJ', hiso ⟨fun v hv hFv => ?_, fun v hv => ?_⟩⟩
    · obtain ⟨u, hu⟩ := hFv
      obtain ⟨u', hu'⟩ := hi' (LQ v) (by simp [hv]) ⟨LP u, by simp [hu]⟩
      exact ⟨LQ.symm u', LQ.injective (by simpa using hu')⟩
    · obtain ⟨u', hu', w, hw⟩ := hs' (LP v) (by simp [hv])
      refine ⟨LQ.symm u', by simpa using hu', LP.symm w, LP.injective ?_⟩
      simpa [map_sub] using hw
  refine ⟨hasSelectedPartners_of_pairs (hasSelectedPartners_self hRc hS)
      (hasSelectedPartners_self hR hS') A A' fun o' => (hforth o').imp fun o => hkey o o',
    hasSelectedPartners_of_pairs (hasSelectedPartners_self hR hS')
      (hasSelectedPartners_self hRc hS) A' A fun o => (hback o).imp fun o' ho => ?_⟩
  intro Good' Good hG' hG
  obtain ⟨J, J', hJ, hJ', ⟨g⟩⟩ := hkey o o' ho Good Good' hG hG'
  exact ⟨J', J, hJ', hJ, ⟨g.symm⟩⟩

end FarFloer.Sutured

end
