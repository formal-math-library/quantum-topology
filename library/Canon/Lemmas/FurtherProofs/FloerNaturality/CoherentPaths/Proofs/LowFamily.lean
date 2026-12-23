/-
Continuation maps are locally constant along curves of marked surfaces.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.CoherentFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.TranslateMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.NearbyDiscs

/-!
# The paths over all marked surfaces form a coherent family

Along a curve of marked surfaces with continuous paths the continuation maps do not change near a
time, up to chain homotopy: with the triangles at the top of a small translate of the upper circles
they give triangle maps, and triangles persist.  So the complexes of the paths of a pointed diagram
over all marked surfaces are a coherent family in the homotopy category.

## Main definitions

* `FurtherProofs.FloerNaturality.lowFamily`: the family.

## Main results

* `FurtherProofs.FloerNaturality.eventually_joining`: continuation maps are locally constant.
-/

open CategoryTheory Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerAnalysis.FlavourLevels FloerAnalysis.SymFamily
open FurtherTheory.FloerNaturality.Associativity (discs triangles)
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator} [Fact (1 ≤ (3 : ℝ≥0∞))]
  (hk : D.k = 1) (m : Fin D.k) (f : Flavour) (hS : IsClassClosed D S) (hord : HasDomainOrder D S)
  {c : ℝ → MarkedSurface D.Surface} {r r' : ∀ t, LowPath A 3 S (c t)}
  (hr : IsContinuousCurve A.nearDiagonal c fun t => (r t).1)
  (hr' : IsContinuousCurve A.nearDiagonal c fun t => (r' t).1)

include hr in
/-- The paths of a continuous curve are near that at the time zero. -/
theorem eventually_pullbackPath_mem (U : UpperTranslate A S) (T : NearbyMulti U.data c)
    {O : Set ((markedDiagram D (c 0)).target.Path D.d)} (hO : O ∈ 𝓝 (r 0).1) :
    ∀ᶠ a in 𝓝 0, pullbackPath (T.map a) (r (T.time a)).1 ∈ O :=
  hr.tendsto T.time T.support T.map _ _ T.contDiff_time T.time_eq
    (T.support_subset.trans (image_mono U.nearDiagonal_subset)) T.isTrivialisedFamily hO

include hk hS hr in
/-- Near a time there are regular families of triangles with the same counts. -/
theorem eventually_exists_corner (U : UpperTranslate A S) (T : NearbyMulti U.data c)
    {J : Fin 3 → Fin 3 → MarkedPath (M := U.multi) (c 0)}
    (h₁ : (U.dataAt (c 0)).IsRegularPath 3 0 2 (by decide) (J 0 2))
    (h₂ : (U.dataAt (c 0)).IsRegularPath 3 2 1 (by decide) (J 2 1))
    {K : (markedMulti U.multi (c 0)).FamilyOn}
    (hK : (U.dataAt (c 0)).IsRegularFamily 3 (withTop J 0 1 (r 0).1) 0 2 1 K) :
    ∃ O₁ ∈ 𝓝 (J 0 2), ∃ O₂ ∈ 𝓝 (J 2 1), ∀ᶠ a in 𝓝 0,
      ∀ J' : Fin 3 → Fin 3 → MarkedPath (M := U.multi) (c (T.time a)),
        (U.dataAt (c (T.time a))).IsRegularPath 3 0 2 (by decide) (J' 0 2) →
        (U.dataAt (c (T.time a))).IsRegularPath 3 2 1 (by decide) (J' 2 1) →
        pullbackPath (T.map a) (J' 0 2) ∈ O₁ → pullbackPath (T.map a) (J' 2 1) ∈ O₂ →
        ∃ K', (U.dataAt (c (T.time a))).IsRegularFamily 3 (withTop J' 0 1 (r (T.time a)).1) 0 2 1
          K' ∧ U.cornerCount m (c (T.time a)) K' = U.cornerCount m (c 0) K := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  set L := withTop (D := markedMulti U.multi (c 0)) J 0 1 (r 0).1 with hL
  have e₁ : L 0 2 = J 0 2 := withTop_left (D := markedMulti U.multi (c 0)) J _ (by decide)
  have e₂ : L 2 1 = J 2 1 := withTop_right (D := markedMulti U.multi (c 0)) J _ (by decide)
  have e₃ : L 0 1 = (r 0).1 := withTop_self (D := markedMulti U.multi (c 0)) J _
  have hB := U.hasBoundedTriangles (X := c 0) hk
  rw [← image_singleton] at hB
  have i₁ : HasPositiveIndexOn (markedMulti U.multi (c 0)) (L 0 2)
      (markedPoint U.multi (c 0) 0 2 '' U.gens) := e₁ ▸
    hasPositiveIndexOn_of_isLowRegular (Δ := U.dataAt (c 0)) hp hp' (by decide) h₁.path
      (isClassClosed_markedPoint (c 0) U.isClassClosed) (isLowRegular_of_isRegularPath h₁ _)
  have i₂ : HasPositiveIndexOn (markedMulti U.multi (c 0)) (L 2 1)
      (markedPoint U.multi (c 0) 2 1 '' univ) := e₂ ▸
    hasPositiveIndexOn_of_isLowRegular (Δ := U.dataAt (c 0)) hp hp' (by decide) h₂.path
      (by rw [image_univ_of_surjective (Equiv.surjective _)]; exact isClassClosed_univ _)
      (isLowRegular_of_isRegularPath h₂ _)
  have i₃ : HasPositiveIndexOn (markedMulti U.multi (c 0)) (L 0 1)
      (markedPoint U.multi (c 0) 0 1 '' S) := e₃ ▸
    hasPositiveIndexOn_of_isLowRegular (Δ := U.dataAt (c 0)) (a := 0) hp hp' (by decide)
      (U.isPath (r 0).2.1) (isClassClosed_markedGenerator hS) (r 0).2.2
  obtain ⟨O₁, hO₁, O₂, hO₂, O₃, hO₃, hev⟩ := T.exists_nhds_triangles (i := 0) (j := 2) (l := 1)
    (by decide) (by decide) (by decide) hp hp' hk (L := L) (G₁ := U.gens)
    (G₂ := univ) (G₃ := S) (e₁ ▸ h₁.path) (e₂ ▸ h₂.path) (e₃ ▸ U.isPath (r 0).2.1) i₁ i₂ i₃ hB hK
    (subset_univ _)
  refine ⟨O₁, e₁ ▸ hO₁, O₂, e₂ ▸ hO₂, ?_⟩
  filter_upwards [hev, eventually_pullbackPath_mem hr U T (e₃ ▸ hO₃)]
    with a ha har J' h₁' h₂' hJ₁ hJ₂
  set L' := withTop (D := markedMulti U.multi (c (T.time a))) J' 0 1 (r (T.time a)).1
  have e₁' : L' 0 2 = J' 0 2 :=
    withTop_left (D := markedMulti U.multi (c (T.time a))) J' _ (by decide)
  have e₂' : L' 2 1 = J' 2 1 :=
    withTop_right (D := markedMulti U.multi (c (T.time a))) J' _ (by decide)
  have e₃' : L' 0 1 = (r (T.time a)).1 :=
    withTop_self (D := markedMulti U.multi (c (T.time a))) J' _
  obtain ⟨K', hK', heq⟩ := ha L' (e₁' ▸ h₁'.path) (e₂' ▸ h₂'.path)
    (e₃' ▸ U.isPath (r (T.time a)).2.1) (e₁' ▸ hJ₁) (e₂' ▸ hJ₂) (e₃' ▸ har)
  exact ⟨K', hK', funext fun x => funext fun v => funext fun n =>
    heq m x.1 x.2 U.top rfl v.1 v.2 n⟩

include hk hS hord hr

omit hr in
/-- The counts of discs are locally constant. -/
theorem eventually_markedCount_eq (hr : IsContinuousCurve A.nearDiagonal c fun t => (r t).1) :
    ∀ᶠ t in 𝓝 0, markedCount m S (c t) (r t).1 = markedCount m S (c 0) (r 0).1 :=
  (hr.eventually (fun t => (r t).2.1) hk (by norm_num) ENNReal.ofNat_ne_top
    (fun x hx y h => (hS x y h).1 hx) hord (r 0).2.2).mono fun t ht =>
      funext₂ fun x y => funext (levelCount_eq_of_classCount (ht.2 x x.2 y y.2) (D.w m))

include hr'

/-- **Continuation maps are locally constant.** -/
theorem eventually_joining {N₀ : ℝ → (markedDiagram D (c 0)).target.Path D.d} {T₀ : ℝ}
    (h₀ : IsLowRegularJoining (markedData (c 0) A) 3 (markedGenerator D (c 0) '' S) N₀ (r 0).1
      (r' 0).1 T₀) :
    ∀ᶠ t in 𝓝 0, ∀ (N : ℝ → (markedDiagram D (c t)).target.Path D.d) (T : ℝ),
      IsLowRegularJoining (markedData (c t) A) 3 (markedGenerator D (c t) '' S) N (r t).1
        (r' t).1 T →
      AreEquivariantlyHomotopic (lowerLevel (ZMod 2) S f.levels)
        (levelDifferential (markedCount m S (c 0) (r 0).1) f.levels)
        (lowerLevel (ZMod 2) S f.levels)
        (levelDifferential (markedCount m S (c 0) (r' 0).1) f.levels)
        (levelMap (markedStrips m S (c t) N) f.levels)
        (levelMap (markedStrips m S (c 0) N₀) f.levels) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨U⟩ := nonempty_upperTranslate A hk hS hord
  obtain ⟨T⟩ := nonempty_nearbyMulti (Δ := U.data) hr.isSurfaceFamily
  obtain ⟨J, h₁, h₂, hJ⟩ := U.exists_isRegularFamily (X := c 0) m f hk
  obtain ⟨K, hK, hb⟩ := hJ (r 0)
  obtain ⟨K', hK', -⟩ := hJ (r' 0)
  obtain ⟨O₁, hO₁, O₂, hO₂, hev⟩ := eventually_exists_corner hk m hS hr U T h₁ h₂ hK
  obtain ⟨O₁', hO₁', O₂', hO₂', hev'⟩ := eventually_exists_corner hk m hS hr' U T h₁ h₂ hK'
  obtain ⟨O₃, hO₃, hdisc⟩ := T.exists_nhds_discs (i := 0) (j := 2) (by decide) hk hp hp'
    (G := U.gens) h₁.path (fun x hx y h => (U.isClassClosed x y h).1 hx) U.hasDomainOrder
    (isLowRegular_of_isRegularPath h₁ _)
  set P : ℝ → Prop := fun t => ∀ (N : ℝ → (markedDiagram D (c t)).target.Path D.d) (T : ℝ),
    IsLowRegularJoining (markedData (c t) A) 3 (markedGenerator D (c t) '' S) N (r t).1
        (r' t).1 T →
      AreEquivariantlyHomotopic (lowerLevel (ZMod 2) S f.levels)
        (levelDifferential (markedCount m S (c 0) (r 0).1) f.levels)
        (lowerLevel (ZMod 2) S f.levels)
        (levelDifferential (markedCount m S (c 0) (r' 0).1) f.levels)
        (levelMap (markedStrips m S (c t) N) f.levels)
        (levelMap (markedStrips m S (c 0) N₀) f.levels) with hP
  show ∀ᶠ t in 𝓝 0, P t
  filter_upwards [hev, hev', hdisc, T.time_eq,
    T.eventually_exists_isRegularPath hr.isSurfaceFamily (i := 0) (j := 2) (by decide) hp hp'
      h₁.path (inter_mem (inter_mem hO₁ hO₁') hO₃),
    T.eventually_exists_isRegularPath hr.isSurfaceFamily (i := 2) (j := 1) (by decide) hp hp'
      h₂.path (inter_mem hO₂ hO₂'),
    eventually_markedCount_eq hk m hS hord hr']
    with a ha ha' hd hta ⟨P₁, hP₁, hPO₁⟩ ⟨P₂, hP₂, hPO₂⟩ hc
  rw [← hta] at hc ⊢
  intro N T' hN
  obtain ⟨J', rfl, rfl, -⟩ := exists_paths_eq (D := markedMulti U.multi (c (T.time a))) (i := 0)
    (j := 2) (l := 1) (by decide) (by decide) P₁ P₂ P₁
  obtain ⟨K₁, hK₁, e₁⟩ := ha J' hP₁ hP₂ hPO₁.1.1 hPO₂.1
  obtain ⟨K₁', hK₁', e₁'⟩ := ha' J' hP₁ hP₂ hPO₁.1.2 hPO₂.2
  have hside : U.sideCount m (c (T.time a)) (J' 0 2) = U.sideCount m (c 0) (J 0 2) :=
    funext fun x => funext fun y => funext fun n =>
      (hd (J' 0 2) hP₁.path hPO₁.2).2 x.1 x.2 y.1 y.2 m n
  have H := U.joining_comp (m := m) (f := f) hk hord hP₁ hP₂ hK₁ hK₁' hN
  rw [hside, hc, e₁, e₁'] at H
  exact AreEquivariantlyHomotopic.of_comp_right
    (U.isEquivariantChainMap_corner hk hord h₁ h₂ hK (r 0).2.1 (r 0).2.2) hb
    (H.trans (U.joining_comp hk hord h₁ h₂ hK hK' h₀).symm)

omit hr hr' in
/-- **The complexes of the paths** that are regular in low index on `S`, over all marked surfaces,
with the classes of their continuation maps. -/
def lowFamily (A : AnalyticData D) :
    CoherentFamily (MarkedSurface D.Surface) (VariableComplex.{0, 0} (ZMod 2)) where
  Datum := LowPath A 3 S
  obj r := lowComplex m f S _ r.1
  iso := lowIso m f hk (hord.isDiscSetting hS)
  iso_trans := lowIso_trans m f hk (hord.isDiscSetting hS)
  IsContinuous c r := IsContinuousCurve A.nearDiagonal c fun t => (r t).1
  eventually_iso_eq {c r r'} hr hr' := by
    have hS' := hord.isDiscSetting (f := f) hS
    obtain ⟨N, hN⟩ := (r 0).exists_joining (r' 0)
    filter_upwards [eventually_markedCount_eq hk m hS hord hr,
      eventually_markedCount_eq hk m hS hord hr', eventually_joining hk m f hS hord hr hr' hN]
      with t h h' ht
    obtain ⟨N', hN'⟩ := (r t).exists_joining (r' t)
    exact VariableComplex.sigma_iso_eq h h' (isEquivariantChainMap_joining hk hS' hN').1
      (isEquivariantChainMap_joining hk hS' hN).1 (homMk_joining hk hS' hN')
      (homMk_joining hk hS' hN) (ht N' 1 hN')

end FurtherProofs.FloerNaturality
