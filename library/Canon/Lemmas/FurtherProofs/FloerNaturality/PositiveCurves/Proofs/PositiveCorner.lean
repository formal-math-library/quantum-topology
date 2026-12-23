/-
Triangle maps at a small translate for paths whose discs have positive index.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.LowFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.PositiveLimits
import Canon.Lemmas.FurtherProofs.FloerNaturality.PositiveCurves.Proofs.TranslateDiagonal

/-!
# Triangles at a small translate for paths with discs of positive index

Let a path of a pointed diagram over a marked surface have discs of positive index only; it need not
be regular.  With regular paths at the other vertices it has regular families of triangles at the
top of a small translate.  Their counts are those of all nearby paths over nearby surfaces, and the
maps are bijective.

## Main results

* `FurtherProofs.FloerNaturality.UpperTranslate.exists_nhds_corner`: triangles persist.
* `FurtherProofs.FloerNaturality.UpperTranslate.exists_forall_bijective`: bijective maps.
-/

open CategoryTheory Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerAnalysis.FlavourLevels FloerAnalysis.SymFamily
open FurtherTheory.FloerNaturality.Associativity (discs triangles)
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator} [Fact (1 ≤ (3 : ℝ≥0∞))]
  (U : UpperTranslate A S) {X : MarkedSurface D.Surface} (hk : D.k = 1) (m : Fin D.k)
  (hS : IsClassClosed D S)

/-- Paths at the vertices have a regular family over the triangle. -/
theorem exists_isRegularFamily_of_paths {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
    {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {J : Fin N → Fin N → D.PathOn}
    (h₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i j))
    (h₂ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J j l))
    (h₃ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i l)) :
    ∃ K, Δ.IsRegularFamily 3 J i j l K := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨⟨K₀, hK₀⟩, G, -, hd, hG⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles hij hjl
    hil h₁ h₂ h₃ hp hp' (fun T _ => Δ.hasTriangleCoefficients hij hjl _ _ _ T)
    (fun T _ => Δ.hasTriangleFredholm hij hjl hil h₁ h₂ h₃ hp hp' T) 1 le_rfl
  obtain ⟨K, hK, -⟩ := hd.exists_mem_open isOpen_univ ⟨⟨K₀, hK₀⟩, mem_univ _⟩
  exact ⟨K.1, hG K hK, 1, le_rfl, K.2⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hS in
/-- Discs of positive index, read in a multi-diagram. -/
theorem hasPositiveIndexOn_of_isPositivePath {P : (markedDiagram D X).target.Path D.d}
    (h : IsPositivePath (D := markedDiagram D X) (markedGenerator D X '' S) P) :
    HasPositiveIndexOn (markedMulti U.multi X) P (markedPoint U.multi X 0 1 '' S) where
  mem_iff φ := isClassClosed_markedGenerator (X := X) hS _ _ ⟨φ⟩
  one_le hp φ w hw hne μ hμ := h.one_le _ hp _ (h.mem _ hp _ ⟨φ⟩) φ μ hμ w hw hne

namespace UpperTranslate

/-- Regular paths at two vertices and a path of the diagram have a regular family. -/
theorem exists_family {J : Fin 3 → Fin 3 → (markedMulti U.multi X).PathOn}
    (h₁ : (U.dataAt X).IsRegularPath 3 0 2 (by decide) (J 0 2))
    (h₂ : (U.dataAt X).IsRegularPath 3 2 1 (by decide) (J 2 1)) {P : MarkedPath (M := U.multi) X}
    (hP : (U.pairAt X).IsPath P) :
    ∃ K, (U.dataAt X).IsRegularFamily 3 (withTop J 0 1 P) 0 2 1 K := by
  have e₁ := withTop_left (D := markedMulti U.multi X) (i := 0) (l := 1) J P (j := 2) (by decide)
  have e₂ := withTop_right (D := markedMulti U.multi X) (i := 0) (l := 1) J P (j := 2) (by decide)
  have e₃ := withTop_self (D := markedMulti U.multi X) (i := 0) (l := 1) J P
  exact exists_isRegularFamily_of_paths (by decide) (by decide) (by decide) (e₁.symm ▸ h₁.path)
    (e₂.symm ▸ h₂.path) (e₃.symm ▸ hP)

include hk hS

/-- **Triangles persist** near a path whose discs have positive index. -/
theorem exists_nhds_corner {c : ℝ → MarkedSurface D.Surface} (T : NearbyMulti U.data c)
    {J : Fin 3 → Fin 3 → MarkedPath (M := U.multi) (c 0)}
    (h₁ : (U.dataAt (c 0)).IsRegularPath 3 0 2 (by decide) (J 0 2))
    (h₂ : (U.dataAt (c 0)).IsRegularPath 3 2 1 (by decide) (J 2 1))
    {P : MarkedPath (M := U.multi) (c 0)} (hP : (U.pairAt (c 0)).IsPath P)
    (hpos : IsPositivePath (D := markedDiagram D (c 0)) (markedGenerator D (c 0) '' S) P)
    {K : (markedMulti U.multi (c 0)).FamilyOn}
    (hK : (U.dataAt (c 0)).IsRegularFamily 3 (withTop J 0 1 P) 0 2 1 K) :
    ∃ O₁ ∈ 𝓝 (J 0 2), ∃ O₂ ∈ 𝓝 (J 2 1), ∃ O ∈ 𝓝 P, ∀ᶠ a in 𝓝 0,
      ∀ J' : Fin 3 → Fin 3 → MarkedPath (M := U.multi) (c (T.time a)),
        (U.dataAt (c (T.time a))).IsRegularPath 3 0 2 (by decide) (J' 0 2) →
        (U.dataAt (c (T.time a))).IsRegularPath 3 2 1 (by decide) (J' 2 1) →
        pullbackPath (T.map a) (J' 0 2) ∈ O₁ → pullbackPath (T.map a) (J' 2 1) ∈ O₂ →
        ∀ P', (U.pairAt (c (T.time a))).IsPath P' → pullbackPath (T.map a) P' ∈ O →
        ∃ K', (U.dataAt (c (T.time a))).IsRegularFamily 3 (withTop J' 0 1 P') 0 2 1 K' ∧
          U.cornerCount m (c (T.time a)) K' = U.cornerCount m (c 0) K := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  set L := withTop (D := markedMulti U.multi (c 0)) J 0 1 P with hL
  have e₁ : L 0 2 = J 0 2 := withTop_left (D := markedMulti U.multi (c 0)) J _ (by decide)
  have e₂ : L 2 1 = J 2 1 := withTop_right (D := markedMulti U.multi (c 0)) J _ (by decide)
  have e₃ : L 0 1 = P := withTop_self (D := markedMulti U.multi (c 0)) J _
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
      (markedPoint U.multi (c 0) 0 1 '' S) :=
    e₃ ▸ hasPositiveIndexOn_of_isPositivePath U hS hpos
  obtain ⟨O₁, hO₁, O₂, hO₂, O₃, hO₃, hev⟩ := T.exists_nhds_triangles (i := 0) (j := 2) (l := 1)
    (by decide) (by decide) (by decide) hp hp' hk (L := L) (G₁ := U.gens)
    (G₂ := univ) (G₃ := S) (e₁ ▸ h₁.path) (e₂ ▸ h₂.path) (e₃ ▸ hP) i₁ i₂ i₃ hB hK (subset_univ _)
  refine ⟨O₁, e₁ ▸ hO₁, O₂, e₂ ▸ hO₂, O₃, e₃ ▸ hO₃, ?_⟩
  filter_upwards [hev] with a ha J' h₁' h₂' hJ₁ hJ₂ P' hP' hPO
  set L' := withTop (D := markedMulti U.multi (c (T.time a))) J' 0 1 P'
  have e₁' : L' 0 2 = J' 0 2 :=
    withTop_left (D := markedMulti U.multi (c (T.time a))) J' _ (by decide)
  have e₂' : L' 2 1 = J' 2 1 :=
    withTop_right (D := markedMulti U.multi (c (T.time a))) J' _ (by decide)
  have e₃' : L' 0 1 = P' := withTop_self (D := markedMulti U.multi (c (T.time a))) J' _
  obtain ⟨K', hK', heq⟩ := ha L' (e₁' ▸ h₁'.path) (e₂' ▸ h₂'.path) (e₃' ▸ hP') (e₁' ▸ hJ₁)
    (e₂' ▸ hJ₂) (e₃' ▸ hPO)
  exact ⟨K', hK', funext fun x => funext fun v => funext fun n =>
    heq m x.1 x.2 U.top rfl v.1 v.2 n⟩

omit hS in
/-- Triangle maps to a regular path are bijective when one of them is, in the flavour hat. -/
theorem bijective_of_injective_hat {J : Fin 3 → Fin 3 → (markedMulti U.multi X).PathOn}
    (h₁ : (U.dataAt X).IsRegularPath 3 0 2 (by decide) (J 0 2))
    (h₂ : (U.dataAt X).IsRegularPath 3 2 1 (by decide) (J 2 1)) {P : MarkedPath (M := U.multi) X}
    (h₃ : (U.dataAt X).IsRegularPath 3 0 1 (by decide) P) {K K' : (markedMulti U.multi X).FamilyOn}
    (hK : (U.dataAt X).IsRegularFamily 3 (withTop J 0 1 P) 0 2 1 K)
    (hK' : (U.dataAt X).IsRegularFamily 3 (withTop J 0 1 P) 0 2 1 K')
    (hb : Injective (levelMap (restrictCoeff (fun x v => triangles (D := markedMulti U.multi X) m K
      x (markedPoint U.multi X 2 1 U.top) v) (markedPoint U.multi X 0 2 '' U.gens)
        (markedPoint U.multi X 0 1 '' S)) Flavour.hat.levels)) (f : Flavour) :
    Bijective (levelMap (restrictCoeff (fun x v => triangles (D := markedMulti U.multi X) m K' x
      (markedPoint U.multi X 2 1 U.top) v) (markedPoint U.multi X 0 2 '' U.gens)
        (markedPoint U.multi X 0 1 '' S)) f.levels) := by
  have H := isWaveTranslate_marked X U.isWaveTranslate
  have hθ := markedPoint_top X U.isWaveTranslate U.top_eq
  have hS := isClassClosed_markedPoint X U.isClassClosed
  have hSS := matchesAlong_marked X U.matchesAlong
  have hord := (hasDomainOrder_marked (D := U.multi.pair 0 2 (by decide)) X
    U.hasDomainOrder).hasStrongDomainAntichain
  set L := withTop (D := markedMulti U.multi X) J 0 1 P with hL
  have e₁ : L 0 2 = J 0 2 := withTop_left (D := markedMulti U.multi X) J _ (by decide)
  have e₂ : L 2 1 = J 2 1 := withTop_right (D := markedMulti U.multi X) J _ (by decide)
  have e₃ : L 0 1 = P := withTop_self (D := markedMulti U.multi X) J _
  rw [← e₁] at h₁
  rw [← e₂] at h₂
  rw [← e₃] at h₃
  exact bijective_of_bijective_hat (D := markedMulti U.multi X) (Δ := U.dataAt X) (i := 0) (j := 2)
    (l := 1) (hij := by decide) (hjl := by decide) (hil := by decide) H hk hθ hS hSS hord h₁ h₂ h₃
    hK hK' hb f

/-- **Triangle maps at the top of the translate are bijective** for all paths whose discs have
positive index. -/
theorem exists_forall_bijective : ∃ J : Fin 3 → Fin 3 → (markedMulti U.multi X).PathOn,
    (U.dataAt X).IsRegularPath 3 0 2 (by decide) (J 0 2) ∧
      (U.dataAt X).IsRegularPath 3 2 1 (by decide) (J 2 1) ∧
        ∀ P : MarkedPath (M := U.multi) X, (U.pairAt X).IsPath P →
          IsPositivePath (D := markedDiagram D X) (markedGenerator D X '' S) P →
          ∀ K, (U.dataAt X).IsRegularFamily 3 (withTop J 0 1 P) 0 2 1 K → ∀ f : Flavour,
            Bijective (levelMap (U.cornerCount m X K) f.levels) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨J, h₁, h₂, hJ⟩ := U.exists_bijective (X := X) m Flavour.hat hk
  refine ⟨J, h₁, h₂, fun P hP hpos K hK f => ?_⟩
  obtain ⟨T⟩ := nonempty_nearbyMulti (Δ := U.data) (c := fun _ => X) (X.isSurfaceFamily_const univ)
  have hT : T.map 0 = Diffeomorph.refl _ _ _ := Diffeomorph.ext fun x => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact (T.isTrivialisedFamily.apply_base p).trans (congrArg SymmetricProductSpace.mk
      (funext fun k => X.map.apply_symm_apply (p k)))
  have hpull : ∀ Q : MarkedPath (M := U.multi) X, pullbackPath (T.map 0) Q = Q := fun Q => by
    rw [hT]
    exact pullbackPath_refl Q
  obtain ⟨O₁, hO₁, O₂, hO₂, O, hO, hev⟩ := U.exists_nhds_corner hk m hS T h₁ h₂ hP hpos hK
  obtain ⟨P', hPO, -, h₃⟩ := exists_mem_of_holdsForGenericPath (U.pairAt X).toNearlySymmetricData
    ((U.dataAt X).holdsForGenericPath_isRegularPath hp hp' (by decide)) hP hO
  obtain ⟨K', hK', heq⟩ := hev.self_of_nhds J h₁ h₂ ((hpull _).symm ▸ mem_of_mem_nhds hO₁)
    ((hpull _).symm ▸ mem_of_mem_nhds hO₂) P' h₃.path ((hpull _).symm ▸ hPO)
  obtain ⟨φ, hφ, hb⟩ := hJ P' h₃.path (isLowRegular_of_isRegularPath h₃ _)
  obtain ⟨K'', hK'', rfl⟩ := hφ.exists_isRegularFamily trivial (U.hasBoundedTriangles hk)
  exact heq ▸ bijective_of_comp_eq (U.levelMap_corner K') (bijective_relabel _)
    (bijective_relabel _) (U.bijective_of_injective_hat hk m h₁ h₂ h₃ hK'' hK' hb.injective f)

end UpperTranslate

end FurtherProofs.FloerNaturality
