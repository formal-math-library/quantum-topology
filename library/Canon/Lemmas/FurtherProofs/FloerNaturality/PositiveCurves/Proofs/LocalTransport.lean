/-
Near a path with discs of positive index all identifications of regular paths have one class.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.Transport
import Canon.Lemmas.FurtherProofs.FloerNaturality.PositiveCurves.Proofs.PositiveCorner

/-!
# Regular paths near a path with discs of positive index

Near a path whose discs have positive index there are many regular paths, also over nearby marked
surfaces.  The identifications of a continuous family of regular paths with all of these have the
class of one and the same map of the chains.

## Main results

* `FurtherProofs.FloerNaturality.exists_eventually_lowIso_eq`: the class.
-/

open CategoryTheory Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerAnalysis.FlavourLevels FloerAnalysis.SymFamily
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Isomorphisms of complexes on the same chains that have the class of one surjective map, with one
of the class of the identity between their sources, give one of this class between their targets. -/
theorem exists_hom_eq_id {M R : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {U a a' b b' : Module.End R M}
    {e : (⟨M, U, a⟩ : VariableComplex.{0, 0} R) ≅ ⟨M, U, b⟩}
    {e' : (⟨M, U, a'⟩ : VariableComplex.{0, 0} R) ≅ ⟨M, U, b'⟩}
    {g : (⟨M, U, a⟩ : VariableComplex.{0, 0} R) ≅ ⟨M, U, a'⟩}
    {ψ : M →ₗ[R] M} (hψ : Surjective ψ)
    (h : ∃ h, e.hom = VariableComplex.homMk (C := ⟨M, U, a⟩) (C' := ⟨M, U, b⟩) ψ h)
    (h' : ∃ h, e'.hom = VariableComplex.homMk (C := ⟨M, U, a'⟩) (C' := ⟨M, U, b'⟩) ψ h)
    (hg : ∃ h, g.hom = VariableComplex.homMk (C := ⟨M, U, a⟩) (C' := ⟨M, U, a'⟩)
      (LinearMap.id (R := R) (M := M)) h) :
    ∃ h, (e.symm ≪≫ g ≪≫ e').hom = VariableComplex.homMk (C := ⟨M, U, b⟩) (C' := ⟨M, U, b'⟩)
      (LinearMap.id (R := R) (M := M)) h := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  obtain ⟨l, hl⟩ := hg
  obtain rfl : a = a' := l.2
  obtain rfl : b = b' := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := hψ x
    exact (LinearMap.congr_fun k.2 x).symm.trans (LinearMap.congr_fun k'.2 x)
  refine ⟨.id, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Iso.inv_comp_eq, Iso.trans_hom, hk, hk', hl]
  rfl

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator} [Fact (1 ≤ (3 : ℝ≥0∞))]
  (m : Fin D.k) (f : Flavour) (hk : D.k = 1) (hS : IsClassClosed D S) (hord : HasDomainOrder D S)

include hS in
/-- A path that is regular in low index has discs of positive index. -/
theorem LowPath.isPositivePath {X : MarkedSurface D.Surface} (r : LowPath A 3 S X) :
    IsPositivePath (D := markedDiagram D X) (markedGenerator D X '' S) r.1 where
  mem x hx y h := (isClassClosed_markedGenerator hS x y h).1 hx
  one_le _ hx _ hy _ _ hμ _ hu hne := r.2.2.one_le (A := markedData X A) (by norm_num)
    ENNReal.ofNat_ne_top r.2.1 hx hy hμ hu hne

variable {c : ℝ → MarkedSurface D.Surface}
  {P : ∀ t, EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (c t).Carrier D.d)}
  (hP : IsContinuousCurve A.nearDiagonal c P) (hA : ∀ t, (markedData (c t) A).IsPath (P t))
  (hpos : IsPositivePath (D := markedDiagram D (c 0)) (markedGenerator D (c 0) '' S) (P 0))
  {q : ∀ t, LowPath A 3 S (c t)} (hq : IsContinuousCurve A.nearDiagonal c fun t => (q t).1)

include hP hA hpos hq

/-- **Near a path with discs of positive index** the identifications of a continuous family with
all regular paths have one class. -/
theorem exists_eventually_lowIso_eq :
    ∃ ψ : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S × f.levels →₀ ZMod 2), Surjective ψ ∧
      ∀ᶠ t in 𝓝 0, ∃ O ∈ 𝓝 (P t), ∀ r : LowPath A 3 S (c t), r.1 ∈ O →
        ∃ h, (lowIso m f hk (hord.isDiscSetting hS) (q t) r).hom = VariableComplex.homMk
          (C := lowComplex m f S (c t) (q t).1) (C' := lowComplex m f S (c t) r.1) ψ h := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨U⟩ := nonempty_upperTranslate A hk hS hord
  obtain ⟨T⟩ := nonempty_nearbyMulti (Δ := U.data) hP.isSurfaceFamily
  obtain ⟨J, h₁, h₂, hJ⟩ := U.exists_forall_bijective (X := c 0) hk m hS
  obtain ⟨K, hK⟩ := U.exists_family h₁ h₂ (U.isPath (hA 0))
  obtain ⟨K', hK'⟩ := U.exists_family h₁ h₂ (U.isPath (q 0).2.1)
  have hb := hJ _ (U.isPath (hA 0)) hpos K hK f
  have hb' := hJ _ (U.isPath (q 0).2.1) ((q 0).isPositivePath hS) K' hK' f
  obtain ⟨O₁, hO₁, O₂, hO₂, O, hO, hev⟩ :=
    U.exists_nhds_corner hk m hS T h₁ h₂ (U.isPath (hA 0)) hpos hK
  obtain ⟨O₁', hO₁', O₂', hO₂', O', hO', hev'⟩ :=
    U.exists_nhds_corner hk m hS T h₁ h₂ (U.isPath (q 0).2.1) ((q 0).isPositivePath hS) hK'
  obtain ⟨O₀, hO₀O, hO₀, hmem⟩ := mem_nhds_iff.1 hO
  set φ := LinearEquiv.ofBijective _ hb' with hφ
  set ψ := levelMap (U.cornerCount m (c 0) K) f.levels ∘ₗ φ.symm.toLinearMap with hψ
  have hψφ : ψ ∘ₗ levelMap (U.cornerCount m (c 0) K') f.levels =
      levelMap (U.cornerCount m (c 0) K) f.levels := LinearMap.ext fun x =>
    congrArg (levelMap (U.cornerCount m (c 0) K) f.levels) (φ.symm_apply_apply x)
  refine ⟨ψ, hb.surjective.comp φ.symm.surjective, ?_⟩
  have hnear : ∀ {J : ∀ t, EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace (c t).Carrier D.d)}, IsContinuousCurve A.nearDiagonal c J →
      ∀ {O}, O ∈ 𝓝 (J 0) → ∀ᶠ a in 𝓝 0, pullbackPath (T.map a) (J (T.time a)) ∈ O := fun h _ hO =>
    h.tendsto T.time T.support T.map _ _ T.contDiff_time T.time_eq
      (T.support_subset.trans (image_mono U.nearDiagonal_subset)) T.isTrivialisedFamily hO
  set R : ℝ → Prop := fun t => ∃ O ∈ 𝓝 (P t), ∀ r : LowPath A 3 S (c t), r.1 ∈ O →
    ∃ h, (lowIso m f hk (hord.isDiscSetting hS) (q t) r).hom = VariableComplex.homMk
      (C := lowComplex m f S (c t) (q t).1) (C' := lowComplex m f S (c t) r.1) ψ h with hR
  show ∀ᶠ t in 𝓝 0, R t
  filter_upwards [hev, hev', T.time_eq, hnear hP (hO₀.mem_nhds hmem), hnear hq hO',
    T.eventually_exists_isRegularPath hP.isSurfaceFamily (i := 0) (j := 2) (by decide) hp hp'
      h₁.path (inter_mem hO₁ hO₁'),
    T.eventually_exists_isRegularPath hP.isSurfaceFamily (i := 2) (j := 1) (by decide) hp hp'
      h₂.path (inter_mem hO₂ hO₂')]
    with a ha ha' hta hPa hqa ⟨P₁, hP₁, hPO₁⟩ ⟨P₂, hP₂, hPO₂⟩
  rw [← hta]
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    ((tendsto_pullbackPath (T.map a) (hA (T.time a)).1) (hO₀.mem_nhds hPa))
  refine ⟨V, hV, fun r hr => ?_⟩
  obtain ⟨J', rfl, rfl, -⟩ := exists_paths_eq (D := markedMulti U.multi (c (T.time a))) (i := 0)
    (j := 2) (l := 1) (by decide) (by decide) P₁ P₂ P₁
  obtain ⟨K₁, hK₁, e₁⟩ := ha J' hP₁ hP₂ hPO₁.1 hPO₂.1 r.1 (U.isPath r.2.1)
    (hO₀O (hsub ⟨hr, r.2.1.1⟩))
  obtain ⟨K₁', hK₁', e₁'⟩ := ha' J' hP₁ hP₂ hPO₁.2 hPO₂.2 _ (U.isPath (q (T.time a)).2.1) hqa
  obtain ⟨N, hN⟩ := (q (T.time a)).exists_joining r
  have H := U.joining_comp (m := m) (f := f) hk hord hP₁ hP₂ hK₁' hK₁ hN
  have H₀ := U.isEquivariantChainMap_corner (m := m) (f := f) hk hord hP₁ hP₂ hK₁'
    (q (T.time a)).2.1 (q (T.time a)).2.2
  rw [e₁, e₁', ← hψφ] at H
  rw [e₁'] at H₀
  have H' := AreEquivariantlyHomotopic.of_comp_right H₀ hb' H
  exact ⟨H'.2.1, (homMk_joining hk (hord.isDiscSetting hS) hN).symm.trans
    ((VariableComplex.homMk_eq_iff _ _).2 H')⟩

end FurtherProofs.FloerNaturality
