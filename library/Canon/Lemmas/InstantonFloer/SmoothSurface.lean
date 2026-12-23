/-
Smooth surfaces among the surfaces that are transverse to a link or a curve.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.Bordism.Basic
import Canon.Lemmas.FurtherTheory.IntersectionNumber
import Canon.Lemmas.InstantonFloer.ArcLinkLocus
import Canon.Lemmas.InstantonFloer.CollarSurface
import Canon.Lemmas.InstantonFloer.SmoothSurface.Height
import Canon.Lemmas.Supplements.SeifertMap.DefiningFunction
import Canon.Lemmas.Links3.Manifold.EmbeddedRange
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.OrientedLevel
import Canon.Lemmas.Manifold.RegularValue
import Canon.Lemmas.Manifold.SubmanifoldEquation
import Canon.Lemmas.FurtherNotions.TorusExcision.LevelField
import Canon.Lemmas.FurtherProofs.SingularDetection.LinkLocus

/-!
# Smooth transverse surfaces

The surfaces of `InstantonFloer.IsTransverseSurface` are topological: they have collars in which the
given set consists of lines.  For a smooth link in a closed oriented 3-manifold, or a smooth curve
with its ends away from the surfaces, one may take the smoothly embedded closed oriented surfaces
that are transverse to it instead.  Each of these has such a collar, along the integral curves of a
field that is tangent to the curve where they meet.  Conversely, a level of a smooth height in a
collar is a smooth surface with as many crossings.

## Main results

* `InstantonFloer.exists_isTransverseSurface_of_crossing`: smooth surfaces have collars.
* `InstantonFloer.exists_smoothSurface`: near a surface with a collar there is a smooth one.
* `InstantonFloer.exists_isTransverseSurface_iff_of_isLinkLocus`: the comparison for curves.
* `InstantonFloer.exists_isTransverseSurface_iff`: the comparison for links.
-/

open Function Manifold Module Set Topology
open scoped ContDiff

namespace InstantonFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {n : ℕ}

/-- An oriented surface is oriented in local homology. -/
private theorem nonempty_rOrientation (X : BordismB.ClosedOrientedManifold 2) :
    Nonempty (TopManifold.ROrientation ℤ 2 X.carrier) := by
  have h := (isOrientableB_iff_nonempty_rOrientation (I := 𝓡 2) (M := X.carrier)).1 ⟨X.orientation⟩
  rwa [finrank_euclideanSpace_fin] at h

/-- A closed oriented surface in an oriented 3-manifold has an equation. -/
theorem exists_surfaceEquation (o : Manifold.Orientation (𝓡 3) Y)
    {X : BordismB.ClosedOrientedManifold 2} {f : X.carrier → Y}
    (hf : IsEmbeddedSubmanifold (𝓡 2) (𝓡 3) f) :
    ∃ u : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
      ∀ x, u (f x) = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (f x) ≠ 0 := by
  obtain ⟨_, _, hR, -⟩ := Published3.exists_isEmbeddedSubmanifold_range hf
  have : IsManifold (𝓡 2) 1 (range f) := .of_le (n := ∞) (by simp)
  have h1 := nonempty_rOrientation_of_homeomorph hf.isEmbedding.toHomeomorph.symm
    (nonempty_rOrientation X)
  obtain ⟨oR⟩ := (isOrientableB_iff_nonempty_rOrientation (I := 𝓡 2) (M := range f)).2
    (by rwa [finrank_euclideanSpace_fin])
  refine (Supplements.SeifertMap.exists_definingFunction (isCompact_range hf.contMDiff.continuous)
    oR o (hR.contMDiff.of_le (by simp)) hR.injective_mfderiv (by simp) fun x =>
      hR.exists_localEquation (by simp) x).imp fun u h => ⟨h.1, fun x => h.2 ⟨f x, x, rfl⟩⟩

/-- The points of a space with Euclidean charts have neighbourhoods homeomorphic to the model. -/
private theorem exists_isOpenEmbedding_chart {k : ℕ} {T : Type} [TopologicalSpace T]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) T] (x : T) :
    ∃ ψ : EuclideanSpace ℝ (Fin k) → T, IsOpenEmbedding ψ ∧ x ∈ range ψ := by
  let Φ := chartAt (EuclideanSpace ℝ (Fin k)) x
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 Φ.open_target _ (Φ.map_source (mem_chart_source _ x))
  let e := (OpenPartialHomeomorph.univBall (Φ x) r).trans Φ.symm
  have hes : e.source = univ := eq_univ_of_forall fun v => ⟨by simp, hsub (by
    rw [← OpenPartialHomeomorph.univBall_target (Φ x) hr]
    exact OpenPartialHomeomorph.map_source _ (by simp))⟩
  exact ⟨e, e.isOpenEmbedding hes, 0, by simp [e, Φ.left_inv (mem_chart_source _ x), Φ]⟩

variable [CompactSpace Y] {L K : Set Y}

/-- **Smooth surfaces.**  A smoothly embedded closed oriented surface misses the ends of a curve and
crosses the curve transversely.  Then it is transverse to the curve in the topological sense. -/
theorem exists_isTransverseSurface_of_crossing (o : Manifold.Orientation (𝓡 3) Y)
    (hK : IsLinkLocus L K) {X : BordismB.ClosedOrientedManifold 2} {f : X.carrier → Y}
    (hf : IsEmbeddedSubmanifold (𝓡 2) (𝓡 3) f) (hL : Disjoint (range f) L)
    (ht : ∀ x, f x ∈ K → ∃ (γ : ℝ → Y) (t : ℝ), f x = γ t ∧
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t ∧ (∀ᶠ s in 𝓝 t, γ s ∈ K) ∧
        Surjective (sumDeriv (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) f γ x t)) :
    ∃ F : Finset (range f), IsTransverseSurface K (range f) F ∧
      (f ⁻¹' K).encard = F.card := by
  obtain ⟨u, hu, hu0⟩ := exists_surfaceEquation o hf
  -- the equation of the curve at a crossing
  have h1 (x : X.carrier) (hx : f x ∈ K) : ∃ (V : Set Y) (g : Y → ℂ), IsOpen V ∧ f x ∈ V ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ g V ∧ (∀ y ∈ V, g y = 0 ↔ y ∈ K) ∧
      (∀ (r : ℝ) (c : ℂ), ∃ v : TangentSpace (𝓡 3) (f x),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (f x) v = r ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g (f x) v = c) ∧
      Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (g ∘ f) x) := by
    obtain ⟨φ, hφ, hxφ, hφK⟩ := hK.2.1 (f x) ⟨hx, disjoint_left.1 hL ⟨x, rfl⟩⟩
    obtain ⟨g, hg, hgK, hgs, hgγ⟩ := IsAxisChart.exists_equation ⟨hφ, hφK⟩
    obtain ⟨γ, t, hγ, hγd, hγK, hs⟩ := ht x hx
    have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) g (f x) :=
      (hg.contMDiffAt (φ.open_source.mem_nhds hxφ)).mdifferentiableAt (by simp)
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (f x)
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g (f x)
    let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) (𝓡 3) f x
    let G : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t
    have hs' (w : EuclideanSpace ℝ (Fin 3)) : ∃ a, ∃ b : ℝ, T a + b • G 1 = w := by
      obtain ⟨⟨a, b⟩, hab⟩ := hs w
      exact ⟨a, b, by rw [← map_smul, smul_eq_mul, mul_one]; exact hab⟩
    have hAT (a) : A (T a) = 0 := by
      have h2 := mfderiv_comp x (hu.mdifferentiableAt (by simp) (x := f x))
        (hf.contMDiff.mdifferentiableAt (by simp))
      rw [show u ∘ f = fun _ => (0 : ℝ) from funext fun x => (hu0 x).1, mfderiv_const] at h2
      exact (DFunLike.congr_fun h2 a).symm
    have hDG : D (G 1) = 0 := by
      have h2 : (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g (γ t) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) = D := by
        rw [← hγ]
      exact h2 ▸ hgγ γ t (hγ ▸ hxφ) hγd hγK
    have hAG : A (G 1) ≠ 0 := fun h0 => (hu0 x).2 (ContinuousLinearMap.ext fun w => by
      obtain ⟨a, b, rfl⟩ := hs' w
      exact (map_add A _ _).trans (by rw [hAT, map_smul, h0, smul_zero, add_zero]; rfl))
    refine ⟨φ.source, g, φ.open_source, hxφ, hg, hgK, fun r c => ?_, fun c => ?_⟩
    · obtain ⟨w, hw⟩ : ∃ w, D w = c := hgs _ hxφ c
      refine ⟨w + ((r - A w) / A (G 1)) • G 1, (?_ : A _ = r), (?_ : D _ = c)⟩
      · rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hAG, add_sub_cancel]
      · rw [map_add, map_smul, hDG, smul_zero, add_zero, hw]
    · obtain ⟨w, hw⟩ : ∃ w, D w = c := hgs _ hxφ c
      obtain ⟨a, b, rfl⟩ := hs' w
      rw [map_add, map_smul, hDG, smul_zero, add_zero] at hw
      exact ⟨a, (DFunLike.congr_fun (mfderiv_comp x hgd (hf.contMDiff.mdifferentiableAt (by simp)))
        a).trans hw⟩
  choose! V g hV hxV hg hgK hgu hgs using h1
  -- the surface meets the curve in finitely many points
  have hfin : (f ⁻¹' K).Finite := by
    refine (hK.1.preimage hf.contMDiff.continuous).isCompact.finite
      ⟨discreteTopology_iff_singleton_mem_nhds.2 fun ⟨x, hx⟩ => ?_⟩
    have hVx : f ⁻¹' V x ∈ 𝓝 x :=
      hf.contMDiff.continuous.continuousAt.preimage_mem_nhds ((hV x hx).mem_nhds (hxV x hx))
    obtain ⟨Φ, hΦx, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓡 2) (J := 𝓘(ℝ, ℂ))
      (n := ∞) (by simp) BoundarylessManifold.isInteriorPoint (by
        filter_upwards [eventually_mem_nhds_iff.2 hVx] with y hy
        exact ((hg x hx).contMDiffAt ((hV x hx).mem_nhds
          (mem_of_mem_nhds hy : y ∈ f ⁻¹' V x))).comp y (hf.contMDiff y))
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (show EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ from
          mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (g x ∘ f) x).toLinearMap) (by simp)).2 (hgs x hx), hgs x hx⟩
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Filter.inter_mem hVx (Φ.open_source.mem_nhds hΦx))] with ⟨y, hy⟩ hyΦ
    refine Subtype.ext (Φ.injOn hyΦ.2 hΦx ?_)
    rw [← hΦ hyΦ.2, ← hΦ hΦx, comp_apply, comp_apply, (hgK x hx _ hyΦ.1).2 hy,
      (hgK x hx _ (hxV x hx)).2 hx]
  -- the collar
  obtain ⟨c, hc0, hcinj, hc⟩ := exists_straightCollar hf.contMDiff hf.isEmbedding.injective
    hf.injective_mfderiv (by simp) hu (fun x => (hu0 x).1) (fun x => (hu0 x).2) hK.1
    (P := hfin.toFinset) (by simp) (by simpa using hV) (by simpa using hxV) (by simpa using hg)
    (by simpa using hgK) (by simpa using hgu) isOpen_univ fun _ => mem_univ _
  let q : X.carrier × ℝ → ℝ × X.carrier := fun p => (OpenPartialHomeomorph.univUnitBall p.2, p.1)
  have hq : IsOpenEmbedding q :=
    ((OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl).prodMap .id).comp
      (Homeomorph.prodComm _ _).isOpenEmbedding
  have hq1 : ∀ p, (q p).1 ∈ Ioo (-1 : ℝ) 1 := fun p => by
    have h := OpenPartialHomeomorph.univUnitBall.map_source (x := p.2) (mem_univ _)
    rwa [OpenPartialHomeomorph.univUnitBall_target, Real.ball_eq_Ioo, zero_sub, zero_add] at h
  have hcq : IsOpenEmbedding (c ∘ q) := by
    have hcont : ∀ p, ContinuousAt (c ∘ q) p := fun p =>
      ((hc _ (hq1 p)).2.1.contMDiffAt.continuousAt).comp hq.continuous.continuousAt
    refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 hcont)
      (fun a b hab => hq.injective (hcinj ⟨hq1 a, mem_univ _⟩ ⟨hq1 b, mem_univ _⟩ hab))
      (isOpenMap_iff_nhds_le.2 fun p => ?_)
    rw [← Filter.map_map, hq.map_nhds_eq, (hc _ (hq1 p)).2.1.map_nhds_eq', comp_apply]
  obtain ⟨F, hF, hFc⟩ := exists_isTransverseSurface_range hcq exists_isOpenEmbedding_chart
    (nonempty_rOrientation X) (j := f) (fun x => by simp [q, hc0]) (K := K)
    (F := hfin.toFinset) (by
      ext p
      simp only [mem_preimage, comp_apply, Finite.coe_toFinset, mem_prod, mem_univ, and_true]
      exact (hc _ (hq1 p)).2.2)
  exact ⟨F, hF, by rw [hFc, hfin.encard_eq_coe_toFinset_card]⟩

/-- **Smoothing.**  A surface misses the ends of a curve and is transverse to the curve in the
topological sense.  In each neighbourhood of it there is a smooth one, transverse to the curve in
the sense of differential topology, that meets the curve in as many points. -/
theorem exists_smoothSurface (o : Manifold.Orientation (𝓡 3) Y) (hK : IsLinkLocus L K) {S : Set Y}
    {F : Finset S} (h : IsTransverseSurface K S F) (hL : Disjoint S L) {U : Set Y} (hU : IsOpen U)
    (hSU : S ⊆ U) :
    ∃ (X : BordismB.ClosedOrientedManifold 2) (f : X.carrier → Y),
      IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f ∧ range f ⊆ U ∧
        (∀ γ : ℝ → Y, IsImmersion 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ → (∀ t, γ t ∈ K) →
          Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) f γ) ∧ (f ⁻¹' K).encard = F.card := by
  obtain ⟨hS, -, -, c₀, hc₀, hc₀0, hc₀K⟩ := h
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  -- a short collar lies in the neighbourhood
  obtain ⟨δ, hδ, hδU⟩ : ∃ δ > 0, ∀ t, |t| < δ → ∀ x : S, c₀ (x, t) ∈ U := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set S), c₀ (x, t) ∈ U :=
      isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
        ((hc₀.continuous.comp continuous_swap).continuousAt (x := ((0 : ℝ), x))).eventually_mem
          (hU.mem_nhds (by
            rw [comp_apply, Prod.swap_prod_mk, hc₀0]
            exact hSU x.2))
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨δ, hδ, fun t ht x => h2 (by simpa using ht) x (mem_univ x)⟩
  let c : S × ℝ → Y := fun p => c₀ (p.1, δ / 2 * p.2)
  have hc : IsOpenEmbedding c := hc₀.comp
    (IsOpenEmbedding.id.prodMap (Homeomorph.mulLeft₀ (δ / 2) (half_pos hδ).ne').isOpenEmbedding)
  have hcK : c ⁻¹' K = (F : Set S) ×ˢ univ := by
    ext ⟨x, t⟩
    change (x, δ / 2 * t) ∈ c₀ ⁻¹' K ↔ _
    rw [hc₀K]
    simp
  have hcU : ∀ q : S × ℝ, |q.2| ≤ 1 → c q ∈ U := fun q hq => hδU _ (by
    rw [abs_mul, abs_of_pos (half_pos hδ)]
    nlinarith) _
  obtain ⟨g, hg, hg1, hθ⟩ := exists_height hc hK.1 hcK fun x hx => by
    have h1 : c (x, 0) = x := by simp [c, hc₀0]
    have h2 : (x, (0 : ℝ)) ∈ c ⁻¹' K := hcK ▸ ⟨hx, mem_univ _⟩
    rw [mem_preimage, h1] at h2
    obtain ⟨φ, hφ, hxφ, hφK⟩ := hK.2.1 x ⟨h2, disjoint_left.1 hL x.2⟩
    exact ⟨φ, ⟨hφ, hφK⟩, h1.symm ▸ hxφ⟩
  obtain ⟨ε, hε, hεθ⟩ := Metric.eventually_nhds_iff.1 (hθ.and
    (continuous_abs.continuousAt.eventually_lt_const (by simp : |(0 : ℝ)| < 1)))
  obtain ⟨θ, hθI, hreg⟩ := exists_mem_Ioo_forall_mfderiv_ne_zero
    (fun _ => BoundarylessManifold.isInteriorPoint) hg (neg_lt_self hε)
  obtain ⟨⟨hcard, hder⟩, hθ1⟩ := hεθ (y := θ) (by simpa [abs_lt] using hθI)
  -- the level surface in the open collar
  let O : TopologicalSpace.Opens Y :=
    ⟨c '' (univ ×ˢ Ioo (-1) 1), hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)⟩
  have hval : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : O → Y) := contMDiff_subtype_val
  have hgO : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y : O => g y - θ :=
    (hg.comp hval).sub contMDiff_const
  have hgd : ∀ y, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g y := fun y => hg.mdifferentiableAt (by simp)
  obtain ⟨X, _, _, _, oX, ι, hι, hιr, hιs, hιd⟩ := exists_orientedLevel (k := 2)
    (o.restrictOpens O) hgO (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun x hx h0 => by
      refine hreg x (sub_eq_zero.1 hx) ?_
      have h1 := (((hgd x).hasMFDerivAt.comp x (hval.mdifferentiableAt (by simp)).hasMFDerivAt).sub
        (hasMFDerivAt_const θ x)).mfderiv.symm.trans h0
      rw [mfderiv_opens_subtype_val] at h1
      exact ContinuousLinearMap.ext fun v => (sub_zero _).symm.trans (DFunLike.congr_fun h1 v))
    (by simp)
  let f : X → Y := Subtype.val ∘ ι
  have hfe : IsEmbedding f := IsEmbedding.subtypeVal.comp hι
  have hfs : ContMDiff (𝓡 2) (𝓡 3) ∞ f := hval.comp hιs
  have hfd : ∀ a, Injective (mfderiv (𝓡 2) (𝓡 3) f a) := fun a => by
    rw [mfderiv_comp a (hval.mdifferentiableAt (by simp)) (hιs.mdifferentiableAt (by simp)),
      mfderiv_opens_subtype_val]
    exact hιd a
  have hfg : ∀ a, g (f a) = θ := fun a => sub_eq_zero.1 (hιr.subset (mem_range_self a))
  have hfr : range f = c '' (univ ×ˢ Icc (-1) 1) ∩ g ⁻¹' {θ} := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨image_mono (prod_mono_right Ioo_subset_Icc_self) (ι a).2, hfg a⟩
    · rintro ⟨⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩, hy⟩
      obtain ⟨h1, h2⟩ := abs_lt.1 hθ1
      have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨ht.1.lt_of_ne (by
        rintro rfl
        exact ((hg1 x).2.trans_lt h1).ne hy), ht.2.lt_of_ne (by
        rintro rfl
        exact (h2.trans_le (hg1 x).1).ne' hy)⟩
      obtain ⟨a, ha⟩ := hιr.superset (show (⟨c (x, t), (x, t), ⟨mem_univ _, ht'⟩, rfl⟩ : O) ∈ _ from
        sub_eq_zero.2 hy)
      exact ⟨a, congrArg Subtype.val ha⟩
  have : CompactSpace X := ⟨hfe.isCompact_iff.2 (by
    rw [image_univ, hfr]
    exact ((isCompact_univ.prod isCompact_Icc).image hc.continuous).inter_right
      (isClosed_singleton.preimage hg.continuous))⟩
  have : T2Space X := hfe.t2Space
  refine ⟨{ carrier := X, orientation := oX }, f,
    isSmoothEmbedding_of_injective_mfderiv (by simp) hfs hfe.injective hfd, ?_,
    fun γ hγ hγK => ?_, ?_⟩
  · rw [hfr]
    rintro _ ⟨⟨q, hq, rfl⟩, -⟩
    exact hcU q (abs_le.2 hq.2)
  · refine (FurtherTheory.transverse_iff_range_inf_eq_bot (by simp) hfd
      (hγ.injective_mfderiv (by simp))).2 fun a t hat => (Submodule.eq_bot_iff _).2 ?_
    rintro w ⟨⟨u, hu⟩, v, hv⟩
    obtain ⟨σ, hσ, h1⟩ := hder γ hγ hγK t (hat ▸ (hfr.subset (mem_range_self a)).1) (hat ▸ hfg a)
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (f a)
    let G : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t
    have hD : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (γ t) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) = D := by
      rw [← hat]
    have h2 := (hasDerivAt_comp_of_hasMFDerivAt (hgd _)
      ((hγ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv
        (ContinuousLinearMap.ext_ring (one_smul ℝ _).symm))).unique h1
    have h3 := mfderiv_comp a (hgd (f a)) (hfs.mdifferentiableAt (by simp))
    rw [show g ∘ f = fun _ => θ from funext hfg, mfderiv_const] at h3
    have h4 : v • G 1 = w := by rw [← map_smul, smul_eq_mul, mul_one]; exact hv
    have h5 : D w = 0 := hu ▸ (DFunLike.congr_fun h3 u).symm
    have h6 : D (G 1) = σ := (DFunLike.congr_fun hD _).symm.trans h2
    rw [← h4, map_smul, h6, smul_eq_mul, mul_eq_zero, or_iff_left hσ] at h5
    rw [← h4, h5, zero_smul]
  · rw [← hcard, ← hfe.injective.encard_image, image_preimage_eq_inter_range, hfr]
    exact congrArg encard (ext fun y => and_congr_right fun _ => and_comm)

/-- **Smooth and topological surfaces transverse to a curve.**  In a closed oriented 3-manifold the
smooth curve `K` has its ends on `L`, and the open set `U` misses `L`.  Then `U` contains a closed
oriented surface with a collar in which `K` consists of `m` lines exactly when it contains a
smoothly embedded closed oriented surface that is transverse to `K`, that is to each immersed curve
in it, and meets it in `m` points. -/
theorem exists_isTransverseSurface_iff_of_isLinkLocus (o : Manifold.Orientation (𝓡 3) Y)
    (hK : IsLinkLocus L K) {U : Set Y} (hU : IsOpen U) (hL : Disjoint U L) (m : ℕ) :
    (∃ S ⊆ U, ∃ F, IsTransverseSurface K S F ∧ F.card = m) ↔
      ∃ (X : BordismB.ClosedOrientedManifold 2) (f : X.carrier → Y),
        IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f ∧ range f ⊆ U ∧
          (∀ γ : ℝ → Y, IsImmersion 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ → (∀ t, γ t ∈ K) →
            Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) f γ) ∧ (f ⁻¹' K).encard = m := by
  constructor
  · rintro ⟨S, hS, F, hF, rfl⟩
    exact exists_smoothSurface o hK hF (hL.mono_left hS) hU hS
  · rintro ⟨X, f, hf, hfU, ht, hm⟩
    obtain ⟨F, hF, hFm⟩ := exists_isTransverseSurface_of_crossing o hK
      (Published3.isEmbeddedSubmanifold_of_isSmoothEmbedding hf) (hL.mono_left hfU) fun x hx => by
        obtain ⟨φ, hφ, hxφ, hφK⟩ := hK.2.1 (f x) ⟨hx, disjoint_left.1 hL (hfU ⟨x, rfl⟩)⟩
        obtain ⟨γ, hγ, hγ0, hγK⟩ := IsAxisChart.exists_isImmersion ⟨hφ, hφK⟩ hxφ hx
        exact ⟨γ, 0, hγ0.symm, hγ.contMDiff.mdifferentiableAt (by simp), .of_forall hγK,
          ht γ hγ hγK x 0 hγ0.symm⟩
    exact ⟨range f, hfU, F, hF, Nat.cast_injective (hFm.symm.trans hm)⟩

/-- **Smooth and topological surfaces transverse to a link.**  An open set of a closed oriented
3-manifold contains a closed oriented surface with a collar in which the link `K` consists of `m`
lines exactly when it contains a smoothly embedded closed oriented surface that is transverse to `K`
and meets it in `m` points. -/
theorem exists_isTransverseSurface_iff (o : Manifold.Orientation (𝓡 3) Y) (K : Knot.Link (𝓡 3) Y n)
    {U : Set Y} (hU : IsOpen U) (m : ℕ) :
    (∃ S ⊆ U, ∃ F, IsTransverseSurface K.carrier S F ∧ F.card = m) ↔
      ∃ (X : BordismB.ClosedOrientedManifold 2) (f : X.carrier → Y),
        IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f ∧ range f ⊆ U ∧
          (∀ i, Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) f (K i)) ∧ (f ⁻¹' K.carrier).encard = m := by
  have hK : IsLinkLocus ∅ K.carrier := FarTopology.Excision.isLinkLocus_of_isSmoothLink o
    (isSmoothLink_iff_exists_link.2 ⟨n, K, rfl⟩)
  have hKi : ∀ i t, K i t ∈ K.carrier := fun i t => Knot.Link.mem_carrier.2 ⟨i, t, rfl⟩
  constructor
  · rintro ⟨S, hS, F, hF, rfl⟩
    obtain ⟨X, f, hf, hfU, ht, hm⟩ := exists_smoothSurface o hK hF (disjoint_empty S) hU hS
    exact ⟨X, f, hf, hfU, fun i => ht (K i) ((isImmersion_iff_injective_mfderiv (by simp)).2
      ⟨K.contMDiff i, fun t => LinearMap.injective_of_ne_zero
        (f := (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t).toLinearMap) fun h0 => K.mfderiv_ne_zero i t
            (ContinuousLinearMap.coe_injective h0)⟩) (hKi i), hm⟩
  · rintro ⟨X, f, hf, hfU, ht, hm⟩
    obtain ⟨F, hF, hFm⟩ := exists_isTransverseSurface_of_crossing o hK
      (Published3.isEmbeddedSubmanifold_of_isSmoothEmbedding hf) (disjoint_empty _) fun x hx => by
        obtain ⟨i, t, hit⟩ := Knot.Link.mem_carrier.1 hx
        exact ⟨K i, t, hit.symm, (K.contMDiff i).mdifferentiableAt (by simp), .of_forall (hKi i),
          ht i x t hit.symm⟩
    exact ⟨range f, hfU, F, hF, Nat.cast_injective (hFm.symm.trans hm)⟩

end InstantonFloer
