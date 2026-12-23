/-
Framed links on a surface: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.LayeredLink.Basic
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.SurfaceLink
import Canon.Published2.SurfaceLink
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Framed links on a surface

The proofs push the cores of disjoint open bands of a surface to level one of a collar in `ℝ³` and
frame them along the surface.  Officially the bands are closed, only their cores are disjoint, and
the level is free.  At level one both notions give the same framed links.

## Main results

* `Published2.Links.LayeredLink.framedLinkEquiv_surfaceLink`: the framed link of the proofs is the
  official one of the closed parts `ℝ / ℤ × [-1/2, 1/2]` of its bands.
* `Published2.Links.LayeredLink.exists_surfaceLink_iff`: the same framed links arise.
-/

open Set Function Filter Topology Published2.DehnTwist Published2.Links.DehnTwist
open Published2.BandCoordinates
open Published2.Links.SpatialFramedLink (framedLinkEquiv)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.LayeredLink

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {C : Canon.LayerCollar F} {m : ℕ}

/-- Let the open band `e` be the official band `b` near its core, up to a change of the heights with
derivative one at the core.  Then both have the same core and the same direction across it. -/
private theorem across_eq {e : Canon.SignedBand F} {b : AnnularBand (𝓡 2) F} {σ : ℝ → ℝ}
    (h0 : σ 0 = 0) (h1 : HasDerivAt σ 1 0) (he : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ x : ℝ, e.band (x, v) =
      b (Circle.exp (2 * Real.pi * x), projIcc 0 1 zero_le_one (1 / 2 + σ v))) (s x : ℝ) :
    C.levelCore e s x = C.toFun (b.core (Circle.exp (2 * Real.pi * x)), s) ∧
      C.across e s x = Published2.LayeredLink.framing C.toFun b s 0 (2 * Real.pi * x) := by
  have hcore : e.band (x, 0) = b.core (Circle.exp (2 * Real.pi * x)) := by
    have h2 := he.self_of_nhds x
    rwa [h0, add_zero, projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩] at h2
  refine ⟨congrArg₂ (fun p z => C.toFun (p, z)) hcore (add_zero s), ?_⟩
  have h2 := hasDerivAt_comp_coords b (isSmoothEmbedding C).contMDiff
    (HasDerivAt.prodMk (hasDerivAt_const (σ 0) (2 * Real.pi * x))
      (HasDerivAt.prodMk (hasDerivAt_id (σ 0)) (hasDerivAt_const (σ 0) s)))
    (by rw [h0]; exact ⟨by norm_num, by norm_num⟩)
  have h3 : HasDerivAt (fun v : ℝ => C.thickBand e s ((x, v), 0)) (C.across e s x) 0 :=
    ((C.contDiff_thickBand e s).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      (f := fun v : ℝ => ((x, v), (0 : ℝ))) 0
      (((hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id (0 : ℝ))).prodMk
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  have h4 := h2.scomp 0 h1
  rw [one_smul] at h4
  refine (h3.unique (h4.congr_of_eventuallyEq ?_)).trans ?_
  · filter_upwards [he] with v hv
    exact congrArg₂ (fun p z => C.toFun (p, z)) (hv x) (add_zero s)
  · rw [h0] at h2
    simp only [Published2.LayeredLink.framing, Int.cast_zero, zero_mul, Real.cos_zero,
      Real.sin_zero, one_smul, zero_smul, add_zero, h0]
    exact h2.deriv.symm

/-- The framed links of bands that agree near their cores. -/
private theorem framedLinkEquiv_eq {e : Fin m → Canon.SignedBand F}
    (he : Pairwise (Disjoint on fun i => range (e i).band)) {b : Fin m → AnnularBand (𝓡 2) F}
    (hb : Pairwise (Disjoint on fun i => range (b i).core)) {σ : ℝ → ℝ} (h0 : σ 0 = 0)
    (h1 : HasDerivAt σ 1 0) (h : ∀ i, ∀ᶠ v in 𝓝 (0 : ℝ), ∀ x : ℝ, (e i).band (x, v) =
      b i (Circle.exp (2 * Real.pi * x), projIcc 0 1 zero_le_one (1 / 2 + σ v))) :
    framedLinkEquiv (Canon.SurgeryDiagram.surfaceLink C e he) =
      ⟨m, surfaceLink C.toFun (isSmoothEmbedding C) b hb 1⟩ := by
  have h2 (t : ℝ) : 2 * Real.pi * ((2 * Real.pi)⁻¹ * t) = t :=
    mul_inv_cancel_left₀ Real.two_pi_pos.ne' t
  refine Sigma.ext rfl (heq_of_eq (Knot.FramedLink.ext' (fun i t => ?_) fun i t => ?_))
  · refine ((across_eq (C := C) h0 h1 (h i) 1 ((2 * Real.pi)⁻¹ * t)).1).trans ?_
    rw [h2]
    rfl
  · refine ((across_eq (C := C) h0 h1 (h i) 1 ((2 * Real.pi)⁻¹ * t)).2).trans ?_
    rw [h2]
    rfl

/-- The closed part of an open band, near the core. -/
private theorem band_eq (e : Canon.SignedBand F) : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ x : ℝ, e.band (x, v) =
    (narrowSigned e).toAnnularBand
      (Circle.exp (2 * Real.pi * x), projIcc 0 1 zero_le_one (1 / 2 + id v)) := by
  filter_upwards [Ioo_mem_nhds (a := -(1 / 2 : ℝ)) (b := 1 / 2) (by norm_num) (by norm_num)]
    with v hv x
  rw [id, projIcc_of_mem zero_le_one ⟨by linarith [hv.1], by linarith [hv.2]⟩, narrowSigned,
    closedBand_apply]
  exact congrArg e.band (Prod.ext rfl (by ring))

/-- The cores of the closed parts of disjoint open bands are disjoint. -/
theorem disjoint_core {e : Fin m → Canon.SignedBand F}
    (he : Pairwise (Disjoint on fun i => range (e i).band)) :
    Pairwise (Disjoint on fun i => range (narrowSigned (e i)).core) := by
  have h (i : Fin m) : range (narrowSigned (e i)).core ⊆ range (e i).band := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have h := (band_eq (e i)).self_of_nhds ((2 * Real.pi)⁻¹ * t)
    rw [mul_inv_cancel_left₀ Real.two_pi_pos.ne', id, add_zero,
      projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩] at h
    exact ⟨_, h⟩
  exact fun i j hij => (he hij).mono (h i) (h j)

/-- **The framed link of disjoint bands of the proofs is an official one**: that of the closed parts
`ℝ / ℤ × [-1/2, 1/2]` of the bands at level one, after the change of parameter to the period
`2π`. -/
theorem framedLinkEquiv_surfaceLink (C : Canon.LayerCollar F) {e : Fin m → Canon.SignedBand F}
    (he : Pairwise (Disjoint on fun i => range (e i).band)) :
    framedLinkEquiv (Canon.SurgeryDiagram.surfaceLink C e he) =
      ⟨m, surfaceLink C.toFun (isSmoothEmbedding C) (fun i => (narrowSigned (e i)).toAnnularBand)
        (disjoint_core he) 1⟩ :=
  framedLinkEquiv_eq he (disjoint_core he) (σ := id) rfl (hasDerivAt_id _) fun i => band_eq (e i)

/-- Heights for open bands around disjoint cores that are disjoint. -/
private theorem exists_height {b : Fin m → AnnularBand (𝓡 2) F}
    (hb : Pairwise (Disjoint on fun i => range (b i).core)) :
    ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ HasDerivAt σ 1 0 ∧ ContDiff ℝ ∞ (fun v => 1 / 2 + σ v) ∧
      (∀ v, 0 < deriv (fun v => 1 / 2 + σ v) v) ∧ ∃ h : ∀ v, 1 / 2 + σ v ∈ Icc (0 : ℝ) 1,
        ∀ ⦃i j⦄, i ≠ j → ∀ (p q : Circle) (v w : ℝ),
          b i (p, ⟨1 / 2 + σ v, h v⟩) ≠ b j (q, ⟨1 / 2 + σ w, h w⟩) := by
  let o : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  -- near the cores the bands are disjoint
  have h : ∀ᶠ w in 𝓝 (o, o), ∀ i j : Fin m, i ≠ j → ∀ y : Circle × Circle,
      b i (y.1, w.1) ≠ b j (y.2, w.2) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ h => (h hij).elim
    · have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (o, o))
        (P := fun w (y : Circle × Circle) => b i (y.1, w.1) ≠ b j (y.2, w.2)) fun y _ =>
          (isOpen_ne_fun ((b i).contMDiff.continuous.comp (by fun_prop))
            ((b j).contMDiff.continuous.comp (by fun_prop))).mem_nhds
              fun e => disjoint_left.1 (hb hij) ⟨y.1, rfl⟩ ⟨y.2, e.symm⟩
      exact h.mono fun w hw _ y => hw y trivial
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
  set δ := min ε (1 / 2) / 2 with hδ
  have hδ0 : 0 < δ := half_pos (lt_min hε (by norm_num))
  have hlt (v : ℝ) : |δ * Real.arctan (v / δ)| < min ε (1 / 2) := by
    have h2 : |Real.arctan (v / δ)| < 2 := abs_lt.2
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan (v / δ), Real.pi_lt_four],
        by linarith [Real.arctan_lt_pi_div_two (v / δ), Real.pi_lt_four]⟩
    rw [abs_mul, abs_of_pos hδ0]
    linarith [mul_lt_mul_of_pos_left h2 hδ0]
  have hI (v : ℝ) : 1 / 2 + δ * Real.arctan (v / δ) ∈ Icc (0 : ℝ) 1 := by
    have h2 := abs_lt.1 ((hlt v).trans_le (min_le_right _ _))
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have ho (v : ℝ) : dist (⟨_, hI v⟩ : Icc (0 : ℝ) 1) o < ε := by
    rw [Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left]
    exact (hlt v).trans_le (min_le_left _ _)
  have hd (v : ℝ) : HasDerivAt (fun v => δ * Real.arctan (v / δ)) (1 / (1 + (v / δ) ^ 2)) v := by
    refine (((hasDerivAt_id v).div_const δ).arctan.const_mul δ).congr_deriv ?_
    simp only [id]
    field_simp
  refine ⟨fun v => δ * Real.arctan (v / δ), by simp, by simpa using hd 0,
    contDiff_const.add (contDiff_const.mul (contDiff_id.div_const δ).arctan), fun v => ?_, hI,
    fun i j hij p q v w =>
      h (y := (⟨_, hI v⟩, ⟨_, hI w⟩)) (max_lt (ho v) (ho w)) i j hij (p, q)⟩
  rw [((hd v).const_add _).deriv]
  positivity

/-- **The same framed links lie on a surface.**  For a map `c` to `ℝ³` from the product of a surface
with the line, a framed link is the one of disjoint bands of the proofs along `c` exactly when it is
the official one, at level one, of bands with disjoint cores. -/
theorem exists_surfaceLink_iff {c : F × ℝ → EuclideanSpace ℝ (Fin 3)}
    (K : Σ n, Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    (∃ (C : Canon.LayerCollar F) (e : Fin K.1 → Canon.SignedBand F)
        (he : Pairwise (Disjoint on fun i => range (e i).band)), C.toFun = c ∧
      framedLinkEquiv (Canon.SurgeryDiagram.surfaceLink C e he) = K) ↔
    ∃ (hc : Manifold.IsSmoothEmbedding ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c)
      (b : Fin K.1 → AnnularBand (𝓡 2) F) (hb : Pairwise (Disjoint on fun i => range (b i).core)),
      surfaceLink c hc b hb 1 = K.2 := by
  obtain ⟨n, K⟩ := K
  constructor
  · rintro ⟨C, e, he, rfl, h⟩
    rw [framedLinkEquiv_surfaceLink] at h
    exact ⟨isSmoothEmbedding C, _, disjoint_core he, eq_of_heq (Sigma.ext_iff.1 h).2⟩
  · change (∃ hc, ∃ (b : Fin n → AnnularBand (𝓡 2) F) (hb : _), surfaceLink c hc b hb 1 = K) → _
    rintro ⟨hc, b, hb, rfl⟩
    obtain ⟨C, rfl⟩ := exists_layerCollar_iff.2 hc
    obtain ⟨σ, h0, h1, hσ, hσ', hσI, hd⟩ := exists_height hb
    let e (i : Fin n) : Canon.SignedBand F :=
      { band := fun q => b i (Circle.exp (2 * Real.pi * q.1), ⟨1 / 2 + σ q.2, hσI q.2⟩)
        isAnnularBand := isAnnularBand_comp (b i) (σ := fun v => ⟨1 / 2 + σ v, hσI v⟩) hσ hσ'
        sign := 1 }
    have he : Pairwise (Disjoint on fun i => range (e i).band) := fun i j hij =>
      disjoint_left.2 (by rintro _ ⟨p, rfl⟩ ⟨q, hq⟩; exact hd hij _ _ _ _ hq.symm)
    exact ⟨C, e, he, rfl, framedLinkEquiv_eq he hb h0 h1 fun i => .of_forall fun v x =>
      congrArg (b i) (Prod.ext rfl (projIcc_of_mem zero_le_one (hσI v)).symm)⟩

end Published2.Links.LayeredLink
