/-
Sheared bands and the triangle between two graphs of a band at an upright strand.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandPair
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TriangleWindowRegion
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleCircles

/-!
# The triangle between two graphs at an upright strand

A band sheared along a periodic graph and scaled is again a band, and positive if the band was.
So a triangle between two graphs of a band and a strand that runs straight across it may be read
in the band in which the first graph is the core: it lies over the angles between the strand and
the crossing of the graphs, and no bound on the slope of the second graph is needed.

## Main definitions

* `KnotFloer.SurgeryFormula.IsUprightStrand`: a strand that runs straight across a band.

## Main results

* `FloerAnalysis.Isotopy.IsBand.shear`, `isPositiveAt_shear`: the sheared band.
* `KnotFloer.SurgeryFormula.exists_uprightRegion`: the triangle between two graphs.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.HS

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Isotopy.IsBand

open _root_.FloerAnalysis.Isotopy _root_.FloerAnalysis.Isotopy.IsBand
open FurtherProofs.RationalSurgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S} (hG : IsBand G)
  {f : ℝ → ℝ} {k : ℝ}

/-- Sheared heights stay in the band. -/
theorem abs_shear_lt (hk : 0 < k) (hb : ∀ s, |f s| + k ≤ 1) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    |f p.1 + k * p.2| < 1 :=
  calc |f p.1 + k * p.2| ≤ |f p.1| + k * |p.2| := (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_of_pos hk])
    _ < |f p.1| + k * 1 := by linarith [mul_lt_mul_of_pos_left hp hk]
    _ ≤ 1 := by linarith [hb p.1]

/-- The derivative of the shear. -/
theorem hasFDerivAt_shear (hf : Differentiable ℝ f) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (q.1, f q.1 + k * q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv f p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + k • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
  hasFDerivAt_fst.prodMk (((hf p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst).add
    (hasFDerivAt_snd.const_mul k))

/-- The derivative of the shear is invertible. -/
theorem bijective_shear (hk : k ≠ 0) (e : ℝ) :
    Bijective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (e • ContinuousLinearMap.fst ℝ ℝ ℝ + k • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  refine ⟨fun x y h => ?_, fun y => ⟨(y.1, (y.2 - e * y.1) / k), ?_⟩⟩
  · simp at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact Prod.ext h1 (mul_left_cancel₀ hk (add_left_cancel h2))
  · refine Prod.ext (by simp) ?_
    simp [mul_div_cancel₀ _ hk]

include hG

/-- **The band sheared along a periodic graph and scaled.** -/
theorem shear (hf : ContDiff ℝ ∞ f) (hper : Periodic f (2 * π)) (hk : 0 < k)
    (hb : ∀ s, |f s| + k ≤ 1) : IsBand fun p : ℝ × ℝ => G (p.1, f p.1 + k * p.2) where
  contMDiff := hG.contMDiff.comp (contDiff_fst.prodMk ((hf.comp contDiff_fst).add
    (contDiff_const.mul contDiff_snd))).contMDiff
  periodic s u := by simp only [hper s, hG.periodic]
  isLocalDiffeomorphAt p hp := by
    set A : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, f q.1 + k * q.2)
    have hA : ContDiff ℝ ∞ A := contDiff_fst.prodMk ((hf.comp contDiff_fst).add
      (contDiff_const.mul contDiff_snd))
    refine IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S (g := G) (f := A)
      (isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hA.contMDiff y) ?_)
      (hG.isLocalDiffeomorphAt _ (abs_shear_lt hk hb hp))
    rw [mfderiv_eq_fderiv, (hasFDerivAt_shear (hf.differentiable (by simp)) p).fderiv]
    exact bijective_shear hk.ne' _
  injective p q hp hq e := by
    obtain ⟨e2, m, hm⟩ := hG.injective _ _ (abs_shear_lt hk hb hp) (abs_shear_lt hk hb hq) e
    simp only at e2 hm
    rw [show p.1 = q.1 + m * (2 * π) by linarith, hper.int_mul m] at e2
    exact ⟨mul_left_cancel₀ hk.ne' (add_left_cancel e2), m, hm⟩

/-- It is positive if the band was. -/
theorem isPositiveAt_shear [RiemannSurface S] (hpos : IsPositiveAt G 0) (hf : ContDiff ℝ ∞ f)
    (hk : 0 < k) (hb : ∀ s, |f s| + k ≤ 1) :
    IsPositiveAt (fun p : ℝ × ℝ => G (p.1, f p.1 + k * p.2)) 0 := by
  have hd := hasFDerivAt_shear (f := f) (k := k) (hf.differentiable (by simp)) ((0 : ℝ), (0 : ℝ))
  refine (hG.isPositiveAt_comp hd.differentiableAt ?_ ?_).2 hpos
  · simpa using abs_shear_lt hk hb (p := (0, 0)) (by simp)
  · rw [hd.fderiv]
    simpa using hk

/-- The points of the band on a graph circle. -/
theorem mem_range_graphCircle_iff (hper : Periodic f (2 * π)) (hb : ∀ s, |f s| < 1) {p : ℝ × ℝ}
    (hp : |p.2| < 1) : G p ∈ range (graphCircle G f) ↔ p.2 = f p.1 := by
  rw [Surgery.range_graphCircle (hG.periodic_graph hper)]
  constructor
  · rintro ⟨s, hs⟩
    exact eq_apply_of_band_eq hG hper hp (hb s) hs.symm
  · exact fun h => ⟨p.1, by simp only [← h]⟩

/-- A graph circle runs along its graph. -/
theorem runsAlong_graphCircle (hper : Periodic f (2 * π)) (hd : Differentiable ℝ f) (s : ℝ) :
    RunsAlong G (graphCircle G f) (s, f s) (1, deriv f s) :=
  runsAlong_of_graph (Eventually.of_forall fun s =>
    circleDescent_exp (hG.periodic_graph hper) s) (hd s).hasDerivAt

end FurtherProofs.RationalSurgery.FloerAnalysis.Isotopy.IsBand

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type*} {d : ℕ}

/-- *An upright strand*: over the heights below `r` the family `a` is, within `η` of `x`, the
straight segment at `x` of its curve `k`, which moves along it. -/
structure IsUprightStrand (G : ℝ × ℝ → S) (a : Fin d → Circle → S) (k : Fin d) (x η r : ℝ) :
    Prop where
  width_pos : 0 < η
  height_pos : 0 < r
  mem : ∀ t ∈ Ioo (-r) r, G (x, t) ∈ range (a k)
  only : ∀ p : ℝ × ℝ, |p.1 - x| < η → |p.2| < r → G p ∈ circleSet a → p.1 = x
  velocity : ∀ t ∈ Ioo (-r) r, ∀ u : Circle, a k u = G (x, t) → ∃ q : ℝ → ℝ × ℝ, ∃ μ : ℝ, μ ≠ 0 ∧
    HasDerivAt q (0, μ) 0 ∧ q 0 = (x, t) ∧
    (fun φ => a k (u * Circle.exp φ)) =ᶠ[𝓝 0] G ∘ q

variable {G : ℝ × ℝ → S} {a : Fin d → Circle → S} {k : Fin d} {x η r : ℝ}

/-- An upright strand is a strand. -/
theorem IsUprightStrand.isStrand [TopologicalSpace S] (h : IsUprightStrand G a k x η r) :
    IsStrand G a k x η r 0 fun _ => x where
  width_pos := h.width_pos
  height_pos := h.height_pos
  zero := rfl
  near t _ := by simpa using h.width_pos
  differentiableAt t _ := differentiableAt_const x
  deriv_le t _ := by simp
  deriv_continuousOn := by simpa using continuousOn_const
  mem := h.mem
  only := h.only
  velocity t ht u hu := by simpa using h.velocity t ht u hu

/-- **An upright strand stays upright in a sheared band.** -/
theorem IsUprightStrand.shear (h : IsUprightStrand G a k x η r) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) {c r' : ℝ} (hc : 0 < c) (hr' : 0 < r')
    (hsmall : ∀ s, |s - x| < η → |f s| + c * r' ≤ r) :
    IsUprightStrand (fun p => G (p.1, f p.1 + c * p.2)) a k x η r' where
  width_pos := h.width_pos
  height_pos := hr'
  mem t ht := h.mem _ (by
    have h1 := hsmall x (by simpa using h.width_pos)
    have h2 : |f x + c * t| < r := (abs_add_le _ _).trans_lt (by
      rw [abs_mul, abs_of_pos hc]
      linarith [mul_lt_mul_of_pos_left (abs_lt.2 ht) hc])
    exact abs_lt.1 h2)
  only p hp hp' hmem := h.only (p.1, f p.1 + c * p.2) hp ((abs_add_le _ _).trans_lt (by
    rw [abs_mul, abs_of_pos hc]
    linarith [hsmall p.1 hp, mul_lt_mul_of_pos_left hp' hc])) hmem
  velocity t ht u hu := by
    have h1 := hsmall x (by simpa using h.width_pos)
    obtain ⟨q, μ, hμ, hq, hq0, hev⟩ := h.velocity (f x + c * t) (abs_lt.1 ((abs_add_le _ _).trans_lt
      (by rw [abs_mul, abs_of_pos hc]; linarith [mul_lt_mul_of_pos_left (abs_lt.2 ht) hc]))) u hu
    refine ⟨fun φ => ((q φ).1, ((q φ).2 - f (q φ).1) / c), μ / c, div_ne_zero hμ hc.ne', ?_, ?_,
      hev.trans (Eventually.of_forall fun φ => ?_)⟩
    · have h2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hq
      have h3 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hq
      have hfd : HasDerivAt f (deriv f x) (q 0).1 := by rw [hq0]; exact (hf x).hasDerivAt
      refine (h2.prodMk ((h3.sub (hfd.comp 0 h2)).div_const c)).congr_deriv (Prod.ext ?_ ?_) <;>
        simp
    · simp [hq0, hc.ne']
    · simp [mul_div_cancel₀ _ hc.ne']

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [PreconnectedSpace S] {G : ℝ × ℝ → S} {a : Fin d → Circle → S}

/-- **The triangle between two graphs at an upright strand.**  Over `[L, R]` the curves `β` and
`γ` are near `f` the graphs of `f` and `g`, which part at `θ`, `g` above after it; the triangle lies
between them there and its vertices are their crossings with the strand and their common point at
`θ`. -/
theorem exists_uprightRegion (hG : Isotopy.IsBand G) (hpos : Isotopy.IsPositiveAt G 0)
    (ha : IsCurveFamily a) {lo hi L R : ℝ} (hwidth : hi - lo ≤ 2 * π) (hlo : lo < L) (hhi : R < hi)
    (hσ : IsUprightStrand G a k x η r) (hwin : Icc (x - η) (x + η) ⊆ Icc L R) {θ : ℝ}
    (hθ : θ ∈ Icc L R) (hside : η < |x - θ|) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hfp : Periodic f (2 * π))
    (hfb : ∀ s, |f s| + 1 / 2 ≤ 1) {r' : ℝ} (hr' : r' ∈ Ioo (0 : ℝ) 1)
    (hfr : ∀ s, |s - x| < η → |f s| + r' / 2 ≤ r) (hgr : ∀ s ∈ Icc L R, |g s - f s| < r' / 2)
    (h0 : g θ = f θ) (hslope : deriv f θ < deriv g θ)
    (hsign : ∀ s ∈ Icc L R, s ≠ θ → 0 < (s - θ) * (g s - f s)) {β γ : Circle → S}
    (hβrun : ∀ s ∈ Icc L R, RunsAlong G β (s, f s) (1, deriv f s))
    (hγrun : ∀ s ∈ Icc L R, RunsAlong G γ (s, g s) (1, deriv g s))
    (hβonly : ∀ p : ℝ × ℝ, p.1 ∈ Icc L R → |p.2 - f p.1| < r' / 2 → G p ∈ range β → p.2 = f p.1)
    (hγonly : ∀ p : ℝ × ℝ, p.1 ∈ Icc L R → |p.2 - f p.1| < r' / 2 → G p ∈ range γ →
      p.2 = g p.1) :
    ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
      IsTranslateRegion (circleSet a) (a k) β γ K E Φ Ψ φ ∧
      K ⊆ G '' {p | p.1 ∈ Icc L R ∧ |p.2 - f p.1| ≤ |g p.1 - f p.1|} ∧
      Ψ (-Complex.I) = G (x, f x) ∧ Ψ Complex.I = G (x, g x) ∧ Ψ (-1) = G (θ, f θ) := by
  set G' : ℝ × ℝ → S := fun p => G (p.1, f p.1 + 1 / 2 * p.2) with hG'
  have hk : (0 : ℝ) < 1 / 2 := by norm_num
  have hB : Isotopy.IsBand G' := hG.shear hf hfp hk hfb
  have hpos' : Isotopy.IsPositiveAt G' 0 := hG.isPositiveAt_shear hpos hf hk hfb
  have hf1 : ∀ s, |f s| < 1 := fun s => by linarith [hfb s]
  set h : ℝ → ℝ := fun s => 2 * (g s - f s) with hh
  have hdh : ∀ s, HasDerivAt h (2 * (deriv g s - deriv f s)) s := fun s =>
    (((hg.differentiable (by simp)) s).hasDerivAt.sub
      ((hf.differentiable (by simp)) s).hasDerivAt).const_mul 2
  have hstrip : ∀ p ∈ Ioo lo hi ×ˢ Ioo (-1 : ℝ) 1, |p.2| < 1 := fun p hp => abs_lt.2 hp.2
  have hσ' : IsUprightStrand G' a k x η r' :=
    hσ.shear (hf.differentiable (by simp)) hk hr'.1 fun s hs => by linarith [hfr s hs]
  have hsmall : ∀ s ∈ Icc L R, |h s| < r' := fun s hs => by
    rw [hh, abs_mul, abs_two]
    linarith [hgr s hs]
  have hrun : ∀ {c : Circle → S} {s w v : ℝ}, RunsAlong G c (s, w) (1, v) →
      RunsAlong G' c (s, 2 * (w - f s)) (1, 2 * (v - deriv f s)) := fun {c s w v} hc => by
    obtain ⟨u, hu, q, μ, hμ, hq, hq0, hev⟩ := hc
    refine ⟨u, by simp [hG', hu], fun φ => ((q φ).1, 2 * ((q φ).2 - f (q φ).1)), μ, hμ, ?_,
      by simp [hq0], hev.trans (Eventually.of_forall fun φ => by simp [hG'])⟩
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hq
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hq
    have hfs : HasDerivAt f (deriv f s) (q 0).1 := by
      rw [hq0]
      exact (hf.differentiable (by simp) s).hasDerivAt
    refine (h1.prodMk ((h2.sub (hfs.comp 0 h1)).const_mul 2)).congr_deriv (Prod.ext ?_ ?_) <;>
      simp
    ring
  have hx : x ∈ Icc L R := hwin ⟨by linarith [hσ.width_pos], by linarith [hσ.width_pos]⟩
  have hxg : G (x, g x) ∈ range (a k) := by
    refine hσ.mem _ (abs_lt.1 ?_)
    have h1 := hfr x (by simpa using hσ.width_pos)
    have h2 := abs_add_le (f x) (g x - f x)
    rw [add_sub_cancel] at h2
    linarith [hgr x hx]
  have hclose : ∀ {s t : ℝ}, t ∈ Ioo (-r') r' → |f s + 1 / 2 * t - f s| < r' / 2 := fun ht => by
    rw [add_sub_cancel_left, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hpt : ∀ s, G' (s, 2 * (g s - f s)) = G (s, g s) := fun s => by
    simp only [hG']
    congr 2
    ring
  obtain ⟨K, E, Φ, Ψ, φ, hreg, hK, hm, hI, h1⟩ := exists_windowRegion (G := G') (ρ := 1)
    (fun p hp => hB.isLocalDiffeomorphAt p (hstrip p hp))
    (hB.injOn hstrip fun p hp q hq => by
      rw [abs_lt]
      constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2])
    (fun p hp => hB.bandArea_pos hpos' (hstrip p hp)) hlo hhi ha hσ'.isStrand hr'.2 hwin hθ hside
    (h := h) (by exact (contDiff_const.mul (hg.sub hf)).of_le (by simp))
    (by simp [hh, h0]) (by rw [(hdh θ).deriv]; linarith)
    (fun s hs hne => by
      rw [hh, mul_left_comm]
      exact mul_pos two_pos (hsign s hs hne))
    hsmall (fun s _ => by simp)
    (β := β) (γ := γ)
    (fun s hs => by simpa using hrun (hβrun s hs))
    (fun s hs => by
      rw [(hdh s).deriv]
      exact hrun (hγrun s hs))
    (fun p hp hpβ => by
      have := hβonly (p.1, f p.1 + 1 / 2 * p.2) hp.1 (hclose hp.2) hpβ
      simp only at this
      linarith)
    (fun p hp hpγ => by
      have := hγonly (p.1, f p.1 + 1 / 2 * p.2) hp.1 (hclose hp.2) hpγ
      simp only [hh] at this ⊢
      linarith)
    (p₁ := (x, h x)) (by simpa using hσ.width_pos) (hsmall x hx)
    (by rw [hh, hpt]; exact hxg)
    (by
      rw [hh, hpt]
      obtain ⟨u, hu, -⟩ := hγrun x hx
      exact ⟨u, hu⟩)
  refine ⟨K, E, Φ, Ψ, φ, hreg, hK.trans ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, ⟨hp, hp', -⟩, rfl⟩
    refine ⟨(p.1, f p.1 + 1 / 2 * p.2), ⟨hp, ?_⟩, rfl⟩
    simp only [hh, abs_mul, abs_two, add_sub_cancel_left,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hp' ⊢
    linarith
  · simpa [hG'] using hm
  · rw [hI, hh, hpt]
  · simpa [hG'] using h1

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
