/-
The triangle between the second curve, the finger and the meridian.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductBands
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductFinger

/-!
# The triangle at the finger

Over the span of a finger push let the height be a coordinate of the whole real line that falls
along the span, and measure it from the finger.  In these coordinates the finger is the axis, the
second curve is the upright line at zero and the meridian a graph that rises through the axis at
the first crossing with the finger.  So they bound an embedded triangle, from the foot of the
finger along the second curve to the meridian of the next window and back along the meridian.

## Main definitions

* `KnotFloer.SurgeryFormula.fingerChart`, `fingerScale`: the coordinate of the span and its inverse.
* `KnotFloer.SurgeryFormula.fingerWindow`, `fingerGraph`: the coordinates about the finger and the
  meridian there.

## Main results

* `KnotFloer.SurgeryFormula.exists_path_of_only`: a curve on a level set.
* `KnotFloer.SurgeryFormula.IsFingerPush.im_pushed_core_ne_zero`: the finger crosses the meridian.
* `KnotFloer.SurgeryFormula.IsFingerPush.fingerWindow_spec`, `fingerWindow_iff`: the coordinates.
* `KnotFloer.SurgeryFormula.IsFingerPush.exists_fingerRegion`: the triangle.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.HS HeegaardFloer
open FloerAnalysis.Isotopy (IsBand IsPositiveAt bandDeriv)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **A curve on a level set**: where an embedded curve lies on a level set in coordinates, it is
there a path of nonzero velocity tangent to it. -/
theorem exists_path_of_only {G : ℝ × ℝ → S} {p : ℝ × ℝ}
    (hG : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G p) {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hp : G p ∈ range c)
    {Φ : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} (hΦ : HasFDerivAt Φ L p)
    (honly : ∀ᶠ x in 𝓝 p, G x ∈ range c → Φ x = 0) :
    ∃ u : Circle, c u = G p ∧ ∃ (r : ℝ → ℝ × ℝ) (w : ℝ × ℝ), w ≠ 0 ∧ L w = 0 ∧
      HasDerivAt r w 0 ∧ r 0 = p ∧ (fun φ => c (u * Circle.exp φ)) =ᶠ[𝓝 0] G ∘ r := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨u, hu⟩ := hp
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  set γ : ℝ → S := fun φ => c (Circle.exp s * Circle.exp φ)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ := by
    have e : γ = (fun θ : ℝ => c (Circle.exp θ)) ∘ fun φ => s + φ :=
      funext fun φ => congrArg c (Circle.exp_add s φ).symm
    rw [e]
    exact ((hc.contMDiff.comp contMDiff_circleExp).of_le (by simp)).comp
      ((contDiff_const.add contDiff_id).contMDiff)
  have hγ0 : γ 0 = G p := by simp [γ, hu]
  set r : ℝ → ℝ × ℝ := fun φ => hG.localInverse (γ φ)
  have hr0 : r 0 = p := by
    simp only [r, hγ0]
    exact hG.localInverse_eqOn_left hG.localInverse_mem_target
  have hinv : ∀ᶠ φ in 𝓝 (0 : ℝ), γ φ ∈ hG.localInverse.source :=
    hγ.continuous.continuousAt.eventually_mem (hG.localInverse_open_source.mem_nhds
      (by rw [hγ0]; exact hG.localInverse_mem_source))
  have hGr : γ =ᶠ[𝓝 0] G ∘ r := hinv.mono fun φ hφ => (hG.localInverse_right_inv hφ).symm
  have hrd : DifferentiableAt ℝ r 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) 1 hG.localInverse (γ 0) := by
      refine ((hG.contmdiffOn_localInverse.contMDiffAt
        (hG.localInverse_open_source.mem_nhds ?_)).of_le (by simp))
      rw [hγ0]
      exact hG.localInverse_mem_source
    exact (h1.comp (0 : ℝ) (hγ 0)).contDiffAt.differentiableAt one_ne_zero
  set w := deriv r 0
  have hr : HasDerivAt r w 0 := hrd.hasDerivAt
  have hne : w ≠ 0 := by
    intro h0
    refine (Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => c) (fun _ => hc)
      fun i j hij => absurd (Subsingleton.elim i j) hij).velocity_ne_zero 0 (Circle.exp s) ?_
    have hd : DifferentiableAt ℝ (fun x => chartAt ℂ (c (Circle.exp s)) (G x)) (r 0) := by
      rw [hr0]
      refine (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ))
        (n := 1) (IsManifold.chart_mem_maximalAtlas (c (Circle.exp s)))
        (x := G p) (hu ▸ mem_chart_source ℂ _)).comp p
        (hG.contMDiffAt.of_le (by simp)))).differentiableAt one_ne_zero
    have h1 : HasDerivAt (fun φ => chartAt ℂ (c (Circle.exp s)) (G (r φ))) 0 0 := by
      have h2 := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hr
      rw [h0, map_zero] at h2
      exact h2
    exact (h1.congr_of_eventuallyEq (hGr.mono fun φ hφ =>
      congrArg (chartAt ℂ (c (Circle.exp s))) hφ)).deriv
  refine ⟨Circle.exp s, hu, r, w, hne, ?_, hr, hr0, hGr⟩
  have h1 : HasDerivAt (fun φ => Φ (r φ)) (L w) 0 :=
    (hr0.symm ▸ hΦ : HasFDerivAt Φ L (r 0)).comp_hasDerivAt (0 : ℝ) hr
  have h2 : (fun φ => Φ (r φ)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    have ht : Tendsto r (𝓝 0) (𝓝 p) := hr0 ▸ hr.continuousAt
    filter_upwards [ht.eventually honly, hGr] with φ h3 h4
    exact h3 ⟨_, h4⟩
  exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h2)

/-- A curve that lies on a graph in coordinates runs along it. -/
theorem runsAlong_of_only {G : ℝ × ℝ → S} {p : ℝ × ℝ}
    (hG : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G p) {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hp : G p ∈ range c) {h : ℝ → ℝ} {m : ℝ}
    (hh : HasDerivAt h m p.1) (honly : ∀ᶠ x in 𝓝 p, G x ∈ range c → x.2 = h x.1) :
    RunsAlong G c p (1, m) := by
  obtain ⟨u, hu, r, w, hw, hLw, hr, hr0, hev⟩ := exists_path_of_only hG hc hp
    (Φ := fun x => x.2 - h x.1) (hasFDerivAt_snd.sub (hh.comp_hasFDerivAt p hasFDerivAt_fst))
    (honly.mono fun x hx hxc => sub_eq_zero.2 (hx hxc))
  simp [sub_eq_zero] at hLw
  refine ⟨u, hu, r, w.1, fun h0 => hw (Prod.ext h0 (by simp [hLw, h0])), ?_, hr0, hev⟩
  rwa [show w.1 • ((1 : ℝ), m) = w from Prod.ext (by simp) (by simp [hLw, mul_comm])]

/-- The velocity of a curve on a level set of a band. -/
theorem exists_velocity_of_only {G : ℝ × ℝ → S} (hG : IsBand G) {p : ℝ × ℝ} (hp1 : |p.2| < 1)
    {c : Circle → S} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {u : Circle}
    (hp : c u = G p) {Φ : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} (hΦ : HasFDerivAt Φ L p)
    (honly : ∀ᶠ x in 𝓝 p, G x ∈ range c → Φ x = 0) :
    ∃ w : ℝ × ℝ, w ≠ 0 ∧ L w = 0 ∧ velocity c u = bandDeriv G p w := by
  obtain ⟨v, hv, r, w, hw, hLw, hr, hr0, hev⟩ :=
    exists_path_of_only (hG.isLocalDiffeomorphAt p hp1) hc ⟨u, hp⟩ hΦ honly
  obtain rfl : v = u := hc.isEmbedding.injective (hv.trans hp.symm)
  obtain ⟨s, rfl⟩ := Circle.exp_surjective v
  refine ⟨w, hw, hLw, ?_⟩
  have hq : HasDerivAt (fun φ => r (φ - s)) w s := by
    exact (hr.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)).congr_deriv (one_smul ℝ w)
  have ht : Tendsto (fun φ : ℝ => φ - s) (𝓝 s) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' s 0 (sub_self s)
  have e := hG.velocity_eq ((hc.contMDiff.comp contMDiff_circleExp).of_le (by simp)) hq
    ((ht.eventually hev).mono fun φ hφ => by
      simp only [comp_apply, ← Circle.exp_add, add_sub_cancel] at hφ
      exact hφ)
  rwa [sub_self, hr0] at e

/-- The coordinate of the span: it falls from one end to the other over the real line. -/
def fingerChart (a₀ δ₀ : ℝ) (q : ℕ) (i : ℤ) (ν x : ℝ) : ℝ :=
  (windowParam a₀ δ₀ q (i + 1) (-(1 / 24)) + windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2)) / 2 -
    (windowParam a₀ δ₀ q (i + 1) (-(1 / 24)) - windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2)) / π *
      Real.arctan x

/-- Its inverse on the open span. -/
def fingerScale (a₀ δ₀ : ℝ) (q : ℕ) (i : ℤ) (ν y : ℝ) : ℝ :=
  Real.tan (π * ((windowParam a₀ δ₀ q (i + 1) (-(1 / 24)) +
      windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2)) / 2 - y) /
    (windowParam a₀ δ₀ q (i + 1) (-(1 / 24)) - windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2)))

variable {a₀ δ₀ ν : ℝ} {q : ℕ} {i : ℤ}

/-- **The coordinate and its inverse** are smooth, fall and invert each other. -/
theorem fingerChart_spec (hlt : windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2) <
    windowParam a₀ δ₀ q (i + 1) (-(1 / 24))) :
    (ContDiff ℝ ∞ (fingerChart a₀ δ₀ q i ν) ∧
      ∀ x, fingerChart a₀ δ₀ q i ν x ∈ Ioo (windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2))
        (windowParam a₀ δ₀ q (i + 1) (-(1 / 24))) ∧
        fingerScale a₀ δ₀ q i ν (fingerChart a₀ δ₀ q i ν x) = x ∧
        ∃ d < 0, HasDerivAt (fingerChart a₀ δ₀ q i ν) d x) ∧
    ∀ y ∈ Ioo (windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2))
        (windowParam a₀ δ₀ q (i + 1) (-(1 / 24))),
      fingerChart a₀ δ₀ q i ν (fingerScale a₀ δ₀ q i ν y) = y ∧
      ContDiffAt ℝ ∞ (fingerScale a₀ δ₀ q i ν) y ∧
      (∃ d < 0, HasDerivAt (fingerScale a₀ δ₀ q i ν) d y) ∧
      ∀ y' ∈ Ioo (windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2))
        (windowParam a₀ δ₀ q (i + 1) (-(1 / 24))),
          y < y' → fingerScale a₀ δ₀ q i ν y' < fingerScale a₀ δ₀ q i ν y := by
  unfold fingerChart fingerScale
  revert hlt
  generalize windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2) = lo
  generalize windowParam a₀ δ₀ q (i + 1) (-(1 / 24)) = hi
  intro hlt
  have hl : 0 < hi - lo := by linarith
  have hπ := Real.pi_pos
  have harg : ∀ y ∈ Ioo lo hi, π * ((hi + lo) / 2 - y) / (hi - lo) ∈ Ioo (-(π / 2)) (π / 2) := by
    intro y hy
    constructor
    · rw [lt_div_iff₀ hl]; nlinarith [hy.2]
    · rw [div_lt_iff₀ hl]; nlinarith [hy.1]
  refine ⟨⟨contDiff_const.sub (contDiff_const.mul Real.contDiff_arctan), fun x => ⟨?_, ?_, ?_⟩⟩,
    fun y hy => ?_⟩
  · have h1 := Real.neg_pi_div_two_lt_arctan x
    have h2 := Real.arctan_lt_pi_div_two x
    simp only [mem_Ioo]
    constructor <;> field_simp <;> nlinarith
  · rw [show π * ((hi + lo) / 2 - ((hi + lo) / 2 - (hi - lo) / π * Real.arctan x)) / (hi - lo) =
        Real.arctan x by field_simp; ring]
    exact Real.tan_arctan x
  · refine ⟨-((hi - lo) / π * (1 / (1 + x ^ 2))), neg_lt_zero.2 (by positivity), ?_⟩
    exact ((Real.hasDerivAt_arctan x).const_mul _).const_sub _
  obtain ⟨h1, h2⟩ := harg y hy
  have hcos : Real.cos (π * ((hi + lo) / 2 - y) / (hi - lo)) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩).ne'
  refine ⟨?_, ?_, ?_, fun y' hy' hlt' => ?_⟩
  · rw [Real.arctan_tan h1 h2]
    field_simp
    ring
  · exact ContDiffAt.comp (g := Real.tan) y (Real.contDiffAt_tan.2 hcos)
      (((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const _).contDiffAt)
  · refine ⟨1 / Real.cos (π * ((hi + lo) / 2 - y) / (hi - lo)) ^ 2 * (π * -1 / (hi - lo)),
      mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by linarith) hl), ?_⟩
    exact (Real.hasDerivAt_tan hcos).comp y
      ((((hasDerivAt_id y).const_sub _).const_mul π).div_const _)
  · refine Real.strictMonoOn_tan (harg y' hy') ⟨h1, h2⟩ ?_
    gcongr

/-- *The coordinates about the finger*: the height, and the place in the coordinate of the span
measured from the finger. -/
def fingerWindow (G : ℝ × ℝ → S) (a₀ δ₀ : ℝ) (q : ℕ) (i : ℤ) (ν : ℝ) (p : ℝ × ℝ) : S :=
  G (fingerChart a₀ δ₀ q i ν (p.2 + fingerScale a₀ δ₀ q i ν (fingerEdge a₀ δ₀ q i ν p.1)), p.1)

/-- The meridian in these coordinates. -/
def fingerGraph (a₀ δ₀ : ℝ) (q : ℕ) (i : ℤ) (ν s : ℝ) : ℝ :=
  fingerScale a₀ δ₀ q i ν (windowParam a₀ δ₀ q (i + 1) 0) -
    fingerScale a₀ δ₀ q i ν (fingerEdge a₀ δ₀ q i ν s)

/-- **The graph of the meridian**: smooth, bounded, positive where the finger is beyond the
meridian, negative where it falls short, and steep where the finger is. -/
theorem fingerGraph_spec (hq : 0 < q) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hν : 0 < ν)
    (hν' : ν < 1 / 8) :
    ContDiff ℝ ∞ (fingerGraph a₀ δ₀ q i ν) ∧
      (∃ r, 0 < r ∧ ∀ s, |fingerGraph a₀ δ₀ q i ν s| < r) ∧
      (∀ s, fingerEdge a₀ δ₀ q i ν s = windowParam a₀ δ₀ q (i + 1) 0 →
        fingerGraph a₀ δ₀ q i ν s = 0) ∧
      (∀ s, windowParam a₀ δ₀ q (i + 1) 0 < fingerEdge a₀ δ₀ q i ν s →
        0 < fingerGraph a₀ δ₀ q i ν s) ∧
      (∀ s, fingerEdge a₀ δ₀ q i ν s < windowParam a₀ δ₀ q (i + 1) 0 →
        fingerGraph a₀ δ₀ q i ν s < 0) ∧
      ∀ s, ∃ c : ℝ, 0 < c ∧ deriv (fingerGraph a₀ δ₀ q i ν) s =
        c * deriv (fingerEdge a₀ δ₀ q i ν) s := by
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨-, hmem, -⟩ := fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨-, hN⟩ := fingerChart_spec (a₀ := a₀) (δ₀ := δ₀) (q := q) (i := i) (ν := ν)
    (by linarith)
  unfold fingerGraph
  set lo := windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2)
  set hi := windowParam a₀ δ₀ q (i + 1) (-(1 / 24))
  set A := windowParam a₀ δ₀ q i (-(1 / 8) - ν)
  set B := windowParam a₀ δ₀ q (i + 1) 0
  set g := fingerEdge a₀ δ₀ q i ν
  set N := fingerScale a₀ δ₀ q i ν
  have hgs : ContDiff ℝ ∞ g :=
    contDiff_const.add (contDiff_const.mul (cosineHump_spec (1 / 4) (1 / 2)).1)
  have hgI : ∀ u, g u ∈ Ioo lo hi := fun u =>
    ⟨h01.trans_le (hmem u).1, (hmem u).2.trans_lt h34⟩
  have hBI : B ∈ Ioo lo hi := ⟨by linarith, by linarith⟩
  have hAI : A ∈ Ioo lo hi := ⟨h01, by linarith⟩
  have hanti : ∀ {x y}, x ∈ Ioo lo hi → y ∈ Ioo lo hi → x ≤ y → N y ≤ N x :=
    fun {x y} hx hy hxy => by
      rcases hxy.eq_or_lt with rfl | h
      exacts [le_rfl, ((hN x hx).2.2.2 y hy h).le]
  refine ⟨contDiff_const.sub (contDiff_iff_contDiffAt.2 fun u =>
      ((hN _ (hgI u)).2.1).comp u hgs.contDiffAt),
    ⟨|N B| + |N A| + |N (fingerTip a₀ δ₀ q i)| + 1, by positivity, fun s => ?_⟩,
    fun s hs => by rw [hs, sub_self],
    fun s hs => sub_pos.2 ((hN B hBI).2.2.2 _ (hgI s) hs),
    fun s hs => sub_neg.2 ((hN _ (hgI s)).2.2.2 B hBI hs), fun s => ?_⟩
  · have hT : fingerTip a₀ δ₀ q i ∈ Ioo lo hi := ⟨by linarith, h34⟩
    have h1 := hanti hAI (hgI s) (hmem s).1
    have h2 := hanti (hgI s) hT (hmem s).2
    rw [abs_lt]
    constructor <;> linarith [neg_abs_le (N B), le_abs_self (N B), le_abs_self (N A),
      neg_abs_le (N (fingerTip a₀ δ₀ q i)), abs_nonneg (N A),
      abs_nonneg (N (fingerTip a₀ δ₀ q i))]
  · obtain ⟨d, hd, hNd⟩ := (hN (g s) (hgI s)).2.2.1
    refine ⟨-d, neg_pos.2 hd, ?_⟩
    have hd' : HasDerivAt (fun x => N B - N (g x)) (-(d * deriv g s)) s :=
      (HasDerivAt.comp (h₂ := N) s hNd
        ((hgs.differentiable (by simp)) s).hasDerivAt).const_sub _
    rw [hd'.deriv, neg_mul]

variable {t : ℕ} {F : WindingFrame S (t + 1)} {κ : ℝ} {δ : Circle → S} {Z : Set S}
  {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}

namespace IsFingerPush

variable (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hq : 0 < q) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1)
  (hν : 0 < ν) (hν' : ν < 1 / 8)

include P hq hδ hδ1 hν hν'

/-- **The finger crosses the meridian transversally.** -/
theorem im_pushed_core_ne_zero (hneg : ∀ s, lowHeight κ ν F.s₀ s ≠ 0)
    (hb : ∀ s, |lowHeight κ ν F.s₀ s| < 1) (v w : Circle)
    (he : (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) v = F.core F.μ w) :
    ((starRingEnd ℂ) (velocity (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) v) *
      velocity (F.core F.μ) w).im ≠ 0 := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨u, hu, hgu, hx⟩ := P.mem_core_pushed hq hδ hδ1 hν hν' hneg hb ⟨w, rfl⟩ ⟨v, he⟩
  obtain ⟨-, -, -, u₁, -, -, hd, hd', -, -, honce⟩ :=
    fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  have hgd : deriv (fingerEdge a₀ δ₀ q i ν) u ≠ 0 := by
    rcases honce u hu hgu with rfl | rfl
    exacts [hd.ne', hd'.ne]
  set B := windowParam a₀ δ₀ q (i + 1) 0
  have hev : ∀ᶠ x in 𝓝 (B, u), x.1 ∈ fingerSpan a₀ δ₀ q i ν ∧ |x.2| < 1 := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Icc_mem_nhds
        (show windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2) < B by linarith)
        (show B < windowParam a₀ δ₀ q (i + 1) (-(1 / 24)) by linarith)),
      continuous_snd.abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hu)] with x h1 h2
    exact ⟨h1, h2⟩
  have hlow : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) :=
    ((F.isBand F.μ).isSmoothEmbedding_graph (moveHeight_spec κ ν F.s₀).2.1
      (moveHeight_spec κ ν F.s₀).2.2 hb).diffeomorph_comp e
  have hcore : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F.core F.μ) :=
    (F.isBand F.μ).isSmoothEmbedding_graph (h := fun _ => (0 : ℝ)) contDiff_const (fun _ => rfl)
      fun _ => by norm_num
  have hgdiff : HasDerivAt (fingerEdge a₀ δ₀ q i ν) (deriv (fingerEdge a₀ δ₀ q i ν) u) u :=
    (((((cosineHump_spec (1 / 4) (1 / 2)).1.differentiable (by simp)) u).const_mul _).const_add
      _).hasDerivAt
  have hg2 := HasDerivAt.comp_hasFDerivAt (h₂ := fingerEdge a₀ δ₀ q i ν) (x := (B, u)) hgdiff
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  obtain ⟨a, ha, hLa, hva⟩ := exists_velocity_of_only P.isBand (p := (B, u)) hu hlow
    (he.trans hx) (Φ := fun x => x.1 - fingerEdge a₀ δ₀ q i ν x.2)
    (hasFDerivAt_fst.sub hg2)
    (hev.mono fun x hx' hm => sub_eq_zero.2
      ((P.mem_range_pushed_iff hq hδ hδ1 hν hν' hx'.1 hx'.2).1 hm))
  obtain ⟨b', hb', hLb, hvb⟩ := exists_velocity_of_only P.isBand (p := (B, u)) hu hcore hx
    (Φ := fun x => x.1 - B) (hasFDerivAt_fst.sub_const B)
    (hev.mono fun x hx' hm => sub_eq_zero.2 ((P.core_iff x hx'.1 hx'.2).1 hm))
  simp [sub_eq_zero] at hLa hLb
  rw [hva, hvb]
  refine P.isBand.im_conj_mul_ne_zero hu ?_
  rw [hLb, mul_zero, sub_zero, hLa]
  exact mul_ne_zero (mul_ne_zero hgd fun h => ha (Prod.ext (by simp [hLa, h]) h))
    fun h => hb' (Prod.ext hLb h)

/-- **The coordinates about the finger** are a positive window: local diffeomorphisms, read
once. -/
theorem fingerWindow_spec :
    (∀ p : ℝ × ℝ, |p.1| < 1 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (fingerWindow G a₀ δ₀ q i ν) p ∧
      0 < bandArea (fingerWindow G a₀ δ₀ q i ν) (fingerWindow G a₀ δ₀ q i ν p) p) ∧
    InjOn (fingerWindow G a₀ δ₀ q i ν) {p | |p.1| < 1} := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨-, hmem, -⟩ := fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨⟨hMs, hM⟩, hN⟩ := fingerChart_spec (a₀ := a₀) (δ₀ := δ₀) (q := q) (i := i) (ν := ν)
    (by linarith)
  set g := fingerEdge a₀ δ₀ q i ν
  set M := fingerChart a₀ δ₀ q i ν
  set N := fingerScale a₀ δ₀ q i ν
  have hgs : ContDiff ℝ ∞ g :=
    contDiff_const.add (contDiff_const.mul (cosineHump_spec (1 / 4) (1 / 2)).1)
  have hNg : ContDiff ℝ ∞ fun u => N (g u) := contDiff_iff_contDiffAt.2 fun u =>
    ((hN _ ⟨h01.trans_le (hmem u).1, (hmem u).2.trans_lt h34⟩).2.1).comp u hgs.contDiffAt
  set Q : ℝ × ℝ → ℝ × ℝ := fun p => (M (p.2 + N (g p.1)), p.1)
  have hQs : ContDiff ℝ ∞ Q :=
    (hMs.comp (contDiff_snd.add (hNg.comp contDiff_fst))).prodMk contDiff_fst
  have hQd : ∀ p : ℝ × ℝ, ∃ a k : ℝ, a < 0 ∧ HasFDerivAt Q
      ((a • (k • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) p := fun p => by
    obtain ⟨a, ha, hMd⟩ := (hM (p.2 + N (g p.1))).2.2
    refine ⟨a, deriv (fun u => N (g u)) p.1, ha, ?_⟩
    have h1 := HasDerivAt.comp_hasFDerivAt (h₂ := fun u => N (g u)) (x := p)
      ((hNg.differentiable (by simp)) p.1).hasDerivAt
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have h2 := HasDerivAt.comp_hasFDerivAt (h₂ := M) (x := p) hMd
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).add h1)
    refine (h2.congr_fderiv ?_).prodMk hasFDerivAt_fst
    rw [add_comm (ContinuousLinearMap.snd ℝ ℝ ℝ)]
  refine ⟨fun p hp => ⟨?_, ?_⟩, fun p hp p' hp' he => ?_⟩
  · refine IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S (g := G) (f := Q)
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hQs.contMDiff y) ?_)
      (P.isBand.isLocalDiffeomorphAt (Q p) hp)
    obtain ⟨a, k, ha, hd⟩ := hQd p
    rw [mfderiv_eq_fderiv, hd.fderiv]
    refine ⟨fun x y h => ?_, fun y => ⟨(y.2, y.1 / a - k * y.2), ?_⟩⟩
    · change (a * (k * x.1 + x.2), x.1) = (a * (k * y.1 + y.2), y.1) at h
      obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ h
      have := mul_left_cancel₀ ha.ne h1
      rw [h2] at this
      exact Prod.ext h2 (by linarith)
    · change (a * (k * y.2 + (y.1 / a - k * y.2)), y.2) = y
      refine Prod.ext ?_ rfl
      have := ha.ne
      field_simp
      ring
  · obtain ⟨a, k, ha, hd⟩ := hQd p
    have hA' := P.isBand.bandArea_pos P.isPositiveAt (p := Q p) hp
    have hG : HasFDerivAt (fun x => chartAt ℂ (G (Q p)) (G x))
        (fderiv ℝ (fun x => chartAt ℂ (G (Q p)) (G x)) (Q p)) (Q p) :=
      ((contDiffAt_chart_band P.isBand (mem_chart_source ℂ _)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hcomp : fderiv ℝ (fun x => chartAt ℂ (fingerWindow G a₀ δ₀ q i ν p)
        (fingerWindow G a₀ δ₀ q i ν x)) p = _ := (hG.comp p hd).fderiv
    rw [bandArea] at hA' ⊢
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply]
    rw [Isotopy.signedArea_map]
    refine mul_pos ?_ hA'
    simp
    linarith
  · have := P.eq_of_span hq hδ hδ1 hν hν' (p := Q p) (p' := Q p') (Ioo_subset_Icc_self (hM _).1)
      hp (Ioo_subset_Icc_self (hM _).1) hp' he
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 this
    simp only [Q] at e1 e2
    have := congrArg N e1
    rw [(hM _).2.1, (hM _).2.1, e2] at this
    exact Prod.ext e2 (by linarith)

omit [RiemannSurface S] in
/-- **The curves in the coordinates**: the finger is the axis and the meridian its graph. -/
theorem fingerWindow_iff {p : ℝ × ℝ} (hp : |p.1| < 1) :
    (fingerWindow G a₀ δ₀ q i ν p ∈
        range (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) ↔ p.2 = 0) ∧
      (fingerWindow G a₀ δ₀ q i ν p ∈ range (F.core F.μ) ↔
        p.2 = fingerGraph a₀ δ₀ q i ν p.1) := by
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨-, hmem, -⟩ := fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨⟨-, hM⟩, hN⟩ := fingerChart_spec (a₀ := a₀) (δ₀ := δ₀) (q := q) (i := i) (ν := ν)
    (by linarith)
  set lo := windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2)
  set hi := windowParam a₀ δ₀ q (i + 1) (-(1 / 24))
  set M := fingerChart a₀ δ₀ q i ν
  set N := fingerScale a₀ δ₀ q i ν
  set g := fingerEdge a₀ δ₀ q i ν
  have hgI : g p.1 ∈ Ioo lo hi := ⟨h01.trans_le (hmem _).1, (hmem _).2.trans_lt h34⟩
  have hBI : windowParam a₀ δ₀ q (i + 1) 0 ∈ Ioo lo hi := ⟨by linarith, by linarith⟩
  have hs := Ioo_subset_Icc_self (hM (p.2 + N (g p.1))).1
  have key : ∀ y ∈ Ioo lo hi, M (p.2 + N (g p.1)) = y ↔ p.2 = N y - N (g p.1) := fun y hy => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h, (hM _).2.1]
      ring
    · rw [show p.2 + N (g p.1) = N y by linarith, (hN y hy).1]
  refine ⟨?_, (P.core_iff (M (p.2 + N (g p.1)), p.1) hs hp).trans (key _ hBI)⟩
  refine (P.mem_range_pushed_iff hq hδ hδ1 hν hν' (p := (M (p.2 + N (g p.1)), p.1)) hs hp).trans
    ((key _ hgI).trans ?_)
  rw [sub_self]

/-- **The triangle at the finger**: with the second curve, the finger and the meridian, from the
foot on the second curve to the meridian of the next window and along it to the first crossing. -/
theorem exists_fingerRegion [PreconnectedSpace S]
    (hfam : CurveFamily.IsCurveFamily (fractionalFamily F δ))
    (hb : ∀ s, |lowHeight κ ν F.s₀ s| < 1) :
    ∃ (u₁ : ℝ) (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
      u₁ ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧
      fingerEdge a₀ δ₀ q i ν u₁ = windowParam a₀ δ₀ q (i + 1) 0 ∧
      IsTranslateRegion (circleSet (fractionalFamily F δ)) δ
        (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) (F.core F.μ) K E Φ Ψ φ ∧
      K ⊆ G '' (Ioc (windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2)) (windowParam a₀ δ₀ q (i + 1) 0) ×ˢ
        Ioo (-(1 / 4)) (1 / 2)) ∧
      Ψ (-Complex.I) = G (windowParam a₀ δ₀ q i (-(1 / 8) - ν), 0) ∧
      Ψ Complex.I = G (windowParam a₀ δ₀ q (i + 1) 0, 0) ∧
      Ψ (-1) = G (windowParam a₀ δ₀ q (i + 1) 0, u₁) := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨hout, hmem, -, u₁, hu₁, hgu, hgd, -, -, hgsign, -⟩ :=
    fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨⟨-, hM⟩, hN⟩ := fingerChart_spec (a₀ := a₀) (δ₀ := δ₀) (q := q) (i := i) (ν := ν)
    (by linarith)
  set lo := windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2)
  set hi := windowParam a₀ δ₀ q (i + 1) (-(1 / 24))
  set A := windowParam a₀ δ₀ q i (-(1 / 8) - ν)
  set B := windowParam a₀ δ₀ q (i + 1) 0
  set g := fingerEdge a₀ δ₀ q i ν with hg
  set M := fingerChart a₀ δ₀ q i ν
  set N := fingerScale a₀ δ₀ q i ν
  have hgs : ContDiff ℝ ∞ g :=
    contDiff_const.add (contDiff_const.mul (cosineHump_spec (1 / 4) (1 / 2)).1)
  have hgI : ∀ u, g u ∈ Ioo lo hi := fun u =>
    ⟨h01.trans_le (hmem u).1, (hmem u).2.trans_lt h34⟩
  have hBI : B ∈ Ioo lo hi := ⟨by linarith, by linarith⟩
  set Q : ℝ × ℝ → ℝ × ℝ := fun p => (M (p.2 + N (g p.1)), p.1)
  set H : ℝ × ℝ → S := fun p => G (Q p) with hH
  obtain ⟨hwin, hinj⟩ := P.fingerWindow_spec hq hδ hδ1 hν hν'
  have hHloc : ∀ p : ℝ × ℝ, |p.1| < 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ H p :=
    fun p hp => (hwin p hp).1
  -- the two graphs
  set h : ℝ → ℝ := fun s => N B - N (g s) with hhdef
  obtain ⟨hhs, ⟨r, hr, hhr⟩, -⟩ := fingerGraph_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  change ContDiff ℝ ∞ h at hhs
  change ∀ s, |h s| < r at hhr
  have hQ0 : ∀ s, Q (s, 0) = (g s, s) := fun s => by
    simp only [Q, zero_add, (hN _ (hgI s)).1]
  have hQh : ∀ s, Q (s, h s) = (B, s) := fun s => by
    simp only [Q, hhdef, sub_add_cancel, (hN B hBI).1]
  have hg0 : ∀ s : ℝ, |s| < 1 → s ∉ Ioo (1 / 4 : ℝ) (3 / 4) → g s = A := hout
  have hgA : g 0 = A := hg0 0 (by norm_num) fun h => by linarith [h.1]
  -- the strand
  have hσ : IsUprightStrand H (fractionalFamily F δ) F.μ 0 (1 / 16) r := by
    refine ⟨by norm_num, hr, fun t _ => ?_, fun p hp _ hm => ?_, fun t _ v hv => ?_⟩
    · refine ⟨Circle.exp (M (t + N (g 0))), ?_⟩
      rw [fractionalFamily_self, P.apply_zero]
    · have hp1 : |p.1| < 1 := lt_trans (by simpa using hp) (by norm_num)
      obtain ⟨j, v, hv⟩ := mem_iUnion.1 hm
      rcases eq_or_ne j F.μ with rfl | hj
      · obtain ⟨y, rfl⟩ := Circle.exp_surjective v
        rw [fractionalFamily_self, P.apply_zero] at hv
        exact ((P.isBand.injective (y, 0) (Q p) (by simp) hp1 hv).1).symm
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective v
        rw [fractionalFamily_exp δ hj] at hv
        exact absurd (band_mem_halfBands hj (p := (s, translateHeight s))
          ((translateHeight_spec.2.2 s).trans (by norm_num))) (hv ▸ P.tunnels (Q p) hp1)
    · rw [fractionalFamily_self] at hv ⊢
      set y := M (t + N (g 0)) with hy
      have hyI : y ∈ Ioo lo hi := (hM _).1
      obtain rfl : v = Circle.exp y := hfam.injective F.μ (by
        rw [fractionalFamily_self, hv, P.apply_zero])
      obtain ⟨d, hd, hNd⟩ := (hN y hyI).2.2.1
      refine ⟨fun φ => (0, N (y + φ) - N A), d, hd.ne, ?_, ?_, ?_⟩
      · exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
          ((HasDerivAt.comp_const_add y (0 : ℝ) (by simpa using hNd)).sub_const _)
      · simp only [add_zero]
        rw [hy, (hM _).2.1, hgA]
        ring_nf
      · have hev : ∀ᶠ φ in 𝓝 (0 : ℝ), y + φ ∈ Ioo lo hi :=
          (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
            (isOpen_Ioo.mem_nhds (by simpa using hyI))
        filter_upwards [hev] with φ hφ
        rw [← Circle.exp_add, P.apply_zero]
        simp only [comp_apply, hH, Q, hgA, sub_add_cancel, (hN _ hφ).1]
  -- the two curves run along their graphs
  have hlow : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) :=
    ((F.isBand F.μ).isSmoothEmbedding_graph (moveHeight_spec κ ν F.s₀).2.1
      (moveHeight_spec κ ν F.s₀).2.2 hb).diffeomorph_comp e
  have hcore : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F.core F.μ) :=
    (F.isBand F.μ).isSmoothEmbedding_graph (h := fun _ => (0 : ℝ)) contDiff_const (fun _ => rfl)
      fun _ => by norm_num
  have hβonly : ∀ p : ℝ × ℝ, |p.1| < 1 → H p ∈
      range (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) → p.2 = 0 := fun p hp =>
    (P.fingerWindow_iff hq hδ hδ1 hν hν' hp).1.1
  have hγonly : ∀ p : ℝ × ℝ, |p.1| < 1 → H p ∈ range (F.core F.μ) → p.2 = h p.1 := fun p hp =>
    (P.fingerWindow_iff hq hδ hδ1 hν hν' hp).2.1
  have hnear : ∀ p : ℝ × ℝ, |p.1| < 1 → ∀ᶠ x in 𝓝 p, |x.1| < 1 := fun p hp =>
    continuous_fst.abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hp)
  have hon : ∀ s : ℝ, |s| < 1 →
      H (s, 0) ∈ range (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) ∧
        H (s, h s) ∈ range (F.core F.μ) := fun s hs => by
    simp only [hH, hQ0, hQh]
    exact ⟨(P.mem_range_pushed_iff hq hδ hδ1 hν hν' (p := (g s, s))
        (Ioo_subset_Icc_self (hgI s)) hs).2 rfl,
      (P.core_iff (B, s) (Ioo_subset_Icc_self hBI) hs).2 rfl⟩
  have hsI : ∀ s ∈ Icc (-(1 / 8)) u₁, |s| < 1 := fun s hs =>
    abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2, hu₁.2]⟩
  obtain ⟨K, E, Φ, Ψ, φ, hreg, hsub, hm, hI, h1⟩ := exists_windowRegion (G := H) (lo := -(3 / 16))
    (hi := 1 / 2) (L := -(1 / 8)) (R := u₁) (ρ := r + 1)
    (fun p hp => hHloc p (show |p.1| < 1 from
      abs_lt.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩))
    (hinj.mono fun p hp => show |p.1| < 1 from
      abs_lt.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
    (fun p hp => (hwin p (abs_lt.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)).2)
    (by norm_num) hu₁.2 hfam hσ.isStrand (lt_add_one r)
    (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2, hu₁.1]⟩) (θ := u₁)
    ⟨by linarith [hu₁.1], le_rfl⟩
    (by rw [zero_sub, abs_neg, abs_of_pos (by linarith [hu₁.1])]; linarith [hu₁.1])
    (h := h) (hhs.of_le (by simp)) (by simp only [hhdef]; rw [hgu, sub_self])
    (by
      obtain ⟨d, hd, hNd⟩ := (hN (g u₁) (hgI u₁)).2.2.1
      have hd' : HasDerivAt h (-(d * deriv g u₁)) u₁ :=
        (HasDerivAt.comp (h₂ := N) u₁ hNd
          ((hgs.differentiable (by simp)) u₁).hasDerivAt).const_sub _
      rw [hd'.deriv]
      exact neg_pos.2 (mul_neg_of_neg_of_pos hd hgd))
    (fun s hs hne => by
      have hgB := hgsign s ⟨by linarith [hs.1], by linarith [hs.2, hu₁.2]⟩ hne
      have hlt : s < u₁ := hs.2.lt_of_ne hne
      refine mul_pos_of_neg_of_neg (by linarith) (sub_neg.2 ((hN (g s) (hgI s)).2.2.2 B hBI ?_))
      by_contra hle
      exact hgB.not_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
    (fun s _ => hhr s) (fun s _ => by simp)
    (β := ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) (γ := F.core F.μ)
    (fun s hs => runsAlong_of_only (hHloc (s, 0) (hsI s hs)) hlow (hon s (hsI s hs)).1
      (h := fun _ => (0 : ℝ)) (hasDerivAt_const _ _)
      ((hnear (s, 0) (hsI s hs)).mono fun x hx hm => hβonly x hx hm))
    (fun s hs => runsAlong_of_only (hHloc (s, h s) (hsI s hs)) hcore (hon s (hsI s hs)).2
      ((hhs.differentiable (by simp)) s).hasDerivAt
      ((hnear (s, h s) (hsI s hs)).mono fun x hx hm => hγonly x hx hm))
    (fun p hp hm => hβonly p (hsI _ hp.1) hm) (fun p hp hm => hγonly p (hsI _ hp.1) hm)
    (p₁ := (0, h 0)) (by norm_num) (hhr 0)
    (by
      refine ⟨Circle.exp B, ?_⟩
      rw [fractionalFamily_self, P.apply_zero]
      simp only [hH, hQh])
    (hon 0 (by norm_num)).2
  rw [fractionalFamily_self] at hreg
  refine ⟨u₁, K, E, Φ, Ψ, φ, hu₁, hgu, hreg, ?_, ?_, ?_, ?_⟩
  · rintro _ hx
    obtain ⟨p, ⟨hp, hp', -⟩, rfl⟩ := hsub hx
    refine ⟨Q p, ⟨⟨(hM _).1.1, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩
    · by_contra hlt
      have hlt' := not_le.1 hlt
      have := (hN B hBI).2.2.2 _ (hM (p.2 + N (g p.1))).1 hlt'
      rw [(hM _).2.1] at this
      have hh0 : h p.1 ≤ 0 := by
        rcases eq_or_ne p.1 u₁ with e' | hne
        · simp only [hhdef]; rw [e', hgu, sub_self]
        · have hgB := hgsign p.1 ⟨by linarith [hp.1], by linarith [hp.2, hu₁.2]⟩ hne
          have hlt'' : p.1 < u₁ := hp.2.lt_of_ne hne
          by_contra hpos
          have hle : B ≤ g p.1 := by
            by_contra hl
            simp only [hhdef] at hpos
            linarith [(hN _ (hgI p.1)).2.2.2 B hBI (not_le.1 hl)]
          exact hgB.not_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      rw [abs_of_nonpos hh0] at hp'
      simp only [hhdef] at hp'
      linarith [neg_abs_le p.2]
    · exact (show -(1 / 4 : ℝ) < p.1 by linarith [hp.1])
    · exact (show p.1 < 1 / 2 by linarith [hp.2, hu₁.2])
  · rw [hm]
    simp only [hH, hQ0, hgA]
  · rw [hI]
    simp only [hH, hQh]
  · rw [h1]
    simp only [hH, hQ0]
    rw [hgu]

end IsFingerPush

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
