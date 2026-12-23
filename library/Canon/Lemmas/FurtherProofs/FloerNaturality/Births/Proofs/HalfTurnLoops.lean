/-
The loop that half a turn near the second handle makes of an arch.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.NearDuals
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.StackedArcs
import Canon.Lemmas.FurtherProofs.LightFloer.DiscEmbedding.Grope.TorusLoops
import Mathlib.Topology.Subpath

/-!
# Loops of half turns

Two handles stand on one band. An arch joins the feet of the second handle through the foot of the
first one. Half a turn near the second handle exchanges its feet, so the image of the arch and the
arch itself close up to a loop at the foot of the first handle. Over the second handle the two
pieces of this loop cancel, and the loop runs once round the core of the band.

## Main results

* `FurtherProofs.FloerNaturality.Cut.IsArch.homotopic`: the loop, read in the plane of the band;
* `FurtherProofs.FloerNaturality.Cut.IsHalfTurn.exists_homotopy`: the loop on the surface with the
  second handle.
-/

noncomputable section

open Set Filter Topology Canon Canon.SimpleClosedCurve
open DiscEmbedding (homotopic_of_convex' homotopic_trans_of_convex')
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.FloerNaturality

open BasedSurface

section Paths

variable {Q : Type*} [TopologicalSpace Q] {x y : Q}

/-- A path in three pieces. -/
theorem exists_homotopic_subpaths (p : Path x y) {u v : I} {a b : Q} (ha : p u = a) (hb : p v = b) :
    ∃ (p₁ : Path x a) (p₂ : Path a b) (p₃ : Path b y), p.Homotopic (p₁.trans (p₂.trans p₃)) ∧
      (∀ t, p₁ t = p (Icc.convexComb 0 u t)) ∧ (∀ t, p₂ t = p (Icc.convexComb u v t)) ∧
        ∀ t, p₃ t = p (Icc.convexComb v 1 t) := by
  subst ha hb
  refine ⟨(p.subpath 0 u).cast p.source.symm rfl, p.subpath u v,
    (p.subpath v 1).cast rfl p.target.symm, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have h1 := (Path.Homotopic.refl (p.subpath 0 u)).hcomp
    ⟨Path.Homotopy.subpathTransSubpath p u v 1⟩
  have h2 := h1.trans ⟨Path.Homotopy.subpathTransSubpath p 0 u 1⟩
  rw [Path.subpath_zero_one] at h2
  exact (h2.pathCast p.source.symm p.target.symm).symm

/-- Two loops in three pieces cancel in part when their middle pieces are inverse to each other, and
so are the pieces between them. -/
theorem homotopic_of_pieces {l r : Q} {ζ ζ' γ : Path x x} {p₁ : Path x r} {c : Path r l}
    {p₃ : Path l x} {p₁' : Path x l} {p₃' : Path r x} (h : ζ.Homotopic (p₁.trans (c.trans p₃)))
    (h' : ζ'.Homotopic (p₁'.trans (c.symm.trans p₃'))) (h1 : p₃'.Homotopic p₁.symm)
    (h2 : (p₁'.trans p₃).Homotopic γ) : (ζ'.trans ζ).Homotopic γ := by
  rw [← Path.Homotopic.Quotient.eq] at *
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at *
  rw [h, h', h1, ← h2]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (.symm (.mk p₁)), Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc (.symm (.mk c)),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

end Paths

namespace Cut

/-- **Half a turn of an arch**, read in the plane of the band: the image of the arch, followed by
the arch, is homotopic to the core of the band. -/
theorem IsArch.homotopic {Q : Type*} [TopologicalSpace Q] [T2Space Q] {Φ : ℝ × ℝ → Q}
    (hΦ : ContinuousOn Φ (univ ×ˢ Ioc (-1) 0))
    (hper : ∀ x, ∀ s ∈ Ioc (-1 : ℝ) 0, Φ (x + 1, s) = Φ (x, s)) {a : ℝ → ℝ × ℝ} (ha : IsArch a)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (h1 : ∀ᶠ s in 𝓝 (-1), ρ s = 1 / 2) (h0 : ρ 0 = 0) {q : Q}
    {ζ ζ' γ : Path q q} (hζ₁ : ∀ t : I, (t : ℝ) < 1 / 2 → ζ t = Φ (a (2 * t)))
    (hζ₂ : ∀ t : I, 1 / 2 < (t : ℝ) → ζ t = Φ (a (2 * t - 2)))
    (hζ₁' : ∀ t : I, (t : ℝ) < 1 / 2 → ζ' t = Φ ((a (2 * t)).1 + ρ (a (2 * t)).2, (a (2 * t)).2))
    (hζ₂' : ∀ t : I, 1 / 2 < (t : ℝ) →
      ζ' t = Φ ((a (2 * t - 2)).1 + ρ (a (2 * t - 2)).2, (a (2 * t - 2)).2))
    (hγ : ∀ t : I, γ t = Φ (1 / 4 + t, 0)) : (ζ'.trans ζ).Homotopic γ := by
  -- near the second handle
  have h1' : ∀ᶠ r : ℝ in 𝓝[>] 0, ρ (r - 1) = 1 / 2 := nhdsWithin_le_nhds
    ((Continuous.tendsto' (f := fun r : ℝ => r - 1) (by fun_prop) 0 (-1) (by simp)).eventually h1)
  obtain ⟨r₁, hr₁, hr⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (((ha.left.and ha.right).and h1').and (Ioo_mem_nhdsGT one_pos))
  have hr' : r₁ < 1 := (hr ⟨hr₁, le_rfl⟩).2.2
  replace hr₁ : 0 < r₁ := hr₁
  replace hr : ∀ r ∈ Ioc 0 r₁, a (r - 1) = (0, r - 1) ∧ a (1 - r) = (1 / 2, r - 1) ∧
    ρ (r - 1) = 1 / 2 := fun r h => ⟨(hr h).1.1.1, (hr h).1.1.2, (hr h).1.2⟩
  let u : I := ⟨1 / 2 - r₁ / 2, by constructor <;> linarith⟩
  have hu : (u : ℝ) = 1 / 2 - r₁ / 2 := rfl
  have hv : ((σ u : I) : ℝ) = 1 / 2 + r₁ / 2 := by rw [unitInterval.coe_symm_eq, hu]; ring
  have hζu : ζ u = Φ (1 / 2, r₁ - 1) := by
    rw [hζ₁ u (by rw [hu]; linarith), hu, show 2 * (1 / 2 - r₁ / 2) = 1 - r₁ by ring,
      (hr r₁ ⟨hr₁, le_rfl⟩).2.1]
  have hζv : ζ (σ u) = Φ (0, r₁ - 1) := by
    rw [hζ₂ _ (by rw [hv]; linarith), hv, show 2 * (1 / 2 + r₁ / 2) - 2 = r₁ - 1 by ring,
      (hr r₁ ⟨hr₁, le_rfl⟩).1]
  -- over the handle the turned loop runs backwards
  have hne : ∀ t : I, u ≤ t → t ≤ σ u → (t : ℝ) ≠ 1 / 2 → ζ' t = ζ (σ t) := by
    intro t hut htu ht
    replace hut : 1 / 2 - r₁ / 2 ≤ (t : ℝ) := hut
    replace htu : (t : ℝ) ≤ 1 / 2 + r₁ / 2 := hv ▸ (show (t : ℝ) ≤ (σ u : I) from htu)
    have hσ : ((σ t : I) : ℝ) = 1 - t := rfl
    rcases lt_or_gt_of_ne ht with ht | ht
    · obtain ⟨h2, h3, h4⟩ := hr (1 - 2 * t) ⟨by linarith, by linarith⟩
      have e1 : a (2 * t) = (1 / 2, 1 - 2 * (t : ℝ) - 1) := by rw [← h3]; congr 1; ring
      have e2 : a (2 * (1 - t) - 2) = (0, 1 - 2 * (t : ℝ) - 1) := by rw [← h2]; congr 1; ring
      rw [hζ₁' t ht, hζ₂ (σ t) (by rw [hσ]; linarith), hσ, e1, e2]
      simp only [h4]
      rw [show (1 / 2 : ℝ) + 1 / 2 = 0 + 1 by norm_num, hper _ _ ⟨by linarith, by linarith⟩]
    · obtain ⟨h2, h3, h4⟩ := hr (2 * t - 1) ⟨by linarith, by linarith⟩
      have e1 : a (2 * (1 - t)) = (1 / 2, 2 * (t : ℝ) - 1 - 1) := by rw [← h3]; congr 1; ring
      have e2 : a (2 * t - 2) = (0, 2 * (t : ℝ) - 1 - 1) := by rw [← h2]; congr 1; ring
      rw [hζ₂' t ht, hζ₁ (σ t) (by rw [hσ]; linarith), hσ, e1, e2]
      simp only [h4, zero_add]
  have hsymm : ∀ t : I, u ≤ t → t ≤ σ u → ζ' t = ζ (σ t) := by
    intro t hut htu
    by_cases ht : (t : ℝ) = 1 / 2
    · have h2 : Tendsto (projIcc (0 : ℝ) 1 zero_le_one) (𝓝[<] (1 / 2)) (𝓝 t) :=
        (continuous_projIcc.tendsto' _ _ (by rw [← ht]; exact projIcc_val _ t)).mono_left
          nhdsWithin_le_nhds
      refine tendsto_nhds_unique ((ζ'.continuous.tendsto t).comp h2)
        (((ζ.continuous.comp unitInterval.continuous_symm).tendsto t).comp h2 |>.congr' ?_)
      filter_upwards [Ioo_mem_nhdsLT (show 1 / 2 - r₁ / 2 < 1 / 2 by linarith)] with s hs
      have h3 : projIcc (0 : ℝ) 1 zero_le_one s = ⟨s, by linarith [hs.1], by linarith [hs.2]⟩ :=
        projIcc_of_mem _ _
      refine (hne _ ?_ ?_ ?_).symm
      · rw [h3]
        exact hs.1.le
      · rw [h3]
        show s ≤ ((σ u : I) : ℝ)
        rw [hv]
        linarith [hs.2]
      · rw [h3]
        exact hs.2.ne
    · exact hne t hut htu ht
  have huv : u ≤ σ u := by
    show (u : ℝ) ≤ (σ u : I)
    rw [hu, hv]
    linarith
  obtain ⟨p₁, c, p₃, hp, hp₁, hc, hp₃⟩ := exists_homotopic_subpaths ζ hζu hζv
  obtain ⟨p₁', c', p₃', hp', hp₁', hc', hp₃'⟩ := exists_homotopic_subpaths ζ'
    ((hsymm u le_rfl huv).trans hζv)
    (((hsymm (σ u) huv le_rfl).trans (congrArg ζ (unitInterval.symm_symm u))).trans hζu)
  obtain rfl : c' = c.symm := Path.ext (funext fun t => by
    refine ((hc' t).trans (hsymm _ (Icc.le_convexComb huv t) (Icc.convexComb_le huv t))).trans
      (Eq.trans (congrArg ζ (Subtype.ext ?_)) (hc (σ t)).symm)
    simp only [unitInterval.coe_symm_eq, Icc.coe_convexComb]
    ring)
  have hS : Convex ℝ ((univ : Set ℝ) ×ˢ Ioc (-1 : ℝ) 0) := convex_univ.prod (convex_Ioc _ _)
  have hac := ha.continuous
  -- the other pieces in the plane of the band
  have hI : ∀ t : I, (1 - (t : ℝ)) * (1 - r₁) ∈ Icc 0 (1 - r₁) := fun t =>
    ⟨mul_nonneg (by linarith [t.2.2]) (by linarith), by nlinarith [t.2.1]⟩
  have hI₁ : ∀ t : I, (t : ℝ) * (1 - r₁) ∈ Icc 0 (1 - r₁) := fun t => by simpa using hI (σ t)
  have ha₁ : ∀ t : I, (a (t * (1 - r₁))).2 ∈ Ioc (-1 : ℝ) 0 := fun t =>
    (ha.mem _ ⟨by linarith [(hI₁ t).1], by linarith [(hI₁ t).2]⟩).2
  have ha₂ : ∀ t : I, (a (-((1 - t) * (1 - r₁)))).2 ∈ Ioc (-1 : ℝ) 0 := fun t =>
    (ha.mem _ ⟨by linarith [(hI t).2], by linarith [(hI t).1]⟩).2
  have hu₁ : ∀ t : I, ((Icc.convexComb 0 u t : I) : ℝ) = t * (1 - r₁) / 2 := fun t => by
    simp only [Icc.coe_convexComb, hu]
    simp
    ring
  have hu₂ : ∀ t : I, ((Icc.convexComb (σ u) 1 t : I) : ℝ) = 1 - (1 - t) * (1 - r₁) / 2 :=
    fun t => by
      simp only [Icc.coe_convexComb, hv]
      simp
      ring
  have hlt₁ : ∀ t : I, ((Icc.convexComb 0 u t : I) : ℝ) < 1 / 2 := fun t => by
    rw [hu₁]
    linarith [(hI₁ t).2]
  have hlt₂ : ∀ t : I, 1 / 2 < ((Icc.convexComb (σ u) 1 t : I) : ℝ) := fun t => by
    rw [hu₂]
    linarith [(hI t).2]
  have ea : ∀ x : ℝ, 2 * (x / 2) = x := fun x => by ring
  have eb : ∀ x : ℝ, 2 * (1 - x / 2) - 2 = -x := fun x => by ring
  simp only [hζ₁ _ (hlt₁ _), hζ₂ _ (hlt₂ _), hζ₁' _ (hlt₁ _), hζ₂' _ (hlt₂ _), hu₁, hu₂, ea, eb]
    at hp₁ hp₃ hp₁' hp₃'
  obtain ⟨e1, e2, e3⟩ := hr r₁ ⟨hr₁, le_rfl⟩
  refine homotopic_of_pieces hp hp' (homotopic_of_convex' hS hΦ
    (fun t => ((a (-((1 - t) * (1 - r₁)))).1 + ρ (a (-((1 - t) * (1 - r₁)))).2,
      (a (-((1 - t) * (1 - r₁)))).2)) (fun t => a (σ t * (1 - r₁))) (by fun_prop) (by fun_prop)
    (fun t => ⟨mem_univ _, ha₂ t⟩) (fun t => ⟨mem_univ _, ha₁ (σ t)⟩) hp₃' (fun t => hp₁ (σ t))
    ?_ ?_) (homotopic_trans_of_convex' hS hΦ
    (fun t => ((a (t * (1 - r₁))).1 + ρ (a (t * (1 - r₁))).2, (a (t * (1 - r₁))).2))
    (fun t => ((a (-((1 - t) * (1 - r₁)))).1 + 1, (a (-((1 - t) * (1 - r₁)))).2))
    (fun t => (1 / 4 + t, 0)) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun t => ⟨mem_univ _, ha₁ t⟩) (fun t => ⟨mem_univ _, ha₂ t⟩) (fun t => ⟨mem_univ _, by simp⟩)
    hp₁' (fun t => (hp₃ t).trans (hper _ _ (ha₂ t)).symm) hγ ?_ ?_ ?_)
  · simp [e1, e2, e3]
  · simp [ha.apply_zero, h0]
  · simp [e1, e2, e3]
    norm_num
  · simp [ha.apply_zero, h0]
  · simp [ha.apply_zero]

variable {F : BasedSurface} {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
  {h : Diffeo L'.base L.base} {B : ℝ × ℝ → L.base}

namespace IsStacked

variable (hS : K.IsStacked K' L' L h B)
include hS

/-- The band on the surface with the second handle is off the points at rest. -/
theorem invFun_symm_mem {q : ℝ × ℝ} (hq : q.2 ≠ -1) :
    L'.cap.invFun (h.symm (B q)) ∈ K.offFoot := by
  have h1 := L'.cap.rightInvOn (hS.symm_apply_notMem hq)
  have h2 : h (h.symm (B q)) = B q := h.toDiffeomorph.apply_symm_apply _
  obtain ⟨h3, h4⟩ := hS.range_subset ⟨q, rfl⟩
  refine ⟨fun h5 => h3 ?_, fun h5 => h4 ?_⟩
  · rw [← h2, ← h1, h5]
    exact h.map_point
  · rw [← h2, ← h1, h5]
    exact (hS.eventually_disc true).self_of_nhds

end IsStacked

/-- **The loop of half a turn.** The arc of the dual circle of the second handle and its image close
up to a loop that runs once round the core of the band, up to homotopy off the basepoint and the
first foot. -/
theorem IsHalfTurn.exists_homotopy {g : Diffeo F F} {g₁ : Diffeo K.base K.base}
    {g₂ : Diffeo K'.base K'.base} {r : Diffeo L.base L.base} {ρ : ℝ → ℝ} {a : ℝ → ℝ × ℝ}
    (hS : K.IsStacked K' L' L h B) (hg : K.IsHalfTurn K' L' L h B g g₁ g₂ r ρ) (hA : IsArch a)
    {e : L'.Dual} (he : e.curve 0 ∈ L'.curve.range)
    (hea : ∀ t ∈ Ioo (0 : ℝ) 1, e.curve t = L'.cap.invFun (h.symm (B (a (2 * t - 1)))))
    {ζ ζ' γ : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0)} (hζ : ∀ t, ζ t = e.curve (1 / 2 + t))
    (hζ' : ∀ t, ζ' t = g₁ (ζ t)) (hγ : ∀ t, γ t = L'.cap.invFun (h.symm (B (1 / 4 + t, 0)))) :
    ∃ H : (ζ'.trans ζ).Homotopy γ, ∀ z, H z ∈ K.offFoot := by
  have hβ : ∀ q : ℝ × ℝ, ∃ y : K.offFoot,
      q.2 ∈ Ioc (-1 : ℝ) 0 → (y : K.base) = L'.cap.invFun (h.symm (B q)) := fun q => by
    by_cases hq : q.2 ∈ Ioc (-1 : ℝ) 0
    · exact ⟨⟨_, hS.invFun_symm_mem hq.1.ne'⟩, fun _ => rfl⟩
    · exact ⟨⟨_, mem_offFoot⟩, fun h => (hq h).elim⟩
  choose Φ hΦ using hβ
  have hc : ContinuousOn Φ (univ ×ˢ Ioc (-1) 0) := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := fun q => L'.cap.invFun (h.symm (B q))) (fun q hq => ?_)
      fun q hq => hΦ q hq.2
    exact ((CutAndCap.contMDiffAt_invFun
      (hS.symm_apply_notMem hq.2.1.ne')).continuousAt.comp (f := fun q => h.symm (B q))
        (h.symm.toDiffeomorph.continuous.comp
          hS.isAnnularBand.contMDiff.continuous).continuousAt).continuousWithinAt
  -- the image of the arc
  have hgβ : ∀ q : ℝ × ℝ, q.2 ∈ Ioc (-1 : ℝ) 0 → g₁ (Φ q) = Φ (q.1 + ρ q.2, q.2) := fun q hq => by
    rw [hΦ q hq, hΦ (q.1 + ρ q.2, q.2) hq, ← hg.apply_band,
      hg.induces'.apply_invFun (hS.symm_apply_notMem hq.1.ne')]
    exact congrArg (fun y => L'.cap.invFun (h.symm (r y))) (h.toDiffeomorph.apply_symm_apply _)
  have hζ₁ : ∀ t : I, (t : ℝ) < 1 / 2 → ζ t = (Φ (a (2 * t)) : K.base) := fun t ht => by
    rw [hζ, hea _ ⟨by linarith [t.2.1], by linarith⟩,
      show 2 * (1 / 2 + (t : ℝ)) - 1 = 2 * t by ring]
    exact (hΦ _ (hA.mem _ ⟨by linarith [t.2.1], by linarith⟩).2).symm
  have hζ₂ : ∀ t : I, 1 / 2 < (t : ℝ) → ζ t = (Φ (a (2 * t - 2)) : K.base) := fun t ht => by
    have h1 := e.curve.periodic (t - 1 / 2)
    rw [hζ, show 1 / 2 + (t : ℝ) = t - 1 / 2 + 1 by ring, h1,
      hea _ ⟨by linarith, by linarith [t.2.2]⟩, show 2 * ((t : ℝ) - 1 / 2) - 1 = 2 * t - 2 by ring]
    exact (hΦ _ (hA.mem _ ⟨by linarith, by linarith [t.2.2]⟩).2).symm
  have hζU : ∀ t, ζ t ∈ K.offFoot := fun t => by
    rcases lt_trichotomy (t : ℝ) (1 / 2) with ht | ht | ht
    · exact hζ₁ t ht ▸ (Φ _).2
    · have h1 : ζ t ∈ L'.curve.range := by
        rw [hζ, ht, show (1 : ℝ) / 2 + 1 / 2 = 0 + 1 by norm_num, e.curve.periodic]
        exact he
      exact ⟨fun h2 => L'.notMem (h2 ▸ h1),
        fun h2 => disjoint_left.1 hS.disjoint_centres (.inl rfl) (h2 ▸ h1)⟩
    · exact hζ₂ t ht ▸ (Φ _).2
  have hζU' : ∀ t, ζ' t ∈ K.offFoot := fun t => by
    rw [hζ']
    refine ⟨fun h1 => (hζU t).1 (g₁.toDiffeomorph.injective (h1.trans g₁.map_point.symm)),
      fun h1 => (hζU t).2 (g₁.toDiffeomorph.injective (h1.trans ?_))⟩
    exact (hg.eventually_eq _ (.inl rfl)).self_of_nhds.symm
  have hγΦ : ∀ t : I, γ t = (Φ (1 / 4 + t, 0) : K.base) := fun t =>
    (hγ t).trans (hΦ (1 / 4 + t, 0) (by simp)).symm
  let lift : ∀ p : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0), (∀ t, p t ∈ K.offFoot) →
      Path (⟨K.cap.disc₂ 0, mem_offFoot⟩ : K.offFoot) ⟨K.cap.disc₂ 0, mem_offFoot⟩ := fun p hp =>
    ⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk hp⟩, Subtype.ext p.source,
      Subtype.ext p.target⟩
  have hp : ((lift ζ' hζU').trans (lift ζ hζU)).Homotopic (lift γ fun t => hγΦ t ▸ (Φ _).2) := by
    refine hA.homotopic hc (fun x s hs => Subtype.ext ?_) hg.continuous hg.eq_half
      (hg.eq_zero 0 (by norm_num)) (fun t ht => Subtype.ext (hζ₁ t ht))
      (fun t ht => Subtype.ext (hζ₂ t ht)) (fun t ht => Subtype.ext ?_)
      (fun t ht => Subtype.ext ?_) fun t => Subtype.ext (hγΦ t)
    · rw [hΦ _ hs, hΦ _ hs, hS.isAnnularBand.periodic]
    · refine ((hζ' t).trans (congrArg g₁ (hζ₁ t ht))).trans (hgβ _ ?_)
      exact (hA.mem _ ⟨by linarith [t.2.1], by linarith⟩).2
    · refine ((hζ' t).trans (congrArg g₁ (hζ₂ t ht))).trans (hgβ _ ?_)
      exact (hA.mem _ ⟨by linarith, by linarith [t.2.2]⟩).2
  obtain ⟨H⟩ := hp
  exact ⟨(H.map ⟨Subtype.val, continuous_subtype_val⟩).cast (by rw [Path.map_trans]; rfl) rfl,
    fun z => (H z).2⟩

end Cut

end FurtherProofs.FloerNaturality

end
