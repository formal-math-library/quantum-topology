/-
The surfaces on which the twisted form vanishes.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.LipschitzFlat
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.TwistedForm

/-!
# The leaves of the twisted form

Where the twist does not change along the loop, the twisted form in a tube has leaves, and its
contact volume is zero.

## Main results

* `FurtherProofs.TautFoliation.IsTwistedTube.form_apply_fderiv_graph`: the form vanishes on the
  graphs of the interpolated heights.
-/

open Set Filter
open scoped Manifold ContDiff Topology NNReal
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

/-- A point of the graph of a function of two variables. -/
def graph (s : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Space3 := !₂[p.1, p.2, s p]

/-- The derivative of a graph. -/
theorem hasFDerivAt_graph {s : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hs : DifferentiableAt ℝ s p) :
    DifferentiableAt ℝ (graph s) p ∧
      ∀ v, fderiv ℝ (graph s) p v = !₂[v.1, v.2, fderiv ℝ s p v] := by
  have h1 : ∀ i : Fin 3, DifferentiableAt ℝ (fun p => graph s p i) p := fun i => by
    fin_cases i
    · exact differentiableAt_fst
    · exact differentiableAt_snd
    · exact hs
  have h2 : DifferentiableAt ℝ (graph s) p := differentiableAt_euclidean.2 h1
  refine ⟨h2, fun v => ?_⟩
  have h3 (i : Fin 3) : fderiv ℝ (graph s) p v i = fderiv ℝ (fun p => graph s p i) p v := by
    have := ((EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp p h2.hasFDerivAt).fderiv
    exact (DFunLike.congr_fun this v).symm
  ext i
  rw [h3]
  fin_cases i
  · exact DFunLike.congr_fun (fderiv_fst (𝕜 := ℝ) (p := p)) v
  · exact DFunLike.congr_fun (fderiv_snd (𝕜 := ℝ) (p := p)) v
  · rfl

/-- The graph of a smooth function is smooth. -/
theorem contDiffAt_graph {s : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hs : ContDiffAt ℝ ∞ s p) :
    ContDiffAt ℝ ∞ (graph s) p :=
  contDiffAt_euclidean.2 fun i => by
    fin_cases i
    · exact contDiffAt_fst
    · exact contDiffAt_snd
    · exact hs

/-- The heights between two leaves. -/
def between (H : ℝ × ℝ → ℝ → ℝ) (σ κ l m : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - step σ κ p.2) * H p l + step σ κ p.2 * H p m

namespace IsTwistedTube

variable {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} {r ρ κ κ' : ℝ} {H : ℝ × ℝ → ℝ → ℝ}
  {g f k : ℝ ≃o ℝ} {σ : ℝ} {J : Set ℝ} (h : IsTwistedTube a r ρ κ κ' H g f k σ J)

include h

/-- The heights between two leaves are smooth. -/
theorem contDiffAt_between {p : ℝ × ℝ} (ht : p.1 ∈ Ioo (-r) (1 + r)) (hy : p.2 ∈ Ioo (-κ) κ)
    {l m : ℝ} (hl : l ∈ Ioo (-ρ) ρ) (hm : m ∈ Ioo (-ρ) ρ) :
    ContDiffAt ℝ ∞ (between H σ κ l m) p := by
  have hy' : p.2 ∈ Ioo (-ρ) ρ := Ioo_subset_Ioo (neg_le_neg h.le) h.le hy
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => step σ κ p.2) p :=
    (contDiff_step.comp contDiff_snd).contDiffAt
  exact ((contDiffAt_const.sub h1).mul (h.isLeafFamily.contDiffAt _ ht _ hy' l hl)).add
    (h1.mul (h.isLeafFamily.contDiffAt _ ht _ hy' m hm))

/-- The twisted form vanishes on the graphs of the heights between two leaves. -/
theorem form_apply_fderiv_graph {p : ℝ × ℝ} (ht : p.1 ∈ Ioo (-r) (1 + r)) (hy : p.2 ∈ Ioo (-κ) κ)
    {l m : ℝ} (hl : l ∈ Ioo (-ρ) ρ) (hm : m ∈ Ioo (-ρ) ρ) (hlm : turning f k r p.1 l = m)
    (v : ℝ × ℝ) : h.form (graph (between H σ κ l m) p)
      (fun _ => fderiv ℝ (graph (between H σ κ l m)) p v) = 0 := by
  have hy' : p.2 ∈ Ioo (-ρ) ρ := Ioo_subset_Ioo (neg_le_neg h.le) h.le hy
  have h1 : h.label (graph (between H σ κ l m) p) = l := by
    have : graph (between H σ κ l m) p = !₂[p.1, p.2, twistedHeight H f k σ κ r (p.1, p.2) l] := by
      rw [graph, between, twistedHeight, ← hlm]
    rw [this, h.label_apply]
  have h2 : h.first (graph (between H σ κ l m) p) = H p l := by
    rw [first, h1]
    rfl
  have h3 : h.second (graph (between H σ κ l m) p) = H p m := by
    rw [second, h1, ← hlm]
    rfl
  have hA := (h.isLeafFamily.contDiffAt _ ht _ hy' l hl).differentiableAt (by simp)
  have hB := (h.isLeafFamily.contDiffAt _ ht _ hy' m hm).differentiableAt (by simp)
  have hS : HasFDerivAt (fun p : ℝ × ℝ => step σ κ p.2)
      (deriv (step σ κ) p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    HasDerivAt.comp_hasFDerivAt (h₂ := step σ κ) p hasDerivAt_step.differentiableAt.hasDerivAt
      hasFDerivAt_snd
  have h4 : fderiv ℝ (between H σ κ l m) p v = (1 - step σ κ p.2) * fderiv ℝ (fun p => H p l) p v +
      step σ κ p.2 * fderiv ℝ (fun p => H p m) p v +
      deriv (step σ κ) p.2 * v.2 * (H p m - H p l) := by
    have h5 := (((hS.const_sub 1).mul hA.hasFDerivAt).add (hS.mul hB.hasFDerivAt)).fderiv
    refine (DFunLike.congr_fun h5 v).trans ?_
    simp
    ring
  have h6 := blend_apply_eq_zero (a := a) (η := step σ κ) (A := h.first) (B := h.second)
    (z := graph (between H σ κ l m) p) (p := v.1) (q := v.2) (dA := fderiv ℝ (fun p => H p l) p v)
    (dB := fderiv ℝ (fun p => H p m) p v) (fun s => h.isLeafFamily.apply_single _)
    (by rw [atHeight_eq, h2]; exact h.isLeafFamily.apply_eq_zero _ ht _ hy' l hl v)
    (by rw [atHeight_eq, h3]; exact h.isLeafFamily.apply_eq_zero _ ht _ hy' m hm v)
  rw [h2, h3] at h6
  rw [(hasFDerivAt_graph ((h.contDiffAt_between ht hy hl hm).differentiableAt (by simp))).2, h4]
  exact h6

/-- Where the twist does not change along the loop the contact volume is zero. -/
theorem hasNonnegVolumeAt_of_lt {z : Space3} (hz : z ∈ region r κ κ') (ht : 3 * r < z 0) :
    HasNonnegVolumeAt (M := Space3) (Manifold.Orientation.euclidean 3) h.form z := by
  have h1 := IsLipschitzAt.volumeInChart_eq_zero (M := Space3)
    (isLipschitzAt_space3_iff.2 (h.exists_lipschitzOnWith_form z)) ?_
  · intro b _
    filter_upwards [h1] with w hw
    rw [hw]
    exact le_rfl
  filter_upwards [isOpen_region.mem_nhds hz, (by fun_prop : Continuous fun z : Space3 => z 0)
    |>.continuousAt.eventually (lt_mem_nhds ht)] with w hw hwt
  set l := h.label w
  obtain ⟨hl, hm⟩ := h.label_mem_Ioo hw
  rw [turning_of_ge h.isLeafFamily.pos hwt.le] at hm
  -- the leaf through a near point
  let e : Plane → ℝ × ℝ := fun u => (w 0 + u 0, w 1 + u 1)
  let L : Plane →L[ℝ] ℝ × ℝ := (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)
  have he : ∀ u, HasFDerivAt e L u := fun u => by
    have : e = fun u => (w 0, w 1) + L u := rfl
    rw [this]
    exact L.hasFDerivAt.const_add _
  have hec : Continuous e := continuous_iff_continuousAt.2 fun u => (he u).continuousAt
  have he0 : e 0 = (w 0, w 1) := by simp [e]
  have h0 : e 0 ∈ Ioo (3 * r) (1 + r) ×ˢ Ioo (-κ) κ := he0 ▸ ⟨⟨hwt, hw.1.2⟩, hw.2.1⟩
  have hev : ∀ᶠ u in 𝓝 (0 : Plane), e u ∈ Ioo (3 * r) (1 + r) ×ˢ Ioo (-κ) κ :=
    hec.continuousAt.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds h0)
  have hr := h.isLeafFamily.pos
  have hd : ∀ u, e u ∈ Ioo (3 * r) (1 + r) ×ˢ Ioo (-κ) κ →
      ContDiffAt ℝ ∞ (graph (between H σ κ l (f l))) (e u) ∧ ∀ v : Plane,
        mfderiv 𝓘(ℝ, Plane) (𝓡 3) (graph (between H σ κ l (f l)) ∘ e) u v =
          fderiv ℝ (graph (between H σ κ l (f l))) (e u) (L v) := fun u hu => by
    have h2 := contDiffAt_graph
      (h.contDiffAt_between ⟨by linarith [hu.1.1], hu.1.2⟩ hu.2 hl hm)
    refine ⟨h2, fun v => ?_⟩
    rw [mfderiv_eq_fderiv, ((h2.differentiableAt (by simp)).hasFDerivAt.comp u (he u)).fderiv]
    rfl
  refine ⟨graph (between H σ κ l (f l)) ∘ e, ?_, ?_, ?_, ?_⟩
  · change graph _ (e 0) = w
    rw [he0]
    have h2 := h.twistedHeight_label w
    rw [twistedHeight, turning_of_ge hr hwt.le] at h2
    ext i
    fin_cases i
    exacts [rfl, rfl, h2]
  · exact (((hd 0 h0).1.comp 0 (by fun_prop : ContDiff ℝ ∞ e).contDiffAt).of_le
      ENat.LEInfty.out).contMDiffAt
  · intro v v' hv
    have h2 := (hasFDerivAt_graph ((h.contDiffAt_between (p := e 0)
      ⟨by linarith [h0.1.1], h0.1.2⟩ h0.2 hl hm).differentiableAt (by simp))).2
    have h3 : fderiv ℝ (graph (between H σ κ l (f l))) (e 0) (L v) =
        fderiv ℝ (graph (between H σ κ l (f l))) (e 0) (L v') :=
      ((hd 0 h0).2 v).symm.trans (hv.trans ((hd 0 h0).2 v'))
    rw [h2, h2] at h3
    refine PiLp.ext (x := (v : Plane)) fun i => ?_
    fin_cases i
    · exact congrArg (fun z : Space3 => z 0) h3
    · exact congrArg (fun z : Space3 => z 1) h3
  · filter_upwards [hev] with u hu v
    rw [(hd u hu).2]
    exact h.form_apply_fderiv_graph ⟨by linarith [hu.1.1], hu.1.2⟩ hu.2 hl hm
      (turning_of_ge hr hu.1.1.le) _

end IsTwistedTube

end FurtherProofs.TautFoliation
