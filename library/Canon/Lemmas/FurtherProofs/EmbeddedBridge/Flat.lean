/-
A flat bifold connection and a chart that surrounds a point of the singular set.
-/
import Canon.Lemmas.GaugeAnalysis.SharpBridge.Meridian

/-!
# No flat connection near a sphere that crosses the singular set once

A flat connection has a parallel frame over any coordinates of space.  If these contain all regular
points near a point of the singular set, then the frame goes around a small meridian, against the
definition of a bifold bundle.

## Main results

* `FurtherProofs.EmbeddedBridge.false_of_chart`: there is no such connection.
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.SphereModel
open GaugeAnalysis.WebAtlas GaugeAnalysis.SharpBridge FarTopology.Excision

noncomputable section

namespace FurtherProofs.EmbeddedBridge

attribute [local instance] fact_four

/-- The inverse of injective coordinates of space is smooth on their range. -/
theorem contDiffAt_invFun {g : E3 → E3} (hg : ∀ z, IsDiffeoAt g z) (hinj : Function.Injective g)
    (z : E3) : ContDiffAt ℝ ∞ (Function.invFun g) (g z) := by
  obtain ⟨e, he, hz, -, hs⟩ := (hg z).exists_chart
  have hmem : g z ∈ e.target := he z ▸ e.map_source hz
  refine (hs _ hmem).smooth.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds hmem] with y hy
  calc Function.invFun g y = Function.invFun g (g (e.symm y)) := by rw [← he, e.right_inv hy]
    _ = e.symm y := Function.leftInverse_invFun hinj _

/-- A box inside the range of coordinates of space. -/
def InnerBox (g : E3 → E3) : Type :=
  {b : (Fin 3 → ℝ) × (Fin 3 → ℝ) // (∀ k, b.1 k < b.2 k) ∧ box b.1 b.2 ⊆ range g}

/-- Every point of the range lies in such a box. -/
theorem exists_innerBox {g : E3 → E3} (hg : ∀ z, IsDiffeoAt g z) (z : E3) :
    ∃ b : InnerBox g, g z ∈ box b.1.1 b.1.2 := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ((hg z).image_mem_nhds univ_mem)
  refine ⟨⟨(fun k => g z k - ε / 2, fun k => g z k + ε / 2), fun k => by simp; linarith,
    fun p hp => ?_⟩, fun k => by constructor <;> simp <;> linarith⟩
  rw [← image_univ]
  refine hb (mem_ball_iff_norm.2 ((sq_lt_sq₀ (norm_nonneg _) hε.le).1 ?_))
  have h : ∀ k, (p k - g z k) ^ 2 < (ε / 2) ^ 2 := fun k => by
    obtain ⟨h1, h2⟩ := hp k
    exact sq_lt_sq' (by linarith) (by linarith)
  rw [norm_sq_space]
  simp only [PiLp.sub_apply]
  nlinarith [h 0, h 1, h 2]

variable {S : Set ThreeSphere} {A : BifoldAtlas 3 (𝓡 3) ThreeSphere S}

/-- **No flat connection.**  Let a chart of a bifold atlas of the sphere be given by coordinates of
space that contain all regular points near a point of the singular set, and let the boxes inside
its range be charts too.  Then no bifold connection is flat. -/
theorem false_of_chart {g : E3 → E3} (hg : ∀ z, IsDiffeoAt g z) (hinj : Function.Injective g)
    {e : Option (InnerBox g) → A.Index} (hax : ∀ o, A.axes (e o) = ∅)
    (hdom : ∀ o, A.domain (e o) = univ) (hchart : ∀ z, A.chart (e none) z = toSphere (g z))
    (hbox : ∀ (b : InnerBox g) z, A.chart (e (some b)) z = toSphere (boxMap b.1.1 b.1.2 z))
    {N : Set E3} (hN : IsOpen N) {p₀ : E3} (hp₀ : p₀ ∈ N) (hS : toSphere p₀ ∈ S)
    (hcover : ∀ p ∈ N, toSphere p ∉ S → p ∈ range g) {P : BifoldBundle A} {B : FrameOneForm A}
    (hB : P.IsConnection B) (hflat : ∀ i x μ ν, curvature B (e i) x μ ν = 0) : False := by
  choose u τ _ hdiff hlift hpar using fun o => ParallelFrame.exists_frame hB (hdom o) (hflat o)
  have hτ : ∀ o x, τ o x ∈ unitary End3 := fun o x => Unitary.mem_iff.2
    ⟨ParallelFrame.star_mul_self_of_lifts (hlift o x),
      (ParallelFrame.lifts_star (hlift o x)).2⟩
  have h : IsBoxCharts (fun b : InnerBox g => e (some b)) (fun b => b.1.1) fun b => b.1.2 :=
    ⟨fun b => b.2.1, fun b => hax _, fun b => hdom _, hbox⟩
  have hreg : ∀ o x, A.IsRegularPoint (e o) x := fun o x =>
    ⟨hdom o ▸ mem_univ x, hax o ▸ isFree_empty x⟩
  let ψ : InnerBox g → E3 → E3 := fun b x => Function.invFun g (boxMap b.1.1 b.1.2 x)
  have hψ : ∀ b x, g (ψ b x) = boxMap b.1.1 b.1.2 x := fun b x =>
    Function.invFun_eq (b.2.2 (boxMap_mem b.2.1 x))
  have hlft : ∀ b, A.IsLift (e (some b)) (e none) univ (ψ b) := fun b =>
    ⟨isOpen_univ, (hdom _).ge, fun _ _ => hdom none ▸ mem_univ _, fun x _ => by
      have h1 := contDiffAt_invFun hg hinj (ψ b x)
      rw [hψ] at h1
      exact (h1.comp x (contDiff_boxMap _ _).contDiffAt).contDiffWithinAt,
      fun x _ => by rw [hchart, hψ, hbox]⟩
  let T : InnerBox g → E3 → End3 := fun b x => P.transition (e (some b)) (e none) x (ψ b x)
  have hT : ∀ b x, T b x ∈ unitary End3 := fun b x => mem_unitary_of_isRotation
    (P.isRotation _ _ _ _ (hreg _ _) (hreg _ _) ((hlft b).2.2.2.2 x trivial).symm)
  let C : InnerBox g → End3 := fun b => star (τ none (ψ b 0)) * T b 0 * τ (some b) 0
  have hC : ∀ b x, star (τ none (ψ b x)) * T b x * τ (some b) x = C b := fun b x =>
    ParallelFrame.change_eq hB (fun x => (hreg _ x).2) (hdiff _) (hdiff _) (hpar _) (hpar _)
      (hlft b) isPreconnected_univ trivial trivial
  have hCu : ∀ b, C b ∈ unitary End3 := fun b =>
    mul_mem (mul_mem (Unitary.star_mem (hτ _ _)) (hT _ _)) (hτ _ _)
  -- the frames of the boxes, corrected by constants, are the frame of the chart
  have hσ : ∀ b x, T b x * (τ (some b) x * star (C b)) = τ none (ψ b x) := fun b x => by
    have h1 : T b x * τ (some b) x = τ none (ψ b x) * C b := by
      rw [← hC b x]
      simp only [← mul_assoc]
      rw [(Unitary.mem_iff.1 (hτ none _)).2, one_mul]
    rw [← mul_assoc, h1, mul_assoc, (Unitary.mem_iff.1 (hCu b)).2, mul_one]
  refine false_of_matched (σ := fun b x => τ (some b) x * star (C b)) h hB
    (fun b => (hdiff _).mul_const _) (fun b x => mul_mem (hτ _ _) (Unitary.star_mem (hCu b)))
    (fun b x μ => ?_) (fun b c p hp => ?_) hN hp₀ hS fun p hp hpS => ?_
  · rw [pderiv_mul_const (hdiff _), hpar]
    exact (neg_mul (B (e (some b)) x μ * τ (some b) x) (star (C b))).trans
      (congrArg Neg.neg (mul_assoc _ _ _))
  · have hb := h.chart_inv hp.1
    have hc := h.chart_inv hp.2
    set r := boxInv b.1.1 b.1.2 p
    set q := boxInv c.1.1 c.1.2 p
    have hrq : ψ b r = ψ c q := congrArg (Function.invFun g)
      ((boxMap_boxInv b.2.1 hp.1).trans (boxMap_boxInv c.2.1 hp.2).symm)
    have hlb := (hlft b).2.2.2.2 r trivial
    have hlc := (hlft c).2.2.2.2 q trivial
    have h1 : P.transition (e none) (e (some c)) (ψ b r) q * T b r =
        P.transition (e (some b)) (e (some c)) r q :=
      P.transition_comp _ _ _ _ _ _ (hreg _ _) (hreg _ _) (hreg _ _) hlb.symm
        (hlb.trans (hb.trans hc.symm))
    have h2 : P.transition (e none) (e (some c)) (ψ b r) q * T c q = 1 := by
      rw [hrq]
      exact (P.transition_comp _ _ _ _ _ _ (hreg _ _) (hreg _ _) (hreg _ _) hlc.symm hlc).trans
        (P.transition_self _ _ (hreg _ _))
    change P.transition (e (some b)) (e (some c)) r q * (τ (some b) r * star (C b)) =
      τ (some c) q * star (C c)
    rw [← h1, mul_assoc, hσ, hrq, ← hσ c q, ← mul_assoc, ← hrq, h2, one_mul]
  · obtain ⟨z, rfl⟩ := hcover p hp hpS
    exact exists_innerBox hg z

end FurtherProofs.EmbeddedBridge

end
