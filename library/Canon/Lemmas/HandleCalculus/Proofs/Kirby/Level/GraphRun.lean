/-
Tubes running over a graph in the box of a crossing.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Lift
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Solid
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Strip
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.Banded

/-!
# Tubes over a graph in the box of a crossing

Before and after a crossing one tube runs in the box over a graph, framed by the plane, and
nothing else comes into the box.  So the framed link read has there the graph in the coordinates
that the box gets in space.

## Main definitions

* `HandleCalculus.IsGraphRun`: the tubes meet the box in a graph.

## Main results

* `HandleCalculus.isGraphRun_of_crossing`, `HandleCalculus.exists_graph_piece`
* `HandleCalculus.readLink_of_piece`, `HandleCalculus.IsGraphRun.readLink_window`
-/

noncomputable section

open Set Function Real Filter
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)

namespace HandleCalculus

open Cerf Detour

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev Model := (ℝ × ℝ) × ℝ

variable {Y : ClosedOrientedManifold 3} {m : ℕ}

/-- The tubes meet the box `S` along the tube `i` only, which runs there over the graph of `f`. -/
structure IsGraphRun (T : Fin m → ℝ × ℂ → Y.carrier) (i : Fin m) (f : ℝ → ℝ)
    (S : Model → Y.carrier) : Prop where
  /-- The cores come into the box over the graph only. -/
  meet : ∀ l x, ∀ p ∈ stripCube, T l (x, 0) = S p →
    l = i ∧ ∃ (X : ℝ) (n : ℤ), |X| < 8 ∧ x = X / 16 + n * (2 * π) ∧ p = ((X, f X), 0)
  /-- Over its window the tube `i` is the graph, thickened in the plane and upwards. -/
  line : ∀ (X : ℝ) (w : ℂ), |X| < 8 → ‖w‖ ≤ 1 →
    T i (X / 16, w) = S ((X, f X + w.re / 8), w.im / 8)

/-- Before and after a crossing the crossing tube runs over the line and over the graph. -/
theorem isGraphRun_of_crossing {k : ℕ} {τ : Fin k → ℝ × ℂ → Y.carrier}
    {T T' : Fin m → ℝ × ℂ → Y.carrier} {i : Fin m} {a : Fin k} {θ₀ ε : ℝ} {c : ℂ} {s : ℂ → ℂ}
    (hτ : IsTubes τ) (hc : c ≠ 0) (hε : ε ≠ 0) (hε1 : |ε| ≤ 1) (hs : s = id ∨ s = starRingEnd ℂ)
    (hT : ∀ l t w, T l (t + 2 * π, w) = T l (t, w))
    (hT' : ∀ l t w, T' l (t + 2 * π, w) = T' l (t, w))
    (hkeep : ∀ l, l ≠ i → T' l = T l)
    (hdis : ∀ l, l ≠ i → Disjoint (stripMap (τ a) θ₀ ε c s '' stripBox) (tubeSet T l))
    (hin : ∀ x w, ‖w‖ ≤ 1 → T i (x, w) ∈ stripMap (τ a) θ₀ ε c s '' stripBox →
      ∃ (X : ℝ) (n : ℤ), |X| < 8 ∧ x = X / 16 + n * (2 * π))
    (hline : ∀ (X : ℝ) (w : ℂ), |X| < 8 → ‖w‖ ≤ 1 →
      T i (X / 16, w) = stripMap (τ a) θ₀ ε c s (⟨X, -3 + w.re / 8⟩, w.im / 8) ∧
      T' i (X / 16, w) = stripMap (τ a) θ₀ ε c s (⟨X, slideGraph X + w.re / 8⟩, w.im / 8))
    (hfar : ∀ x w, ‖w‖ ≤ 1 → (∀ n : ℤ, 4 / 16 ≤ |x - n * (2 * π)|) → T' i (x, w) = T i (x, w)) :
    IsGraphRun T i (fun _ => -3) (stripModel (τ a) θ₀ ε c s) ∧
      IsGraphRun T' i slideGraph (stripModel (τ a) θ₀ ε c s) := by
  have hL : ∀ (X : ℝ) (w : ℂ), |X| < 8 → ‖w‖ ≤ 1 →
      T i (X / 16, w) = stripModel (τ a) θ₀ ε c s ((X, -3 + w.re / 8), w.im / 8) ∧
      T' i (X / 16, w) = stripModel (τ a) θ₀ ε c s ((X, slideGraph X + w.re / 8), w.im / 8) :=
    fun X w hX hw => by simpa [stripModel, planeModel_apply] using hline X w hX hw
  have hinj := injOn_stripModel (θ₀ := θ₀) hτ hc hε hε1 hs a
  have hcube : ∀ X y : ℝ, |X| < 8 → |y| < 8 → (((X, y), 0) : Model) ∈ stripCube := fun X y h h' =>
    ⟨h, h', by simp⟩
  have hg : ∀ X, |slideGraph X| < 8 := fun X =>
    abs_lt.2 ⟨by linarith [(slideGraph_mem X).1], by linarith [(slideGraph_mem X).2]⟩
  -- the line
  have hmeet : ∀ l x, ∀ p ∈ stripCube, T l (x, 0) = stripModel (τ a) θ₀ ε c s p →
      l = i ∧ ∃ (X : ℝ) (n : ℤ), |X| < 8 ∧ x = X / 16 + n * (2 * π) ∧ p = ((X, -3), 0) := by
    intro l x p hp e
    have hmem : T l (x, 0) ∈ stripMap (τ a) θ₀ ε c s '' stripBox :=
      ⟨_, planeModel_mem_stripBox hp, e.symm⟩
    by_cases hl : l = i
    · subst hl
      obtain ⟨X, n, hX, hx⟩ := hin x 0 (by simp) hmem
      refine ⟨rfl, X, n, hX, hx, hinj hp (hcube X (-3) hX (by norm_num)) ?_⟩
      rw [← e, hx, apply_add_int (hT l), (hL X 0 hX (by simp)).1]
      simp
    · exact absurd ⟨(x, 0), ⟨mem_univ _, by simp⟩, rfl⟩ (disjoint_left.1 (hdis l hl) hmem)
  refine ⟨⟨hmeet, fun X w hX hw => (hL X w hX hw).1⟩, fun l x p hp e => ?_,
    fun X w hX hw => (hL X w hX hw).2⟩
  by_cases hl : l = i
  · subst hl
    refine ⟨rfl, ?_⟩
    by_cases hx : ∀ n : ℤ, 4 / 16 ≤ |x - n * (2 * π)|
    · rw [hfar x 0 (by simp) hx] at e
      obtain ⟨-, X, n, hX, hxX, hp'⟩ := hmeet l x p hp e
      refine ⟨X, n, hX, hxX, hp'.trans ?_⟩
      have h4 := hx n
      rw [hxX, add_sub_cancel_right, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at h4
      rw [slideGraph_of_large (by nlinarith [sq_abs X])]
    · push Not at hx
      obtain ⟨n, hn⟩ := hx
      set X := 16 * (x - n * (2 * π))
      have hX : |X| < 8 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith
      have hxX : x = X / 16 + n * (2 * π) := by simp only [X]; ring
      refine ⟨X, n, hX, hxX, hinj hp (hcube X _ hX (hg X)) ?_⟩
      rw [← e, hxX, apply_add_int (hT' l), (hL X 0 hX (by simp)).2]
      simp
  · rw [hkeep l hl] at e
    exact absurd (hmeet l x p hp e).1 hl

/-- The parameter of the window of a period shifted by periods. -/
theorem windowX_eq {X : ℝ} (hX : |X| < 8) (k : ℤ) : windowX (X / (32 * π) + k) = X := by
  have h0 : round (X / (32 * π)) = 0 := by
    have hlt : |X / (32 * π)| < 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 32 * π), div_lt_iff₀ (by positivity)]
      nlinarith [pi_gt_three]
    rw [round_eq_zero_iff]
    exact ⟨by linarith [(abs_lt.1 hlt).1], (abs_lt.1 hlt).2⟩
  rw [windowX, round_add_intCast, h0]
  field_simp
  ring_nf

/-- Near a point of its window a tube over a graph is a piece in the coordinates, and the framing is vertical. -/
theorem exists_graph_piece (Ψ : Model → Y.carrier) {K : ℝ × ℂ → Y.carrier}
    (hper : ∀ t w, K (t + 2 * π, w) = K (t, w)) {f : ℝ → ℝ} (hf : Profile f)
    (hline : ∀ (X : ℝ) (w : ℂ), |X| < 8 → ‖w‖ ≤ 1 →
      K (X / 16, w) = Ψ ((X, f X + w.re / 8), w.im / 8)) {t : ℝ} (ht : |windowX t| < 8) :
    ∃ P : ℝ × ℂ → Model, DifferentiableAt ℝ P (2 * π * t, 0) ∧
      P (2 * π * t, 0) = ((windowX t, f (windowX t)), 0) ∧
      K =ᶠ[𝓝 (2 * π * t, (0 : ℂ))] Ψ ∘ P ∧
      HasDerivAt (fun r : ℝ => P (2 * π * t, (r : ℂ))) ((0, 1 / 8), 0) 0 := by
  set n : ℤ := round t
  let P : ℝ × ℂ → Model := fun x =>
    ((16 * (x.1 - n * (2 * π)), f (16 * (x.1 - n * (2 * π))) + Complex.reCLM x.2 / 8),
      Complex.imCLM x.2 / 8)
  have hX : 16 * (2 * π * t - n * (2 * π)) = windowX t := by
    rw [windowX]
    ring
  refine ⟨P, ?_, by simp [P, hX], ?_, ?_⟩
  · have := hf.contDiff.differentiable (by simp)
    fun_prop
  · have hcont : Continuous fun x : ℝ × ℂ => |16 * (x.1 - n * (2 * π))| := by fun_prop
    filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const
      (show |16 * (2 * π * t - n * (2 * π))| < 8 by rwa [hX]),
      (continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
        (show ‖(0 : ℂ)‖ < 1 by simp)] with x hx hw
    have h1 := apply_add_int hper n (16 * (x.1 - n * (2 * π)) / 16) x.2
    rw [show 16 * (x.1 - n * (2 * π)) / 16 + n * (2 * π) = x.1 by ring, hline _ _ hx hw.le] at h1
    exact h1
  · simp only [P, Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofReal_re, Complex.ofReal_im,
      zero_div]
    exact ((hasDerivAt_const (0 : ℝ) _).prodMk (((hasDerivAt_id' (0 : ℝ)).div_const 8).const_add
      _)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3}
  {ψ : SphereThree → Y.carrier} {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier}


/-- The link read in the coordinates of a piece of a tube. -/
theorem readLink_of_piece (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    {V : Fin m → ℝ × ℂ → Y.carrier} (hV : IsReadable F ψ V) {l : Fin m} {t : ℝ}
    {S : Model → Y.carrier} {P : ℝ × ℂ → Model} (hP : DifferentiableAt ℝ P (2 * π * t, 0))
    (hS : ContMDiffAt 𝓘(ℝ, Model) (𝓡 3) ∞ S (P (2 * π * t, 0)))
    (hev : V l =ᶠ[𝓝 (2 * π * t, (0 : ℂ))] S ∘ P) {v : Model}
    (hv : HasDerivAt (fun r : ℝ => P (2 * π * t, (r : ℂ))) v 0) :
    (readLink g hV).curve l t = spaceLift F ψ (S (P (2 * π * t, 0))) ∧
      (readLink g hV).framing l t = fderiv ℝ (spaceLift F ψ ∘ S) (P (2 * π * t, 0)) v := by
  have h0 : V l (2 * π * t, 0) = S (P (2 * π * t, 0)) := hev.self_of_nhds
  have hSd : DifferentiableAt ℝ (spaceLift F ψ ∘ S) (P (2 * π * t, 0)) :=
    (contDiffAt_spaceLift_comp g hS (h0 ▸ hV.mem l _)).differentiableAt (by simp)
  refine ⟨congrArg (spaceLift F ψ) h0, ?_⟩
  have hline : HasDerivAt (fun r : ℝ => ((2 * π * t, (r : ℂ)) : ℝ × ℂ)) ((0 : ℝ), (1 : ℂ)) 0 :=
    (hasDerivAt_const (0 : ℝ) _).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp)
  show fderiv ℝ (spaceLift F ψ ∘ V l) (2 * π * t, 0) ((0 : ℝ), (1 : ℂ)) = _
  rw [(hev.fun_comp (spaceLift F ψ)).fderiv_eq,
    show (spaceLift F ψ ∘ (S ∘ P)) = (spaceLift F ψ ∘ S) ∘ P from rfl,
    fderiv_comp _ hSd hP, ContinuousLinearMap.comp_apply,
    (hP.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique hv]

variable {T : Fin m → ℝ × ℂ → Y.carrier}

/-- Over the window the link read has the graph in the coordinates of the box in space. -/
theorem IsGraphRun.readLink_window (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (h : IsReadable F ψ T) {i : Fin m} {f : ℝ → ℝ} {S : Model → Y.carrier}
    (hR : IsGraphRun T i f S) (hf : Profile f) (hS : ContMDiff 𝓘(ℝ, Model) (𝓡 3) ∞ S) {t : ℝ}
    (ht : |windowX t| < 8) :
    (readLink g h).curve i t = spaceLift F ψ (S ((windowX t, f (windowX t)), 0)) ∧
      (readLink g h).framing i t =
        fderiv ℝ (spaceLift F ψ ∘ S) ((windowX t, f (windowX t)), 0) ((0, 1 / 8), 0) := by
  obtain ⟨P, hP, hP0, hev, hv⟩ := exists_graph_piece S (h.cores.periodic i) hf hR.line ht
  rw [← hP0]
  exact readLink_of_piece g h hP (hS _) hev hv

end HandleCalculus

end
