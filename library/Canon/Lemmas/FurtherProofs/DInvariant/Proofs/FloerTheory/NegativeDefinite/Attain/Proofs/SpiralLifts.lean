import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.MiddleLift
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Members.Frame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.TurnMap

/-!
# Logarithms at a pushed twisted frame

Carried along by the push, a map with periodic logarithms along the lower circles and the bands
turns along no circle of the pushed twisted frame but the meridian, `μ` times, and the last middle
circle, about `μ N` times.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.map_symm_eq_self`: the push fixes what is
  off its annulus.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_spiralLifts`: the logarithms and the
  degrees.
-/

open scoped Manifold ContDiff Topology Real

open Set Function Manifold Manifold3 HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.Surgery.TriangleFrame FloerAnalysis.Winding

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F G : TriangleFrame S t} {a : ℕ} {w₀ : ℝ}

/-- The push fixes the points off its annulus. -/
theorem map_symm_eq_self (hP : IsPush G a w₀) {x : S}
    (h : ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → pushBand G w₀ p ≠ x) : hP.map.symm x = x :=
  hP.map.injective ((hP.map.apply_symm_apply x).trans
    ((hP.map_eventuallyEq h).self_of_nhds).symm)

/-- **The logarithms.**  Those along the lower circles are the given ones, those along the copies
of the cores are bounded, the one along the last middle circle follows the twist, and the degrees
are `0`, but `μ` on the meridian and within a bound of `μ N` on the last middle circle. -/
theorem exists_spiralLifts {c W : ℝ} {N : ℤ} (hlow : G.lower = F.lower)
    (hband : G.band = F.band)
    (htor : G.torus = fun x =>
      F.torus (x.2 + c + N * Real.periodicStep 0 (2 * W) id x.1, -x.1))
    (hW : 0 < W) (hGW : G.radius ≤ W / 4) (hP : IsPush G a w₀) (ha : 0 < a) {i : ℕ} (hi : i ≤ a)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hεw : ε ≤ w₀) (hε2 : ε ≤ 1 / 2)
    (hb : IsCurveFamily (hP.frame ha hi).meridianSystem)
    (hc : IsCurveFamily ((hP.frame ha hi).middleSystem hε hε')) (f : C(S, Circle)) {μ : ℤ}
    {W₁ C : ℝ} {U V : ℝ × ℝ → ℝ} (hW₁ : |c| + W₁ < F.radius) (hWW : W ≤ W₁)
    (hUc : ContinuousOn U {x | |x.2| ≤ W₁})
    (hUe : ∀ x : ℝ × ℝ, |x.2| ≤ W₁ → Circle.exp (U x) = f (F.torus x))
    (hUp : ∀ x : ℝ × ℝ, |x.2| ≤ W₁ → U (x.1 + 1, x.2) = U x + 2 * π * μ)
    (hUb : ∀ x : ℝ × ℝ, |x.2| ≤ W₁ → |U x - 2 * π * μ * x.1| ≤ C)
    (hVc : ContinuousOn V {x | |x.1 - c| ≤ W₁ ∧ |x.2| ≤ 1})
    (hVe : ∀ x : ℝ × ℝ, |x.1 - c| ≤ W₁ → |x.2| ≤ 1 → Circle.exp (V x) = f (F.torus x))
    (hVb : ∀ x : ℝ × ℝ, |x.1 - c| ≤ W₁ → |x.2| ≤ 1 → |V x| ≤ C)
    (hUV : ∀ x : ℝ × ℝ, |x.1 - c| ≤ W₁ → |x.2| ≤ W₁ → U x = V x)
    {L : Fin (t + 1) → C(ℝ, ℝ)} {Bl : Fin t → C(ℝ × ℝ, ℝ)}
    (hL : ∀ k s, Circle.exp (L k s) = f (F.lower k (Circle.exp s)) ∧
      L k (s + 2 * π) = L k s ∧ |L k s| ≤ C)
    (hBl : ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → Circle.exp (Bl j p) = f (F.band j p) ∧
      Bl j (p.1 + 2 * π, p.2) = Bl j p ∧ |Bl j p| ≤ C) :
    ∃ (f' : C(S, Circle)) (H : Fin (t + 1) → C(ℝ, ℝ)),
      (∀ k s, Circle.exp (L k s) = f' ((hP.frame ha hi).lower k (Circle.exp s))) ∧
      (∀ k, Circle.degree (f'.comp ⟨(hP.frame ha hi).lower k,
        ((hP.frame ha hi).lower_isSmoothEmbedding k).isEmbedding.continuous⟩) = 0) ∧
      (∀ k s, Circle.exp (H k s) =
        f' ((hP.frame ha hi).middleSystem hε hε' k (Circle.exp s))) ∧
      (∀ k, k ≠ Fin.last t →
        Circle.degree (f'.comp ⟨(hP.frame ha hi).middleSystem hε hε' k, hc.continuous k⟩) = 0 ∧
        Circle.degree (f'.comp ⟨(hP.frame ha hi).meridianSystem k, hb.continuous k⟩) = 0 ∧
        ∀ s, |H k s| ≤ C) ∧
      Circle.degree
        (f'.comp ⟨(hP.frame ha hi).meridianSystem (Fin.last t), hb.continuous _⟩) = μ ∧
      |(Circle.degree (f'.comp ⟨(hP.frame ha hi).middleSystem hε hε' (Fin.last t),
          hc.continuous _⟩) : ℝ) - μ * N| * π ≤ C + 2 * π * |(μ : ℝ)| * (a + 2) ∧
      (∀ u ∈ Ioc (-W) 0, H (Fin.last t) (2 * π * u) =
        U (middleHeight hε hε' u + c + N * Real.periodicStep 0 (2 * W) id u, -u)) ∧
      ∀ u : ℝ, |u| ≤ 1 / 2 →
        |H (Fin.last t) (2 * π * u) - 2 * π * μ * N * Real.periodicStep 0 (2 * W) id u| ≤
          C + 2 * π * |(μ : ℝ)| * (a + 2) := by
  obtain ⟨Hl, hHe, hHU, hHb⟩ := exists_middleLift htor hW hGW hP ha hi hε hε' hεw f hW₁ hWW
    hUc hUe hUp hUb hVc hVe hVb hUV
  set G' := hP.frame ha hi
  set f' : C(S, Circle) := f.comp ⟨hP.map.symm, hP.map.symm.continuous⟩
  have hw := hP.pos
  have hle := hP.le_radius
  have hW₁2 : W₁ < 1 / 2 := by linarith [F.radius_lt, abs_nonneg c]
  have hbandfix : ∀ (j : Fin t) (p : ℝ × ℝ), |p.2| < 1 → hP.map.symm (F.band j p) = F.band j p :=
    fun j p hp => map_symm_eq_self hP fun q _ e =>
      G.band_ne_torus j p hp _ ((hP.band_coordinate q.2).2 _) (by rw [hband]; exact e.symm)
  have hsin : ∀ s, |ε * Real.sin s| ≤ 1 / 2 := fun s => by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_of_le_one_right hε.le (Real.abs_sin_le_one s)).trans hε2
  set H : Fin (t + 1) → C(ℝ, ℝ) := Fin.snoc (α := fun _ => C(ℝ, ℝ))
    (fun j => ⟨fun s => Bl j (s, ε * Real.sin s), by fun_prop⟩) Hl
  have hHk : ∀ k s, Circle.exp (H k s) = f' (G'.middleSystem hε hε' k (Circle.exp s)) := by
    intro k s
    induction k using Fin.lastCases with
    | last => simp only [H, Fin.snoc_last]; exact hHe s
    | cast j =>
      simp only [H, Fin.snoc_castSucc, ContinuousMap.coe_mk, middleSystem_castSucc_exp,
        f', ContinuousMap.comp_apply]
      rw [show G'.band = F.band from hband, hbandfix j _ ((hsin s).trans_lt (by norm_num))]
      exact (hBl j _ (hsin s)).1
  have hLk : ∀ k s, Circle.exp (L k s) = f' (G'.lower k (Circle.exp s)) := fun k s => by
    show _ = f (hP.map.symm (hP.map (G.lower k (Circle.exp s))))
    rw [hP.map.symm_apply_apply, hlow]
    exact (hL k s).1
  have hmid0 : ∀ k, k ≠ Fin.last t →
      Circle.degree (f'.comp ⟨G'.middleSystem hε hε' k, hc.continuous k⟩) = 0 := fun k hk => by
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hk
    refine Circle.degree_eq_of_lift (H j.castSucc).continuous (hHk _) (t := 0) ?_
    simpa [H] using (hBl j (0, ε * Real.sin 0) (hsin 0)).2.1
  have hst : ∀ u : ℝ, |u| ≤ 1 / 2 →
      Real.periodicStep 0 (2 * W) id u = Real.smoothStep (-W) W u := fun u hu => by
    simpa using periodicStep_id_eq hW (by linarith) 0 (u := u) (by
      simpa using hu.trans (by linarith))
  refine ⟨f', H, hLk, fun k => ?_, hHk, fun k hk => ⟨hmid0 k hk, ?_, ?_⟩, ?_, ?_, fun u hu => ?_,
    fun u hu => ?_⟩
  · refine Circle.degree_eq_of_lift (L k).continuous (hLk k) (t := 0) ?_
    simpa using (hL k 0).2.1
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hk
    rw [← degree_middleSystem_castSucc G' hε hε' j f' (hc.continuous _) (hb.continuous _)]
    exact hmid0 _ hk
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hk
    simp only [H, Fin.snoc_castSucc, ContinuousMap.coe_mk]
    exact fun s => (hBl j _ (hsin s)).2.2
  · -- along the meridian it is `U` on the axis
    set c₀ := c + N * Real.periodicStep 0 (2 * W) id 0
    have hUline : Continuous fun s : ℝ => U (s / (2 * π) + c₀, 0) :=
      hUc.comp_continuous (by fun_prop) fun s => by
        simpa using hW.le.trans hWW
    refine Circle.degree_eq_of_lift hUline (fun s => ?_) (t := 0) ?_
    · show _ = f (hP.map.symm (G'.meridianSystem (Fin.last t) (Circle.exp s)))
      rw [meridianSystem_last_exp]
      rw [show G'.torus = G.torus from rfl, map_symm_eq_self hP fun q hq e => ?_, htor,
        hUe _ (by simpa using hW.le.trans hWW)]
      · simp only [c₀, neg_zero]
        congr 3
        ring
      · obtain ⟨⟨k, hk⟩, -⟩ := G.torus_injective _ ((hP.band_coordinate q.2).2 _) _
          (G.meridian_mem_cross (s / (2 * π))) e
        obtain ⟨q1, q2⟩ := abs_le.1 hq
        rw [clampParam_of_abs_le (hq.trans (by norm_num))] at hk
        simp only [sub_zero] at hk
        have h1 : (0 : ℝ) < k := by rw [← hk]; nlinarith
        have h2 : (k : ℝ) < 1 := by rw [← hk]; nlinarith [G.radius_lt]
        have h1' : 0 < k := by exact_mod_cast h1
        have h2' : k < 1 := by exact_mod_cast h2
        omega
    · have e := hUp (c₀, 0) (by simpa using hW.le.trans hWW)
      rw [show (0 + 2 * π) / (2 * π) + c₀ = c₀ + 1 by field_simp; ring,
        show (0 : ℝ) / (2 * π) + c₀ = c₀ by ring, e]
      ring
  · have e := Circle.lift_add_two_pi
      (f := f'.comp ⟨G'.middleSystem hε hε' (Fin.last t), hc.continuous _⟩)
      Hl.continuous hHe (2 * π * (-1 / 2))
    have h1 := hHb (1 / 2) (by norm_num [abs_of_pos])
    have h2 := hHb (-1 / 2) (by norm_num)
    rw [hst (1 / 2) (by norm_num [abs_of_pos]),
      Real.smoothStep_of_ge (by linarith) (by linarith)] at h1
    rw [hst (-1 / 2) (by norm_num),
      Real.smoothStep_of_le (by linarith) (by linarith)] at h2
    rw [show 2 * π * (-1 / 2) + 2 * π = 2 * π * (1 / 2) by ring] at e
    rw [e] at h1
    simp only [mul_zero, sub_zero, mul_one] at h1 h2
    rw [← abs_of_pos Real.pi_pos, ← abs_mul, abs_of_pos Real.pi_pos]
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_le.1 h2
    rw [abs_le]
    constructor <;> linarith
  · simp only [H, Fin.snoc_last]
    exact hHU u hu
  · simp only [H, Fin.snoc_last]
    exact hHb u hu

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
