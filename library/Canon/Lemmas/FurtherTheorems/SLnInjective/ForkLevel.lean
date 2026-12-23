/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.StripFace
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallExchange

/-!
# Two ends at a boundary side are raised

A web over a face is moved by a shear such that two neighbouring ends at a boundary side become
strands with increasing heights, and the other points near the port have known heights.

## Main definitions

* `FurtherTheorems.SLnInjective.Strip.forkLevel`: these heights.

## Main results

* `FurtherTheorems.SLnInjective.Strip.contDiff_forkLevel`: the heights are smooth.
* `FurtherTheorems.SLnInjective.IsRefilled.exists_forkLevel`: the moved web.
-/

open scoped Manifold ContDiff
open Set Skein Skein.FramedWeb Skein.WebPicture Surface Real

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The height to which the points at the height zero over a face are moved near the port of the
side `k`, at the distance `s` from the edge and the place `y`: near the edge the two strands of the
strip end with increasing heights, further away they are at one height below, and the strands to the
left of them are lower. -/
def Strip.forkLevel {N j : ℕ} (T : Strip N j 2) (k : Fin 3) (ε : Fin 3 → ℝ) (s y : ℝ) : ℝ :=
  (1 - smoothTransition (64 * s - 2)) * (heightTilt ε y - ε k * (y - portPlace k - T.mid)) +
    (y - portPlace k - T.mid) * smoothTransition (5 / 2 - 160 * s) +
    smoothTransition (64 * s - 2) * (T.height (ε k) (-3 / 4) -
      smoothTransition (2 * N * (T.place k (-1 / 2) - y)) *
        smoothTransition (2 * (y - portPlace k) + 3 / 2) * smoothTransition (35 / 8 - 3 * s) / 4)

/-- These heights are smooth. -/
theorem Strip.contDiff_forkLevel {N j : ℕ} (T : Strip N j 2) (k : Fin 3) (ε : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (T.forkLevel k ε)) := by
  have hs : ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun p => smoothTransition (g p) :=
    fun hg => smoothTransition.contDiff.comp hg
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ => heightTilt ε p.2 :=
    (contDiff_heightTilt ε).comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 - portPlace k - T.mid := by fun_prop
  have h2 := hs (show ContDiff ℝ ∞ fun p : ℝ × ℝ => 64 * p.1 - 2 by fun_prop)
  exact (((contDiff_const.sub h2).mul (ht.sub (contDiff_const.mul h1))).add
    (h1.mul (hs (by fun_prop)))).add (h2.mul (contDiff_const.sub
      ((((hs (by fun_prop)).mul (hs (by fun_prop))).mul (hs (by fun_prop))).div_const _)))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : F → Fin 3 → ℝ}
  {w : F → Fin 3 → List Bool} {W : FramedWeb (𝓡∂ 2) S n} {f : F} {k : Fin 3} [DecidableEq F]
  {x : ∀ f, FaceTangle n (portWord (w f))} {P : List (ℝ × Bool)} {a c : ℕ} {A : FramedTangleB a c}
  {R : Type*} [CommRing R]

/-- **Two ends at a boundary side are raised**: a refilled web is moved by a shear, and if the slope
at the side is negative then the heights of the two ends are exchanged. -/
theorem IsRefilled.exists_forkLevel [T2Space S] (hk : IsFaceCharts o lam κ) (hn : 2 ≤ n)
    (hfk : lam.IsBoundaryEdge (lam.side f k)) (he : |ε f k| = 1) (q : Rˣ)
    (h : IsRefilled lam κ ε w x f P A W) {j : ℕ} (hj : j + 2 ≤ (w f k).length)
    (T : Strip (w f k).length j 2) :
    ∃ (u : S → ℝ) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (W₁ W₂ : FramedWeb (𝓡∂ 2) S n) (v : Rˣ)
      (st : Fin 2 → Fin n),
      (∀ s y, 1 / 64 < s → T.forkLevel k (ε f) s y = heightTilt (ε f) y + u (κ f !₂[s, y])) ∧
      W₁.frames = tangentPairMap (heightShear hu) '' W.frames ∧
      W₁.vertices = heightShear hu '' W.vertices ∧
      AgreeOutside (Prod.map (T.disc k (1 / 160) (κ f)) (T.height (ε f k)) '' {p | p.1.1 0 < 3})
        W₁ W₂ ∧
      HasWallLegs o (T.disc k (1 / 160) (κ f)) (T.height (ε f k)) (strandPos 2) (strandPos 2)
        (fun i => (w f k).get ⟨j + i, by omega⟩) st W₂ ∧ (∀ i, (st i : ℕ) + 1 = n) ∧
      StatedSLnSkein.mk o R q W = v • StatedSLnSkein.mk o R q W₂ := by
  have hp : ∀ i : Fin 2, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => p i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hsc : ∀ (a b c : ℝ) (i : Fin 2), ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) =>
      smoothTransition (a * (p i - b) + c) := fun a b c i =>
    hs.comp ((contDiff_const.mul ((hp i).sub contDiff_const)).add contDiff_const)
  obtain ⟨u, hu, hu1, hu0⟩ := hk.exists_contMDiff_eq f (v := fun p =>
    (smoothTransition (-160 * (p 0 - 0) + 5 / 2) - 1) * (ε f k * (p 1 - portPlace k - T.mid)) +
      smoothTransition (64 * (p 0 - 0) + -2) * (T.height (ε f k) (-3 / 4) -
        smoothTransition (-(2 * (w f k).length) * (p 1 - T.place k (-1 / 2)) + 0) *
          smoothTransition (2 * (p 1 - portPlace k) + 3 / 2) *
            smoothTransition (-3 * (p 0 - 0) + 35 / 8) / 4 - heightTilt (ε f) (p 1) +
              ε f k * (p 1 - portPlace k - T.mid))) (d := 1 / 160)
    ((((hsc _ _ _ _).sub contDiff_const).mul (contDiff_const.mul
      (((hp 1).sub contDiff_const).sub contDiff_const))).add ((hsc _ _ _ _).mul
        (((contDiff_const.sub ((((hsc _ _ _ _).mul (hsc _ _ _ _)).mul (hsc _ _ _ _)).div_const
          _)).sub ((contDiff_heightTilt _).comp (hp 1))).add (contDiff_const.mul
            (((hp 1).sub contDiff_const).sub contDiff_const))))) (by norm_num) fun p hp => by
    rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.zero_of_nonpos
      (x := 64 * (p 0 - 0) + -2) (by linarith), sub_self, zero_mul, zero_mul, add_zero]
  have hT : T.IsShear f k (ε f k) (1 / 160) κ u := by
    refine ⟨fun p hp0 hp => ?_, hu0⟩
    rw [hu1 p hp0, smoothTransition.zero_of_nonpos (x := 64 * (p 0 - 0) + -2) (by linarith),
      zero_mul, add_zero, show -160 * (p 0 - 0) + 5 / 2 = 5 / 2 - p 0 / (1 / 160) by ring]
  have hub : ∀ x ∈ (𝓡∂ 2).boundary S, u x = 0 := fun x hx =>
    hu0 x fun ⟨p, hp, he⟩ => hk.notMem_boundary hp (he ▸ hx)
  have hlevel : ∀ s y, 1 / 64 < s →
      T.forkLevel k (ε f) s y = heightTilt (ε f) y + u (κ f !₂[s, y]) := fun s y hs => by
    rw [hu1 _ (lt_trans (by norm_num) hs), Strip.forkLevel]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [smoothTransition.zero_of_nonpos (x := 5 / 2 - 160 * s) (by linarith),
      smoothTransition.zero_of_nonpos (x := -160 * (s - 0) + 5 / 2) (by linarith)]
    ring_nf
  obtain ⟨W₁, hi, hf, hv, hst⟩ := exists_isotopic_heightShear W hu hub
  obtain ⟨st, hL⟩ := ((h.hasBoundaryPorts hk).mono hk (by norm_num :
    5 * (1 / 160) ≤ (1 / 32 : ℝ))).hasWallLegs hk hfk (by norm_num) hn T hj he hu hT hf
  have hst' : ∀ i, (st i : ℕ) + 1 = n := fun i => by
    by_contra hne
    have h1 := ((hL.picture.2.2 (st i)).superset ⟨_, ⟨⟨i, rfl, rfl⟩, by
      show (halfPoint 0 (strandPos 2 i)).1 0 < 5
      rw [coe_halfPoint le_rfl]
      exact (by norm_num : (0 : ℝ) < 5)⟩, rfl⟩).1
    rw [hst, h.hasHighestStates hk _ hne, image_empty] at h1
    exact h1
  have hWW : StatedSLnSkein.mk o R q W = StatedSLnSkein.mk o R q W₁ :=
    StatedSLnSkein.mk_eq_of_isotopic hi
  rcases (abs_eq zero_le_one).1 he with h1 | h1
  · rw [show (fun i => ε f k * strandPos 2 i) = strandPos 2 from funext fun i => by
      rw [h1, one_mul]] at hL
    exact ⟨u, hu, W₁, W₁, 1, st, hlevel, hf, hv, ⟨rfl, rfl, fun _ => rfl⟩, hL, hst', by
      rw [one_smul, hWW]⟩
  · rw [show (fun i => ε f k * strandPos 2 i) = fun i => -strandPos 2 i from funext fun i => by
      rw [h1, neg_one_mul]] at hL
    obtain ⟨W₂, v, hL₂, ha, hWv⟩ := hL.exists_exchange q hst'
    exact ⟨u, hu, W₁, W₂, v, st, hlevel, hf, hv, ha, hL₂, hst', hWW.trans hWv⟩

end FurtherTheorems.SLnInjective
