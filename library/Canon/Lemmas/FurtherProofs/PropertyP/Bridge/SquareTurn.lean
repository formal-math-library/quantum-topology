/-
The frame of a visible surface may be turned by a square.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NormalTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SubDisc

/-!
# Frames turned by squares

A stable frame turned about the normal by the square of a map to the circle belongs to the same
spin structure, and a surface which is visible with one frame is visible with the other one.

## Main results

* `FurtherProofs.PropertyP.turnedTangent_turnedTangent`: turns one after the other.
* `FurtherProofs.PropertyP.SurfaceNeck.IsDiscVisible.of_isPart`: frames of one spin structure.
* `FurtherProofs.PropertyP.SurfaceNeck.IsDiscVisible.turned_sq`: turns by squares.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology Matrix
open Set Function Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

section Frame

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {n : Fin 3 → S → ℝ} {u : Fin 3 → (r : S) → TangentSpace (𝓡 2) r}

/-- Turns one after the other. -/
theorem turnedTangent_turnedTangent (h : IsStableFrame (𝓡 2) n u) (ψ ψ' : S → ℂ) :
    turnedTangent n (turnedTangent n u ψ) ψ' = turnedTangent n u fun s => ψ s * ψ' s := by
  funext i s
  have hsum : ∀ {V : Type} [AddCommGroup V] (f : Fin 3 → V) (i : Fin 3),
      ∑ j, f j = f i + f (i + 1) + f (i + 2) := fun f i => by
    rw [Fin.sum_univ_three]
    fin_cases i
    exacts [rfl, by change _ = f 1 + f 2 + f 0; abel, by change _ = f 2 + f 0 + f 1; abel]
  have h1 := (hsum _ i).symm.trans (h.sum_mul_self s)
  have h2 : n i s • u i s + n (i + 1) s • u (i + 1) s + n (i + 2) s • u (i + 2) s = 0 :=
    (hsum (fun k => n k s • u k s) i).symm.trans (h.sum_smul s)
  have h3 : ∀ i : Fin 3, i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 2 = i + 1 ∧
    i + 2 + 1 = i := by decide
  simp only [turnedTangent, h3 i, Complex.mul_re, Complex.mul_im]
  have h4 := congrArg (fun t : ℝ => t • u i s) h1
  simp only [one_smul] at h4
  linear_combination (norm := module) ((ψ s).im * (ψ' s).im * n i s) • h2 -
    ((ψ s).im * (ψ' s).im) • h4

end Frame

namespace SurfaceNeck

variable {K : SurfaceNeck} {m : ℕ} {c : Fin m → ℝ} {n : Counting} {α : ℝ} {ν : Fin 3 → K → ℝ}
  {u : Fin 3 → (s : K) → TangentSpace (𝓡 2) s}

/-- **Frames of one spin structure** of the product with the disc. -/
theorem IsDiscVisible.of_isPart (hn : IsInvariant n) (h : IsStableFrame (𝓡 2) ν u)
    {f : (K.reframe h).disc c → K.disc c} (hf : Piece.IsPart f) (hff : Piece.CarriesField f
      (fun x => normalField ν ((K.reframe h).discBase c x).2)
      fun x => normalField K.normal (K.discBase c x).2)
    (hfb : ∀ x, K.discBase c (f x) = (K.reframe h).discBase c x) (hV : K.IsDiscVisible c n α) :
    (K.reframe h).IsDiscVisible c n α := by
  obtain ⟨X, j, hj, l, hX, hl, hlj, hg⟩ := hV
  have hjp := hj.isPart
  refine ⟨X, j ∘ f, ⟨hjp.comp hf, hj.carriesField.comp hff hjp hf⟩, l, hX, hl,
    fun p hp => (hlj p hp).mono_right (range_comp_subset_range _ _), ?_⟩
  have h1 : ∀ k, n X (discPlaces hjp k ++ l) = n X (discPlaces (hjp.comp hf) k ++ l) :=
    number_subDisc hn hX hjp h hf (γ := id) (fun z _ hz => ⟨contDiffAt_id, by
      simp [planeDeriv, Matrix.det_fin_two], hz⟩) hfb hl hlj
  simp only [h1] at hg
  exact hg

/-- **The frame may be turned by a square.** -/
theorem IsDiscVisible.turned_sq (hn : IsInvariant n) {r : K → ℂ}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ r) (hr1 : ∀ s, ‖r s‖ = 1) {ψ : K → ℂ}
    (hψ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ) (hψ1 : ∀ s, ‖ψ s‖ = 1) (hψr : ∀ s, ψ s = r s * r s)
    (hV : K.IsDiscVisible c n α) :
    (K.reframe (K.isStableFrame.turned hψ hψ1)).IsDiscVisible c n α := by
  obtain ⟨τ, hτ, hτb, hτe⟩ := K.exists_normalTurn c hψ hψ1
  refine hV.of_isPart hn _ hτ ?_ hτb
  let K' := K.reframe (K.isStableFrame.turned hψ hψ1)
  let v (x : K'.disc c) : ℍ[ℝ] :=
    unitQuaternion (normalField K.normal (K'.discBase c x).2) (r (K'.discBase c x).2)
  have hb : ContMDiff (𝓡 4) (𝓡 2) ∞ fun x => (K'.discBase c x).2 :=
    contMDiff_snd.comp IsLabelling.contMDiff_base
  have hbG : ∀ (g : Fin 2 → ℤˣ) x, K'.discBase c (g • x) = K'.discBase c x :=
    IsLabelling.base_smul
  have hv : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ v :=
    contMDiff_unitQuaternion (K.isStableFrame.contMDiff_normalField.comp hb) (hr.comp hb)
  have hs (x) := K.isStableFrame.normal_mul_self (K'.discBase c x).2
  have hv1 : ∀ x, ‖v x‖ = 1 := fun x => norm_unitQuaternion (hs x) (hr1 _)
  have hvG : ∀ (g : Fin 2 → ℤˣ) x, v (g • x) = v x := fun g x => by simp only [v, hbG]
  let T : SpinTurn (K'.disc c) :=
    { SpinTurn.refl _ with
      left := v
      right := v
      contMDiff_left := hv
      contMDiff_right := hv
      norm_left := hv1
      norm_right := hv1
      left_smul := hvG
      right_smul := hvG }
  refine ⟨T, fun i x => (hτe i x).trans ?_, fun x => ?_⟩
  · rw [hτb, hψr, normalMatrix_eq (hs x) (hr1 _)]
    have h1 : T.matrix x = pairTurn (v x) (v x) := one_mul _
    rw [h1]
  · have h1 : normalField K.normal (K'.discBase c x).2 * v x =
        v x * normalField K.normal (K'.discBase c x).2 := by
      simp [v, unitQuaternion, mul_add, add_mul]
    refine (congrArg (fun p => normalField K.normal p.2) (hτb x)).trans ?_
    change _ = star (v x) * normalField K.normal (K'.discBase c x).2 * v x
    rw [mul_assoc, h1, ← mul_assoc, star_mul_self_of_norm_eq_one (hv1 x), one_mul]

end SurfaceNeck

end FurtherProofs.PropertyP
