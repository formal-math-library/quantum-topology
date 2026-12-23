/-
Sequences of maps of the half plane that are uniformly near each other.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.NearMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Overlap
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.WindowGrowth
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearCylinders

/-!
# Maps that are uniformly near each other

Two sequences of maps may approach each other uniformly on a set that is not compact, with covectors
compared relative to their lengths.

## Main definitions

* `KnotContact.UniformlyNear S f g`: the maps `f n` and `g n` approach each other on `S`.

## Main results

* `KnotContact.UniformlyNear.of_translate`: translates that agree at one point.
* `KnotContact.UniformlyNear.lift`: maps moved by diffeomorphisms that tend to the identity.
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness

/-- The maps `f n` and `g n` approach each other uniformly on `S`. -/
def UniformlyNear (S : Set ℂ) (f g : ℕ → ℂ → Phase) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ S, relDist (f n z) (g n z) ≤ ε

/-- Cotangent lifts near the identity keep covectors near each other. -/
theorem eventually_relDist_cotangentLift_le
    {ψ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space}
    (hψ : TendstoSmoothlyOn univ univ (fun n => ⇑(ψ n)) id) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x y : Phase, ‖y.1‖ ≤ B → y.2 ≠ 0 → relDist x y ≤ ε →
      relDist (cotangentLift (ψ n) x) y ≤ 2 * ε := by
  filter_upwards [eventually_relDist_cotangentLift hψ B hε] with n hn x y hB hy h
  have h1 : scaleFibre ‖y.2‖ (y.1, ‖y.2‖⁻¹ • y.2) = y :=
    Prod.ext rfl (smul_inv_smul₀ (norm_ne_zero_iff.2 hy) _)
  have h2 := hn x (y.1, ‖y.2‖⁻¹ • y.2) ‖y.2‖ (norm_pos_iff.2 hy) hB (norm_smul_inv_norm hy)
    (h1.symm ▸ h)
  rwa [h1] at h2

namespace UniformlyNear

variable {S S' : Set ℂ} {f g k : ℕ → ℂ → Phase}

theorem mono (h : UniformlyNear S f g) (hS : S' ⊆ S) : UniformlyNear S' f g := fun ε hε =>
  (h ε hε).mono fun _ hn z hz => hn z (hS hz)

theorem union (h : UniformlyNear S f g) (h' : UniformlyNear S' f g) :
    UniformlyNear (S ∪ S') f g := fun ε hε => by
  filter_upwards [h ε hε, h' ε hε] with n h1 h2 z hz using hz.elim (h1 z) (h2 z)

theorem refl (S : Set ℂ) (f : ℕ → ℂ → Phase) : UniformlyNear S f f := fun ε hε =>
  .of_forall fun n z _ => by simpa [relDist] using hε.le

/-- Maps that approach the same maps approach each other. -/
theorem of_near (h : UniformlyNear S f k) (h' : UniformlyNear S g k)
    (hk : ∀ n, ∀ z ∈ S, (k n z).2 ≠ 0) : UniformlyNear S f g := fun ε hε => by
  obtain ⟨δ, hδ, h1⟩ := exists_relDist_trans hε
  filter_upwards [h δ hδ, h' (min (1 / 4) (δ / 2)) (by positivity)] with n h2 h3 z hz
  have h4 := h3 z hz
  have h5 := snd_ne_zero_of_relDist_le (hk n z hz) (h4.trans (min_le_left _ _))
  exact h1 (hk n z hz) h5 (h2 z hz) ((relDist_le_two_mul h5 (hk n z hz) (h4.trans
    ((min_le_left _ _).trans (by norm_num)))).trans (by linarith [min_le_right (1 / 4) (δ / 2)]))

/-- **Translates.**  If the maps `f n` are near multiples of `g n`, and near `g n` itself at one
point, then they are near `g n` everywhere. -/
theorem of_translate (hg : ∀ n, ∀ z ∈ S, (g n z).2 ≠ 0) {z₀ : ℂ} (hz₀ : z₀ ∈ S)
    (h₀ : UniformlyNear {z₀} f g) (h : ∀ ε > 0, ∀ᶠ n in atTop, ∃ s : ℝ, 0 < s ∧ ∀ z ∈ S,
      relDist (f n z) (scaleFibre s (g n z)) ≤ ε) : UniformlyNear S f g := fun ε hε => by
  have hδ : 0 < min (1 / 16) (ε / 13) := by positivity
  have h1 (x : Phase) : relDist x (scaleFibre 1 x) = 0 := by simp [relDist, scaleFibre]
  filter_upwards [h _ hδ, h₀ _ hδ] with n ⟨s, hs, hn⟩ h2 z hz
  refine (relDist_le_of_translate hs one_pos (hg n z₀ hz₀) (hg n z hz) (min_le_left _ _)
    (min_le_left _ _) (hn z₀ hz₀) ((h1 _).trans_le hδ.le) (h2 z₀ rfl) (hn z hz)
    ((h1 _).trans_le hδ.le)).trans ?_
  linarith [min_le_right (1 / 16) (ε / 13)]

/-- **Lifts.**  Diffeomorphisms of space that tend to the identity change nothing. -/
theorem lift (h : UniformlyNear S f g) {ψ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space}
    (hψ : TendstoSmoothlyOn univ univ (fun n => ⇑(ψ n)) id) {B : ℝ}
    (hB : ∀ n, ∀ z ∈ S, ‖(g n z).1‖ ≤ B) (hg : ∀ n, ∀ z ∈ S, (g n z).2 ≠ 0) :
    UniformlyNear S (fun n z => cotangentLift (ψ n) (f n z)) g := fun ε hε => by
  filter_upwards [h (ε / 2) (half_pos hε),
    eventually_relDist_cotangentLift_le hψ B (half_pos hε)] with n h1 h2 z hz
  exact (h2 _ _ (hB n z hz) (hg n z hz) (h1 z hz)).trans_eq (mul_div_cancel₀ _ two_ne_zero)

end UniformlyNear

end KnotContact

end
