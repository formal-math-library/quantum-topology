/-
Sheets that consist of copies of the positive part of the edge.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LevelRim

/-!
# Copies of the positive part of the edge

A map that consists on the edge of copies of `R₊` alone is banded.  Its values there depend on the
chosen sides in the narrow band only, and about one filled suture it climbs as a function of the
suture function.

## Main results

* `FurtherTheorems.ZeroSurgery.isBanded_of_copies`
* `FurtherTheorems.ZeroSurgery.exists_wideSides`
* `FurtherTheorems.ZeroSurgery.exists_climb_filledBand`
-/

noncomputable section

open Set Function Topology Filter Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ₀ φ : N → ℂ} {δ w : ℝ} {o o₁ : N → ℝ} {e : N × ℝ → N} {k : ℕ}

/-- Copies of `R₊` depend on the sides in the band only. -/
theorem isShifted_congr_sides (h : P.IsShifted φ₀ δ o k φ) (hδ : 0 ≤ δ)
    (ho : ∀ y ∈ P.edge, |P.sign y| ≤ δ → o₁ y = o y) : P.IsShifted φ₀ δ o₁ k φ := by
  obtain ⟨a, b, u, ha, hb, hu, hφ, hua⟩ := h
  refine ⟨a, b, u, ha, hb, hu, hφ, fun x hx => ?_⟩
  rcases le_total |P.sign x| δ with hs | hs
  · rw [hua x hx, ho x hx hs]
  rw [hua x hx]
  rcases le_abs'.1 hs with hs | hs
  · rw [ha.eq_zero _ (by linarith), hb.eq_zero _ (by linarith)]
    simp
  · rw [ha.eq_natCast _ hs, hb.eq_natCast _ (by linarith)]
    ring

/-- About one filled suture copies of `R₊` climb as a function of the suture function. -/
theorem exists_climb_filledBand (hf : IsConnected P.filled) {r : ℝ} (hδ : 0 < δ) (hr : 2 * δ ≤ r)
    (ho : P.IsSideChoice r o) (h : P.IsShifted (fun _ => -1) δ o k φ) :
    ∃ θ : ℝ → ℝ, Monotone θ ∧ Continuous θ ∧ θ (-r) = π ∧ θ r = π + 2 * π * k ∧
      ∀ y ∈ P.filledBand r, φ y = Circle.exp (θ (P.sign y)) := by
  obtain ⟨a, b, u, ha, hb, -, hφu, hua⟩ := h
  obtain ⟨x₀, hx₀⟩ := hf.nonempty
  have hconst : ∀ S ⊆ {z | z ∈ P.edge ∧ |P.sign z| ≤ r}, IsPreconnected S → ∀ y ∈ S, ∀ z ∈ S,
      o y = o z := fun S hS hSc y hy z hz =>
    eq_of_isPreconnected_of_int hSc ho.contMDiff.continuous.continuousOn (fun x hx =>
      (ho.eq_zero_or_one (hS hx).1 (hS hx).2).elim (fun h => ⟨0, by simp [h]⟩)
        fun h => ⟨1, by simp [h]⟩) hy hz
  have hfS : P.filled ⊆ {z | z ∈ P.edge ∧ |P.sign z| ≤ r} := fun y hy => by
    have := P.filled_subset hy
    exact ⟨this.1, by rw [this.2, abs_zero]; linarith⟩
  have hoF : ∀ y ∈ P.filledBand r, o y = o x₀ := fun y ⟨x, hx, hxy⟩ => by
    rw [hconst _ (connectedComponentIn_subset _ x) isPreconnected_connectedComponentIn y hxy x
      (mem_connectedComponentIn (hfS hx)), hconst _ hfS hf.isPreconnected x hx x₀ hx₀]
  have hoI := ho.mem_Icc x₀
  refine ⟨fun t => π + 2 * π * ((1 - o x₀) * a t + o x₀ * b (t + δ)), fun s t hst => ?_,
    continuous_const.add (continuous_const.mul ((continuous_const.mul ha.contDiff.continuous).add
      (continuous_const.mul (hb.contDiff.continuous.comp (continuous_id.add continuous_const))))),
    ?_, ?_, fun y hy => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (ha.monotone hst) (sub_nonneg.2 hoI.2)
    have h2 := mul_le_mul_of_nonneg_left
      (hb.monotone (show s + δ ≤ t + δ by linarith)) hoI.1
    dsimp only
    gcongr
  · dsimp only
    rw [ha.eq_zero _ (by linarith), hb.eq_zero _ (by linarith)]
    ring
  · dsimp only
    rw [ha.eq_natCast _ (by linarith), hb.eq_natCast _ (by linarith)]
    ring
  · obtain ⟨x, hx, hxy⟩ := id hy
    have hyE : y ∈ P.edge := (connectedComponentIn_subset _ _ hxy).1
    rw [hφu y (Piece.edge_subset_side hyE), hua y hyE, hoF y hy, Circle.exp_add,
      Circle.coe_mul]
    simp

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- Copies of `R₊` alone are banded. -/
theorem isBanded_of_copies (hδ1 : δ ≤ 1) (he : P.IsBandChart δ e) (ho : P.IsSideChoice δ o)
    (hw : w ∈ Ioc 0 (δ / 4)) (hsh : P.IsShifted (fun _ => -1) w o k φ) : P.IsBanded δ o e φ := by
  refine isBanded_of_cleared hδ1 he ho (fun x hx => ⟨fun _ _ _ => rfl, ?_⟩) (fun _ _ _ _ => rfl) hw
    hsh fun W hW s _ hne _ h => ?_
  · obtain ⟨c⟩ := P.nonempty_homeomorph_circle_of_mem_sutures hx
    exact ⟨c, fun _ => π, continuous_const, monotone_const, fun t => by simp⟩
  · obtain ⟨x, hx⟩ := hne
    have hx' := closure_minimal hW ((isClosed_eq P.continuous_height continuous_const).inter
      (isClosed_le continuous_const P.continuous_sign.abs)) hx.1
    have := (h x hx).1
    rw [hsh.eq_of_notMem_band hw.1.le hx'.1 (hw.2.trans hx'.2)] at this
    norm_num at this

/-- Sides in a band extend to a wider one. -/
theorem exists_wideSides [SigmaCompactSpace N]
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (ho : P.IsSideChoice δ o) :
    ∃ o₁, P.IsSideChoice 1 o₁ ∧ ∀ y ∈ P.edge, |P.sign y| ≤ δ → o₁ y = o y := by
  obtain ⟨o₁, h₁, hO⟩ := Piece.exists_isSideChoice_eq (P := P) le_rfl
    {K | ∃ x ∈ P.sutures, K = connectedComponentIn P.sutures x ∧ o x = 1}
  obtain ⟨e, he, -⟩ := (isStraight_const P 0 hδ).exists_isBandChart
  refine ⟨o₁, h₁, fun y hy hs => ?_⟩
  obtain ⟨x, hx, hxy⟩ := he.exists_eq hy hs
  have h₁' : P.IsSideChoice δ o₁ :=
    ⟨h₁.contMDiff, h₁.mem_Icc, fun x hx h => h₁.eventually_eq x hx (h.trans hδ.2)⟩
  rw [hxy, sideChoice_apply_band hδ.1.le he h₁' hx (mem_connectedComponentIn hx) (abs_le.1 hs),
    sideChoice_apply_band hδ.1.le he ho hx (mem_connectedComponentIn hx) (abs_le.1 hs)]
  obtain ⟨-, h01⟩ := ho.eq_of_component hδ.1.le hx (mem_connectedComponentIn hx)
  rcases h01 with h0 | h0
  · rw [h0]
    refine (hO x hx).2 fun ⟨x', hx', hxx, h'⟩ => ?_
    rw [(ho.eq_of_component hδ.1.le hx (hxx ▸ mem_connectedComponentIn hx')).1, h0] at h'
    exact zero_ne_one h'
  · rw [h0]
    exact (hO x hx).1 ⟨x, hx, rfl, h0⟩

end FurtherTheorems.ZeroSurgery

end
