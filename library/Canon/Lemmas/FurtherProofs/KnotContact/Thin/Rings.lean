/-
Thin knots on one strand.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Rotation
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ExistsFamily

/-!
# Thin knots on one strand

One strand around the circle is given by its radii and its heights.  With a bound for how small the
radii are and how fast they change, small waves of one depth and frequency make all of them wavy.

## Main definitions

* `KnotContact.Thin.IsRing C f g`: one strand with the bound `C`.
* `KnotContact.Thin.IsRingKnot m a ε f g N`: a thin knot along it, with names of its chords.
* `KnotContact.ConeDisc.IsHalfTurn D σ δ`: the four kinds of half turns round the axis.

## Main results

* `KnotContact.Thin.IsRing.segment`: these strands are a convex set.
* `KnotContact.Thin.eventually_isSliced_of_isRing`: with small waves they are sliced.
* `KnotContact.Thin.eventually_exists_isRingKnot`: there are such knots.
-/

open Filter Set Topology Braid
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The disc makes half a turn round the axis in the direction `σ`, and its covectors make half a
turn in the direction `δ`. -/
def ConeDisc.IsHalfTurn {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}
    (D : ConeDisc K J) (σ δ : ℤˣ) : Prop :=
  D.RotatesBy ((σ : ℤ) * Real.pi) ∧ ∃ τ, D.TiltsBy τ ∧ |τ - (δ : ℤ) * Real.pi| < 1

theorem ConeDisc.IsHalfTurn.of_isSame {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}
    {D E : ConeDisc K J} {σ δ : ℤˣ} (h : D.IsSame E) (hD : D.IsHalfTurn σ δ) :
    E.IsHalfTurn σ δ :=
  ⟨hD.1.of_isSame h, hD.2.imp fun _ h1 => ⟨h1.1.of_isSame h, h1.2⟩⟩

namespace Thin

variable {m : ℕ} {C a ε : ℝ} {f g f' g' : ℝ → ℝ}

/-- One strand around the circle, with the radii `f` and the heights `g` and with the bound `C`. -/
structure IsRing (C : ℝ) (f g : ℝ → ℝ) : Prop where
  contDiff_f : ContDiff ℝ ∞ f
  contDiff_g : ContDiff ℝ ∞ g
  one_le : ∀ θ, 1 ≤ C * f θ
  abs_deriv_le : ∀ θ, |deriv f θ| ≤ C
  periodic_f : f.Periodic (2 * Real.pi)
  periodic_g : g.Periodic (2 * Real.pi)

/-- The knot `K` follows the strand with small waves, and its chords have the names `N`. -/
structure IsRingKnot (m : ℕ) (a ε : ℝ) (f g : ℝ → ℝ) {K : SpaceKnot}
    (N : SlicedChord 1 m → ReebChord K) : Prop where
  isKnot : IsKnot (ripple m a (a ^ 2) fun _ : Fin 1 => f) (ripple m a 0 fun _ => g) ε K
  isNaming : IsNaming (ripple m a (a ^ 2) fun _ : Fin 1 => f) (ripple m a 0 fun _ => g) ε
    (fun _ => 1) N

namespace IsRing

variable (h : IsRing C f g)
include h

theorem bound_pos : 0 < C := by
  refine ((abs_nonneg _).trans (h.abs_deriv_le 0)).lt_of_ne fun h1 => ?_
  have h2 := h.one_le 0
  rw [← h1, zero_mul] at h2
  linarith

theorem le (θ : ℝ) : C⁻¹ ≤ f θ :=
  (inv_le_iff_one_le_mul₀' h.bound_pos).2 (h.one_le θ)

/-- It is a loop of configurations. -/
theorem isConfLoop : IsConfLoop (1 : Equiv.Perm (Fin 1)) (fun _ => f) fun _ => g where
  contDiff_r _ := h.contDiff_f
  contDiff_z _ := h.contDiff_g
  pos _ θ := (inv_pos.2 h.bound_pos).trans_le (h.le θ)
  inj _ i j _ _ := Subsingleton.elim i j
  shift_r _ := h.periodic_f
  shift_z _ := h.periodic_g

/-- **Strands around the circle** with a bound are a convex set. -/
theorem segment (h' : IsRing C f' g') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsRing C (fun θ => (1 - t) * f θ + t * f' θ) fun θ => (1 - t) * g θ + t * g' θ where
  contDiff_f := (contDiff_const.mul h.contDiff_f).add (contDiff_const.mul h'.contDiff_f)
  contDiff_g := (contDiff_const.mul h.contDiff_g).add (contDiff_const.mul h'.contDiff_g)
  one_le θ := by nlinarith [h.one_le θ, h'.one_le θ, ht.1, ht.2]
  abs_deriv_le θ := by
    have hd {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) := (hf.differentiable (by simp) θ).hasDerivAt
    rw [(((hd h.contDiff_f).const_mul (1 - t)).fun_add ((hd h'.contDiff_f).const_mul t)).deriv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.2 ht.2)]
    nlinarith [h.abs_deriv_le θ, h'.abs_deriv_le θ, ht.1, ht.2]
  periodic_f θ := by simp only [h.periodic_f θ, h'.periodic_f θ]
  periodic_g θ := by simp only [h.periodic_g θ, h'.periodic_g θ]

end IsRing

/-- **With small waves these strands are sliced.** -/
theorem eventually_isSliced_of_isRing (ha : 1 + 2 * C ≤ a) : ∀ᶠ m : ℕ in atTop,
    ∀ {f g : ℝ → ℝ}, IsRing C f g →
      IsSliced m 1 (ripple m a (a ^ 2) fun _ : Fin 1 => f) (ripple m a 0 fun _ => g) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * |a|),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (4 * |a ^ 2| / C⁻¹)] with m h1 h2 f g h
  have hC := h.bound_pos
  refine ⟨isWavy_ripple h.isConfLoop (B := C) (C := 0) (confHomotopic_ripple_of_lt h.isConfLoop
    (inv_pos.2 hC) (fun _ => h.le) h1 h2).isConfLoop_right one_pos
    (fun _ i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => h.abs_deriv_le)
    (fun i j θ => by simp) (by rwa [abs_of_pos hC]) (by rw [abs_zero]; linarith) h1, fun θ _ =>
      ⟨Function.injective_of_subsingleton _, fun i j k hij => absurd (Subsingleton.elim i j) hij⟩⟩

/-- **There are thin knots on one strand**, with a point off them and in general position. -/
theorem eventually_exists_isRingKnot (hm : 0 < m)
    (h : IsSliced m 1 (ripple m a (a ^ 2) fun _ : Fin 1 => f) (ripple m a 0 fun _ => g)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ (K : SpaceKnot) (N : SlicedChord 1 m → ReebChord K) (p : Space),
      IsRingKnot m a ε f g N ∧ HasMorseLinkChords K p ∧
      HasSimpleLines (unitConormal K ∪ unitFibre p) ∧ (∀ s, ‖K 0 s‖ < 2) ∧ ‖p‖ < 2 := by
  have hρ (i j : Fin 1) : (1 : Equiv.Perm (Fin 1)).SameCycle i j := Subsingleton.elim i j ▸ .rfl
  filter_upwards [self_mem_nhdsWithin, h.exists_chords hm hρ, h.exists_isNaming hm hρ fun _ => 1,
    eventually_norm_lt h.toIsConfLoop] with ε hε h1 h2 h3
  obtain ⟨K, hK⟩ :=
    exists_knot (confHomotopic_shrink h.toIsConfLoop hε).symm.isConfLoop_right hρ 0
  obtain ⟨N, hN⟩ := h2 K ⟨_, hK⟩
  obtain ⟨p, hp, hpK, hl⟩ := exists_point_hasMorseLinkChords (h1 K ⟨_, hK⟩).1
    (h1 K ⟨_, hK⟩).2.1 Metric.isOpen_ball ⟨0, Metric.mem_ball_self two_pos⟩
  exact ⟨K, N, p, ⟨⟨_, hK⟩, hN⟩, hpK, hl, fun s => hK s ▸ h3 _ _, mem_ball_zero_iff.1 hp⟩

end Thin

end KnotContact

end
