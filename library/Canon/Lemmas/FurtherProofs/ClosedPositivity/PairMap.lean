/-
The map of two curves that cross is connected.
-/
import Canon.Lemmas.FurtherProofs.ClosedPositivity.Darts
import Canon.Lemmas.FurtherProofs.ClosedPositivity.Regions

/-!
# The map of two crossing curves

The edge of a dart joins it to another dart of the same curve, so the numbers of the two darts have
the same parity.  Crossings of one curve are joined by the edges along it.  So the map of two
curves is connected.

## Main results

* `FurtherProofs.ClosedPositivity.CrossingMap.e_ne`,
  `FurtherProofs.ClosedPositivity.CrossingMap.isEven_e`: the ends of an edge.
* `FurtherProofs.ClosedPositivity.CrossingMap.eq_of_append_eq`: crossings of one curve are joined
  by edges along it.
* `FurtherProofs.ClosedPositivity.CrossingMap.circleSetoid_eq_top`: the map is connected.
-/

open scoped Manifold ContDiff
open Set Surface Goldman StateCircles

noncomputable section

namespace FurtherProofs.ClosedPositivity.CrossingMap

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : _root_.Manifold.Orientation (𝓡∂ 2) F} {C : Type*}

/-- The darts of a crossing are joined. -/
private theorem rel_crossing (e : C × ZMod 4 → C × ZMod 4) (d : C × ZMod 4) :
    circleSetoid e (fun d => (d.1, d.2 + 1)) (d.1, 0) d := by
  set S := circleSetoid e fun d => (d.1, d.2 + 1)
  obtain ⟨c, k⟩ := d
  have h1 (k : ZMod 4) : S (c, k) (c, k + 1) := circleSetoid_apply_right e _ (c, k)
  rcases dart_cases k with rfl | rfl | rfl | rfl
  exacts [S.refl' _, h1 0, S.trans' (h1 0) (h1 1), S.trans' (S.trans' (h1 0) (h1 1)) (h1 2)]

section

variable {m n : ℕ} {x : Fin m → ℝ → F} {y : Fin n → ℝ → F} (M : CrossingMap o x y C)
  (h : IsTransversePair x y)
include h

/-- The two ends of an edge are different darts. -/
theorem e_ne (d : C × ZMod 4) : M.e d ≠ d := fun hd => by
  have h1 := (M.idx_e_and_dir_e h d).2
  have h2 := M.abs_dir (o := o) d
  rw [hd, self_eq_neg] at h1
  simp [h1] at h2

/-- The two ends of an edge are both on the first curves or both on the second ones. -/
theorem isEven_e (d : C × ZMod 4) : isEven (M.e d).2 = isEven d.2 := by
  have key (d : C × ZMod 4) : isEven d.2 = decide ((M.idx d : ℕ) < m) := by
    obtain ⟨c, k⟩ := d
    have h1 : ((M.upper c).1 : ℕ) < m := (M.upper c).1.isLt
    have h2 : ¬ m + ((M.lower c).1 : ℕ) < m := by omega
    rcases dart_cases k with rfl | rfl | rfl | rfl
    exacts [(decide_eq_true h1).symm, (decide_eq_false h2).symm, (decide_eq_true h1).symm,
      (decide_eq_false h2).symm]
  rw [key, key, (M.idx_e_and_dir_e h d).1]

/-- **Crossings of one curve** are joined by the edges along the curve: a function on the crossings
that has the same value at both ends of these edges is constant on the crossings of the curve. -/
theorem eq_of_append_eq [Finite C] [T2Space F] {α : Type*} {f : C → α} {i : Fin (m + n)}
    (hf : ∀ d, M.idx d = i → M.dir o d = 1 → f (M.e d).1 = f d.1) {s t : ℝ} {c c' : C}
    (hc : Fin.append x y i s = M.point c) (hc' : Fin.append x y i t = M.point c') : f c = f c' := by
  have hcont := (h.isDiagram.contMDiff i).continuous
  -- the second crossing is later than the first one
  wlog hst : s ≤ t generalizing t
  · refine this (t := t + ⌈s - t⌉) ?_ (by linarith [Int.le_ceil (s - t)])
    rw [h.isDiagram.apply_add_intCast, hc']
  -- the last crossing before it with the value of the first one
  set T : Set ℝ := Icc s t ∩ Fin.append x y i ⁻¹' (M.point '' {c₁ | f c = f c₁})
  have hT : IsCompact T :=
    isCompact_Icc.inter_right (((toFinite _).image M.point).isClosed.preimage hcont)
  obtain ⟨s₁, ⟨hs₁, c₁, hc₁, he₁⟩, hmax⟩ := hT.exists_isGreatest
    ⟨s, ⟨le_rfl, hst⟩, c, rfl, hc.symm⟩
  obtain rfl | hlt := hs₁.2.eq_or_lt
  · rwa [← M.injective (he₁.trans hc')]
  obtain ⟨k, ⟨hi, l, hl⟩, hdir⟩ := M.exists_dart (o := o) h he₁.symm (abs_one (α := ℝ))
  have hray (u : ℝ) : M.ray o (c₁, k) u = Fin.append x y i (s₁ + u) := by
    rw [M.ray_eq, hdir, one_mul, hl, ← hi, add_right_comm, h.isDiagram.apply_add_intCast]
  have h0 := M.len_pos (c₁, k)
  by_cases hle : s₁ + M.len (c₁, k) ≤ t
  · have h2 := hmax ⟨⟨by linarith [hs₁.1], hle⟩, _, hc₁.trans (hf _ hi.symm hdir).symm,
      (M.ray_len (c₁, k)).symm.trans (hray _)⟩
    linarith
  · exact (M.ray_ne (c₁, k) (t - s₁) (by linarith) (by linarith) c' (by
      rw [hray, add_sub_cancel, hc'])).elim

/-- Crossings of one curve are joined by the edges of the map. -/
theorem circleSetoid_of_append_eq [Finite C] [T2Space F] {i : Fin (m + n)} {s t : ℝ} {c c' : C}
    (hc : Fin.append x y i s = M.point c) (hc' : Fin.append x y i t = M.point c') :
    circleSetoid M.e (fun d => (d.1, d.2 + 1)) (c, 0) (c', 0) := by
  set S := circleSetoid M.e fun d => (d.1, d.2 + 1)
  refine Quotient.exact (s := S) (M.eq_of_append_eq h (f := fun c => Quotient.mk S (c, 0))
    (fun d _ _ => Quotient.sound ?_) hc hc')
  exact S.trans' (rel_crossing M.e _)
    (S.trans' (S.symm' (circleSetoid_apply_left M.e _ d)) (S.symm' (rel_crossing M.e d)))

end

/-- **The map of two curves** is connected. -/
theorem circleSetoid_eq_top [Finite C] [T2Space F] {x y : Fin 1 → ℝ → F} (M : CrossingMap o x y C)
    (h : IsTransversePair x y) : circleSetoid M.e (fun d => (d.1, d.2 + 1)) = ⊤ := by
  have h1 (c : C) : Fin.append x y (Fin.castAdd 1 0) (M.upper c).2 = M.point c := by
    rw [Fin.append_left, Subsingleton.elim 0 (M.upper c).1]
    rfl
  refine Setoid.eq_top_iff.2 fun d d' => ?_
  exact Setoid.trans' _ (Setoid.symm' _ (rel_crossing M.e d)) (Setoid.trans' _
    (M.circleSetoid_of_append_eq h (h1 d.1) (h1 d'.1)) (rel_crossing M.e d'))

end FurtherProofs.ClosedPositivity.CrossingMap

end
