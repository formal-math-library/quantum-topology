/-
The darts of two transverse systems of curves.
-/
import Canon.Lemmas.FurtherProofs.ClosedPositivity.CrossingMap

/-!
# The darts of two transverse systems of curves

A dart of a crossing of two systems of curves is a time of one of the curves with a direction.  Two
darts with the same curve, time and direction are equal, and every point of a curve which has a
crossing lies on one half of the edge of a dart, which is unique up to the ends of the edges.

## Main results

* `FurtherProofs.ClosedPositivity.IsTransversePair.isDiagram`
* `FurtherProofs.ClosedPositivity.CrossingMap.eq_or_eq_of_ray_eq`
* `FurtherProofs.ClosedPositivity.CrossingMap.exists_ray_eq`
-/

open scoped Manifold ContDiff
open Set Surface Goldman

noncomputable section

namespace FurtherProofs.ClosedPositivity

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {m n : ℕ} {x : Fin m → ℝ → F} {y : Fin n → ℝ → F}

/-- Every dart is one of four. -/
theorem dart_cases (k : ZMod 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  decide +revert

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The two systems together are a diagram. -/
theorem IsTransversePair.isDiagram (h : IsTransversePair x y) :
    IsDiagram (𝓡∂ 2) (Fin.append x y) := by
  have hne : ∀ {k : ℕ} {z : Fin k → ℝ → F}, IsCurveSystem z → ∀ i t,
      pathVelocity (𝓡∂ 2) (z i) t ≠ 0 := by
    intro k z hz i t h0
    refine hz.mfderiv_ne_zero i t ?_
    have h1 : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (z i) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) = 0 :=
      ContinuousLinearMap.ext_ring h0
    exact h1
  refine ⟨fun i => ?_, fun i => ?_, fun i t => ?_, fun i t => ?_, ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact h.left.contMDiff i
    · rw [Fin.append_right]; exact h.right.contMDiff j
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact h.left.periodic i
    · rw [Fin.append_right]; exact h.right.periodic j
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hne h.left i t
    · rw [Fin.append_right]; exact hne h.right j t
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact h.left.isInteriorPoint i t
    · rw [Fin.append_right]; exact h.right.isInteriorPoint j t
  · intro i t j t'
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro heq hs
    · obtain ⟨rfl, k, hk⟩ := h.left.eq_imp i j t t' heq
      exact absurd ⟨rfl, k, hk⟩ hs
    · exact h.transverse i t j t' heq
    · exact LinearIndependent.pair_symm_iff.1 (h.transverse j t' i t heq.symm)
    · obtain ⟨rfl, k, hk⟩ := h.right.eq_imp i j t t' heq
      exact absurd ⟨rfl, k, hk⟩ hs
  · intro i t j t' l t''
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro heq heq' hs
    all_goals
      have key : ∀ {k k' : ℕ} {z : Fin k → ℝ → F} (_ : IsCurveSystem z) (f : Fin k → Fin k')
          {i j : Fin k} {t t' : ℝ}, z i t = z j t' → SameParam (f i) t (f j) t' :=
        fun hz f _ _ _ _ he => ⟨congrArg f (hz.eq_imp _ _ _ _ he).1, (hz.eq_imp _ _ _ _ he).2⟩
      first
        | exact Or.inl (key h.left _ heq')
        | exact Or.inl (key h.right _ heq')
        | exact Or.inr (key h.left _ (heq.symm.trans heq'))
        | exact Or.inr (key h.right _ (heq.symm.trans heq'))
        | exact absurd (key h.left _ heq) hs
        | exact absurd (key h.right _ heq) hs

/-! ### Darts as times with a direction -/

variable {C : Type*} {o : Manifold.Orientation (𝓡∂ 2) F}

namespace Crossings

/-- The curve of a dart, in the two systems together. -/
def idx (K : Crossings x y C) (d : C × ZMod 4) : Fin (m + n) :=
  (![Fin.castAdd n (K.upper d.1).1, Fin.natAdd m (K.lower d.1).1, Fin.castAdd n (K.upper d.1).1,
    Fin.natAdd m (K.lower d.1).1] : Fin 4 → Fin (m + n)) d.2

/-- The time of a dart on its curve. -/
def time (K : Crossings x y C) (d : C × ZMod 4) : ℝ :=
  (![(K.upper d.1).2, (K.lower d.1).2, (K.upper d.1).2, (K.lower d.1).2] : Fin 4 → ℝ) d.2

/-- The direction of a dart on its curve, `1` or `-1`. -/
def dir (o : Manifold.Orientation (𝓡∂ 2) F) (K : Crossings x y C) (d : C × ZMod 4) : ℝ :=
  (![1, K.sign o d.1, -1, -K.sign o d.1] : Fin 4 → ℝ) d.2

variable (K : Crossings x y C)

/-- A dart leaves its crossing along its curve, in its direction. -/
theorem ray_eq (d : C × ZMod 4) (u : ℝ) :
    K.ray o d u = Fin.append x y (K.idx d) (K.time d + K.dir o d * u) := by
  obtain ⟨c, k⟩ := d
  rcases dart_cases k with rfl | rfl | rfl | rfl
  · show x _ _ = Fin.append x y (Fin.castAdd n _) (_ + 1 * u)
    rw [Fin.append_left, one_mul]
    rfl
  · show y _ _ = Fin.append x y (Fin.natAdd m _) _
    rw [Fin.append_right]
    rfl
  · show x _ _ = Fin.append x y (Fin.castAdd n _) (_ + -1 * u)
    rw [Fin.append_left, neg_one_mul, sub_eq_add_neg]
    rfl
  · show y _ _ = Fin.append x y (Fin.natAdd m _) (_ + -_ * u)
    rw [Fin.append_right, neg_mul, ← sub_eq_add_neg]
    rfl

/-- A direction is `1` or `-1`. -/
theorem abs_dir (d : C × ZMod 4) : |K.dir o d| = 1 := by
  have h : |K.sign o d.1| = 1 := abs_crossSign o _ _ _
  obtain ⟨c, k⟩ := d
  rcases dart_cases k with rfl | rfl | rfl | rfl
  · exact abs_one
  · exact h
  · exact (abs_neg 1).trans abs_one
  · exact (abs_neg _).trans h

/-- Darts begin at their crossing. -/
theorem ray_zero (d : C × ZMod 4) : K.ray o d 0 = K.point d.1 := by
  obtain ⟨c, k⟩ := d
  rcases dart_cases k with rfl | rfl | rfl | rfl
  · exact congrArg (x _) (add_zero _)
  · exact (congrArg (y _) (by rw [mul_zero, add_zero])).trans (K.meet c).symm
  · exact congrArg (x _) (sub_zero _)
  · exact (congrArg (y _) (by rw [mul_zero, sub_zero])).trans (K.meet c).symm

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A point at two different times of the two systems is a crossing. -/
theorem exists_point_eq (h : IsTransversePair x y) {i j : Fin (m + n)} {t t' : ℝ}
    (heq : Fin.append x y i t = Fin.append x y j t') (hs : ¬ SameParam i t j t') :
    ∃ c, K.point c = Fin.append x y i t := by
  revert heq hs
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [Fin.append_left, Fin.append_right] <;> intro heq hs
  · exact absurd ⟨congrArg _ (h.left.eq_imp _ _ _ _ heq).1, (h.left.eq_imp _ _ _ _ heq).2⟩ hs
  · exact K.exists_eq _ _ _ _ heq
  · exact heq ▸ K.exists_eq _ _ _ _ heq.symm
  · exact absurd ⟨congrArg _ (h.right.eq_imp _ _ _ _ heq).1, (h.right.eq_imp _ _ _ _ heq).2⟩ hs

/-- A dart is determined by its curve, time and direction. -/
theorem dart_ext (h : IsTransversePair x y) {d d' : C × ZMod 4}
    (hs : SameParam (K.idx d) (K.time d) (K.idx d') (K.time d')) (hd : K.dir o d = K.dir o d') :
    d = d' := by
  have h1 := h.isDiagram.apply_eq_of_sameParam hs
  have h2 : K.point d.1 = K.point d'.1 := by
    rw [← K.ray_zero (o := o) d, ← K.ray_zero (o := o) d', ray_eq, ray_eq, mul_zero, mul_zero,
      add_zero, add_zero, h1]
  obtain ⟨c, k⟩ := d
  obtain ⟨c', k'⟩ := d'
  obtain rfl : c = c' := K.injective h2
  have hσ : K.sign o c ≠ 0 := fun h0 => by
    have := abs_crossSign o (K.point c) (pathVelocity (𝓡∂ 2) (x (K.upper c).1) (K.upper c).2)
      (pathVelocity (𝓡∂ 2) (y (K.lower c).1) (K.lower c).2)
    rw [← sign, h0] at this
    simp at this
  have hi := congrArg Fin.val hs.1
  have hlt := (K.upper c).1.isLt
  rcases dart_cases k with rfl | rfl | rfl | rfl <;>
    rcases dart_cases k' with rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | exact absurd (show ((K.upper c).1 : ℕ) = m + (K.lower c).1 from hi) (by omega)
      | exact absurd (show m + (K.lower c).1 = ((K.upper c).1 : ℕ) from hi) (by omega)
      | exact absurd (show (1 : ℝ) = -1 from hd) (by norm_num)
      | exact absurd (show (-1 : ℝ) = 1 from hd) (by norm_num)
      | exact absurd (self_eq_neg.1 (show K.sign o c = -K.sign o c from hd)) hσ
      | exact absurd (self_eq_neg.1 (show -K.sign o c = K.sign o c from hd).symm) hσ

/-- Both directions of both curves through a crossing are darts. -/
theorem exists_dart (h : IsTransversePair x y) {c : C} {i : Fin (m + n)} {t : ℝ}
    (hc : Fin.append x y i t = K.point c) {ε : ℝ} (hε : |ε| = 1) :
    ∃ k : ZMod 4, SameParam i t (K.idx (c, k)) (K.time (c, k)) ∧ K.dir o (c, k) = ε := by
  have hσ : |K.sign o c| = 1 := abs_crossSign o _ _ _
  revert hc
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    intro hc
    have h1 := h.left.eq_imp _ _ _ _ hc
    have hs : SameParam (Fin.castAdd n i) t (Fin.castAdd n (K.upper c).1) (K.upper c).2 :=
      ⟨congrArg _ h1.1, h1.2⟩
    rcases (abs_eq zero_le_one).1 hε with rfl | rfl
    · exact ⟨0, hs, rfl⟩
    · exact ⟨2, hs, rfl⟩
  · rw [Fin.append_right]
    intro hc
    have h1 := h.right.eq_imp _ _ _ _ (hc.trans (K.meet c))
    have hs : SameParam (Fin.natAdd m j) t (Fin.natAdd m (K.lower c).1) (K.lower c).2 :=
      ⟨congrArg _ h1.1, h1.2⟩
    rcases (abs_eq_abs (a := ε) (b := K.sign o c)).1 (hε.trans hσ.symm) with rfl | rfl
    · exact ⟨1, hs, rfl⟩
    · exact ⟨3, hs, rfl⟩

end Crossings

/-! ### Edges -/

namespace CrossingMap

variable (M : CrossingMap o x y C)

/-- Inside an edge the curve has no other time with the same point. -/
theorem sameParam_of_ray_eq (h : IsTransversePair x y) {d : C × ZMod 4} {u : ℝ} (hu : 0 < u)
    (hu' : u < M.len d) {i : Fin (m + n)} {t : ℝ} (heq : M.ray o d u = Fin.append x y i t) :
    SameParam (M.idx d) (M.time d + M.dir o d * u) i t := by
  by_contra hs
  rw [M.ray_eq] at heq
  obtain ⟨c, hc⟩ := M.exists_point_eq h heq hs
  exact M.ray_ne d u hu hu' c ((M.ray_eq d u).trans hc.symm)

/-- The two ends of an edge lie on the same curve, and their darts have opposite directions. -/
theorem idx_e_and_dir_e (h : IsTransversePair x y) (d : C × ZMod 4) :
    M.idx (M.e d) = M.idx d ∧ M.dir o (M.e d) = -M.dir o d := by
  set δ := min (M.len d / 4) (1 / 8) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith [M.len_pos d]) (by norm_num)
  have hδ1 : δ ≤ M.len d / 4 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 8 := min_le_right _ _
  have key : ∀ u, 0 < u → u < M.len d → SameParam (M.idx d)
      (M.time d + M.dir o d * (M.len d - u)) (M.idx (M.e d))
      (M.time (M.e d) + M.dir o (M.e d) * u) := fun u h0 h1 => by
    refine M.sameParam_of_ray_eq h (by linarith) (by linarith) ?_
    rw [← M.ray_eq, M.ray_e]
  obtain ⟨hi, k, hk⟩ := key δ hδ0 (by linarith)
  obtain ⟨-, l, hl⟩ := key (2 * δ) (by linarith) (by linarith)
  refine ⟨hi.symm, ?_⟩
  have h1 : ((l - k : ℤ) : ℝ) = (M.dir o (M.e d) + M.dir o d) * δ := by
    push_cast
    linarith
  have h2 : |((l - k : ℤ) : ℝ)| < 1 := by
    rw [h1, abs_mul, abs_of_pos hδ0]
    have h3 := abs_add_le (M.dir o (M.e d)) (M.dir o d)
    rw [M.abs_dir, M.abs_dir] at h3
    nlinarith
  have h3 : l - k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [h3, Int.cast_zero] at h1
  linarith [(mul_eq_zero.1 h1.symm).resolve_right hδ0.ne']

/-- The two ends of an edge see the same length. -/
theorem len_e (d : C × ZMod 4) : M.len (M.e d) = M.len d := by
  have key : ∀ d, M.len d ≤ M.len (M.e d) := fun d => by
    by_contra hlt
    push Not at hlt
    have h1 : M.ray o (M.e d) (M.len (M.e d)) = M.point d.1 := by
      have h2 := M.ray_e (M.e d) 0
      rw [sub_zero, M.e_e, M.ray_zero] at h2
      exact h2.symm
    rw [M.ray_e] at h1
    exact M.ray_ne d _ (by linarith) (by linarith [M.len_pos (M.e d)]) _ h1
  exact ((key (M.e d)).trans_eq (congrArg M.len (M.e_e d))).antisymm (key d)

/-- A dart ends at the crossing of the other end of its edge. -/
theorem ray_len (d : C × ZMod 4) : M.ray o d (M.len d) = M.point (M.e d).1 := by
  rw [← M.ray_zero (o := o) (M.e d), M.ray_e, sub_zero]

/-- **Edges meet at their ends only.**  A point inside two edges lies on one edge, seen from the
same end or from the two ends. -/
theorem eq_or_eq_of_ray_eq (h : IsTransversePair x y) {d d' : C × ZMod 4} {u u' : ℝ} (hu : 0 < u)
    (hu1 : u < M.len d) (hu' : 0 < u') (hu1' : u' < M.len d')
    (heq : M.ray o d u = M.ray o d' u') :
    (d' = d ∧ u' = u) ∨ (d' = M.e d ∧ u' = M.len d - u) := by
  -- the case of equal directions
  have key : ∀ {d d' : C × ZMod 4} {u u' : ℝ}, 0 < u → u < M.len d → 0 < u' → u' ≤ u →
      M.ray o d u = M.ray o d' u' → M.dir o d = M.dir o d' → d' = d ∧ u' = u := by
    intro d d' u u' hu hu1 hu' hle heq hd
    have hs := M.sameParam_of_ray_eq h hu hu1 (heq.trans (M.ray_eq d' u'))
    obtain ⟨hi, k, hk⟩ := hs
    have hs' : SameParam (M.idx d) (M.time d + M.dir o d * (u - u')) (M.idx d') (M.time d') :=
      ⟨hi, k, by rw [← hd] at hk; linarith⟩
    have h1 : M.ray o d (u - u') = M.point d'.1 := by
      rw [M.ray_eq, ← h.isDiagram.apply_eq_of_sameParam hs', ← M.ray_zero (o := o), M.ray_eq,
        mul_zero, add_zero]
    have h2 : u = u' := by
      by_contra hne
      exact M.ray_ne d _ (sub_pos.2 (lt_of_le_of_ne hle (Ne.symm hne))) (by linarith) _ h1
    subst h2
    rw [sub_self, mul_zero, add_zero] at hs'
    exact ⟨(M.dart_ext h hs' hd).symm, rfl⟩
  have key' : ∀ {d d' : C × ZMod 4} {u u' : ℝ}, 0 < u → u < M.len d → 0 < u' → u' < M.len d' →
      M.ray o d u = M.ray o d' u' → M.dir o d = M.dir o d' → d' = d ∧ u' = u := by
    intro d d' u u' hu hu1 hu' hu1' heq hd
    rcases le_total u' u with hle | hle
    · exact key hu hu1 hu' hle heq hd
    · obtain ⟨h1, h2⟩ := key hu' hu1' hu hle heq.symm hd.symm
      exact ⟨h1.symm, h2.symm⟩
  rcases (abs_eq_abs (a := M.dir o d') (b := M.dir o d)).1
    ((M.abs_dir d').trans (M.abs_dir d).symm) with hd | hd
  · exact Or.inl (key' hu hu1 hu' hu1' heq hd.symm)
  · refine Or.inr ((key' (d := M.e d) (u := M.len d - u) (by linarith) ?_ hu' hu1' ?_ ?_))
    · rw [M.len_e]; linarith
    · rw [M.ray_e, sub_sub_cancel, heq]
    · rw [(M.idx_e_and_dir_e h d).2, hd]

/-- **Half edges cover the curves.**  A point of a curve with a crossing lies on one half of an
edge. -/
theorem exists_ray_eq [Finite C] [T2Space F] (h : IsTransversePair x y) {i : Fin (m + n)} {c : C}
    {s : ℝ} (hc : Fin.append x y i s = M.point c) (t : ℝ) :
    ∃ d u, 0 ≤ u ∧ u ≤ M.len d / 2 ∧ M.ray o d u = Fin.append x y i t := by
  have hcont := (h.isDiagram.contMDiff i).continuous
  -- the last crossing before the given time
  set T : Set ℝ := Icc (t - 1) t ∩ Fin.append x y i ⁻¹' range M.point with hT
  have hTc : IsCompact T :=
    isCompact_Icc.inter_right ((finite_range M.point).isClosed.preimage hcont)
  have hTn : T.Nonempty := by
    refine ⟨s + ⌊t - s⌋, ⟨?_, ?_⟩, c, ?_⟩
    · linarith [Int.lt_floor_add_one (t - s)]
    · linarith [Int.floor_le (t - s)]
    · rw [h.isDiagram.apply_add_intCast, hc]
  obtain ⟨s₀, ⟨hs₀, c₀, hc₀⟩, hmax⟩ := hTc.exists_isGreatest hTn
  obtain ⟨k, hk, hdir⟩ := M.exists_dart (o := o) h hc₀.symm (abs_one (α := ℝ))
  have hray : ∀ u, M.ray o (c₀, k) u = Fin.append x y i (s₀ + u) := fun u => by
    obtain ⟨hi, l, hl⟩ := hk
    rw [M.ray_eq, hdir, one_mul, hl, ← hi, add_right_comm, h.isDiagram.apply_add_intCast]
  have hlt : t - s₀ < M.len (c₀, k) := by
    by_contra hle
    push Not at hle
    have h0 := M.len_pos (c₀, k)
    have h1 := hmax ⟨⟨by linarith [hs₀.1], by linarith⟩, _, (M.ray_len (c₀, k)).symm.trans (hray _)⟩
    linarith
  rcases le_total (t - s₀) (M.len (c₀, k) / 2) with hle | hle
  · exact ⟨_, _, sub_nonneg.2 hs₀.2, hle, by rw [hray, add_sub_cancel]⟩
  · refine ⟨M.e (c₀, k), M.len (c₀, k) - (t - s₀), by linarith, by rw [M.len_e]; linarith, ?_⟩
    rw [M.ray_e, sub_sub_cancel, hray, add_sub_cancel]

end CrossingMap

end FurtherProofs.ClosedPositivity
