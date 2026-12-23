/-
Two transverse systems of curves draw a map.
-/
import Canon.Lemmas.FurtherProofs.ClosedPositivity.Darts

/-!
# The map drawn by two transverse systems of curves

Two transverse systems of simple closed curves have finitely many common points, and from every
dart the curve runs to a next crossing.  So they draw a map on the surface.

## Main results

* `FurtherProofs.ClosedPositivity.IsTransversePair.exists_crossings`
* `FurtherProofs.ClosedPositivity.Crossings.exists_crossingMap`
* `FurtherProofs.ClosedPositivity.IsTransversePair.exists_crossingMap`
-/

open scoped Manifold ContDiff
open Set Surface Goldman

noncomputable section

namespace FurtherProofs.ClosedPositivity

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {m n : ℕ} {x : Fin m → ℝ → F} {y : Fin n → ℝ → F}
  {C : Type*} {o : Manifold.Orientation (𝓡∂ 2) F}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The curves of both systems are simple. -/
theorem IsTransversePair.exists_eq_add (h : IsTransversePair x y) {i : Fin (m + n)} {t t' : ℝ}
    (heq : Fin.append x y i t = Fin.append x y i t') : ∃ k : ℤ, t' = t + k := by
  revert heq
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact fun heq => (h.left.eq_imp _ _ _ _ heq).2
  · rw [Fin.append_right]
    exact fun heq => (h.right.eq_imp _ _ _ _ heq).2

/-- Two transverse systems have finitely many crossings. -/
theorem IsTransversePair.exists_crossings [T2Space F] (h : IsTransversePair x y) :
    ∃ k : ℕ, Nonempty (Crossings x y (Fin k)) := by
  set P : Set F := {p | ∃ (q : Fin m × ℝ) (r : Fin n × ℝ), x q.1 q.2 = p ∧ y r.1 r.2 = p} with hP
  have hfin : P.Finite := by
    refine (finite_iUnion fun q : Fin m × Fin n => (h.isDiagram.finite_meetings (Fin.castAdd n q.1)
      (Fin.natAdd m q.2) 0 1).image fun r => x q.1 r.1).subset ?_
    rintro p ⟨⟨i, t⟩, ⟨j, t'⟩, rfl, hp⟩
    have e1 : ∀ {k : ℕ} {z : Fin k → ℝ → F} (_ : IsCurveSystem z) i t, z i (Int.fract t) = z i t :=
      fun hz i t => by simpa [Int.self_sub_floor] using (hz.periodic i).sub_int_mul_eq (x := t) ⌊t⌋
    refine mem_iUnion.2 ⟨(i, j), (Int.fract t, Int.fract t'), ⟨⟨⟨Int.fract_nonneg _,
      (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, ?_, ?_⟩,
      e1 h.left i t⟩
    · rw [Fin.append_left, Fin.append_right, e1 h.left, e1 h.right]
      exact hp.symm
    · rintro ⟨h1, -⟩
      have := congrArg Fin.val h1
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
  have := hfin.to_subtype
  obtain ⟨k, ⟨f⟩⟩ := Finite.exists_equiv_fin P
  have hex : ∀ c, ∃ (q : Fin m × ℝ) (r : Fin n × ℝ), x q.1 q.2 = (f.symm c : F) ∧
      y r.1 r.2 = (f.symm c : F) := fun c => (f.symm c).2
  choose q r hq hr using hex
  refine ⟨k, ⟨⟨q, r, fun c => (hq c).trans (hr c).symm, fun c c' hc => ?_, fun i t j t' hp => ?_⟩⟩⟩
  · exact f.symm.injective (Subtype.ext ((hq c).symm.trans (hc.trans (hq c'))))
  · exact ⟨f ⟨x i t, (i, t), (j, t'), rfl, hp.symm⟩, by rw [hq, f.symm_apply_apply]⟩

/-- **The map of two transverse systems.**  From every dart the curve runs to a next crossing. -/
theorem Crossings.exists_crossingMap [Finite C] (h : IsTransversePair x y) (K : Crossings x y C)
    (o : Manifold.Orientation (𝓡∂ 2) F) : ∃ M : CrossingMap o x y C, M.toCrossings = K := by
  have hdir : ∀ d, K.dir o d = 1 ∨ K.dir o d = -1 := fun d =>
    (abs_eq zero_le_one).1 (K.abs_dir d)
  -- the first crossing on the way
  have hex : ∀ d, ∃ l ∈ {u | u ∈ Ioc (0 : ℝ) 1 ∧ K.ray o d u ∈ range K.point},
      ∀ u ∈ {u | u ∈ Ioc (0 : ℝ) 1 ∧ K.ray o d u ∈ range K.point}, l ≤ u := by
    intro d
    refine Set.exists_min_image _ id ?_ ⟨1, ⟨one_pos, le_rfl⟩, d.1, ?_⟩
    · refine (finite_iUnion fun c : C => Set.Subsingleton.finite
        (s := {u | u ∈ Ioc (0 : ℝ) 1 ∧ K.ray o d u = K.point c}) ?_).subset ?_
      · rintro u ⟨hu, hc⟩ u' ⟨hu', hc'⟩
        obtain ⟨k, hk⟩ := h.exists_eq_add (i := K.idx d) (t := K.time d + K.dir o d * u)
          (t' := K.time d + K.dir o d * u') (by rw [← K.ray_eq, ← K.ray_eq, hc, hc'])
        have h1 : |(k : ℝ)| < 1 := by
          have h2 : (k : ℝ) = K.dir o d * (u' - u) := by linarith
          rw [h2, abs_mul, K.abs_dir, one_mul, abs_lt]
          constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2]
        have h2 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
        rw [h2, Int.cast_zero, add_zero, add_right_inj] at hk
        rcases hdir d with h3 | h3 <;> rw [h3] at hk <;> linarith
      · rintro u ⟨hu, c, hc⟩
        exact mem_iUnion.2 ⟨c, hu, hc.symm⟩
    · have h1 := h.isDiagram.apply_add_intCast (K.idx d) (K.time d)
      rw [← K.ray_zero (o := o) d, K.ray_eq, K.ray_eq, mul_zero, add_zero, mul_one]
      rcases hdir d with h3 | h3 <;> rw [h3]
      · exact_mod_cast (h1 1).symm
      · exact_mod_cast (h1 (-1)).symm
  choose len hlen hmin using hex
  choose c' hc' using fun d => (hlen d).2
  have hend : ∀ d, ∃ k : ZMod 4, SameParam (K.idx d) (K.time d + K.dir o d * len d)
      (K.idx (c' d, k)) (K.time (c' d, k)) ∧ K.dir o (c' d, k) = -K.dir o d := fun d =>
    K.exists_dart h (by rw [← K.ray_eq, hc']) (by rw [abs_neg, K.abs_dir])
  choose k hk hkd using hend
  set e : C × ZMod 4 → C × ZMod 4 := fun d => (c' d, k d) with he
  have hray : ∀ d u, K.ray o (e d) u = K.ray o d (len d - u) := fun d u => by
    obtain ⟨hi, l, hl⟩ := hk d
    rw [K.ray_eq, K.ray_eq, hkd, hl, ← hi, add_right_comm, h.isDiagram.apply_add_intCast]
    exact congrArg _ (by ring)
  have hne : ∀ d u, 0 < u → u < len d → ∀ c, K.ray o d u ≠ K.point c := fun d u h0 h1 c hc =>
    absurd (hmin d u ⟨⟨h0, h1.le.trans (hlen d).1.2⟩, c, hc.symm⟩) (not_le.2 h1)
  have hle : ∀ d, len (e d) = len d := fun d => by
    refine le_antisymm (hmin _ _ ⟨(hlen d).1, d.1, ?_⟩) ?_
    · rw [hray, sub_self, K.ray_zero]
    · by_contra hlt
      push Not at hlt
      refine hne d (len d - len (e d)) (sub_pos.2 hlt) (by linarith [(hlen (e d)).1.1])
        (c' (e d)) ?_
      rw [← hray, hc']
  have hee : Function.Involutive e := fun d => by
    refine K.dart_ext h (o := o) ?_ (by rw [hkd, hkd, neg_neg])
    refine SameParam.symm ?_
    obtain ⟨hi, l, hl⟩ := hk d
    obtain ⟨hi', l', hl'⟩ := hk (e d)
    refine ⟨hi.trans hi', l + l', ?_⟩
    rw [hl', hkd, hle, hl]
    push_cast
    ring
  exact ⟨⟨K, e, len, hee, fun d => (hlen d).1.1, hray, hne⟩, rfl⟩

/-- Two transverse systems of simple closed curves of an oriented surface draw a map. -/
theorem IsTransversePair.exists_crossingMap [T2Space F] (h : IsTransversePair x y)
    (o : Manifold.Orientation (𝓡∂ 2) F) : ∃ k : ℕ, Nonempty (CrossingMap o x y (Fin k)) := by
  obtain ⟨k, ⟨K⟩⟩ := h.exists_crossings
  obtain ⟨M, -⟩ := K.exists_crossingMap h o
  exact ⟨k, ⟨M⟩⟩

end FurtherProofs.ClosedPositivity
