/-
Segments between two edges of a face of a tetrahedron.
-/
import Canon.Lemmas.NormalSurface.GluingPieces

/-!
# Segments between two edges of a face

A segment between inner points of two edges of a face of the tetrahedron is an embedded path, and it
is the zero set, in this face, of an affine function.  So such zero sets are arcs.
-/

namespace Published3

open NormalSurface

/-- A sum over the four corners, which are listed in any order. -/
theorem sum_corners {a b c d : Fin 4} (h : [a, b, c, d].Nodup) (w : Fin 4 → ℝ) :
    ∑ i, w i = w a + w b + w c + w d := by
  have : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by revert a b c d; decide
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rw [this, Finset.sum_insert (by simp; tauto), Finset.sum_insert (by simp; tauto),
    Finset.sum_insert (by simp; tauto), Finset.sum_singleton]
  ring

/-- The segment between inner points of the edges `b c` and `b d` as an embedded path, which runs
through the inside of the face with the corners `b`, `c` and `d`. -/
theorem exists_path_segment {a b c d : Fin 4} (h : [a, b, c, d].Nodup) {p q : stdSimplex ℝ (Fin 4)}
    (hp : ∀ i, (p : Fin 4 → ℝ) i = 0 ↔ i = a ∨ i = d)
    (hq : ∀ i, (q : Fin 4 → ℝ) i = 0 ↔ i = a ∨ i = c) :
    ∃ γ : C(unitInterval, stdSimplex ℝ (Fin 4)), Function.Injective γ ∧
      Set.range γ = {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) ∈ segment ℝ (p : Fin 4 → ℝ) q} ∧
      γ 0 = p ∧ γ 1 = q ∧ ∀ t ∈ Set.Ioo 0 1, ∀ i, (γ t : Fin 4 → ℝ) i = 0 ↔ i = a := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  have hpq : (p : Fin 4 → ℝ) ≠ q := fun e =>
    ((hp c).1 ((congr_fun e c).trans ((hq c).2 (.inr rfl)))).elim (Ne.symm h.1.2.1) h.2.2.1
  let f (t : ℝ) : Fin 4 → ℝ := AffineMap.lineMap (p : Fin 4 → ℝ) (q : Fin 4 → ℝ) t
  have hf (t : unitInterval) : f t ∈ stdSimplex ℝ (Fin 4) :=
    (convex_stdSimplex ℝ (Fin 4)).lineMap_mem p.2 q.2 t.2
  refine ⟨⟨fun t => ⟨f t, hf t⟩, (AffineMap.lineMap_continuous.comp
      continuous_subtype_val).subtype_mk _⟩, fun s t e => Subtype.ext
      (AffineMap.lineMap_injective ℝ hpq (congrArg Subtype.val e)), Set.ext fun x => ?_,
    Subtype.ext (AffineMap.lineMap_apply_zero _ _), Subtype.ext (AffineMap.lineMap_apply_one _ _),
    fun t ht i => ?_⟩
  · rw [Set.mem_ofPred_eq, segment_eq_image_lineMap]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, t.2, congrArg Subtype.val ht⟩,
      fun ⟨t, ht, hx⟩ => ⟨⟨t, ht⟩, Subtype.ext hx⟩⟩
  · have h0 : 0 < (t : ℝ) := ht.1
    have h1 : 0 < 1 - (t : ℝ) := sub_pos.2 ht.2
    have hpi : 0 ≤ (p : Fin 4 → ℝ) i := p.2.1 i
    have hqi : 0 ≤ (q : Fin 4 → ℝ) i := q.2.1 i
    have hfi : f t i = (1 - t) * (p : Fin 4 → ℝ) i + t * (q : Fin 4 → ℝ) i := by
      simp [f, AffineMap.lineMap_apply_module]
    change f t i = 0 ↔ _
    rw [hfi, add_eq_zero_iff_of_nonneg (mul_nonneg h1.le hpi) (mul_nonneg h0.le hqi),
      mul_eq_zero_iff_left h1.ne', mul_eq_zero_iff_left h0.ne', hp, hq, ← or_and_left]
    exact or_iff_left fun e => h.2.2.1 (e.2.symm.trans e.1)

/-- The segment between inner points of the edges `b c` and `b d` is the zero set, in the face with
the corners `b`, `c` and `d`, of an affine function that vanishes at these two points but not at
`b`. -/
theorem mem_segment_iff {a b c d : Fin 4} (h : [a, b, c, d].Nodup) {p q : stdSimplex ℝ (Fin 4)}
    (hp : ∀ i, (p : Fin 4 → ℝ) i = 0 ↔ i = a ∨ i = d)
    (hq : ∀ i, (q : Fin 4 → ℝ) i = 0 ↔ i = a ∨ i = c) {v : Fin 4 → ℝ} (hb : v b ≠ 0)
    (hvp : affineValue v p = 0) (hvq : affineValue v q = 0) (x : stdSimplex ℝ (Fin 4)) :
    (x : Fin 4 → ℝ) ∈ segment ℝ (p : Fin 4 → ℝ) q ↔
      (x : Fin 4 → ℝ) a = 0 ∧ affineValue v x = 0 := by
  have hpa := (hp a).2 (.inl rfl)
  have hpd := (hp d).2 (.inr rfl)
  have hqa := (hq a).2 (.inl rfl)
  have hqc := (hq c).2 (.inr rfl)
  constructor
  · rintro ⟨α, β, -, -, -, hx⟩
    simp only [affineValue, ← hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, mul_left_comm _ α, mul_left_comm _ β, ← Finset.mul_sum] at hvp hvq ⊢
    rw [hpa, hqa, hvp, hvq]
    simp
  · rintro ⟨hxa, hx⟩
    have h' := h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h'
    have hpc : (p : Fin 4 → ℝ) c ≠ 0 := fun e => ((hp c).1 e).elim (Ne.symm h'.1.2.1) h'.2.2.1
    have hqd : (q : Fin 4 → ℝ) d ≠ 0 := fun e =>
      ((hq d).1 e).elim (Ne.symm h'.1.2.2) (Ne.symm h'.2.2.1)
    obtain ⟨α, hα, hα'⟩ : ∃ α, 0 ≤ α ∧ (x : Fin 4 → ℝ) c = (p : Fin 4 → ℝ) c * α :=
      ⟨_, div_nonneg (x.2.1 c) (p.2.1 c), (mul_div_cancel₀ _ hpc).symm⟩
    obtain ⟨β, hβ, hβ'⟩ : ∃ β, 0 ≤ β ∧ (x : Fin 4 → ℝ) d = (q : Fin 4 → ℝ) d * β :=
      ⟨_, div_nonneg (x.2.1 d) (q.2.1 d), (mul_div_cancel₀ _ hqd).symm⟩
    have hs (y : stdSimplex ℝ (Fin 4)) := (sum_corners h y).symm.trans y.2.2
    have hv (y : stdSimplex ℝ (Fin 4)) := sum_corners h fun i => v i * (y : Fin 4 → ℝ) i
    have hxb : (x : Fin 4 → ℝ) b = α * (p : Fin 4 → ℝ) b + β * (q : Fin 4 → ℝ) b := by
      refine mul_left_cancel₀ hb ?_
      rw [affineValue, hv] at hvp hvq hx
      rw [hpa, hpd] at hvp
      rw [hqa, hqc] at hvq
      rw [hxa, hα', hβ'] at hx
      linear_combination hx - α * hvp - β * hvq
    refine ⟨α, β, hα, hβ, ?_, ?_⟩
    · have h1 := hs x
      have h2 := hs p
      have h3 := hs q
      rw [hpa, hpd] at h2
      rw [hqa, hqc] at h3
      linear_combination h1 - hxa - hxb - hα' - hβ' - α * h2 - β * h3
    · ext i
      have hi : i = a ∨ i = b ∨ i = c ∨ i = d := by clear * - h; revert a b c d i; decide
      rcases hi with rfl | rfl | rfl | rfl
      · simp [hpa, hqa, hxa]
      · simp [hxb]
      · simp [hα', hqc, mul_comm]
      · simp [hβ', hpd, mul_comm]

/-- An affine function with different signs at the ends of an edge vanishes at an inner point of the
edge. -/
theorem exists_affineValue_eq_zero {a b c d : Fin 4} (h : [a, b, c, d].Nodup) {v : Fin 4 → ℝ}
    (hb : v b < 0) (hc : 0 < v c) : ∃ p : stdSimplex ℝ (Fin 4),
      (∀ i, (p : Fin 4 → ℝ) i = 0 ↔ i = a ∨ i = d) ∧ affineValue v p = 0 := by
  have hi (i) : i = a ∨ i = b ∨ i = c ∨ i = d := by clear hb hc; revert a b c d i; decide
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  have hw : 0 < v c - v b := by linarith
  have h0 : 0 < -v b / (v c - v b) := div_pos (by linarith) hw
  have h1 : -v b / (v c - v b) < 1 := (div_lt_one hw).2 (by linarith)
  refine ⟨edgePoint c b _ h0.le h1.le, fun i => ?_, ?_⟩
  · rw [edgePoint_apply]
    rcases hi i with rfl | rfl | rfl | rfl
    · simp [h.1]
    · simp [h.2.1, Ne.symm h.1.1, sub_ne_zero.2 h1.ne']
    · simp [h.2.2.1, Ne.symm h.1.2.1, Ne.symm h.2.1.1, h0.ne']
    · simp [Ne.symm h.2.1.2, Ne.symm h.2.2.1]
  · rw [affineValue_edgePoint]
    field_simp
    ring

/-- The zero set in a face of an affine function that is negative at the corner `b` and positive at
the other two corners is an arc between inner points of the edges at `b`. -/
theorem exists_path_affine {a b c d : Fin 4} (h : [a, b, c, d].Nodup) {v : Fin 4 → ℝ}
    (hb : v b < 0) (hc : 0 < v c) (hd : 0 < v d) :
    ∃ γ : C(unitInterval, stdSimplex ℝ (Fin 4)), Function.Injective γ ∧
      Set.range γ = {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) a = 0 ∧ affineValue v x = 0} ∧
      (∀ i, (γ 0 : Fin 4 → ℝ) i = 0 ↔ i = a ∨ i = d) ∧
        (∀ i, (γ 1 : Fin 4 → ℝ) i = 0 ↔ i = a ∨ i = c) ∧
          ∀ t ∈ Set.Ioo 0 1, ∀ i, (γ t : Fin 4 → ℝ) i = 0 ↔ i = a := by
  have h' : [a, b, d, c].Nodup := by clear hb hc hd; revert a b c d; decide
  obtain ⟨p, hp, hvp⟩ := exists_affineValue_eq_zero h hb hc
  obtain ⟨q, hq, hvq⟩ := exists_affineValue_eq_zero h' hb hd
  obtain ⟨γ, hγ, hE, rfl, rfl, ht⟩ := exists_path_segment h hp hq
  exact ⟨γ, hγ, hE.trans (Set.ext (mem_segment_iff h hp hq hb.ne hvp hvq)), hp, hq, ht⟩

/-- The points of a face with the same weight at a corner are an arc. -/
theorem exists_path_weight {a b c d : Fin 4} (h : [a, b, c, d].Nodup) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ γ : C(unitInterval, stdSimplex ℝ (Fin 4)), Function.Injective γ ∧
      Set.range γ = {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) a = 0 ∧ (x : Fin 4 → ℝ) b = s} ∧
      (∀ i, (γ 0 : Fin 4 → ℝ) i = 0 ↔ i = a ∨ i = d) ∧
        (∀ i, (γ 1 : Fin 4 → ℝ) i = 0 ↔ i = a ∨ i = c) ∧
          ∀ t ∈ Set.Ioo 0 1, ∀ i, (γ t : Fin 4 → ℝ) i = 0 ↔ i = a := by
  have hx (x : stdSimplex ℝ (Fin 4)) :
      affineValue (fun i => s - if i = b then 1 else 0) x = s - (x : Fin 4 → ℝ) b := by
    simp only [affineValue, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show ∑ i, (x : Fin 4 → ℝ) i = 1 from x.2.2]
    simp
  have h' := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h'
  obtain ⟨γ, hγ, hE, hends⟩ := exists_path_affine h (v := fun i => s - if i = b then 1 else 0)
    (by simpa using hs.2) (by simpa [Ne.symm h'.2.1.1] using hs.1)
    (by simpa [Ne.symm h'.2.1.2] using hs.1)
  exact ⟨γ, hγ, hE.trans (by simp only [hx, sub_eq_zero, eq_comm (a := s)]), hends⟩

end Published3
