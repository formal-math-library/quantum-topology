/-
Pushing a filling over several triangles at once.
-/
import Canon.Lemmas.Knot.Filling.Push

/-!
# Batches of pushes

Pushes over triangles that meet one another only in common ends of their segments can be done
one after the other.  If a pushed segment is clear and the new one turns little, the new segment
is clear again.

* `Knot.Filling.IsBatch`: pushes that can be done together.
* `Knot.Filling.IsBatch.exists_filling`: the filling after a batch.
* `Knot.Filling.IsBatch.exists_rightClear_left`, `Knot.Filling.IsBatch.exists_rightClear_right`:
  clearness of the new segments.
-/

open Topology PolyLink Filter

noncomputable section

namespace Knot.Filling

/-- The triangle of a triple. -/
def tripleTriangle (k : R3 × R3 × R3) : Set R3 := triangle k.1 k.2.1 k.2.2

/-- The segments after all pushes of `K`. -/
def batchEdges (E : Set (R3 × R3)) (K : Finset (R3 × R3 × R3)) : Set (R3 × R3) :=
  {e | (e ∈ E ∧ ∀ k ∈ K, e ≠ (k.1, k.2.1)) ∨ ∃ k ∈ K, e = (k.1, k.2.2) ∨ e = (k.2.2, k.2.1)}

/-- The pushes over the triangles `A B C` of the triples `(A, B, C)` in `K` can be done
together. -/
structure IsBatch (E : Set (R3 × R3)) (S : Set (ℂ × ℂ)) (K : Finset (R3 × R3 × R3)) : Prop where
  /-- Each push can be done. -/
  push : ∀ k ∈ K, IsPush E S k.1 k.2.1 k.2.2
  /-- Two segments of the batch have different starts and different ends, and their triangles meet
  only in common ends of the two segments. -/
  inter : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → k.1 ≠ k'.1 ∧ k.2.1 ≠ k'.2.1 ∧
    ∀ X ∈ tripleTriangle k, X ∈ tripleTriangle k' →
      (X = k.1 ∨ X = k.2.1) ∧ (X = k'.1 ∨ X = k'.2.1)

/-- The points of `S'` are over points of `S`, not lower in the fourth coordinate, or over the
triangles of `K`. -/
def IsBatchSurface (S : Set (ℂ × ℂ)) (K : Finset (R3 × R3 × R3)) (S' : Set (ℂ × ℂ)) : Prop :=
  ∀ y ∈ S', (∃ x ∈ S, x.1 = y.1 ∧ x.2.re = y.2.re ∧ x.2.im ≤ y.2.im) ∨
    ∃ k ∈ K, drop y ∈ tripleTriangle k

/-- A property of the points of `S` near a boundary point holds for the points below the nearby
points with `0 ≤ im`. -/
theorem eventually_below {S : Set (ℂ × ℂ)} (hS : ∀ x ∈ S, 0 ≤ x.2.im) {X : R3}
    {P : ℂ × ℂ → Prop} (hP : ∀ᶠ x in 𝓝 (lift X), x ∈ S → P x) :
    ∀ᶠ y in 𝓝 (lift X), ∀ x ∈ S, x.1 = y.1 → x.2.re = y.2.re → x.2.im ≤ y.2.im → P x := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hP
  refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun y hy x hx h1 h2 h3 => hball (lt_of_le_of_lt
    ?_ hy) hx⟩
  rw [Prod.dist_eq, Prod.dist_eq, h1]
  refine max_le_max le_rfl ?_
  rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im, h2, lift_snd_im]
  refine Real.sqrt_le_sqrt (add_le_add le_rfl ?_)
  simp only [sub_zero]
  exact pow_le_pow_left₀ (hS x hx) h3 2

/-- Near the boundary point over `X`, the points over a triangle need `X` in the triangle. -/
theorem eventually_drop_notMem {A B C X : R3} (hX : X ∉ triangle A B C) :
    ∀ᶠ y in 𝓝 (lift X), drop y ∉ triangle A B C :=
  continuous_drop.continuousAt.eventually (p := fun Y => Y ∉ triangle A B C)
    (by rw [drop_lift]; exact (isCompact_triangle A B C).isClosed.isOpen_compl.eventually_mem hX)

/-- The segments at a point that rise still do so after a push. -/
theorem IsPush.rises_pushEdges {E : Set (R3 × R3)} {S : Set (ℂ × ℂ)} {A B C : R3}
    (h : IsPush E S A B C) {v : R3} (hv : Rises E v) : Rises (pushEdges E A B C) v := by
  intro e he hev
  rcases Set.mem_insert_iff.1 he with rfl | he
  · exact h.lt_apex
  rcases Set.mem_insert_iff.1 he with rfl | he
  · exact h.apex_lt
  · exact hv e he.1 hev

/-- At a clear segment the surface near the ends over a triangle on the right lies below and
above as a push needs. -/
theorem IsPush.of_rightClear {E : Set (R3 × R3)} {S : Set (ℂ × ℂ)} {A B C : R3} {δ : ℝ}
    (hδ : 0 ≤ δ) (hclear : RightClear δ S A B) (hmem : (A, B) ∈ E) (harea : area2 A B C < 0)
    (hAC : A 2 < C 2) (hCB : C 2 < B 2) (hA : Rises E A) (hB : Rises E B)
    (hinter : ∀ X ∈ triangle A B C, ∀ e ∈ E, e ≠ (A, B) → X ∈ segment ℝ e.1 e.2 →
      (X = A ∨ X = B) ∧ (X = e.1 ∨ X = e.2)) : IsPush E S A B C := by
  have hAB : A ≠ B := fun e => absurd (e ▸ hAC.trans hCB) (lt_irrefl _)
  have hright : ∀ x : ℂ × ℂ, x.1 ∈ proj '' triangle A B C → x.1 ∉ proj '' segment ℝ A B →
      area2 A B (drop x) < 0 := by
    rintro x ⟨Y, hY, hYx⟩ hnot
    have hsp : SameProj (drop x) Y := ⟨by simp [← hYx, proj], by simp [← hYx, proj]⟩
    obtain ⟨a, b, c, ha, hb, hc, hsum, hYe⟩ := hY
    rw [area2_congr (.refl A) (.refl B) hsp, (area2_of_mem_triangle hsum hYe).1]
    refine mul_neg_of_pos_of_neg (hc.lt_of_ne fun hc0 => hnot ⟨Y, ?_, hYx⟩) harea
    exact ⟨a, b, ha, hb, by linarith, by rw [hYe, ← hc0]; simp⟩
  refine ⟨hmem, harea, hAC, hCB, hA, hB, hinter, ?_, ?_⟩
  · filter_upwards [(hclear A (left_mem_segment ℝ A B)).1 hAB] with x hx hxS hT hnot
    exact hx hxS ((hright x hT hnot).trans_le (mul_nonneg hδ (le_max_left _ _)))
  · filter_upwards [(hclear B (right_mem_segment ℝ A B)).2 hAB.symm] with x hx hxS hT hnot
    exact hx hxS ((hright x hT hnot).trans_le (mul_nonneg hδ (le_max_left _ _)))

namespace IsBatch

variable {E : Set (R3 × R3)} {S : Set (ℂ × ℂ)} {K : Finset (R3 × R3 × R3)}

/-- **A batch of pushes.**  The segments after the pushes have a filling over the old one and the
triangles. -/
theorem exists_filling (h : IsBatch E S K) (hS : IsFilling E S) :
    ∃ S', IsFilling (batchEdges E K) S' ∧ IsBatchSurface S K S' := by
  classical
  induction K using Finset.induction_on generalizing E S with
  | empty =>
    refine ⟨S, ?_, fun y hy => Or.inl ⟨y, hy, rfl, rfl, le_rfl⟩⟩
    have e : batchEdges E ∅ = E := by ext; simp [batchEdges]
    rwa [e]
  | insert k K hk ih =>
    have hp := h.push k (Finset.mem_insert_self k K)
    obtain ⟨hAB, hAC, hCB⟩ := hp.endpoints_ne
    obtain ⟨S₁, hS₁, hsurf⟩ := hp.exists_filling hS
    have hsep : ∀ k' ∈ K, k.1 ≠ k'.1 ∧ k.2.1 ≠ k'.2.1 ∧
        ∀ X ∈ tripleTriangle k, X ∈ tripleTriangle k' →
          (X = k.1 ∨ X = k.2.1) ∧ (X = k'.1 ∨ X = k'.2.1) := fun k' hk' =>
      h.inter k (Finset.mem_insert_self k K) k' (Finset.mem_insert_of_mem hk')
        fun e => hk (e ▸ hk')
    have h₁ : IsBatch (pushEdges E k.1 k.2.1 k.2.2) S₁ K := by
      refine ⟨fun k' hk' => ?_, fun a ha b hb => h.inter a (Finset.mem_insert_of_mem ha) b
        (Finset.mem_insert_of_mem hb)⟩
      have hp' := h.push k' (Finset.mem_insert_of_mem hk')
      obtain ⟨hne₁, hne₂, hX⟩ := hsep k' hk'
      refine ⟨Or.inr (Or.inr ⟨hp'.mem, fun e => hne₁ (congrArg Prod.fst e).symm⟩), hp'.area,
        hp'.lt_apex, hp'.apex_lt, hp.rises_pushEdges hp'.rises_left,
        hp.rises_pushEdges hp'.rises_right, fun X hX' e he hne hXe => ?_, ?_, ?_⟩
      · rcases Set.mem_insert_iff.1 he with rfl | he
        · obtain ⟨h1, h2⟩ := hX X (segment_left_subset_triangle _ _ _ hXe) hX'
          refine ⟨h2, Or.inl (h1.resolve_right fun e' => ?_)⟩
          subst e'
          have := area2_eq_zero_of_mem_segment hXe
          rw [area2_swap k.1 k.2.1] at this
          linarith [hp.area]
        rcases Set.mem_insert_iff.1 he with rfl | he
        · obtain ⟨h1, h2⟩ := hX X (segment_right_subset_triangle _ _ _ hXe) hX'
          refine ⟨h2, Or.inr (h1.resolve_left fun e' => ?_)⟩
          subst e'
          have := area2_eq_zero_of_mem_segment hXe
          have e'' : area2 k.2.2 k.2.1 k.1 = -area2 k.1 k.2.1 k.2.2 := by simp [area2]; ring
          linarith [hp.area]
        · exact hp'.inter X hX' e he.1 hne hXe
      · have hnew : ∀ᶠ y in 𝓝 (lift k'.1), drop y ∈ tripleTriangle k →
            y.1 ∉ proj '' segment ℝ k'.1 k'.2.1 → y.2.re < k'.1 2 := by
          by_cases hA : k'.1 ∈ tripleTriangle k
          · have hB' : k'.1 = k.2.1 := ((hX k'.1 hA
              (segment_subset_triangle _ _ _ (left_mem_segment ℝ _ _))).1.resolve_left hne₁.symm)
            refine Eventually.of_forall fun y hy hy' => ?_
            have := (hp.height_lt hy).2 fun e => hy' ⟨k'.1, left_mem_segment ℝ _ _, by
              rw [hB', ← e]; simp [proj]⟩
            rwa [drop_two, ← hB'] at this
          · filter_upwards [eventually_drop_notMem hA] with y hy hy' using absurd hy' hy
        filter_upwards [eventually_below hS.im_nonneg hp'.low, hnew] with y hold hy hyS hT hnot
        rcases hsurf y hyS with ⟨x, hx, e1, e2, e3⟩ | hd
        · exact e2 ▸ hold x hx e1 e2 e3 (e1.symm ▸ hT) (e1.symm ▸ hnot)
        · exact hy hd hnot
      · have hnew : ∀ᶠ y in 𝓝 (lift k'.2.1), drop y ∈ tripleTriangle k →
            y.1 ∉ proj '' segment ℝ k'.1 k'.2.1 → k'.2.1 2 < y.2.re := by
          by_cases hB : k'.2.1 ∈ tripleTriangle k
          · have hA' : k'.2.1 = k.1 := ((hX k'.2.1 hB
              (segment_subset_triangle _ _ _ (right_mem_segment ℝ _ _))).1.resolve_right hne₂.symm)
            refine Eventually.of_forall fun y hy hy' => ?_
            have := (hp.height_lt hy).1 fun e => hy' ⟨k'.2.1, right_mem_segment ℝ _ _, by
              rw [hA', ← e]; simp [proj]⟩
            rwa [drop_two, ← hA'] at this
          · filter_upwards [eventually_drop_notMem hB] with y hy hy' using absurd hy' hy
        filter_upwards [eventually_below hS.im_nonneg hp'.high, hnew] with y hold hy hyS hT hnot
        rcases hsurf y hyS with ⟨x, hx, e1, e2, e3⟩ | hd
        · exact e2 ▸ hold x hx e1 e2 e3 (e1.symm ▸ hT) (e1.symm ▸ hnot)
        · exact hy hd hnot
    obtain ⟨S', hS', hsurf'⟩ := ih h₁ hS₁
    refine ⟨S', ?_, fun y hy => ?_⟩
    · have e : batchEdges (pushEdges E k.1 k.2.1 k.2.2) K = batchEdges E (insert k K) := by
        ext e
        simp only [batchEdges, pushEdges, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff, Finset.forall_mem_insert, Finset.exists_mem_insert]
        constructor
        · rintro (⟨rfl | rfl | ⟨h1, h2⟩, h3⟩ | h4)
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inr (Or.inl (Or.inr rfl))
          · exact Or.inl ⟨h1, h2, h3⟩
          · exact Or.inr (Or.inr h4)
        · rintro (⟨h1, h2, h3⟩ | (rfl | rfl) | h4)
          · exact Or.inl ⟨Or.inr (Or.inr ⟨h1, h2⟩), h3⟩
          · exact Or.inl ⟨Or.inl rfl, fun k' hk' e => (hsep k' hk').1 (congrArg Prod.fst e :)⟩
          · exact Or.inl ⟨Or.inr (Or.inl rfl), fun k' hk' e => (hsep k' hk').2.1 (congrArg Prod.snd e :)⟩
          · exact Or.inr h4
      rwa [← e]
    · rcases hsurf' y hy with ⟨x, hx, e1, e2, e3⟩ | ⟨k', hk', hd⟩
      · rcases hsurf x hx with ⟨x', hx', f1, f2, f3⟩ | hd
        · exact Or.inl ⟨x', hx', f1.trans e1, f2.trans e2, f3.trans e3⟩
        · refine Or.inr ⟨k, Finset.mem_insert_self k K, ?_⟩
          rwa [show drop y = drop x from ext3 (by simp [e1]) (by simp [e1]) (by simp [e2])]
      · exact Or.inr ⟨k', Finset.mem_insert_of_mem hk', hd⟩

end IsBatch

/-- Clearness with a smaller cone. -/
theorem RightClear.mono {δ δ' : ℝ} {S : Set (ℂ × ℂ)} {A B : R3} (h : RightClear δ S A B)
    (hδ : δ' ≤ δ) : RightClear δ' S A B := fun X hX =>
  ⟨fun hne => ((h X hX).1 hne).mono fun _ hx hxS hlt =>
      hx hxS (hlt.trans_le (mul_le_mul_of_nonneg_right hδ (le_max_left _ _))),
    fun hne => ((h X hX).2 hne).mono fun _ hx hxS hlt =>
      hx hxS (hlt.trans_le (mul_le_mul_of_nonneg_right hδ (le_max_left _ _)))⟩

/-- In a small cone about an edge of a triangle the height changes as along the edge. -/
theorem lt_of_small_cone {α b D m N u v δ : ℝ} (hα : 0 ≤ α) (hD : 0 < D) (hN : 0 ≤ N) (hv : 0 < v)
    (hδ : 0 < δ) (hδm : δ * |m| < D / 2) (hδN : 2 * δ * N * v < D * u)
    (h : α * D < δ * max 0 (α * m + b * N)) : α * v < b * u := by
  rcases le_or_gt (α * m + b * N) 0 with hd | hd
  · rw [max_eq_left hd, mul_zero] at h
    linarith [mul_nonneg hα hD.le]
  · rw [max_eq_right hd.le] at h
    have h1 := mul_le_mul_of_nonneg_left hδm.le hα
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self m) (mul_nonneg hδ.le hα)
    have h4 : α * D < 2 * δ * N * b := by linarith
    have hb : 0 < b := pos_of_mul_pos_right (lt_of_le_of_lt (mul_nonneg hα hD.le) h4) (by positivity)
    have h5 := mul_lt_mul_of_pos_right h4 hv
    have h6 := mul_lt_mul_of_pos_left hδN hb
    have h7 : α * v * D < b * u * D := by linarith
    exact lt_of_mul_lt_mul_right h7 hD.le

/-- A cone about a turned direction lies in a wider cone about the old one. -/
theorem lt_of_cone {a b c d δ δ' : ℝ} (hb : 0 < b) (hδ' : 0 ≤ δ') (hpos : 0 < a - δ' * b)
    (hwide : b + δ' * a ≤ δ * (a - δ' * b))
    (h : a * c - b * d < δ' * max 0 (a * d + b * c)) : c < δ * max 0 d := by
  have ha : 0 < a := by linarith [mul_nonneg hδ' hb.le]
  have hδ : 0 ≤ δ := by
    by_contra hlt
    push Not at hlt
    linarith [mul_neg_of_neg_of_pos hlt hpos, mul_nonneg hδ' ha.le]
  have hfin : ∀ k, 0 < k → k ≤ δ → c < k * d → c < δ * max 0 d := fun k hk hkδ hc => by
    rcases le_total 0 d with hd | hd
    · rw [max_eq_right hd]
      exact hc.trans_le (mul_le_mul_of_nonneg_right hkδ hd)
    · rw [max_eq_left hd, mul_zero]
      linarith [mul_nonpos_of_nonneg_of_nonpos hk.le hd]
  rcases le_total (a * d + b * c) 0 with hd' | hd'
  · rw [max_eq_left hd', mul_zero] at h
    refine hfin (b / a) (div_pos hb ha) ?_ ?_
    · rw [div_le_iff₀ ha]
      linarith [mul_nonneg hδ' ha.le, mul_nonneg hδ (mul_nonneg hδ' hb.le)]
    · rw [div_mul_eq_mul_div, lt_div_iff₀ ha]
      linarith
  · rw [max_eq_right hd'] at h
    refine hfin ((b + δ' * a) / (a - δ' * b)) (div_pos (by positivity) hpos) ?_ ?_
    · rwa [div_le_iff₀ hpos]
    · rw [div_mul_eq_mul_div, lt_div_iff₀ hpos]
      linarith

/-- A small cone about the second direction lies in the cone of size `δ` about the first. -/
theorem exists_cone {a b δ : ℝ} (h : b < δ * a) :
    ∀ᶠ δ' : ℝ in 𝓝 0, 0 < a - δ' * b ∧ b + δ' * a ≤ δ * (a - δ' * b) ∨ a ≤ 0 := by
  rcases le_or_gt a 0 with ha | ha
  · exact Eventually.of_forall fun _ => Or.inr ha
  have h1 : ∀ᶠ δ' : ℝ in 𝓝 0, 0 < a - δ' * b :=
    ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (by simpa using ha)
  have h2 : ∀ᶠ δ' : ℝ in 𝓝 0, b + δ' * a < δ * (a - δ' * b) :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using h)
  filter_upwards [h1, h2] with δ' g1 g2 using Or.inl ⟨g1, g2.le⟩

namespace IsBatch

variable {E : Set (R3 × R3)} {S : Set (ℂ × ℂ)} {K : Finset (R3 × R3 × R3)} {S' : Set (ℂ × ℂ)}

/-- Near a point of a new segment the points of the new surface are over the triangle of its
push, unless the point is an end of the old segment. -/
theorem eventually_new (h : IsBatch E S K) (hS : IsFilling E S) (hsurf : IsBatchSurface S K S')
    {k : R3 × R3 × R3} (hk : k ∈ K) {X : R3} (hX : X ∈ tripleTriangle k)
    (hne : X ∉ segment ℝ k.1 k.2.1) :
    ∀ᶠ y in 𝓝 (lift X), y ∈ S' → drop y ∈ tripleTriangle k := by
  have hne' : X ≠ k.1 ∧ X ≠ k.2.1 :=
    ⟨fun e => hne (e ▸ left_mem_segment ℝ _ _), fun e => hne (e ▸ right_mem_segment ℝ _ _)⟩
  have hnot : lift X ∉ S := fun hXS => by
    obtain ⟨e, he, hXe⟩ := mem_carrier.1 (drop_lift X ▸ hS.drop_mem hXS (lift_snd_im X))
    by_cases heq : e = (k.1, k.2.1)
    · subst heq
      exact hne hXe
    · exact ((h.push k hk).inter X hX e he heq hXe).1.elim hne'.1 hne'.2
  have hold := eventually_below hS.im_nonneg (P := fun x => x ∉ S)
    ((hS.isCompact.isClosed.isOpen_compl.eventually_mem hnot).mono fun x hx _ => hx)
  have hoth : ∀ᶠ y in 𝓝 (lift X), ∀ k' ∈ K, drop y ∈ tripleTriangle k' → k' = k := by
    refine (eventually_all_finset K).2 fun k' hk' => ?_
    by_cases hkk : k' = k
    · exact Eventually.of_forall fun _ _ => hkk
    · have hX' : X ∉ tripleTriangle k' := fun hX' =>
        ((h.inter k hk k' hk' (Ne.symm hkk)).2.2 X hX hX').1.elim hne'.1 hne'.2
      filter_upwards [eventually_drop_notMem hX'] with y hy hy' using absurd hy' hy
  filter_upwards [hold, hoth] with y g1 g2 hy
  rcases hsurf y hy with ⟨x, hx, e1, e2, e3⟩ | ⟨k', hk', hd⟩
  · exact absurd hx (g1 x hx e1 e2 e3)
  · exact g2 k' hk' hd ▸ hd

/-- **The second new segment is clear** with a small cone, if the old one is and it turns less
than the cone. -/
theorem exists_rightClear_right (h : IsBatch E S K) (hS : IsFilling E S)
    (hsurf : IsBatchSurface S K S') {k : R3 × R3 × R3} (hk : k ∈ K) {δ : ℝ} (hδ : 0 < δ)
    (hclear : RightClear δ S k.1 k.2.1)
    (hturn : -area2 k.1 k.2.1 k.2.2 < δ * along k.1 k.2.1 k.2.2 k.2.1) :
    ∀ᶠ δ' in 𝓝[>] (0 : ℝ), RightClear δ' S' k.2.2 k.2.1 := by
  obtain ⟨A, B, C⟩ := k
  simp only at hclear hturn ⊢
  have hp : IsPush E S A B C := h.push _ hk
  obtain ⟨hAB, hAC, hCB⟩ := hp.endpoints_ne
  set D := -area2 A B C with hD
  have hD0 : 0 < D := by linarith [hp.area]
  set m := along C B C A with hm
  set N := along C B C B with hN
  have hN0 : 0 ≤ N := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hu : 0 < B 2 - C 2 := sub_pos.2 hp.apex_lt
  have hv : 0 < C 2 - A 2 := sub_pos.2 hp.lt_apex
  set L := along A B A B with hL
  have hL0 : 0 < L := by
    refine (add_nonneg (mul_self_nonneg (B 0 - A 0)) (mul_self_nonneg (B 1 - A 1))).lt_of_ne
      fun e => hp.area.ne ?_
    obtain ⟨e0, e1⟩ := (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).1 e.symm
    simp [area2, mul_self_eq_zero.1 e0, mul_self_eq_zero.1 e1]
  have ha : 0 < along A B C B := by
    by_contra hle
    push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos hδ.le hle]
  have hsmall : ∀ᶠ δ' : ℝ in 𝓝[>] 0, 0 < δ' ∧ δ' * |m| < D / 2 ∧
      2 * δ' * N * (C 2 - A 2) < D * (B 2 - C 2) ∧
      (0 < along A B C B - δ' * D ∧
        D + δ' * along A B C B ≤ δ * (along A B C B - δ' * D)) := by
    have h1 : ∀ᶠ δ' : ℝ in 𝓝 0, δ' * |m| < D / 2 :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using half_pos hD0)
    have h2 : ∀ᶠ δ' : ℝ in 𝓝 0, 2 * δ' * N * (C 2 - A 2) < D * (B 2 - C 2) :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using mul_pos hD0 hu)
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
      (exists_cone hturn).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with
      δ' g1 g2 g3 g4
    exact ⟨g4, g1, g2, g3.resolve_right (not_le.2 ha)⟩
  filter_upwards [hsmall] with δ' hδ'
  obtain ⟨hδ'0, hδm, hδN, hcone⟩ := hδ'
  intro X hX
  obtain ⟨s, hs0, hs1, hXeq⟩ := mem_segment_iff.1 hX
  have hXT : X ∈ triangle A B C := segment_right_subset_triangle A B C hX
  -- the points over the triangle, seen from `X`
  have hcoord : ∀ y, drop y ∈ triangle A B C → ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧
      area2 C B (drop y) = α * D ∧ along C B X (drop y) = α * m + (β - s) * N ∧
      y.2.re - X 2 = α * (A 2 - C 2) + (β - s) * (B 2 - C 2) := by
    rintro y ⟨α, β, γ, hα, hβ, hγ, hsum, hy⟩
    obtain rfl : γ = 1 - α - β := by linarith
    have h0 := coord_of_mem_triangle hy
    refine ⟨α, β, hα, hβ, by linarith, ?_, ?_, ?_⟩
    · simp only [hD, area2, h0]
      ring
    · simp only [hm, hN, along, hXeq, lineMap_apply', h0]
      ring
    · rw [← drop_two, h0, hXeq, lineMap_apply']
      ring
  constructor
  · intro hne
    have hXn : X ∉ segment ℝ A B := fun hXs => by
      have e0 := area2_eq_zero_of_mem_segment hXs
      rw [hXeq, area2_line, area2_self_right, mul_zero, add_zero, mul_eq_zero] at e0
      rcases e0 with e0 | e0
      · refine hne ?_
        rw [hXeq, show s = 1 by linarith]
        module
      · exact hp.area.ne e0
    filter_upwards [h.eventually_new hS hsurf hk hXT hXn] with y hy hyS hlt
    obtain ⟨α, β, hα, hβ, -, e1, e2, e3⟩ := hcoord y (hy hyS)
    rw [e1, e2] at hlt
    have := lt_of_small_cone (m := -m) (b := s - β) hα hD0 hN0 hv hδ'0 (by rwa [abs_neg]) hδN
      (hlt.trans_eq (by congr 2; ring))
    linarith [mul_nonneg hα hv.le]
  · intro hne
    rcases hs1.eq_or_lt with rfl | hs1
    · -- the old end
      obtain rfl : X = B := by rw [hXeq]; module
      have hold := eventually_below hS.im_nonneg
        ((hclear X (right_mem_segment ℝ A X)).2 fun e => hAB e.symm)
      have hoth : ∀ᶠ y in 𝓝 (lift X), ∀ k' ∈ K, drop y ∈ tripleTriangle k' →
          k' = (A, X, C) ∨ k'.1 = X := by
        refine (eventually_all_finset K).2 fun k' hk' => ?_
        by_cases hkk : k' = (A, X, C)
        · exact Eventually.of_forall fun _ _ => Or.inl hkk
        by_cases hX' : X ∈ tripleTriangle k'
        · refine Eventually.of_forall fun _ _ => Or.inr ?_
          obtain ⟨-, hne2, hcap⟩ := h.inter _ hk k' hk' (Ne.symm hkk)
          exact (((hcap X hXT hX').2).resolve_right hne2).symm
        · filter_upwards [eventually_drop_notMem hX'] with y hy hy' using absurd hy' hy
      filter_upwards [hold, hoth] with y g1 g2 hy hlt
      rcases hsurf y hy with ⟨x, hx, e1, e2, e3⟩ | ⟨k', hk', hd⟩
      · have hd : drop x = drop y := ext3 (by simp [e1]) (by simp [e1]) (by simp [e2])
        refine e2 ▸ g1 x hx e1 e2 e3 ?_
        rw [hd]
        refine lt_of_cone hD0 hδ'0.le hcone.1 hcone.2 ?_
        have f1 : area2 C X (drop y) * L =
            along A X C X * area2 A X (drop y) - D * along A X X (drop y) := by
          simp only [hL, hD, area2, along]
          ring
        have f2 : along C X X (drop y) * L =
            along A X C X * along A X X (drop y) + D * area2 A X (drop y) := by
          simp only [hL, hD, area2, along]
          ring
        rw [← f1, ← f2]
        calc area2 C X (drop y) * L < δ' * max 0 (along C X X (drop y)) * L :=
              mul_lt_mul_of_pos_right hlt hL0
          _ = δ' * max 0 (along C X X (drop y) * L) := by
            rw [mul_assoc, max_mul_of_nonneg _ _ hL0.le, zero_mul]
      · rcases g2 k' hk' hd with rfl | hA'
        · exfalso
          obtain ⟨α, β, hα, hβ, hsum, e1, e2, -⟩ := hcoord y hd
          rw [e1, e2] at hlt
          have := lt_of_small_cone hα hD0 hN0 hv hδ'0 hδm hδN hlt
          linarith [mul_nonneg hα hv.le, mul_nonneg (show 0 ≤ 1 - β by linarith) hu.le]
        · have hyX : drop y ≠ X := fun e => by
            rw [e, area2_self_right] at hlt
            simp [along] at hlt
          have := ((h.push k' hk').height_lt hd).1 (hA'.symm ▸ hyX)
          rwa [drop_two, hA'] at this
    · have hXn : X ∉ segment ℝ A B := fun hXs => by
        have e0 := area2_eq_zero_of_mem_segment hXs
        rw [hXeq, area2_line, area2_self_right, mul_zero, add_zero, mul_eq_zero] at e0
        exact e0.elim (fun e => by linarith) hp.area.ne
      filter_upwards [h.eventually_new hS hsurf hk hXT hXn] with y hy hyS hlt
      obtain ⟨α, β, hα, hβ, -, e1, e2, e3⟩ := hcoord y (hy hyS)
      rw [e1, e2] at hlt
      linarith [lt_of_small_cone hα hD0 hN0 hv hδ'0 hδm hδN hlt]

/-- **The first new segment is clear** with a small cone, if the old one is and it turns less
than the cone. -/
theorem exists_rightClear_left (h : IsBatch E S K) (hS : IsFilling E S)
    (hsurf : IsBatchSurface S K S') {k : R3 × R3 × R3} (hk : k ∈ K) {δ : ℝ} (hδ : 0 < δ)
    (hclear : RightClear δ S k.1 k.2.1)
    (hturn : -area2 k.1 k.2.1 k.2.2 < δ * along k.1 k.2.1 k.1 k.2.2) :
    ∀ᶠ δ' in 𝓝[>] (0 : ℝ), RightClear δ' S' k.1 k.2.2 := by
  obtain ⟨A, B, C⟩ := k
  simp only at hclear hturn ⊢
  have hp : IsPush E S A B C := h.push _ hk
  obtain ⟨hAB, hAC, hCB⟩ := hp.endpoints_ne
  set D := -area2 A B C with hD
  have hD0 : 0 < D := by linarith [hp.area]
  set m := along A C A B with hm
  set N := along A C A C with hN
  have hN0 : 0 ≤ N := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hu : 0 < C 2 - A 2 := sub_pos.2 hp.lt_apex
  have hv : 0 < B 2 - A 2 := sub_pos.2 (hp.lt_apex.trans hp.apex_lt)
  set L := along A B A B with hL
  have hL0 : 0 < L := by
    refine (add_nonneg (mul_self_nonneg (B 0 - A 0)) (mul_self_nonneg (B 1 - A 1))).lt_of_ne
      fun e => hp.area.ne ?_
    obtain ⟨e0, e1⟩ := (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).1 e.symm
    simp [area2, mul_self_eq_zero.1 e0, mul_self_eq_zero.1 e1]
  have ha : 0 < along A B A C := by
    by_contra hle
    push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos hδ.le hle]
  have hsmall : ∀ᶠ δ' : ℝ in 𝓝[>] 0, 0 < δ' ∧ δ' * |m| < D / 2 ∧
      2 * δ' * N * (B 2 - A 2) < D * (C 2 - A 2) ∧
      (0 < along A B A C - δ' * D ∧
        D + δ' * along A B A C ≤ δ * (along A B A C - δ' * D)) := by
    have h1 : ∀ᶠ δ' : ℝ in 𝓝 0, δ' * |m| < D / 2 :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using half_pos hD0)
    have h2 : ∀ᶠ δ' : ℝ in 𝓝 0, 2 * δ' * N * (B 2 - A 2) < D * (C 2 - A 2) :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using mul_pos hD0 hu)
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
      (exists_cone hturn).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with
      δ' g1 g2 g3 g4
    exact ⟨g4, g1, g2, g3.resolve_right (not_le.2 ha)⟩
  filter_upwards [hsmall] with δ' hδ'
  obtain ⟨hδ'0, hδm, hδN, hcone⟩ := hδ'
  intro X hX
  obtain ⟨s, hs0, hs1, hXeq⟩ := mem_segment_iff.1 hX
  have hXT : X ∈ triangle A B C := segment_left_subset_triangle A B C hX
  -- the points over the triangle, seen from `X`
  have hcoord : ∀ y, drop y ∈ triangle A B C → ∃ β γ : ℝ, 0 ≤ β ∧ 0 ≤ γ ∧ β + γ ≤ 1 ∧
      area2 A C (drop y) = β * D ∧ along A C X (drop y) = β * m + (γ - s) * N ∧
      y.2.re - X 2 = β * (B 2 - A 2) + (γ - s) * (C 2 - A 2) := by
    rintro y ⟨α, β, γ, hα, hβ, hγ, hsum, hy⟩
    obtain rfl : α = 1 - β - γ := by linarith
    have h0 := coord_of_mem_triangle hy
    refine ⟨β, γ, hβ, hγ, by linarith, ?_, ?_, ?_⟩
    · simp only [hD, area2, h0]
      ring
    · simp only [hm, hN, along, hXeq, lineMap_apply', h0]
      ring
    · rw [← drop_two, h0, hXeq, lineMap_apply']
      ring
  constructor
  · intro hne
    rcases hs0.eq_or_lt with rfl | hs0
    · -- the old start
      obtain rfl : X = A := by rw [hXeq]; module
      have hold := eventually_below hS.im_nonneg
        ((hclear X (left_mem_segment ℝ X B)).1 hAB)
      have hoth : ∀ᶠ y in 𝓝 (lift X), ∀ k' ∈ K, drop y ∈ tripleTriangle k' →
          k' = (X, B, C) ∨ k'.2.1 = X := by
        refine (eventually_all_finset K).2 fun k' hk' => ?_
        by_cases hkk : k' = (X, B, C)
        · exact Eventually.of_forall fun _ _ => Or.inl hkk
        by_cases hX' : X ∈ tripleTriangle k'
        · refine Eventually.of_forall fun _ _ => Or.inr ?_
          obtain ⟨hne1, -, hcap⟩ := h.inter _ hk k' hk' (Ne.symm hkk)
          exact (((hcap X hXT hX').2).resolve_left hne1).symm
        · filter_upwards [eventually_drop_notMem hX'] with y hy hy' using absurd hy' hy
      filter_upwards [hold, hoth] with y g1 g2 hy hlt
      rcases hsurf y hy with ⟨x, hx, e1, e2, e3⟩ | ⟨k', hk', hd⟩
      · have hd : drop x = drop y := ext3 (by simp [e1]) (by simp [e1]) (by simp [e2])
        refine e2 ▸ g1 x hx e1 e2 e3 ?_
        rw [hd]
        refine lt_of_cone hD0 hδ'0.le hcone.1 hcone.2 ?_
        have f1 : area2 X C (drop y) * L =
            along X B X C * area2 X B (drop y) - D * -along X B X (drop y) := by
          simp only [hL, hD, area2, along]
          ring
        have f2 : -along X C X (drop y) * L =
            along X B X C * -along X B X (drop y) + D * area2 X B (drop y) := by
          simp only [hL, hD, area2, along]
          ring
        rw [← f1, ← f2]
        calc area2 X C (drop y) * L < δ' * max 0 (-along X C X (drop y)) * L :=
              mul_lt_mul_of_pos_right hlt hL0
          _ = δ' * max 0 (-along X C X (drop y) * L) := by
            rw [mul_assoc, max_mul_of_nonneg _ _ hL0.le, zero_mul]
      · rcases g2 k' hk' hd with rfl | hB'
        · exfalso
          obtain ⟨β, γ, hβ, hγ, -, e1, e2, -⟩ := hcoord y hd
          rw [e1, e2] at hlt
          have := lt_of_small_cone (m := -m) (b := -γ) hβ hD0 hN0 hv hδ'0 (by rwa [abs_neg]) hδN
            (hlt.trans_eq (by congr 2; ring))
          linarith [mul_nonneg hβ hv.le, mul_nonneg hγ hu.le]
        · have hyX : drop y ≠ X := fun e => by
            rw [e, area2_self_mid] at hlt
            simp [along] at hlt
          have := ((h.push k' hk').height_lt hd).2 (hB'.symm ▸ hyX)
          rwa [drop_two, hB'] at this
    · have hXn : X ∉ segment ℝ A B := fun hXs => by
        have e0 := area2_eq_zero_of_mem_segment hXs
        rw [hXeq, area2_line, area2_self_mid, mul_zero, zero_add, mul_eq_zero] at e0
        exact e0.elim (fun e => by linarith) hp.area.ne
      filter_upwards [h.eventually_new hS hsurf hk hXT hXn] with y hy hyS hlt
      obtain ⟨β, γ, hβ, hγ, -, e1, e2, e3⟩ := hcoord y (hy hyS)
      rw [e1, e2] at hlt
      linarith [lt_of_small_cone (m := -m) (b := s - γ) hβ hD0 hN0 hv hδ'0 (by rwa [abs_neg]) hδN
        (hlt.trans_eq (by congr 2; ring))]
  · intro hne
    have hXn : X ∉ segment ℝ A B := fun hXs => by
      have e0 := area2_eq_zero_of_mem_segment hXs
      rw [hXeq, area2_line, area2_self_mid, mul_zero, zero_add, mul_eq_zero] at e0
      rcases e0 with e0 | e0
      · refine hne ?_
        rw [hXeq, e0]
        module
      · exact hp.area.ne e0
    filter_upwards [h.eventually_new hS hsurf hk hXT hXn] with y hy hyS hlt
    obtain ⟨β, γ, hβ, hγ, -, e1, e2, e3⟩ := hcoord y (hy hyS)
    rw [e1, e2] at hlt
    linarith [lt_of_small_cone hβ hD0 hN0 hv hδ'0 hδm hδN hlt, mul_nonneg hβ hv.le]

end IsBatch

end Knot.Filling
