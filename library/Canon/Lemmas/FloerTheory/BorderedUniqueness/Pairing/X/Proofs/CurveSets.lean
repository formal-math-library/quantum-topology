/-
The curves of the capped diagram read on its two sides.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.TorusMap
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Picture.Crossings
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.Seam

/-!
# The curves of the capped diagram

The capped diagram has the pushed β-circles of the diagram and the pushed loops of the picture as
lower curves, and the pushed α-circles and completed arcs as β-circles.  Read on the two sides of
the seam they are the curves of the diagram and those of the picture; the middle of the seam meets
only the axes, in the four directions of the ends.

## Main definitions

* `FloerTheory.BorderedUniqueness.HasCappedCurves`: the circles of the capped diagram.

## Main results

* `FloerTheory.BorderedUniqueness.HasCappedCurves.mem_right`: the side of the diagram.
* `FloerTheory.BorderedUniqueness.HasCappedCurves.mem_left`: the side of the picture.
* `FloerTheory.BorderedUniqueness.HasCappedCurves.mem_middle`: the middle of the seam.
-/

open scoped Manifold ContDiff Real
open Set Metric Topology Function BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
  BorderedFloer.PointedMatchedCircle HeegaardFloer FloerTheory.DiagonalPiece
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- A curve line holds with a point all its translates. -/
theorem mem_curveLine_of_translate {κ : Fin 4} {x y : ℝ × ℝ} (h : IsTranslate x y)
    (hy : y ∈ curveLine κ) : x ∈ curveLine κ :=
  (h.mem_curveLine_iff κ).2 hy

/-- An axis is a line of the picture. -/
theorem mem_axis_iff (s : Fin 2) (x : ℝ × ℝ) :
    x ∈ curveLine (s.natAdd 2) ↔ ∃ t, IsTranslate x (axisPoint s t) := by
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · rw [show (Fin.natAdd 2 (0 : Fin 2) : Fin 4) = 2 from rfl, mem_curveLine_two]
    refine ⟨fun ⟨n, hn⟩ => ⟨x.2, n, 0, ?_⟩, fun ⟨t, i, j, h⟩ => ⟨i, ?_⟩⟩
    · ext <;> simp [axisPoint, hn]
    · simpa [axisPoint] using congrArg Prod.fst h
  · rw [show (Fin.natAdd 2 (1 : Fin 2) : Fin 4) = 3 from rfl, mem_curveLine_three]
    refine ⟨fun ⟨n, hn⟩ => ⟨x.1, 0, n, ?_⟩, fun ⟨t, i, j, h⟩ => ⟨j, ?_⟩⟩
    · ext <;> simp [axisPoint, hn]
    · simpa [axisPoint] using congrArg Prod.snd h

/-- A loop is the image of an axis under the shears. -/
theorem mem_loop_iff (s : Fin 2) (x : ℝ × ℝ) :
    x ∈ curveLine (s.castAdd 2) ↔ ∃ t, IsTranslate x (shears 0 (axisPoint s t)) := by
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · rw [show (Fin.castAdd 2 (0 : Fin 2) : Fin 4) = 0 from rfl]
    refine ⟨fun h => ?_, fun ⟨t, h⟩ => mem_curveLine_of_translate h ?_⟩
    · obtain ⟨n, hn⟩ := mem_curveLine_zero.1 h
      refine ⟨x.2 - upright 0, n, 0, ?_⟩
      ext
      · simp [axisPoint, shears, shearFst, shearSnd]; linarith
      · simp [axisPoint, shears, shearFst, shearSnd]
    · exact mem_curveLine_zero.2 ⟨0, by simp [axisPoint, shears, shearFst, shearSnd]⟩
  · rw [show (Fin.castAdd 2 (1 : Fin 2) : Fin 4) = 1 from rfl]
    refine ⟨fun h => ?_, fun ⟨t, h⟩ => mem_curveLine_of_translate h ?_⟩
    · obtain ⟨n, hn⟩ := mem_curveLine_one.1 h
      refine ⟨x.1 - sideways x.2, 0, n, ?_⟩
      have hy : x.2 = upright (x.1 - sideways x.2) + n := by linarith
      have hs : sideways (upright (x.1 - sideways x.2)) = sideways x.2 :=
        (congrArg sideways (show upright (x.1 - sideways x.2) = x.2 - n by linarith)).trans
          (sideways_sub_int x.2 n)
      ext
      · simp [axisPoint, shears, shearFst, shearSnd, hs]
      · simp [axisPoint, shears, shearFst, shearSnd]; linarith
    · exact mem_curveLine_one.2 ⟨0, by simp [axisPoint, shears, shearFst, shearSnd]⟩

/-- Pushing out keeps the loops. -/
theorem pushOut_mem_loop_iff {x : ℝ × ℝ} (hx : ¬IsTranslate x 0) {κ : Fin 4}
    (hκ : κ = 0 ∨ κ = 1) : pushOut x ∈ curveLine κ ↔ x ∈ curveLine κ := by
  have hout : ∀ {y}, y ∈ curveLine κ → 13 / 50 ≤ latticeDist y := fun {y} h =>
    loop_outside hκ h (round y.1) (round y.2)
  refine ⟨fun h => ?_, fun h => by rwa [pushOut_eq_self (hout h)]⟩
  rcases le_or_gt (13 / 50) (latticeDist x) with hd | hd
  · rwa [pushOut_eq_self hd] at h
  · have := hout h
    rw [(pushOut_near ((latticeDist_pos_iff x).2 hx) hd.le).1] at this
    linarith

/-- Pushing out keeps the axes. -/
theorem pushOut_mem_axis_iff {x : ℝ × ℝ} (hx : ¬IsTranslate x 0) (s : Fin 2) :
    pushOut x ∈ curveLine (s.natAdd 2) ↔ x ∈ curveLine (s.natAdd 2) := by
  rcases le_or_gt (13 / 50) (latticeDist x) with hd | hd
  · rw [pushOut_eq_self hd]
  have h0 := (latticeDist_pos_iff x).2 hx
  have hp := pushOut_eq h0 hd.le
  rw [hp.mem_curveLine_iff, (isTranslate_nearZero x).mem_curveLine_iff]
  set a := (1 / 4 + latticeDist x / 26) / latticeDist x
  have ha : a * latticeDist x = 1 / 4 + latticeDist x / 26 := div_mul_cancel₀ _ h0.ne'
  have key : ∀ {c : ℝ}, |c| ≤ latticeDist x →
      ((∃ n : ℤ, a * c = n) ↔ ∃ n : ℤ, c = n) := fun {c} hc => by
    have hz : ∀ {d : ℝ} {n : ℤ}, |d| < 1 → d = n → d = 0 := fun {d} {n} hd e => by
      subst e
      have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hd)
      simp [this]
    constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨0, ?_⟩
    · have hb : |a * c| < 1 := by
        rw [abs_mul, abs_of_pos (show 0 < a by positivity)]
        calc a * |c| ≤ a * latticeDist x := mul_le_mul_of_nonneg_left hc (by positivity)
          _ < 1 := by rw [ha]; linarith
      simpa [(show a ≠ 0 by positivity)] using hz hb hn
    · rw [hz (hc.trans_lt (by linarith)) hn]
      simp
  fin_cases s
  · exact key (le_max_left _ _)
  · exact key (le_max_right _ _)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {o : Manifold.Orientation (𝓡∂ 3) M}
  {H : AnalyticBorderedDiagram torusCircle} {e : H.Surface → M} {Hα Hβ : Set M} {turn : ℝ → ℝ}
  {Κ : torusCircle.Surface × ℝ → M} {push : M → M}
  {a : Fin (H.alphaCount + 1) → Circle → M} {b : Fin (H.alphaCount + 1 + 1) → Circle → M}
  {l : Fin 2 → Circle → M}

/-- The circles `a`, `b` and the loops `l` are the pushed curves of the capped diagram. -/
structure HasCappedCurves (φ : ℝ × ℝ → M) (e : H.Surface → M) (push : M → M)
    (a : Fin (H.alphaCount + 1) → Circle → M) (b : Fin (H.alphaCount + 1 + 1) → Circle → M)
    (l : Fin 2 → Circle → M) : Prop where
  /-- The α-circles are the β-circles of the diagram. -/
  range_lower : ∀ j, range (a j) = push '' (e '' range (H.beta (j.cast (add_comm _ _))))
  /-- The β-circles are the α-curves of the diagram. -/
  range_upper : ∀ i,
    range (b (circleIndex i)) = push '' alphaCurve H e (torusParametrisation φ) i
  /-- The loops are those of the picture. -/
  loop : ∀ (s : Fin 2) (t : ℝ),
    l s (Circle.exp (2 * Real.pi * t)) = push (φ (shears 0 (axisPoint s t)))

variable (hC : HasCappedCurves φ e push a b l)

include hC

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The pushed loop is the line of the picture. -/
theorem HasCappedCurves.range_loop (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) (s : Fin 2) :
    range (l s) = push '' (φ '' curveLine (s.castAdd 2)) := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    refine ⟨_, mem_image_of_mem φ ((mem_loop_iff s _).2 ⟨θ / (2 * π), isTranslate_refl _⟩), ?_⟩
    rw [← hC.loop, mul_div_cancel₀ _ (by positivity)]
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := (mem_loop_iff s x).1 hx
    exact ⟨_, (hC.loop s t).trans
      (congrArg push ((apply_eq_iff_isTranslate hφ _ _).2 ht.symm))⟩

omit hC in
omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The pushed core of a handle. -/
theorem image_handleCore (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) (s : Fin 2) :
    torusParametrisation φ '' Surface.handleCore torusCircle s =
      φ '' {x | x ∈ curveLine (s.natAdd 2) ∧ 1 / 4 ≤ latticeDist x} := by
  have hpair : IsTorusPair φ (torusParametrisation φ) :=
    ⟨hφ.apply_eq_iff, fun x => torusParametrisation_mk hφ x,
      (isEmbedding_torusParametrisation hφ).injective⟩
  have hd : ∀ t ∈ Ico (0 : ℝ) 1,
      (1 / 4 ≤ latticeDist (axisPoint s t) ↔ t ∈ Icc (1 / 4 : ℝ) (3 / 4)) := fun t ht => by
    have e : latticeDist (axisPoint s t) = |t - round t| := by
      obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
      all_goals simp [axisPoint, latticeDist, abs_nonneg]
    rw [e, abs_sub_round_eq_min, Int.fract_eq_self.2 ht, mem_Icc]
    rcases le_total t (1 - t) with h | h
    · rw [min_eq_left h]
      exact ⟨fun h' => ⟨h', by linarith⟩, fun h' => h'.1⟩
    · rw [min_eq_right h]
      exact ⟨fun h' => ⟨by linarith, by linarith⟩, fun h' => by linarith [h'.2]⟩
  ext y
  rw [hpair.mem_core_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨(mem_axis_iff s _).2 ⟨t, isTranslate_refl _⟩,
      (hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2 ht⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    obtain ⟨t, ht⟩ := (mem_axis_iff s x).1 hx
    have hf : IsTranslate (axisPoint s t) (axisPoint s (Int.fract t)) := by
      refine ⟨if s = 0 then 0 else ⌊t⌋, if s = 0 then ⌊t⌋ else 0, ?_⟩
      fin_cases s <;> ext <;> simp [axisPoint, Int.fract_add_floor]
    refine ⟨Int.fract t, (hd _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩).1 ?_,
      (apply_eq_iff_isTranslate hφ _ _).2 (ht.trans hf)⟩
    rwa [latticeDist_eq, ← nearZero_eq (ht.trans hf), ← latticeDist_eq]

variable (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
  (hP : IsPiece H o (torusParametrisation φ) e Hα Hβ turn)
  (hp : IsPush (torusParametrisation φ) Κ push)

include hφ hP hp

omit hC in
/-- A point of the boundary of the punctured surface. -/
theorem push_apply_ne {x : H.Surface} (hx : x ≠ H.puncture) (y : ℝ × ℝ) :
    push (e x) ≠ push (φ y) := fun h => by
  obtain ⟨w, hw⟩ := (range_torusParametrisation hφ).ge (hφ.range_eq.le (mem_range_self y))
  exact hP.ne_boundary hx w ((hp.isEmbedding.injective h).trans hw.symm)

/-- **The side of the diagram.** -/
theorem HasCappedCurves.mem_right {x : H.Surface} (hx : x ≠ H.puncture) :
    (∀ j, push (e x) ∈ range (a j) ↔ x ∈ range (H.beta (j.cast (add_comm _ _)))) ∧
    (∀ s, push (e x) ∉ range (l s)) ∧
    ∀ i, push (e x) ∈ range (b (circleIndex i)) ↔
      x ∈ range (Sum.elim H.alpha H.arc i) := by
  have hne : ∀ (A : Set H.Surface), A ⊆ {H.puncture}ᶜ →
      (push (e x) ∈ push '' (e '' A) ↔ x ∈ A) := fun A hA => by
    rw [hp.isEmbedding.injective.mem_set_image]
    exact hP.injOn.mem_image_iff hA hx
  have hoff : ∀ {γ : Circle → H.Surface}, Disjoint (range γ) H.endChart.source →
      range γ ⊆ {H.puncture}ᶜ := fun h => fun y hy e' =>
    disjoint_left.1 h hy ((mem_singleton_iff.1 e') ▸ H.endChart_spec.1)
  refine ⟨fun j => ?_, fun s h => ?_, fun i => ?_⟩
  · rw [hC.range_lower]
    exact hne _ (hoff (H.circle_spec.1 _).2)
  · rw [hC.range_loop hφ] at h
    obtain ⟨_, ⟨y, -, rfl⟩, hy⟩ := h
    exact push_apply_ne hφ hP hp hx y hy.symm
  · rw [hC.range_upper]
    rcases i with i | s
    · exact hne _ (hoff (H.circle_spec.2.1 i).2)
    · show push (e x) ∈ push '' (e '' (range (H.arc s) \ {H.puncture}) ∪ _) ↔ _
      rw [image_union, mem_union, hne _ (fun y hy => hy.2), image_handleCore hφ]
      refine ⟨?_, fun h => .inl ⟨h, hx⟩⟩
      rintro (h | ⟨_, ⟨y, -, rfl⟩, hy⟩)
      · exact h.1
      · exact absurd hy.symm (push_apply_ne hφ hP hp hx y)

/-- The pushed boundary meets no circle of the diagram. -/
theorem HasCappedCurves.notMem_circles (y : ℝ × ℝ) :
    (∀ j, push (φ y) ∉ range (a j)) ∧ ∀ i, push (φ y) ∉ range (b (circleIndex (Sum.inl i))) := by
  constructor <;> intro i h
  · rw [hC.range_lower] at h
    obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := h
    exact push_apply_ne hφ hP hp
      (fun e' : x = H.puncture => disjoint_left.1 (H.circle_spec.1 _).2 hx (e' ▸ H.endChart_spec.1)) y he
  · rw [hC.range_upper] at h
    obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := h
    exact push_apply_ne hφ hP hp
      (fun e' : x = H.puncture => disjoint_left.1 (H.circle_spec.2.1 i).2 hx (e' ▸ H.endChart_spec.1)) y he

/-- **The boundary outside the marked square.** -/
theorem HasCappedCurves.mem_outside (s : Fin 2) {y : ℝ × ℝ} (hy : 1 / 4 ≤ latticeDist y) :
    (push (φ y) ∈ range (l s) ↔ y ∈ curveLine (s.castAdd 2)) ∧
      (push (φ y) ∈ range (b (circleIndex (Sum.inr s))) ↔ y ∈ curveLine (s.natAdd 2)) := by
  constructor
  · rw [hC.range_loop hφ, hp.isEmbedding.injective.mem_set_image]
    exact apply_mem_image_iff hφ (fun x z h => mem_curveLine_of_translate h) y
  · rw [hC.range_upper]
    show push (φ y) ∈ push '' (e '' _ ∪ _) ↔ _
    rw [image_union, mem_union, image_handleCore hφ, hp.isEmbedding.injective.mem_set_image,
      hp.isEmbedding.injective.mem_set_image]
    rw [apply_mem_image_iff hφ
      (K := {x | x ∈ curveLine (s.natAdd 2) ∧ 1 / 4 ≤ latticeDist x})
      (fun x z h hz => ⟨mem_curveLine_of_translate h hz.1, by
        rw [latticeDist_eq, nearZero_eq h, ← latticeDist_eq]; exact hz.2⟩) y]
    refine ⟨?_, fun h => .inr ⟨h, hy⟩⟩
    rintro (⟨x, hx, he⟩ | h)
    · exact absurd (congrArg push he) (push_apply_ne hφ hP hp hx.2 y)
    · exact h.1

/-- **The side of the picture.** -/
theorem HasCappedCurves.mem_left (s : Fin 2) {x : ℝ × ℝ} (hx : ¬IsTranslate x 0) :
    (push (φ (pushOut x)) ∈ range (l s) ↔ x ∈ curveLine (s.castAdd 2)) ∧
      (push (φ (pushOut x)) ∈ range (b (circleIndex (Sum.inr s))) ↔
        x ∈ curveLine (s.natAdd 2)) := by
  obtain ⟨h1, h2⟩ := hC.mem_outside hφ hP hp s (latticeDist_pushOut hx).le
  exact ⟨h1.trans (pushOut_mem_loop_iff hx (by fin_cases s <;> simp)),
    h2.trans (pushOut_mem_axis_iff hx s)⟩

/-- **The middle of the seam.** -/
theorem HasCappedCurves.mem_middle (s : Fin 2) (u : Circle) :
    push (φ (rimPoint u)) ∉ range (l s) ∧
      (push (φ (rimPoint u)) ∈ range (b (circleIndex (Sum.inr s))) ↔
        ![(u : ℂ).im, (u : ℂ).re] s = 0) := by
  obtain ⟨hd, hn⟩ := rimPoint_spec u
  obtain ⟨h1, h2⟩ := hC.mem_outside hφ hP hp s hd.ge
  refine ⟨fun h => ?_, h2.trans ?_⟩
  · have hl : 13 / 50 ≤ latticeDist (rimPoint u) :=
      loop_outside (by fin_cases s <;> simp) (h1.1 h) (round _) (round _)
    linarith
  · have hm := (rimSize_spec u).1
    have ha : (1 / 4 / rimSize u) * rimSize u = 1 / 4 := div_mul_cancel₀ _ hm.ne'
    have key : ∀ {c : ℝ}, |c| ≤ rimSize u →
        ((∃ n : ℤ, 1 / 4 / rimSize u * -c = n) ↔ c = 0) := fun {c} hc => by
      refine ⟨fun ⟨n, e'⟩ => ?_, fun h => ⟨0, by simp [h]⟩⟩
      have hlt : |(n : ℝ)| < 1 := by
        rw [← e', abs_mul, abs_neg, abs_of_pos (show 0 < 1 / 4 / rimSize u by positivity)]
        calc _ ≤ 1 / 4 / rimSize u * rimSize u := mul_le_mul_of_nonneg_left hc (by positivity)
          _ < 1 := by rw [ha]; norm_num
      have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
      simpa [this, hm.ne'] using e'
    fin_cases s
    · exact key (le_max_left _ _)
    · exact key (le_max_right _ _)

end FloerTheory.BorderedUniqueness
