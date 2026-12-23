/-
Monotone polygonal configurations with common levels.
-/
import Canon.Lemmas.LinkHomotopy.ClassGroup
import Canon.Lemmas.LinkHomotopy.Decide.ClosedPolygon

/-!
# Monotone polygonal configurations

Strands that pass through given points at the levels `k / H` and move straight in between form a
configuration when they never meet.  Cutting at a level where all strands are over their points
gives the product of the classes.

## Main definitions and results

* `LinkHomotopy.planarPath`, `LinkHomotopy.IsPlanar`, `LinkHomotopy.planarConfig`.
* `LinkHomotopy.ofPlanar_homotopic_reparam`: common changes of time are harmless.
* `LinkHomotopy.isPlanar_glue`: cutting at a level.
-/

open Set Function AffineMap
open scoped unitInterval
open DiscStringLink (openDisc centres)

noncomputable section

namespace LinkHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H a b : ℕ} {n : ℕ}

/-- Up to a middle vertex a polygonal line is the line through the vertices up to there. -/
theorem polyLine_add_left (v : ℕ → E) {y : ℝ} (hy : y ≤ a) :
    polyLine (a + b) v y = polyLine a v y := by
  rw [polyLine, polyLine, Finset.sum_range_add,
    Finset.sum_eq_zero (s := Finset.range b) fun k _ => ?_, add_zero]
  rw [max_eq_left (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]),
    min_eq_right zero_le_one, zero_smul]

/-- After a middle vertex a polygonal line is the line through the vertices from there. -/
theorem polyLine_add_right (v : ℕ → E) {y : ℝ} (hy : (a : ℝ) ≤ y) :
    polyLine (a + b) v y = polyLine b (fun k => v (a + k)) (y - a) := by
  rw [polyLine, polyLine, Finset.sum_range_add,
    Finset.sum_congr rfl fun k hk => show _ = v (k + 1) - v k by
      have hk' : (k : ℝ) + 1 ≤ a := by exact_mod_cast Finset.mem_range.1 hk
      rw [max_eq_right (by linarith), min_eq_left (by linarith), one_smul],
    Finset.sum_range_sub, ← add_assoc, add_sub_cancel]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
  rw [Nat.add_assoc]
  push_cast
  rw [sub_sub]

/-- A polygonal line only depends on its vertices. -/
theorem polyLine_congr {v w : ℕ → E} (h : ∀ k ≤ H, v k = w k) (y : ℝ) :
    polyLine H v y = polyLine H w y := by
  rw [polyLine, polyLine, h 0 (Nat.zero_le H)]
  refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
  rw [Finset.mem_range] at hk
  rw [h k hk.le, h (k + 1) hk]

/-- The polygonal line at its first time. -/
theorem polyLine_zero (v : ℕ → E) : polyLine H v 0 = v 0 := by
  rw [polyLine, Finset.sum_eq_zero fun k _ => ?_, add_zero]
  rw [max_eq_left (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]), min_eq_right zero_le_one,
    zero_smul]

/-- The polygonal line at its last time. -/
theorem polyLine_last (v : ℕ → E) : polyLine H v H = v H := by
  have h := polyLine_add_right (a := H) (b := 0) v (y := (H : ℝ)) le_rfl
  rw [Nat.add_zero, sub_self, polyLine_zero, Nat.add_zero] at h
  exact h

/-- A constant polygonal line. -/
theorem polyLine_const (c : E) (y : ℝ) : polyLine H (fun _ => c) y = c := by
  simp [polyLine]

/-- Every time lies on an edge. -/
theorem exists_edge (hH : H ≠ 0) {y : ℝ} (h₀ : 0 ≤ y) (h₁ : y ≤ H) :
    ∃ j < H, (j : ℝ) ≤ y ∧ y ≤ j + 1 := by
  rcases h₁.lt_or_eq with h | rfl
  · exact ⟨⌊y⌋₊, (Nat.floor_lt h₀).2 h, Nat.floor_le h₀, (Nat.lt_floor_add_one y).le⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH
    exact ⟨j, j.lt_succ_self, by push_cast; linarith, by push_cast; linarith⟩

/-- Traversed backwards, a polygonal line runs through the vertices in reverse order. -/
theorem polyLine_reverse (v : ℕ → E) (hH : H ≠ 0) {y : ℝ} (h₀ : 0 ≤ y) (h₁ : y ≤ H) :
    polyLine H (fun k => v (H - k)) y = polyLine H v (H - y) := by
  obtain ⟨j, hj, hj₁, hj₂⟩ := exists_edge hH h₀ h₁
  obtain ⟨d, rfl⟩ : ∃ d, H = j + 1 + d := ⟨H - (j + 1), by omega⟩
  rw [polyLine_eq _ hj hj₁ hj₂,
    polyLine_eq v (show d < j + 1 + d by omega) (by push_cast; linarith) (by push_cast; linarith),
    show j + 1 + d - j = d + 1 by omega, show j + 1 + d - (j + 1) = d by omega,
    lineMap_apply_module, lineMap_apply_module]
  push_cast
  match_scalars <;> ring

/-- The planar path through the vertices `v 0, …, v H`, each edge taking an equal time. -/
def planarPath (H : ℕ) (v : ℕ → ℂ) : C(I, ℂ) :=
  ⟨fun t => polyLine H v ((H : ℝ) * t), (continuous_polyLine H v).comp (by fun_prop)⟩

/-- The values of the planar path. -/
theorem planarPath_apply (H : ℕ) (v : ℕ → ℂ) (t : I) :
    planarPath H v t = polyLine H v ((H : ℝ) * t) := rfl

variable {p : Fin n ↪ openDisc}

/-- The vertices `v i` give disjoint monotone strands over `p`. -/
structure IsPlanar (p : Fin n ↪ openDisc) (H : ℕ) (v : Fin n → ℕ → ℂ) : Prop where
  left : ∀ i, v i 0 = centres p i
  right : ∀ i, v i H = centres p i
  mem : ∀ i t, planarPath H (v i) t ∈ Metric.closedBall (0 : ℂ) 1
  ne : ∀ i j, i ≠ j → ∀ t, planarPath H (v i) t ≠ planarPath H (v j) t

/-- The strand starts over its point. -/
theorem IsPlanar.path_zero {v : Fin n → ℕ → ℂ} (h : IsPlanar p H v) (i : Fin n) :
    planarPath H (v i) 0 = centres p i := by
  rw [planarPath_apply, Icc.coe_zero, mul_zero, polyLine_zero, h.left]

/-- The strand ends over its point. -/
theorem IsPlanar.path_one {v : Fin n → ℕ → ℂ} (h : IsPlanar p H v) (i : Fin n) :
    planarPath H (v i) 1 = centres p i := by
  rw [planarPath_apply, Icc.coe_one, mul_one, polyLine_last, h.right]

/-- The configuration of monotone polygonal strands. -/
def planarConfig {v : Fin n → ℕ → ℂ} (h : IsPlanar p H v) : Config (centres p) :=
  Config.ofPlanar (fun i => planarPath H (v i)) h.path_zero h.path_one h.mem h.ne

/-- The class of monotone polygonal strands. -/
def planarClass {v : Fin n → ℕ → ℂ} (h : IsPlanar p H v) : ConfigClass p :=
  ConfigClass.mk (planarConfig h)

/-- A common change of time does not change the class. -/
theorem ofPlanar_homotopic_reparam {q : Fin n → ℂ} {x y : Fin n → C(I, ℂ)}
    {hx0 : ∀ i, x i 0 = q i} {hx1 : ∀ i, x i 1 = q i}
    {hxm : ∀ i t, x i t ∈ Metric.closedBall (0 : ℂ) 1} {hxn : ∀ i j, i ≠ j → ∀ t, x i t ≠ x j t}
    {hy0 : ∀ i, y i 0 = q i} {hy1 : ∀ i, y i 1 = q i}
    {hym : ∀ i t, y i t ∈ Metric.closedBall (0 : ℂ) 1} {hyn : ∀ i j, i ≠ j → ∀ t, y i t ≠ y j t}
    (φ : C(I, I)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1) (h : ∀ i t, y i t = x i (φ t)) :
    (Config.ofPlanar x hx0 hx1 hxm hxn).Homotopic (Config.ofPlanar y hy0 hy1 hym hyn) := by
  let ψ : I → I → I := fun u t => Icc.convexComb t (φ t) u
  have hψ : Continuous fun w : I × I => ψ w.1 w.2 := by fun_prop
  have hψ0 : ∀ u, ψ u 0 = 0 := fun u => Subtype.ext (by simp [ψ, hφ0])
  have hψ1 : ∀ u, ψ u 1 = 1 := fun u => Subtype.ext (by simp [ψ, hφ1])
  let C : I → Config q := fun u => Config.ofPlanar
    (fun i => (x i).comp ⟨ψ u, hψ.comp (Continuous.prodMk_right u)⟩)
    (fun i => by simp [hψ0, hx0]) (fun i => by simp [hψ1, hx1]) (fun i t => hxm i _)
    fun i j hij t => hxn i j hij _
  have hC := Config.homotopic_of_family C fun i =>
    (((x i).continuous.comp hψ).prodMk (continuous_subtype_val.comp continuous_snd) :
      Continuous fun w : I × I => (x i (ψ w.1 w.2), ((w.2 : I) : ℝ)))
  have e0 : C 0 = Config.ofPlanar x hx0 hx1 hxm hxn :=
    Config.ext fun i t => Prod.ext (by simp [C, ψ, Config.ofPlanar]) rfl
  have e1 : C 1 = Config.ofPlanar y hy0 hy1 hym hyn :=
    Config.ext fun i t => Prod.ext (by simp [C, ψ, Config.ofPlanar, h]) rfl
  rwa [e0, e1] at hC

/-- Vertices put one after the other. -/
def glueVerts (a : ℕ) (u w : Fin n → ℕ → ℂ) (i : Fin n) (k : ℕ) : ℂ :=
  if k ≤ a then u i k else w i (k - a)

/-- **Cutting at a level.** -/
theorem isPlanar_glue {u w : Fin n → ℕ → ℂ} (hu : IsPlanar p a u) (hw : IsPlanar p b w)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ h : IsPlanar p (a + b) (glueVerts a u w), planarClass h = planarClass hu * planarClass hw := by
  have ha' : (0 : ℝ) < a := by positivity
  have hb' : (0 : ℝ) < b := by positivity
  have hl : ∀ i, ∀ y : ℝ, y ≤ a → polyLine (a + b) (glueVerts a u w i) y = polyLine a (u i) y :=
    fun i y hy => by
      rw [polyLine_add_left _ hy]
      exact polyLine_congr (fun k hk => if_pos hk) y
  have hr : ∀ i, ∀ y : ℝ, (a : ℝ) ≤ y →
      polyLine (a + b) (glueVerts a u w i) y = polyLine b (w i) (y - a) := fun i y hy => by
    rw [polyLine_add_right _ hy]
    refine polyLine_congr (fun k _ => ?_) _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [glueVerts, hu.right, hw.left]
    · rw [glueVerts, if_neg (by omega), Nat.add_sub_cancel_left]
  have key : ∀ t : I, (∃ s : I, ∀ i, planarPath (a + b) (glueVerts a u w i) t = planarPath a (u i) s) ∨
      ∃ s : I, ∀ i, planarPath (a + b) (glueVerts a u w i) t = planarPath b (w i) s := fun t => by
    rcases le_total (((a + b : ℕ) : ℝ) * t) a with h | h
    · refine Or.inl ⟨⟨((a + b : ℕ) : ℝ) * t / a, by have := t.2.1; positivity,
        (div_le_one ha').2 h⟩, fun i => ?_⟩
      rw [planarPath_apply, planarPath_apply, hl i _ h, mul_div_cancel₀ _ ha'.ne']
    · refine Or.inr ⟨⟨(((a + b : ℕ) : ℝ) * t - a) / b, div_nonneg (sub_nonneg.2 h) hb'.le,
        (div_le_one hb').2 ?_⟩, fun i => ?_⟩
      · have := mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg (a + b) : (0 : ℝ) ≤ _)
        push_cast at this ⊢
        linarith
      · rw [planarPath_apply, planarPath_apply, hr i _ h, mul_div_cancel₀ _ hb'.ne']
  have hP : IsPlanar p (a + b) (glueVerts a u w) := by
    refine ⟨fun i => (if_pos (Nat.zero_le a)).trans (hu.left i), fun i => ?_, fun i t => ?_,
      fun i j hij t => ?_⟩
    · rw [glueVerts, if_neg (by omega), Nat.add_sub_cancel_left, hw.right]
    · rcases key t with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [hs i]
      exacts [hu.mem i s, hw.mem i s]
    · rcases key t with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [hs i, hs j]
      exacts [hu.ne i j hij s, hw.ne i j hij s]
  refine ⟨hP, ?_⟩
  simp only [planarClass, ConfigClass.mk_mul_mk]
  rw [ConfigClass.mk_eq_mk_iff]
  -- the change of time
  let f : ℝ → ℝ := fun y => if y ≤ a then y / (2 * a) else 1 / 2 + (y - a) / (2 * b)
  have hf : Continuous f := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      fun y hy => ?_
    subst hy
    simp only [sub_self, zero_div, add_zero]
    field_simp
  let φ : C(I, I) := ⟨fun t => projIcc 0 1 zero_le_one (f (((a + b : ℕ) : ℝ) * t)),
    continuous_projIcc.comp (hf.comp (by fun_prop))⟩
  have hφ0 : φ 0 = 0 := Subtype.ext (by simp [φ, f])
  have hφ1 : φ 1 = 1 := Subtype.ext (by
    simp only [φ, f, ContinuousMap.coe_mk, Icc.coe_one, mul_one]
    rw [if_neg (by push_cast; linarith),
      show (1 : ℝ) / 2 + (((a + b : ℕ) : ℝ) - a) / (2 * b) = 1 by push_cast; field_simp; ring,
      projIcc_right])
  set c := (planarConfig hu).stack (planarConfig hw) with hc
  let x : Fin n → C(I, ℂ) := fun i => ⟨fun t => (c.path i t).1, by fun_prop⟩
  have hmono : c.IsMonotone :=
    Config.IsMonotone.stack (fun _ _ => rfl) fun _ _ => rfl
  have hcx : c = Config.ofPlanar x (fun i => by simp [x]) (fun i => by simp [x])
      (fun i t => (c.mem i t).1) fun i j hij t => hmono.fst_ne hij t :=
    Config.ext fun i t => Prod.ext rfl (hmono i t)
  rw [hcx]
  refine (ofPlanar_homotopic_reparam φ hφ0 hφ1 fun i t => ?_).symm
  show planarPath (a + b) (glueVerts a u w i) t = (c.path i (φ t)).1
  have hy0 : 0 ≤ ((a + b : ℕ) : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) t.2.1
  rw [planarPath_apply]
  rcases le_or_gt (((a + b : ℕ) : ℝ) * t) a with h | h
  · have hlo : ((a + b : ℕ) : ℝ) * t / (2 * a) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hv : (φ t : ℝ) = ((a + b : ℕ) : ℝ) * t / (2 * a) := by
      simp only [φ, f, ContinuousMap.coe_mk, if_pos h]
      rw [projIcc_of_mem _ ⟨by positivity, by linarith⟩]
    rw [hl i _ h, hc, Config.stack_path_of_le _ _ i (by rw [hv]; exact hlo)
      (s := ⟨((a + b : ℕ) : ℝ) * t / a, by positivity, (div_le_one ha').2 h⟩)
      (by rw [hv]; simp only; field_simp)]
    show _ = planarPath a (u i) _
    rw [planarPath_apply]
    simp only
    rw [mul_div_cancel₀ _ ha'.ne']
  · have h2 := mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg (a + b) : (0 : ℝ) ≤ _)
    push_cast at h2 h
    have hhi : 1 / 2 + (((a + b : ℕ) : ℝ) * t - a) / (2 * b) ≤ 1 := by
      rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]; push_cast; linarith
    have hpos : 0 < (((a + b : ℕ) : ℝ) * t - a) / (2 * b) :=
      div_pos (by push_cast; linarith) (by positivity)
    have hv : (φ t : ℝ) = 1 / 2 + (((a + b : ℕ) : ℝ) * t - a) / (2 * b) := by
      simp only [φ, f, ContinuousMap.coe_mk]
      rw [if_neg (by push_cast; linarith), projIcc_of_mem _ ⟨by linarith, hhi⟩]
    rw [hr i _ (by push_cast; linarith), hc, Config.stack_path_of_lt _ _ i
      (by rw [hv]; linarith)
      (s := ⟨(((a + b : ℕ) : ℝ) * t - a) / b,
        div_nonneg (by push_cast; linarith) hb'.le, (div_le_one hb').2 (by push_cast; linarith)⟩)
      (by rw [hv]; simp only; field_simp; ring)]
    show _ = planarPath b (w i) _
    rw [planarPath_apply]
    simp only
    rw [mul_div_cancel₀ _ hb'.ne']

end LinkHomotopy

end
