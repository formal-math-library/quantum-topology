/-
Roundings of integer polygons that draw a code, with their diagrams.
-/
import Canon.Lemmas.Diagram.NumberedUnique.IntegerPolygons
import Canon.Lemmas.Diagram.PolygonMarking

/-!
# Roundings of drawings

Integer polygons that draw a code have roundings, as near to them as desired, with a diagram on
which the code is marked in the middles of the edges.  Near a vertex a coordinate that both edges
there keep is a coordinate that the rounding keeps.

## Main results

* `FurtherProofs.HaydenSundberg.exists_marked_rounding`
* `FurtherProofs.HaydenSundberg.apply_eq_of_const`
-/

noncomputable section

open Set Knot Diagram Diagram.IntPolygons
open scoped Manifold InnerProductSpace

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ} {m : Fin k → ℕ} {D : PD} {u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ}
  {A B : Fin D.numCrossings → Σ j : Fin k, Fin (m j + 1)} {ε : Fin D.numCrossings → ℤˣ}

/-- The passages of a crossing of a drawing. -/
theorem crossing_of_draws (h : Draws D u A B ε) (c : Fin D.numCrossings) :
    (mid (A c)).2 ∈ Ioo (0 : ℝ) 1 ∧ (mid (B c)).2 ∈ Ioo (0 : ℝ) 1 ∧
      polygonShadow (polygonPoint (vertices 1 u) (mid (A c))) =
        polygonShadow (polygonPoint (vertices 1 u) (mid (B c))) ∧
      polygonTurn (vertices 1 u) (mid (A c)).1 (mid (B c)).1 ≠ 0 ∧
      (D.oddOver c = true ↔ polygonPoint (vertices 1 u) (mid (A c)) 2 <
        polygonPoint (vertices 1 u) (mid (B c)) 2) := by
  obtain ⟨m0, m1, ht, -, hov⟩ := h.crossing c
  refine ⟨by norm_num [mid], by norm_num [mid], ?_, ?_, by simp [hov, h.height_lt one_pos c]⟩
  · simp only [polygonShadow, mid, (point_eq (A c) _).1, (point_eq (A c) _).2.1,
      (point_eq (B c) _).1, (point_eq (B c) _).2.1]
    have m0' : ((tail u (A c)).1 : ℝ) + (head u (A c)).1 =
        (tail u (B c)).1 + (head u (B c)).1 := by exact_mod_cast m0
    have m1' : ((tail u (A c)).2.1 : ℝ) + (head u (A c)).2.1 =
        (tail u (B c)).2.1 + (head u (B c)).2.1 := by exact_mod_cast m1
    exact Prod.ext (by linear_combination m0' / 2) (by linear_combination m1' / 2)
  · change polygonTurn (vertices 1 u) (A c) (B c) ≠ 0
    rw [polygonTurn_eq]
    exact mul_ne_zero (pow_ne_zero _ one_ne_zero) (Int.cast_ne_zero.2 ht)

/-- The shadows of the edges of a drawing meet inside the edges only, and there they cross. -/
theorem regular_of_draws (h : Draws D u A B ε) :
    ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint (vertices 1 u) p) =
        polygonShadow (polygonPoint (vertices 1 u) q) →
        0 < p.2 ∧ polygonTurn (vertices 1 u) p.1 q.1 ≠ 0 := fun p hp q hq hne he => by
  obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h.exists_passage one_pos hp.2 hq.2 hne he
  · exact ⟨(crossing_of_draws h c).1.1, (crossing_of_draws h c).2.2.2.1⟩
  · refine ⟨(crossing_of_draws h c).2.1.1, ?_⟩
    rw [polygonTurn_swap]
    exact neg_ne_zero.2 (crossing_of_draws h c).2.2.2.1

/-- **Roundings of drawings.**  Polygons that draw a code have roundings, as near as desired, with a
diagram on which the code is marked in the middles of the edges. -/
theorem exists_marked_rounding (h : Draws D u A B ε) {o : D.Orientation}
    (ho : ∀ d, o.out d = true ↔ direction u A B ε d = 1) {r₀ ρ η : ℝ} (hr₀ : 0 < r₀) (hρ : 0 < ρ)
    (hη : 0 < η) :
    ∃ r ≤ r₀, ∃ (L : Link 𝓘(ℝ, E3) E3 k) (P : PlaneDiagram k), IsRounding (vertices 1 u) L r ∧
      IsNear (fun j => polygonLoop (vertices 1 u j)) ρ η L ∧ P.IsProjectionOf L ∧
      D.IsMarking o P (fun d => (passage A B d).1)
        fun d => polygonAngle (m (passage A B d).1) (((passage A B d).2 : ℕ) + 1 / 2) := by
  have hsh : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint (vertices 1 u) p) =
        polygonShadow (polygonPoint (vertices 1 u) q) →
        ∃ c, (p = mid (A c) ∧ q = mid (B c)) ∨ (p = mid (B c) ∧ q = mid (A c)) :=
    fun p hp q hq hne he => h.exists_passage one_pos hp.2 hq.2 hne he
  have hinj : Function.Injective (Sum.elim (fun c => mid (A c)) fun c => mid (B c)) := by
    have e : Sum.elim (fun c => mid (A c)) (fun c => mid (B c)) = mid ∘ Sum.elim A B := by
      ext x <;> cases x <;> rfl
    rw [e]
    exact Function.Injective.comp (fun p q e' => congrArg Prod.fst e') h.injective
  have hc := crossing_of_draws h
  have hloops : D.loops = (Finset.univ.filter fun j : Fin k =>
      ∀ c, (mid (A c)).1.1 ≠ j ∧ (mid (B c)).1.1 ≠ j).card := by
    rw [h.loops, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    obtain ⟨c, hc' | hc'⟩ := h.covered j
    exacts [(hj c).1 hc', (hj c).2 hc']
  obtain ⟨r₁, hr₁, H⟩ := exists_pos_forall_mem_Ioo (fun c => (hc c).1) (fun c => (hc c).2.1)
  obtain ⟨r, -, hle, L, hL, hnear⟩ := exists_isRounding (h.injOn_polygonPoint one_pos)
    (regular_of_draws h) (lt_min hr₀ hr₁) hρ hη
  have hr := H r (hle.trans (min_le_right _ _))
  obtain ⟨-, P, -, hP, -⟩ := hL.exists_presents hinj hc hsh (h.edge_spec one_pos) hloops hr
  have hm := hL.isMarking hinj hc hsh (h.edge_spec one_pos) hloops hr hP (o := o) fun d => by
    rw [h.dartDirection_eq one_pos]
    exact ho d
  simp only [Draws.dartPassage_eq, polygonPlace_mid] at hm
  exact ⟨r, hle.trans (min_le_left _ _), L, P, hL, hnear, hP, hm⟩

variable {L : Link 𝓘(ℝ, E3) E3 k} {r ρ η : ℝ}

/-- Along two edges that keep a coordinate the polygon keeps it. -/
theorem polygonRun_apply_eq (j : Fin k) {z : ℤ} {l : Fin 3} {x : ℝ}
    (h₁ : vertices 1 u j (polygonEdgeAt (m j) z - 1) l = x)
    (h₂ : vertices 1 u j (polygonEdgeAt (m j) z) l = x)
    (h₃ : vertices 1 u j (polygonEdgeAt (m j) z + 1) l = x) {t : ℝ} (ht : |t - z| ≤ 1) :
    polygonRun (vertices 1 u j) t l = x := by
  obtain ⟨h4, h5⟩ := abs_le.1 ht
  rcases le_total (z : ℝ) t with h | h
  · have hf : ⌊(z : ℝ)⌋ = z := Int.floor_intCast z
    rw [polygonRun_of_floor_le _ (z : ℝ) (by rw [hf]; exact h) (by rw [hf]; linarith),
      AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, h₂, h₃]
    simp only [smul_eq_mul]
    ring
  · have hf : ⌊(z : ℝ) - 1⌋ = z - 1 := by rw [Int.floor_sub_one, Int.floor_intCast]
    rw [polygonRun_of_floor_le _ ((z : ℝ) - 1) (by rw [hf]; push_cast; linarith)
      (by rw [hf]; push_cast; linarith), AffineMap.lineMap_apply_module, PiLp.add_apply,
      PiLp.smul_apply, PiLp.smul_apply, polygonEdgeAt_sub_one, h₁, sub_add_cancel, h₂]
    simp only [smul_eq_mul]
    ring

/-- **Kept coordinates.**  Near a vertex where both edges keep a coordinate the rounding keeps
it. -/
theorem apply_eq_of_const (h : Draws D u A B ε) (hL : IsRounding (vertices 1 u) L r)
    (hnear : IsNear (fun j => polygonLoop (vertices 1 u j)) ρ η L) (j : Fin k)
    (hρ : ρ * ((m j : ℝ) + 1) / (2 * Real.pi) ≤ 1 / 4) {z : ℤ} {l : Fin 3} {x : ℝ}
    (h₁ : vertices 1 u j (polygonEdgeAt (m j) z - 1) l = x)
    (h₂ : vertices 1 u j (polygonEdgeAt (m j) z) l = x)
    (h₃ : vertices 1 u j (polygonEdgeAt (m j) z + 1) l = x) {t : ℝ} (ht : |t - z| ≤ 3 / 4) :
    L j (polygonAngle (m j) t) l = x := by
  have hr := hL.lt
  obtain ⟨w, -, μ, hμ, hw⟩ :=
    exists_monoRate_polygonLoop_vertex (h.injOn_polygonPoint one_pos) (regular_of_draws h) j z
  have hd : Differentiable ℝ (L j) := (L.contDiff j).differentiable (by simp)
  have hmono : ∀ {x y}, polygonAngle (m j) x ≤ polygonAngle (m j) y ↔ x ≤ y :=
    (polygonAngle_strictMono _).le_iff_le
  have hsub : ∀ x y, polygonAngle (m j) x - polygonAngle (m j) y =
      2 * Real.pi / ((m j : ℝ) + 1) * (x - y) := polygonAngle_sub (m j)
  have hρ' : ρ ≤ 2 * Real.pi / ((m j : ℝ) + 1) * (1 / 4) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ Real.two_pi_pos] at hρ
    linarith
  have hrun : ∀ s ∈ Icc (polygonAngle (m j) (z - 1)) (polygonAngle (m j) (z + 1)),
      polygonLoop (vertices 1 u j) s l = x := fun s hs => by
    obtain ⟨s, rfl⟩ : ∃ t, polygonAngle (m j) t = s := ⟨_, polygonAngle_mul_div (m j) s⟩
    rw [polygonLoop_polygonAngle]
    exact polygonRun_apply_eq j h₁ h₂ h₃
      (abs_le.2 ⟨by linarith [hmono.1 hs.1], by linarith [hmono.1 hs.2]⟩)
  -- the velocity has no component in the kept direction
  have hzero : ∀ θ ∈ Icc (polygonAngle (m j) (z - 3 / 4)) (polygonAngle (m j) (z + 3 / 4)),
      deriv (L j) θ l = 0 := by
    intro θ hθ
    have key : ∀ a : ℝ, 0 < ⟪deriv (L j) θ, w⟫_ℝ + a * deriv (L j) θ l := fun a => by
      have h4 := hnear.2 j θ (w + a • EuclideanSpace.single l 1) μ hμ fun s t hs hst ht => by
        have e1 := hsub (z - 3 / 4) (z - 1)
        have e2 := hsub (z + 1) (z + 3 / 4)
        have hs' : polygonAngle (m j) (z - 1) ≤ s := by linarith [hθ.1]
        have ht' : t ≤ polygonAngle (m j) (z + 1) := by linarith [hθ.2]
        rw [inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
          PiLp.sub_apply, hrun t ⟨hs'.trans hst, ht'⟩, hrun s ⟨hs', hst.trans ht'⟩, sub_self,
          map_zero, mul_zero, add_zero]
        exact hw s t hs' hst ht'
      rwa [inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right, one_mul] at h4
    by_contra hne
    have := key (-(⟪deriv (L j) θ, w⟫_ℝ / deriv (L j) θ l))
    rw [neg_mul, div_mul_cancel₀ _ hne, add_neg_cancel] at this
    exact lt_irrefl _ this
  have hder : ∀ θ, HasDerivAt (fun θ => L j θ l) (deriv (L j) θ l) θ := fun θ =>
    (EuclideanSpace.proj l : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt θ (hd θ).hasDerivAt
  have hmem : ∀ t : ℝ, |t - z| ≤ 3 / 4 → polygonAngle (m j) t ∈
      Icc (polygonAngle (m j) (z - 3 / 4)) (polygonAngle (m j) (z + 3 / 4)) := fun t ht =>
    ⟨hmono.2 (by linarith [(abs_le.1 ht).1]), hmono.2 (by linarith [(abs_le.1 ht).2])⟩
  have hhalf : |(z : ℝ) + 1 / 2 - z| ≤ 3 / 4 := by
    rw [add_sub_cancel_left]
    norm_num
  have h6 := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le (C := 0)
    (f := fun θ => L j θ l) (fun θ _ => (hder θ).differentiableAt)
    (fun θ hθ => by rw [(hder θ).deriv, hzero θ hθ, norm_zero]) (hmem _ hhalf) (hmem t ht)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h6
  have hfr : Int.fract ((z : ℝ) + 1 / 2) = 1 / 2 := by
    rw [Int.fract_intCast_add, Int.fract_eq_self]
    norm_num
  rw [h6, hL.apply_eq j _ (by rw [hfr]; constructor <;> linarith), polygonLoop_polygonAngle]
  exact polygonRun_apply_eq j h₁ h₂ h₃ (hhalf.trans (by norm_num))

/-- **The place of a rounding.**  A point of a rounding with short corners is on an edge or near a
vertex, where it keeps the coordinates that both edges keep. -/
theorem exists_edge_or_vertex (h : Draws D u A B ε) (hL : IsRounding (vertices 1 u) L r)
    (hnear : IsNear (fun j => polygonLoop (vertices 1 u j)) ρ η L) (j : Fin k)
    (hρ : ρ * ((m j : ℝ) + 1) / (2 * Real.pi) ≤ 1 / 4) {Λ : ℝ}
    (hΛ : ∀ i, ‖vertices 1 u j (i + 1) - vertices 1 u j i‖ ≤ Λ) (hr : Λ * r + η ≤ 1 / 2) (θ : ℝ) :
    ∃ i : Fin (m j + 1),
      (∃ τ ∈ Icc (0 : ℝ) 1,
        L j θ = AffineMap.lineMap (vertices 1 u j i) (vertices 1 u j (i + 1)) τ) ∨
      ∀ l, |L j θ l - vertices 1 u j i l| ≤ 1 / 2 ∧
        (vertices 1 u j (i - 1) l = vertices 1 u j i l →
          vertices 1 u j (i + 1) l = vertices 1 u j i l → L j θ l = vertices 1 u j i l) := by
  obtain ⟨t, rfl⟩ : ∃ t, polygonAngle (m j) t = θ := ⟨_, polygonAngle_mul_div (m j) θ⟩
  by_cases ht : Int.fract t ∈ Icc r (1 - r)
  · refine ⟨polygonEdgeAt (m j) t, .inl ⟨_, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩⟩
    rw [hL.apply_eq j t ht, polygonLoop_polygonAngle, polygonRun_eq]
  obtain ⟨z, hz⟩ : ∃ z : ℤ, |t - z| ≤ r := by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · refine ⟨⌊t⌋, ?_⟩
      rw [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg t)]
      exact ht.le
    · refine ⟨⌊t⌋ + 1, ?_⟩
      rw [Int.cast_add, Int.cast_one, ← sub_sub, Int.self_sub_floor,
        abs_of_nonpos (by linarith [Int.fract_lt_one t])]
      linarith
  have hr8 := hL.lt
  refine ⟨polygonEdgeAt (m j) z, .inr fun l => ⟨?_, fun h1 h2 =>
    apply_eq_of_const h hL hnear j hρ h1 rfl h2 (by linarith)⟩⟩
  have e : vertices 1 u j (polygonEdgeAt (m j) z) = polygonRun (vertices 1 u j) z := by
    rw [polygonRun_eq, Int.fract_intCast, AffineMap.lineMap_apply_zero]
  have h1 := norm_polygonRun_sub_le_abs (vertices 1 u j) hΛ (s := z) (t := t) (by linarith)
  have h2 : ‖L j (polygonAngle (m j) t) - polygonRun (vertices 1 u j) t‖ ≤ η :=
    polygonLoop_polygonAngle (vertices 1 u j) t ▸ hnear.1 j (polygonAngle (m j) t)
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ 0)
  have h3 := mul_le_mul_of_nonneg_left hz hΛ0
  rw [← Real.norm_eq_abs, ← PiLp.sub_apply, e]
  refine (PiLp.norm_apply_le _ l).trans ((norm_sub_le_norm_sub_add_norm_sub _
    (polygonRun (vertices 1 u j) t) _).trans ?_)
  linarith

end FurtherProofs.HaydenSundberg

end
