/-
The walls of a foam at a point over the end of an inner segment on the rim.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.FanCollars

/-!
# Walls over the outer end of an inner segment

Over a point of the rim where a segment leaves the disc and one in the disc ends, the walls reach
away along the outer segment.  Two points of a triangle over the point span one step of the
upright line, and along any other edge from an inner height there are two triangles.

## Main definitions

* `FloerLinks.TangleMaps.IsOuterEnd`: the outer end of an inner segment, with the segment that
  leaves.

## Main results

* `FloerLinks.TangleMaps.WallFrame.exists_collar_twin`: cells of outer layers are in the foam.
* `FloerLinks.TangleMaps.WallFrame.wall_ray`: the walls lie along the outer segment.
* `FloerLinks.TangleMaps.WallFrame.upright_step_of_two`: upright sides are steps.
* `FloerLinks.TangleMaps.WallFrame.exists_other_triangle`: two triangles at an edge of the walls.
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks.OneLine

namespace FloerLinks.TangleMaps

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'} {ε ε' : ℝ}

/-- The point of the set is an end of the segment, which leaves the set, and of one in the set. -/
structure IsOuterEnd (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) (e : Fin Γ.numEdges) (p : ℝ × ℝ) :
    Prop where
  /-- The point is in the set. -/
  mem : p ∈ U
  /-- It is an end of the segment. -/
  through : e ∈ Γ.segmentsThrough p
  /-- The segment leaves the set. -/
  outer : Γ.tail e ∉ U ∨ Γ.head e ∉ U
  /-- A segment in the set ends there. -/
  inner : (innerAt U Γ p).Nonempty

/-- The outer end is an end of the segment. -/
theorem IsOuterEnd.end_eq {e : Fin Γ.numEdges} {p : ℝ × ℝ} (hx : IsOuterEnd U Γ e p) :
    Γ.tail e = p ∨ Γ.head e = p :=
  PlaneWeb.mem_segmentsThrough.1 hx.through

namespace WallFrame

variable (h : WallFrame U W ε ε')
include h

/-- One segment leaves at the outer end of an inner one. -/
theorem eq_of_outer {e e' : Fin Γ.numEdges} {p : ℝ × ℝ} (hx : IsOuterEnd U Γ e p)
    (hout : Γ.tail e' ∉ U ∨ Γ.head e' ∉ U) (hpe : p ∈ segment ℝ (Γ.tail e') (Γ.head e')) :
    e' = e := by
  classical
  obtain ⟨f, hf⟩ := hx.inner
  have hpe₀ : p ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
    rcases hx.end_eq with q | q <;> rw [← q]
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  obtain ⟨-, -, hT⟩ := innerAt_outer h.rim hx.mem hf hx.outer hpe₀
  have hm := (innerAt_outer h.rim hx.mem hf hout hpe).1
  rw [hT, Finset.mem_insert, Finset.mem_singleton] at hm
  refine hm.resolve_right fun q => ?_
  subst q
  exact hout.elim (· (Finset.mem_filter.1 hf).2.1) (· (Finset.mem_filter.1 hf).2.2)

/-- A cell of an outer layer is in the foam, outside the piece. -/
theorem exists_collar_twin (c : FanCell U W ε ε') (hc : c.1.2 ≠ 1) :
    ∃ u, ¬ IsLocal U W u ∧ range (W.vertex u) = range (cellVertex U W ε ε' c) := by
  obtain ⟨k, hk⟩ := h.cell_not_local c
  suffices ∃ u, range (W.vertex u) = range (cellVertex U W ε ε' c) by
    obtain ⟨u, hu⟩ := this
    refine ⟨u, fun hl => hk ?_, hu⟩
    obtain ⟨m, hm⟩ : cellVertex U W ε ε' c k ∈ range (W.vertex u) := hu ▸ mem_range_self k
    exact hm ▸ hl m
  have rot : ∀ {f g : Fin 3 → (ℝ × ℝ) × ℝ} {r : Fin 3}, (∀ k, f (k + r) = g k) →
      range f = range g := fun {f g r} hr => by
    refine (range_subset_iff.2 fun i => ?_).antisymm (range_subset_iff.2 fun i => ?_)
    exacts [⟨i - r, by rw [← hr, sub_add_cancel]⟩, ⟨i + r, hr i⟩]
  obtain ⟨⟨e, l⟩, σ, hσ⟩ := c
  obtain rfl | rfl : l = 0 ∨ l = 2 := by dsimp only at hc; omega
  · obtain ⟨f, hf, -⟩ := h.lower
    obtain ⟨j, hj⟩ := (exists_lower_side (localPieces U W) (Γ.tail e.1) (Γ.head e.1)).2 σ hσ
    obtain ⟨r, hr⟩ := (hf e.1 j).2
    refine ⟨f (e.1, j), ?_⟩
    rw [rot hr, ← hj]
    rfl
  · obtain ⟨e₁, ht₁, hh₁⟩ := h.exists_top e.2
    obtain ⟨f, hf, -⟩ := h.upper
    obtain ⟨j, hj⟩ := (exists_upper_side (localPieces U W) (Γ.tail e.1) (Γ.head e.1)).2 σ hσ
    obtain ⟨r, hr⟩ := (hf e₁ j).2
    refine ⟨f (e₁, j), ?_⟩
    rw [rot hr, ht₁, hh₁, ← hj]
    rfl

variable {e : Fin Γ.numEdges} {p : ℝ × ℝ} (hx : IsOuterEnd U Γ e p)
include hx

/-- A triangle of the walls at the point lies along the outer segment. -/
theorem wall_ray {t : Fin W.numTriangles} (ht : ¬ IsLocal U W t) {i : Fin 3}
    (hi : (W.vertex t i).1 = p) (k : Fin 3) :
    ∃ c : ℝ, 0 ≤ c ∧ (W.vertex t k).1 - p = c • (Γ.segmentMiddle e - p) := by
  subst hi
  obtain ⟨e', hout, hseg, hdir⟩ := h.wall_at ht (i := i) hx.mem
  obtain ⟨-, hdir⟩ := hdir hx.inner
  obtain rfl := h.eq_of_outer hx hout hseg
  exact hdir k

/-- Along the ray of the outer segment only its end is in the set. -/
theorem ray_notMem {c : ℝ} (hc : 0 < c) : p + c • (Γ.segmentMiddle e - p) ∉ U := by
  intro hmem
  have hle : (0 : ℝ) < 1 / max 1 c := by positivity
  have hmem' := h.strict.convex hx.mem hmem (a := 1 - 1 / max 1 c) (b := 1 / max 1 c)
    (by
      have : (1 : ℝ) ≤ max 1 c := le_max_left _ _
      have h1 : 1 / max 1 c ≤ 1 := by rw [div_le_one (by positivity)]; exact this
      linarith) hle.le (by ring)
  set s := c / max 1 c
  have hs : 0 < s ∧ s ≤ 1 :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; exact le_max_right _ _⟩
  have heq : (1 - 1 / max 1 c) • p + (1 / max 1 c) • (p + c • (Γ.segmentMiddle e - p)) =
      p + s • (Γ.segmentMiddle e - p) := by
    simp only [s]
    match_scalars <;> field_simp
    ring
  rw [heq] at hmem'
  have hpe : p ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
    rcases hx.end_eq with q | q <;> rw [← q]
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have hmid : Γ.segmentMiddle e ∈ segment ℝ (Γ.tail e) (Γ.head e) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (smul_add _ _ _).symm⟩
  have hseg : p + s • (Γ.segmentMiddle e - p) ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
    have := convex_segment (𝕜 := ℝ) (Γ.tail e) (Γ.head e) hpe hmid
      (a := 1 - s) (b := s) (by linarith [hs.2]) hs.1.le (by ring)
    convert this using 1
    module
  have heq' := eq_of_mem_outer h.strict h.rim hx.outer hpe hx.mem hseg hmem'
  have hz : s • (Γ.segmentMiddle e - p) = 0 := by
    rw [← add_right_inj p, ← heq', add_zero]
  rw [smul_eq_zero, or_iff_right hs.1.ne', sub_eq_zero] at hz
  obtain ⟨g₁, g₂⟩ := Γ.segmentMiddle_ne e
  exact hx.end_eq.elim (fun q => g₁ (hz.trans q.symm)) fun q => g₂ (hz.trans q.symm)

/-- Two vertices of a triangle over the point span a step of the upright line. -/
theorem upright_step_of_two {t : Fin W.numTriangles} {i j : Fin 3} (hi : (W.vertex t i).1 = p)
    (hj : (W.vertex t j).1 = p) (hij : (W.vertex t i).2 < (W.vertex t j).2) :
    ((W.vertex t i).2, (W.vertex t j).2) ∈ uprightSteps U W ε ε' p := by
  have hne : i ≠ j := fun q => hij.ne (by rw [q])
  obtain ⟨u, a, b, hu, ha, hb, hab, hmem⟩ :=
    h.exists_local_upright hx.mem hx.through hx.outer hx.inner
      (z := ((W.vertex t i).2 + (W.vertex t j).2) / 2) (by
        have h₁ := W.mem_slab _ (Finset.mem_image.2 ⟨(t, i), Finset.mem_univ _, rfl⟩)
        have h₂ := W.mem_slab _ (Finset.mem_image.2 ⟨(t, j), Finset.mem_univ _, rfl⟩)
        exact ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩)
  -- the middle of the side is on the local side
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_range_of_mem_side (t := t) (t' := u) hne (s := 1 / 2)
    ⟨by norm_num, by norm_num⟩ (by
      set s := (((W.vertex t i).2 + (W.vertex t j).2) / 2 - (W.vertex u a).2) /
        ((W.vertex u b).2 - (W.vertex u a).2) with hs
      have hd : 0 < (W.vertex u b).2 - (W.vertex u a).2 := sub_pos.2 hab
      have hs₀ : 0 ≤ s := div_nonneg (sub_nonneg.2 hmem.1) hd.le
      have hs₁ : s ≤ 1 := (div_le_one hd).2 (by linarith [hmem.2])
      have := convex_convexHull ℝ (range (W.vertex u))
        (subset_convexHull ℝ _ (mem_range_self a)) (subset_convexHull ℝ _ (mem_range_self b))
        (a := 1 - s) (b := s) (by linarith) hs₀ (by ring)
      convert this using 1
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, hi, hj, ha, hb]; module
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hs]
        field_simp
        ring)
  have hmn : m ≠ n := fun q => hij.ne (by rw [← hm, ← hn, q])
  have key := h.upright_cases hx.mem hx.through hx.outer hx.inner hu (i := m) (j := n)
    (by rw [hm, hi]) (by rw [hn, hj]) (by rw [hm, hn]; exact hij)
  rw [hm, hn] at key
  refine mem_iUnion.2 ?_
  rcases key with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | hz
  · exact ⟨0, by simp [layerSteps, e₁, e₂]⟩
  · exact ⟨2, by simp [layerSteps, e₁, e₂]⟩
  · exact ⟨1, Or.inl hz⟩

/-- Every step of the upright line is in a triangle of the piece. -/
theorem exists_step_triangle {z : ℝ × ℝ} (hz : z ∈ uprightSteps U W ε ε' p) :
    ∃ t, IsLocal U W t ∧ (p, z.1) ∈ range (W.vertex t) ∧ (p, z.2) ∈ range (W.vertex t) := by
  obtain ⟨l, hl⟩ := mem_iUnion.1 hz
  obtain ⟨hlow, hupp⟩ := h.exists_collar_upright hx.mem hx.through hx.outer hx.inner
  obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  · obtain rfl : z = (0, ε) := hl
    exact hlow
  · exact h.exists_local_of_step hx.mem hx.through hx.outer hx.inner hl
  · obtain rfl : z = (1 - ε', 1) := hl
    exact hupp

/-- At an inner height an edge that leaves along the outer segment is in two triangles. -/
theorem exists_other_triangle {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) {x : (ℝ × ℝ) × ℝ} {c : ℝ}
    (hc : 0 < c) (hxp : x.1 - p = c • (Γ.segmentMiddle e - p)) {t : Fin W.numTriangles}
    (hv : (p, z) ∈ range (W.vertex t)) (hxt : x ∈ range (W.vertex t)) :
    ∃ u, u ≠ t ∧
      ∀ y, (p, z) ∈ range (W.vertex y) ∧ x ∈ range (W.vertex y) ↔ y = t ∨ y = u := by
  classical
  have hne : ((p, z) : (ℝ × ℝ) × ℝ) ≠ x := fun q => by
    rw [← congrArg Prod.fst q, sub_self] at hxp
    exact (h.ray_notMem hx hc) (by rw [← hxp, add_zero]; exact hx.mem)
  obtain ⟨k, hk⟩ := exists_side hv hxt hne
  have hnb : ¬ IsBoundary W.vertex (t, k) := fun hb => by
    rcases Sym2.eq_iff.1 hk with ⟨q₁, -⟩ | ⟨-, q₂⟩ <;>
      rcases W.boundary_mem_planes (t, k) hb with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩
    · rw [q₁] at b₁; exact hz.1.ne' b₁
    · rw [q₁] at b₁; exact hz.2.ne b₁
    · rw [q₂] at b₂; exact hz.1.ne' b₂
    · rw [q₂] at b₂; exact hz.2.ne b₂
  have h3 : ¬ IsBinding W.vertex (t, k) := fun hb => by
    -- a point of the edge close to the end is an inner point of the wall
    set θ := min (1 / 2) (1 / c) with hθ
    have hθ₀ : 0 < θ := lt_min (by norm_num) (by positivity)
    have hcθ : c * θ ≤ 1 := by
      calc c * θ ≤ c * (1 / c) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
        _ = 1 := by field_simp
    set q₀ : ℝ := if Γ.tail e = p then c * θ / 2 else 1 - c * θ / 2
    have hq₀ : q₀ ∈ Ioo (0 : ℝ) 1 := by
      have := mul_pos hc hθ₀
      simp only [q₀]; split_ifs <;> constructor <;> linarith
    have hline : AffineMap.lineMap (Γ.tail e) (Γ.head e) q₀ =
        p + (c * θ) • (Γ.segmentMiddle e - p) := by
      simp only [q₀, PlaneWeb.segmentMiddle, AffineMap.lineMap_apply_module]
      split_ifs with q
      · simp only [q]; module
      · simp only [hx.end_eq.resolve_left q]; module
    refine not_isBindingPoint_wallPoint h.walls (e := e) (q := (q₀, (1 - θ) * z + θ * x.2)) hq₀
      (by rw [hline]; exact h.ray_notMem hx (mul_pos hc hθ₀)) ?_
    have hx1 : x.1 = p + c • (Γ.segmentMiddle e - p) := by rw [← hxp]; abel
    have hθ₁ : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    unfold Trace.IsBindingPoint
    rcases Sym2.eq_iff.1 hk with ⟨q₁, q₂⟩ | ⟨q₁, q₂⟩
    · refine ⟨(t, k), θ, ⟨hθ₀, hθ₁⟩, ?_, hb⟩
      rw [q₁, q₂, wallPoint, hline]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, hx1]; module
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]; ring
    · refine ⟨(t, k), 1 - θ, ⟨by linarith, by linarith⟩, ?_, hb⟩
      rw [q₁, q₂, wallPoint, hline]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, hx1]; module
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]; ring
  have hcard : Nat.card {y // (p, z) ∈ range (W.vertex y) ∧ x ∈ range (W.vertex y)} = 2 := by
    have hle := W.sides_le (t, k)
    have hpos : 0 < (sidesAlong W.vertex (t, k)).card :=
      Finset.card_pos.2 ⟨(t, k), by simp [sidesAlong]⟩
    rw [← card_sidesAlong_eq W.vertex_injective hk]
    unfold IsBoundary at hnb
    unfold IsBinding at h3
    omega
  obtain ⟨y₁, y₂, hy, huniv⟩ := Nat.card_eq_two_iff.1 hcard
  have hall : ∀ y : {y // (p, z) ∈ range (W.vertex y) ∧ x ∈ range (W.vertex y)},
      y = y₁ ∨ y = y₂ := fun y => by
    have : y ∈ ({y₁, y₂} : Set _) := huniv ▸ mem_univ y
    simpa using this
  rcases hall ⟨t, hv, hxt⟩ with q | q
  · refine ⟨y₂.1, fun q' => hy ((Subtype.ext q').trans q).symm, fun y => ⟨fun hy' => ?_, ?_⟩⟩
    · exact (hall ⟨y, hy'⟩).imp (fun r => congrArg Subtype.val (r.trans q.symm))
        fun r => congrArg Subtype.val r
    · rintro (rfl | rfl)
      exacts [⟨hv, hxt⟩, y₂.2]
  · refine ⟨y₁.1, fun q' => hy ((Subtype.ext q').trans q), fun y => ⟨fun hy' => ?_, ?_⟩⟩
    · exact ((hall ⟨y, hy'⟩).imp (fun r => congrArg Subtype.val r)
        fun r => congrArg Subtype.val (r.trans q.symm)).symm
    · rintro (rfl | rfl)
      exacts [⟨hv, hxt⟩, y₁.2]

end WallFrame

end FloerLinks.TangleMaps

end
