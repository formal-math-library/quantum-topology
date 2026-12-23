/-
Bindings and turns of two triangulations of one polyhedron.
-/
import Canon.Lemmas.FloerLinks.TraceCones
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Two triangulations of one polyhedron

Three half-planes along a line are not the cone of a plane or of two half-planes.  So two
triangulations of one polyhedron have the same binding points away from their vertices, and at
such a point their bindings run along one line, half-plane by half-plane.  Where neither has a
binding the turns of the triangles of each are coherent.

## Main definitions

* `FloerLinks.Trace.inner`: the inside of a triangle.
* `FloerLinks.Trace.Meets`: two triangles share inner points.
* `FloerLinks.Trace.SameTurn`: two triangles are turned the same way.

## Main results

* `FloerLinks.Trace.exists_binding_match`: binding points and their half-planes agree.
* `FloerLinks.Trace.IsSpatial.meets_of_mem`: triangles through a common inner point meet.
-/

open GlFoam GlFoam.Triangulation Set Filter Topology

namespace FloerLinks.Trace

variable {T T' : ℕ} (V : Fin T → Fin 3 → Space) (V' : Fin T' → Fin 3 → Space)

/-- The inside of a triangle. -/
def inner (t : Fin T) : Set Space :=
  {x | ∃ w : Fin 3 → ℝ, (∀ k, 0 < w k) ∧ ∑ k, w k = 1 ∧ comb V t w = x}

/-- The determinant of the two edge vectors of a triangle and a vector. -/
def turnOf (t : Fin T) (w : Space) : ℝ :=
  det3 (V t 1 - V t 0) (V t 2 - V t 0) w

/-- The triangles share inner points. -/
def Meets (t : Fin T) (t' : Fin T') : Prop :=
  (inner V t ∩ inner V' t').Nonempty

/-- The triangles are turned the same way. -/
def SameTurn (t : Fin T) (t' : Fin T') : Prop :=
  ∀ w, 0 < turnOf V t w ↔ 0 < turnOf V' t' w

/-- The side of a binding has the point inside it. -/
def IsBindingPoint (x : Space) : Prop :=
  ∃ s, ∃ θ ∈ Ioo (0 : ℝ) 1, tail V s + θ • (head V s - tail V s) = x ∧ IsBinding V s

variable {V V'}

theorem Meets.symm {t : Fin T} {t' : Fin T'} (h : Meets V V' t t') : Meets V' V t' t := by
  rwa [Meets, inter_comm]

theorem inner_subset_hull (t : Fin T) : inner V t ⊆ convexHull ℝ (range (V t)) :=
  fun _ ⟨w, hw₀, hw, e⟩ => (mem_hull_iff t _).2 ⟨w, fun k => (hw₀ k).le, hw, e⟩

/-- The determinant seen from a point of the edge of a side. -/
theorem turnOf_side (s : Fin T × Fin 3) (θ : ℝ) (w : Space) :
    turnOf V s.1 w = det3 (head V s - tail V s)
      (apexFrom V (tail V s + θ • (head V s - tail V s)) s) w := by
  obtain ⟨t, k⟩ := s
  have h1 : ∀ k : Fin 3, turnOf V t w =
      det3 (V t (k + 1) - V t k) (V t (k + 2) - V t k) w := by
    intro k
    fin_cases k <;> simp [turnOf, det3] <;> ring
  rw [h1 k]
  simp only [apexFrom, Triangulation.tail, Triangulation.head, det3, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem det3_combine (u v w : Space) (a b c e : ℝ) :
    det3 (a • u + b • v) (c • u + e • v) w = (a * e - b * c) * det3 u v w := by
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Three half-planes along a line that meet only in it do not lie in one plane. -/
theorem no_three_pages_in_plane {D u v : Space} (hD : D ≠ 0) (n : Fin 3 → Space)
    (hn : ∀ i, ∃ a b : ℝ, n i = a • u + b • v) (hDu : ∃ a b : ℝ, D = a • u + b • v)
    (hmeet : ∀ i j, i ≠ j → ∀ a a' b b' : ℝ, 0 ≤ b → 0 ≤ b' →
      a • D + b • n i = a' • D + b' • n j → b = 0) : False := by
  obtain ⟨d₁, d₂, rfl⟩ := hDu
  choose p q hpq using hn
  have hc : ∀ i, d₁ * q i - d₂ * p i ≠ 0 := by
    intro i h0
    obtain ⟨c, hc⟩ : ∃ c : ℝ, n i = c • (d₁ • u + d₂ • v) := by
      by_cases h1 : d₁ = 0
      · subst h1
        have h2 : d₂ ≠ 0 := by rintro rfl; simp at hD
        have : p i = 0 := by
          simpa [h2] using h0
        exact ⟨q i / d₂, by
          rw [hpq, this]
          simp [smul_smul, div_mul_cancel₀ _ h2]⟩
      · refine ⟨p i / d₁, ?_⟩
        rw [hpq]
        match_scalars
        · field_simp
        · field_simp
          linarith
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, i ≠ j := (exists_ne i).imp fun _ => Ne.symm
    exact one_ne_zero (hmeet i j hj 0 c 1 0 zero_le_one le_rfl (by rw [hc]; module))
  have key : ∀ i j, i ≠ j → 0 < d₁ * q i - d₂ * p i → 0 < d₁ * q j - d₂ * p j → False := by
    intro i j hij hi hj
    refine hj.ne' (hmeet i j hij 0 (p i * q j - q i * p j) _ _ hj.le hi.le ?_)
    rw [hpq i, hpq j]
    module
  have key' : ∀ i j, i ≠ j → d₁ * q i - d₂ * p i < 0 → d₁ * q j - d₂ * p j < 0 → False := by
    intro i j hij hi hj
    refine (neg_pos.2 hj).ne' (hmeet i j hij 0 (-(p i * q j - q i * p j)) _ _
      (neg_pos.2 hj).le (neg_pos.2 hi).le ?_)
    rw [hpq i, hpq j]
    module
  rcases lt_or_gt_of_ne (hc 0) with h₀ | h₀ <;> rcases lt_or_gt_of_ne (hc 1) with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne (hc 2) with h₂ | h₂
  all_goals first
    | exact key 0 1 (by decide) h₀ h₁ | exact key 0 2 (by decide) h₀ h₂
    | exact key 1 2 (by decide) h₁ h₂ | exact key' 0 1 (by decide) h₀ h₁
    | exact key' 0 2 (by decide) h₀ h₂ | exact key' 1 2 (by decide) h₁ h₂

/-- Half-planes along a line whose union is kept by moves in a second direction lie in the plane of
the two directions. -/
theorem pages_in_span {ι : Type*} [Finite ι] {D D' : Space} (hpar : ∀ c : ℝ, D' ≠ c • D)
    (n : ι → Space)
    (hinv : ∀ i (r : ℝ), ∃ j, ∃ a b : ℝ, n i + r • D' = a • D + b • n j) (i : ι) :
    ∃ a b : ℝ, n i = a • D + b • D' := by
  choose f a b he using hinv i
  obtain ⟨m, m', hne, hf⟩ := Finite.exists_ne_map_eq_of_infinite fun m : ℕ => f m
  have e' := he m'
  rw [← hf] at e'
  have hdiff : ((m : ℝ) - m') • D' = (a m - a m') • D + (b m - b m') • n (f m) := by
    linear_combination (norm := module) he m - e'
  have hm : (m : ℝ) - m' ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
  have hb : b m - b m' ≠ 0 := fun h0 => hpar ((a m - a m') / ((m : ℝ) - m')) <|
    smul_right_injective Space hm (by
      simp only
      rw [hdiff, h0, zero_smul, add_zero, smul_smul, mul_div_cancel₀ _ hm])
  refine ⟨a m - b m * (a m - a m') / (b m - b m'),
    b m * ((m : ℝ) - m') / (b m - b m') - m, smul_right_injective Space hb ?_⟩
  have e1 : (b m - b m') • n i = (b m - b m') • (a m • D + b m • n (f m) - (m : ℝ) • D') := by
    rw [← he m, add_sub_cancel_right]
  have e2 : (b m - b m') • (b m • n (f m)) =
      b m • (((m : ℝ) - m') • D' - (a m - a m') • D) := by
    rw [hdiff]; module
  simp only [smul_add, smul_sub, smul_smul] at e1 e2 ⊢
  rw [e1, e2]
  match_scalars <;> field_simp
  exact rfl

namespace IsSpatial

variable (h : IsSpatial V) (h' : IsSpatial V')
include h

theorem edge_ne_zero (s : Fin T × Fin 3) : head V s - tail V s ≠ 0 :=
  sub_ne_zero.2 ((h.vertex_injective s.1).ne (by
    have : ∀ k : Fin 3, k + 1 ≠ k := by decide
    exact this _))

theorem inner_inj {t t' : Fin T} {x : Space} (hx : x ∈ inner V t)
    (hx' : x ∈ convexHull ℝ (range (V t'))) : t' = t := by
  obtain ⟨w, hw₀, hw, rfl⟩ := hx
  exact h.eq_of_mem hw₀ hw hx'

theorem inner_not_vertex {t : Fin T} {x : Space} (hx : x ∈ inner V t) : x ∉ points V := by
  intro hmem
  obtain ⟨⟨t', k⟩, -, he⟩ := Finset.mem_image.1 hmem
  obtain rfl : t' = t := h.inner_inj hx (he ▸ subset_convexHull ℝ _ (mem_range_self k))
  obtain ⟨w, hw₀, hw, rfl⟩ := hx
  have e := h.weights_unique t' hw (w' := Pi.single k 1) (by simp)
    (by simpa [comb, Pi.single_apply] using he.symm)
  have := congrFun e (k + 1)
  rw [Pi.single_eq_of_ne (show k + 1 ≠ k by
    have : ∀ k : Fin 3, k + 1 ≠ k := by decide
    exact this _)] at this
  exact (hw₀ _).ne' this

/-- No point inside a triangle is a binding point. -/
theorem inner_not_binding {t : Fin T} {x : Space} (hx : x ∈ inner V t) :
    ¬ IsBindingPoint V x := by
  rintro ⟨s, θ, hθ, rfl, hs⟩
  have hall : ∀ s' ∈ sidesAlong V s, s' = s := fun s' hs' => by
    refine h.side_ext (Finset.mem_filter.1 hs').2 ?_
    exact (h.inner_inj hx (mem_hull_of_mem_sidesAlong hs' ⟨hθ.1.le, hθ.2.le⟩)).trans
      (h.inner_inj hx (mem_hull_of_mem_sidesAlong
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) ⟨hθ.1.le, hθ.2.le⟩)).symm
  have : (sidesAlong V s).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb =>
    (hall a ha).trans (hall b hb).symm
  rw [IsBinding] at hs
  omega

theorem coneAt_inner {t : Fin T} {x : Space} (hx : x ∈ inner V t) :
    coneAt V x = {v | ∃ a b : ℝ, v = a • (V t 1 - V t 0) + b • (V t 2 - V t 0)} := by
  obtain ⟨w, hw₀, hw, rfl⟩ := hx
  exact h.coneAt_interior t hw₀ hw

omit h in
/-- Small steps in the plane of a triangle stay inside it. -/
theorem eventually_mem_inner {t : Fin T} {x v : Space} (hx : x ∈ inner V t)
    (hv : ∃ a b : ℝ, v = a • (V t 1 - V t 0) + b • (V t 2 - V t 0)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), x + r • v ∈ inner V t := by
  obtain ⟨w, hw₀, hw, rfl⟩ := hx
  obtain ⟨a, b, rfl⟩ := hv
  let ω : ℝ → Fin 3 → ℝ := fun r => ![w 0 - r * (a + b), w 1 + r * a, w 2 + r * b]
  have hlim : ∀ k, Tendsto (fun r => ω r k) (𝓝 0) (𝓝 (w k)) := fun k => by
    have hc : Continuous fun r => ω r k := by fin_cases k <;> simp [ω] <;> fun_prop
    have := hc.tendsto 0
    fin_cases k <;> simpa [ω] using this
  filter_upwards [nhdsWithin_le_nhds (eventually_all.2 fun k =>
    (hlim k).eventually (eventually_gt_nhds (hw₀ k)))] with r hr
  have hsum : ∑ k, ω r k = 1 := by
    rw [Fin.sum_univ_three] at hw
    simp [ω, Fin.sum_univ_three]
    linarith
  refine ⟨ω r, hr, hsum, ?_⟩
  rw [comb_eq_add t 0 hsum, comb_eq_add t 0 hw]
  simp [ω]
  module

omit h in
/-- Steps into a triangle from inside an edge get inside it. -/
theorem eventually_mem_inner_of_side {s s' : Fin T × Fin 3} (hs' : s' ∈ sidesAlong V s) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), tail V s + θ • (head V s - tail V s) +
      r • (a • (head V s - tail V s) +
        b • apexFrom V (tail V s + θ • (head V s - tail V s)) s') ∈ inner V s'.1 := by
  obtain ⟨ω, hsum, hω, hpos, he⟩ := eventually_step_eq hs' hθ a (b := b)
  filter_upwards [hpos, self_mem_nhdsWithin] with r hr hr0
  refine ⟨ω r, fun j => ?_, hsum r, he r⟩
  have : ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by decide
  rcases this j s'.2 with rfl | rfl | rfl
  · exact hr.1
  · exact hr.2
  · rw [hω]; exact mul_pos hr0 hb

/-- An inner point seen from a point of an edge of its triangle lies strictly in its
half-plane. -/
theorem exists_pos_of_mem_inner {s s' : Fin T × Fin 3} (hs' : s' ∈ sidesAlong V s) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) {y : Space} (hy : y ∈ inner V s'.1) :
    ∃ a b : ℝ, 0 < b ∧ y - (tail V s + θ • (head V s - tail V s)) =
      a • (head V s - tail V s) + b • apexFrom V (tail V s + θ • (head V s - tail V s)) s' := by
  set x := tail V s + θ • (head V s - tail V s) with hxdef
  have hin : y - x ∈ coneAt V x := by
    rw [coneAt_eq]
    refine mem_iUnion₂.2 ⟨s'.1, mem_hull_of_mem_sidesAlong hs' ⟨hθ.1.le, hθ.2.le⟩, 1, one_pos, ?_⟩
    rw [one_smul, add_sub_cancel]
    exact inner_subset_hull _ hy
  rw [hxdef, h.coneAt_side hθ] at hin
  obtain ⟨s'', hs'', a, b, hb, he⟩ := hin
  obtain ⟨t₁, k₁⟩ := s''
  obtain ⟨ω, hω1, hω, -, hωe⟩ := eventually_step_eq hs'' hθ a (b := b)
  have ey : comb V t₁ (ω 1) = y := by rw [hωe 1, one_smul, ← he]; abel
  -- the step lands in the triangle: compare with the weights there
  obtain ⟨w, hw₀, hw, hwy⟩ := hy
  rcases eq_or_ne (t₁, k₁) s' with rfl | hne
  · refine ⟨a, b, lt_of_le_of_ne hb fun h0 => ?_, he⟩
    have e := h.weights_unique _ hw (hω1 1) (hwy.trans ey.symm)
    have := congrFun e (k₁ + 2)
    rw [hω, ← h0, mul_zero] at this
    exact (hw₀ _).ne' this
  · exfalso
    obtain ⟨ω', hω'1, hω', -, hω'e⟩ := eventually_step_eq hs' hθ (0 : ℝ) (b := 0)
    have ex : comb V s'.1 (ω' 0) = x := by simp [hω'e, hxdef]
    -- express y - x in the plane of its own triangle
    rw [comb_eq_add _ s'.2 hw] at hwy
    rw [comb_eq_add _ s'.2 (hω'1 0), hω' 0, mul_zero, zero_smul, add_zero] at ex
    obtain ⟨ω₁, hω₁1, hω₁, -, hω₁e⟩ := eventually_step_eq hs' hθ (1 : ℝ) (b := 0)
    have e1 := hω₁e 1
    rw [comb_eq_add _ s'.2 (hω₁1 1), hω₁ 1, mul_zero, zero_smul, add_zero] at e1
    simp only [one_smul, zero_smul, add_zero] at e1
    have hd : head V s - tail V s =
        (ω₁ 1 (s'.2 + 1) - ω' 0 (s'.2 + 1)) • (V s'.1 (s'.2 + 1) - V s'.1 s'.2) := by
      rw [hxdef] at ex
      linear_combination (norm := module) -e1 + ex
    set c := ω₁ 1 (s'.2 + 1) - ω' 0 (s'.2 + 1) with hc
    have hc0 : c ≠ 0 := fun e => h.edge_ne_zero s (by rw [hd, e, zero_smul])
    have hy' : y - x = ((w (s'.2 + 1) - ω' 0 (s'.2 + 1) + w (s'.2 + 2) * ω' 0 (s'.2 + 1)) / c) •
        (head V s - tail V s) + w (s'.2 + 2) • apexFrom V x s' := by
      rw [hd, smul_smul, div_mul_cancel₀ _ hc0]
      simp only [apexFrom]
      linear_combination (norm := module) -hwy + (1 - w (s'.2 + 2)) • ex
    have := h.halfPlanes_meet hs' hs'' hne.symm hθ (hw₀ _).le hb (hy'.symm.trans he)
    exact (hw₀ _).ne' this

/-- The determinant of a triangle is not identically zero. -/
theorem exists_turnOf_ne_zero (t : Fin T) : ∃ w, turnOf V t w ≠ 0 := by
  by_contra hall
  push Not at hall
  have e1 := hall ((1, 0), 0)
  have e2 := hall ((0, 1), 0)
  have e3 := hall ((0, 0), 1)
  simp only [turnOf, det3] at e1 e2 e3
  set u := V t 1 - V t 0 with hu
  set v := V t 2 - V t 0 with hv
  simp at e1 e2 e3
  have hu0 : u ≠ 0 := sub_ne_zero.2 ((h.vertex_injective t).ne (by decide))
  -- the two edge vectors are dependent
  obtain ⟨p, q, hpq, he⟩ : ∃ p q : ℝ, (p ≠ 0 ∨ q ≠ 0) ∧ p • u + q • v = 0 := by
    by_cases a : u.1.1 = 0
    · by_cases b : u.1.2 = 0
      · by_cases c : u.2 = 0
        · exact absurd (Prod.ext (Prod.ext a b) c) hu0
        · exact ⟨v.2, -u.2, Or.inr (neg_ne_zero.2 c), by
            refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp <;> linarith⟩
      · exact ⟨v.1.2, -u.1.2, Or.inr (neg_ne_zero.2 b), by
          refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp <;> linarith⟩
    · exact ⟨v.1.1, -u.1.1, Or.inr (neg_ne_zero.2 a), by
        refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp <;> linarith⟩
  have hlin := affineIndependent_iff.1 (h.indep t) Finset.univ ![-(p + q), p, q]
    (by simp [Fin.sum_univ_three])
    (by rw [hu, hv] at he
        simp [Fin.sum_univ_three]
        linear_combination (norm := module) he)
  rcases hpq with hp | hq
  · exact hp (by simpa using hlin 1 (Finset.mem_univ _))
  · exact hq (by simpa using hlin 2 (Finset.mem_univ _))

include h' in
/-- Triangles that share an inner point have proportional determinants. -/
theorem exists_turnOf_eq_mul {t : Fin T} {t' : Fin T'} (hP : polyhedron V = polyhedron V')
    (hm : Meets V V' t t') : ∃ c : ℝ, c ≠ 0 ∧ ∀ w, turnOf V' t' w = c * turnOf V t w := by
  obtain ⟨x, hx, hx'⟩ := hm
  have hc : coneAt V x = coneAt V' x := by rw [coneAt, coneAt, hP]
  rw [h.coneAt_inner hx, h'.coneAt_inner hx'] at hc
  obtain ⟨a, b, hab⟩ := hc ▸ (show V' t' 1 - V' t' 0 ∈
    {v | ∃ a b : ℝ, v = a • (V' t' 1 - V' t' 0) + b • (V' t' 2 - V' t' 0)} from ⟨1, 0, by simp⟩)
  obtain ⟨c, e, hce⟩ := hc ▸ (show V' t' 2 - V' t' 0 ∈
    {v | ∃ a b : ℝ, v = a • (V' t' 1 - V' t' 0) + b • (V' t' 2 - V' t' 0)} from ⟨0, 1, by simp⟩)
  have hmul : ∀ w, turnOf V' t' w = (a * e - b * c) * turnOf V t w := fun w => by
    rw [turnOf, hab, hce, det3_combine, turnOf]
  obtain ⟨w, hw⟩ := h'.exists_turnOf_ne_zero t'
  exact ⟨_, fun h0 => hw (by rw [hmul, h0, zero_mul]), hmul⟩

include h' in
/-- A triangle through an inner point of another triangulation meets the triangle there. -/
theorem meets_of_mem (hP : polyhedron V = polyhedron V') {t : Fin T} {t' : Fin T'} {x : Space}
    (hx : x ∈ inner V t) (hv : x ∉ points V') (hx' : x ∈ convexHull ℝ (range (V' t'))) :
    Meets V V' t t' := by
  have hxP : x ∈ polyhedron V' := mem_iUnion.2 ⟨t', hx'⟩
  rcases IsSpatial.exists_weights_or_side hxP hv with ⟨t₁, w, hw₀, hw, rfl⟩ | ⟨s, θ, hθ, rfl⟩
  · obtain rfl := h'.eq_of_mem hw₀ hw hx'
    exact ⟨_, hx, w, hw₀, hw, rfl⟩
  obtain ⟨s', hs', rfl⟩ := h'.exists_side_of_mem hθ hx'
  set x := tail V' s + θ • (head V' s - tail V' s) with hxdef
  have hc : coneAt V x = coneAt V' x := by rw [coneAt, coneAt, hP]
  have hv : apexFrom V' x s' ∈ coneAt V x := by
    rw [hc, hxdef, h'.coneAt_side hθ]
    exact ⟨s', hs', 0, 1, zero_le_one, by simp⟩
  rw [h.coneAt_inner hx] at hv
  have h1 := eventually_mem_inner hx hv
  have h2 := eventually_mem_inner_of_side hs' hθ 0 (b := 1) one_pos
  obtain ⟨r, e1, e2⟩ := (h1.and h2).exists
  simp only [zero_smul, zero_add, one_smul] at e2
  exact ⟨_, e1, e2⟩

end IsSpatial

/-- **Bindings agree.**  A binding point of one triangulation that is no vertex of the other is a
binding point of that one, on the same line, and every half-plane of the one lies in one of the
other. -/
theorem exists_binding_match (h : IsSpatial V) (h' : IsSpatial V')
    (hle : ∀ s, (sidesAlong V' s).card ≤ 3)
    (hP : polyhedron V = polyhedron V') {s : Fin T × Fin 3} {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hs : IsBinding V s) (hv : tail V s + θ • (head V s - tail V s) ∉ points V') :
    ∃ s' : Fin T' × Fin 3, ∃ θ' ∈ Ioo (0 : ℝ) 1,
      tail V' s' + θ' • (head V' s' - tail V' s') = tail V s + θ • (head V s - tail V s) ∧
      IsBinding V' s' ∧ (∃ c : ℝ, head V' s' - tail V' s' = c • (head V s - tail V s)) ∧
      ∀ i ∈ sidesAlong V s, ∃ j ∈ sidesAlong V' s', ∃ a b : ℝ, 0 < b ∧
        apexFrom V (tail V s + θ • (head V s - tail V s)) i = a • (head V s - tail V s) +
          b • apexFrom V' (tail V s + θ • (head V s - tail V s)) j := by
  classical
  set x := tail V s + θ • (head V s - tail V s) with hxdef
  set D := head V s - tail V s with hD
  have hc : coneAt V x = coneAt V' x := by rw [coneAt, coneAt, hP]
  let e := (Finset.equivFinOfCardEq hs).symm
  let n : Fin 3 → Space := fun i => apexFrom V x (e i).1
  have hmeet : ∀ i j, i ≠ j → ∀ a a' b b' : ℝ, 0 ≤ b → 0 ≤ b' →
      a • D + b • n i = a' • D + b' • n j → b = 0 := fun i j hij a a' b b' hb hb' he =>
    h.halfPlanes_meet (e i).2 (e j).2 (fun k => hij (e.injective (Subtype.ext k))) hθ hb hb' he
  have hn : ∀ i, n i ∈ coneAt V x := fun i => by
    rw [hxdef, h.coneAt_side hθ]
    exact ⟨_, (e i).2, 0, 1, zero_le_one, by simp [n, hxdef, hD]⟩
  have hDmem : D ∈ coneAt V x := by
    rw [hxdef, h.coneAt_side hθ]
    exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, 1, 0, le_rfl, by simp [hD]⟩
  have hxP : x ∈ polyhedron V' := by
    rw [← hP]
    exact mem_iUnion.2 ⟨s.1, IsSpatial.mem_hull_of_mem_sidesAlong
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) ⟨hθ.1.le, hθ.2.le⟩⟩
  rcases IsSpatial.exists_weights_or_side hxP hv with ⟨t', w, hw₀, hw, hx'⟩ | ⟨s', θ', hθ', hx'⟩
  · have hin : x ∈ inner V' t' := ⟨w, hw₀, hw, hx'⟩
    rw [hc, h'.coneAt_inner hin] at hn hDmem
    exact (no_three_pages_in_plane (h.edge_ne_zero s) n hn hDmem hmeet).elim
  have hcone : coneAt V' x = _ := hx' ▸ h'.coneAt_side hθ'
  -- the second line is the first
  obtain ⟨c, hpar⟩ : ∃ c : ℝ, head V' s' - tail V' s' = c • D := by
    by_contra hno
    push Not at hno
    have hspan := pages_in_span hno n fun i r => by
      have hi := hn i
      rw [hc, hcone] at hi
      obtain ⟨j, hj, a, b, hb, he⟩ := hi
      have hmem : n i + r • (head V' s' - tail V' s') ∈ coneAt V' x := by
        rw [hcone]
        exact ⟨j, hj, a + r, b, hb, by rw [he]; module⟩
      rw [← hc, hxdef, h.coneAt_side hθ] at hmem
      obtain ⟨k, hk, a', b', -, he'⟩ := hmem
      exact ⟨e.symm ⟨k, hk⟩, a', b', by simpa [n, hD, hxdef] using he'⟩
    exact no_three_pages_in_plane (h.edge_ne_zero s) n hspan ⟨1, 0, by simp [hD]⟩ hmeet
  -- each half-plane lies in one of the other
  have page : ∀ i : Fin 3, ∃ j ∈ sidesAlong V' s', ∃ a b : ℝ, 0 < b ∧
      n i = a • D + b • apexFrom V' x j := fun i => by
    have hi := hn i
    rw [hc, hcone] at hi
    obtain ⟨j, hj, a, b, hb, he⟩ := hi
    rw [hpar, smul_smul] at he
    refine ⟨j, hj, a * c, b, lt_of_le_of_ne hb fun h0 => ?_, he⟩
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, i ≠ k := (exists_ne i).imp fun _ => Ne.symm
    exact one_ne_zero (hmeet i k hk 0 (a * c) 1 0 zero_le_one le_rfl (by rw [he, ← h0]; module))
  choose g hg ga gb hgb hge using page
  have ginj : Function.Injective g := by
    intro i k hik
    by_contra hne
    have ei := hge i
    have ek := hge k
    rw [← hik] at ek
    refine (hgb k).ne' (hmeet i k hne 0 (gb k * ga i - gb i * ga k) (gb k) (gb i) (hgb k).le
      (hgb i).le ?_)
    rw [ei, ek]
    module
  have hbind : IsBinding V' s' := le_antisymm (hle s')
    (by simpa using Finset.card_le_card_of_injOn g (s := Finset.univ) (fun i _ => hg i) ginj.injOn)
  refine ⟨s', θ', hθ', hx', hbind, ⟨c, hpar⟩, fun i hi => ?_⟩
  obtain ⟨k, hk⟩ := e.surjective ⟨i, hi⟩
  refine ⟨g k, hg k, ga k, gb k, hgb k, ?_⟩
  have := hge k
  simpa [n, hk] using this

end FloerLinks.Trace
