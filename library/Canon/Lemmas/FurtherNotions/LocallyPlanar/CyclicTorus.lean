/-
The torus with `N` punctures, cut into `2 N` triangles which are permuted cyclically.
-/
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Canon.Lemmas.Surface.PuncturedTriangulation
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.Punctured
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# A cyclic triangulation of the torus with `N` punctures

The map `(z, w) ↦ (z ^ N / w ^ 2, w)` is a cyclic `N`-fold covering of the torus by itself.  It
lifts the two triangles of the torus to `2 N` triangles with their corners at the `N` points over
`(1, 1)`.  Numbered by the integers modulo `N`, the puncture `k` is joined to `k + 1`, `k + 2` and
`k + 3`.  For `N = 7` any two of the punctures are joined by one edge: this is the triangulation of
Möbius.

## Main definitions

* `FurtherNotions.CyclicTorus.punctures N`: the `N` punctures.
* `FurtherNotions.CyclicTorus.triangulation N`: the lifted triangulation.

## Main results

* `FurtherNotions.CyclicTorus.isPuncturedSurface_val`: without the punctures, the torus has type
  `(1, N)`.
* `FurtherNotions.CyclicTorus.map_corner`: the corners of the triangles.
-/

open Set Surface Surface.IdealTriangulation

noncomputable section

namespace FurtherNotions.CyclicTorus

/-- The cyclic covering of the torus by itself. -/
def cover (N : ℕ) (p : Circle × Circle) : Circle × Circle :=
  (p.1 ^ N / p.2 ^ 2, p.2)

/-- The punctures: the points over `(1, 1)`. -/
def punctures (N : ℕ) : Set (Circle × Circle) :=
  cover N ⁻¹' {1}

/-- The number of the lower triangle beside a side of the triangle number `0` of its kind. -/
def shift : Fin 2 → Fin 3 → ℤ :=
  ![![0, 0, 0], ![0, 2, -1]]

/-- The edge on each side of the `2 N` triangles: the edge of the torus below it and the number of
the lower triangle beside it. -/
def side {N : ℕ} (p : Fin 2 × ZMod N) (i : Fin 3) : Fin 3 × ZMod N :=
  (torusSide p.1 i, p.2 + shift p.1 i)

/-- Every edge is a side of a lower triangle. -/
theorem side_lower {N : ℕ} (e : Fin 3 × ZMod N) : side (0, e.2) e.1 = e := by
  obtain ⟨i, k⟩ := e
  fin_cases i <;> simp [side, shift, torusSide]

/-- Different sides of triangles of one kind lie on different edges. -/
theorem eq_of_side_eq {N : ℕ} {f : Fin 2} {k k' : ZMod N} {i i' : Fin 3}
    (h : side (f, k) i = side (f, k') i') : (k, i) = (k', i') := by
  have ht : ∀ f i i', torusSide f i = torusSide f i' → i = i' := by decide
  obtain rfl := ht f i i' (congrArg Prod.fst h)
  exact Prod.ext (add_right_cancel (congrArg Prod.snd h)) rfl

/-- No edge is a side three times. -/
theorem side_le_two {N : ℕ} : SideLeTwo (side (N := N)) := by
  rintro ⟨⟨f, k⟩, i⟩ ⟨⟨f', k'⟩, i'⟩ ⟨⟨f'', k''⟩, i''⟩ h h'
  have h2 : ∀ f f' f'' : Fin 2, f = f' ∨ f' = f'' ∨ f = f'' := by decide
  obtain rfl | rfl | rfl := h2 f f' f''
  · have := eq_of_side_eq h
    simp_all
  · have := eq_of_side_eq h'
    simp_all
  · have := eq_of_side_eq (h.trans h')
    simp_all

variable {N : ℕ} [NeZero N]

/-- The lift number `k` of the point of the torus with the coordinates `(a, b)` in the square. -/
def lift (k : ZMod N) (a b : ℝ) : Circle × Circle :=
  (ZMod.toCircle k * Circle.exp (2 * Real.pi * ((a + 2 * b) / N)), Circle.exp (2 * Real.pi * b))

/-- The lifts in terms of integers. -/
theorem lift_intCast (j : ℤ) (a b : ℝ) : lift (j : ZMod N) a b =
    (Circle.exp (2 * Real.pi * ((a + 2 * b + j) / N)), Circle.exp (2 * Real.pi * b)) := by
  have h : ZMod.toCircle (j : ZMod N) = Circle.exp (2 * Real.pi * (j / N)) := by
    ext
    rw [ZMod.toCircle_intCast, Circle.coe_exp]
    push_cast
    ring_nf
  refine Prod.ext ?_ rfl
  show _ * _ = _
  rw [h, ← Circle.exp_add]
  congr 1
  ring

/-- Going round the torus leads to another lift. -/
theorem lift_add (k : ZMod N) (i j : ℤ) (a b : ℝ) :
    lift k (a + i) (b + j) = lift (k + ((i + 2 * j : ℤ) : ZMod N)) a b := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective k
  rw [← Int.cast_add, lift_intCast, lift_intCast]
  refine Prod.ext ?_ (Circle.exp_eq_exp.2 ⟨j, by ring⟩)
  show Circle.exp _ = Circle.exp _
  congr 2
  push_cast
  ring

/-- A lift lies over its point. -/
theorem cover_lift (k : ZMod N) (a b : ℝ) :
    cover N (lift k a b) = (Circle.exp (2 * Real.pi * a), Circle.exp (2 * Real.pi * b)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective k
  rw [lift_intCast]
  refine Prod.ext ?_ rfl
  show _ ^ N / _ ^ 2 = _
  rw [← Circle.exp_natCast_mul, ← Circle.exp_natCast_mul, ← Circle.exp_sub, Circle.exp_eq_exp]
  refine ⟨n, ?_⟩
  push_cast
  field_simp
  ring

/-- The lifts of a point are different. -/
theorem lift_injective {k k' : ZMod N} {a b : ℝ} (h : lift k a b = lift k' a b) : k = k' :=
  ZMod.injective_toCircle (mul_right_cancel (congrArg Prod.fst h))

/-- Every point of the torus is a lift of a point of the square. -/
theorem exists_lift (y : Circle × Circle) :
    ∃ (k : ZMod N) (p : unitInterval × unitInterval), lift k p.1 p.2 = y := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  obtain ⟨c, -, hc⟩ := exists_circle_exp_two_pi_mul y.1
  obtain ⟨b, hb, hb'⟩ := exists_circle_exp_two_pi_mul y.2
  refine ⟨(⌊N * c - 2 * b⌋ : ℤ),
    (⟨Int.fract (N * c - 2 * b), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨b, hb⟩), ?_⟩
  rw [lift_intCast]
  refine Prod.ext ?_ hb'
  rw [← hc]
  show Circle.exp _ = _
  congr 1
  have := Int.fract_add_floor (N * c - 2 * b)
  rw [show Int.fract (N * c - 2 * b) + 2 * b + ⌊N * c - 2 * b⌋ = N * c by linarith]
  field_simp

/-- The map of the triangle number `k` over the triangle `f`. -/
def map (p : Fin 2 × ZMod N) (x : stdSimplex ℝ (Fin 3)) : Circle × Circle :=
  lift p.2 (unitSquareMap p.1 x).1 (unitSquareMap p.1 x).2

/-- The triangles lie over those of the torus. -/
theorem cover_map (p : Fin 2 × ZMod N) (x : stdSimplex ℝ (Fin 3)) :
    cover N (map p x) = torusMap p.1 x :=
  cover_lift _ _ _

/-- The triangle maps are continuous. -/
theorem continuous_map (p : Fin 2 × ZMod N) : Continuous (map p) := by
  have h := continuous_unitSquareMap p.1
  unfold map lift
  fun_prop

/-- The triangles cover the torus. -/
theorem exists_map (y : Circle × Circle) : ∃ (p : Fin 2 × ZMod N) (x : _), map p x = y := by
  obtain ⟨k, q, rfl⟩ := exists_lift (N := N) y
  obtain ⟨f, x, hx⟩ := unitSquareMap_cover q
  exact ⟨(f, k), x, by simp only [map, hx]⟩

/-- Only corners go to the punctures. -/
theorem map_mem_punctures_iff (p : Fin 2 × ZMod N) (x : stdSimplex ℝ (Fin 3)) :
    map p x ∈ punctures N ↔ ∃ i, (x : Fin 3 → ℝ) i = 1 := by
  rw [punctures, mem_preimage, cover_map]
  exact torusMap_mem_singleton p.1 x

/-- Glued points of a lower and an upper triangle agree. -/
theorem map_eq_of_glued {k k' : ZMod N} {i l : Fin 3} (hs : side (0, k) i = side (1, k') l)
    {x y : idealTriangle} (hx : (x : Fin 3 → ℝ) (i + 2) = 0) (hy : (y : Fin 3 → ℝ) (l + 2) = 0)
    (h1 : (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (i + 1))
    (h2 : (y : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) i) :
    map (0, k) (toSimplex x) = map (1, k') (toSimplex y) := by
  obtain ⟨a0, a1, a2, as, -, -, -⟩ := idealTriangle_facts x
  obtain ⟨c0, c1, c2, cs, -, -, -⟩ := idealTriangle_facts y
  simp only [map, (unitSquareMap_zero _).1, (unitSquareMap_zero _).2, (unitSquareMap_one _).1,
    (unitSquareMap_one _).2, toSimplex_apply]
  fin_cases i <;> fin_cases l <;> simp [side, torusSide, shift] at hs <;> subst hs <;>
    simp at hx hy h1 h2 ⊢
  · have := lift_add k' 0 1 ((x : Fin 3 → ℝ) 1) 0
    norm_num at this
    rw [hx, h1, add_zero, ← this, show (x : Fin 3 → ℝ) 1 + (y : Fin 3 → ℝ) 2 = 1 by linarith]
  · have := lift_add (k' + -1) 1 0 0 ((x : Fin 3 → ℝ) 2)
    norm_num at this
    rw [hy, h1, zero_add, ← this, show (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 = 1 by linarith]
  · rw [hx, hy, h2, zero_add, add_zero]

/-- Glued points of the triangles agree. -/
theorem map_eq_of_sideGlued {p q : (_ : Fin 2 × ZMod N) × idealTriangle}
    (h : SideGlued side p q) : map p.1 (toSimplex p.2) = map q.1 (toSimplex q.2) := by
  obtain ⟨⟨f, k⟩, x⟩ := p
  obtain ⟨⟨f', k'⟩, y⟩ := q
  obtain ⟨i, l, hne, hs, hp, hq, h1, h2⟩ := h
  have h2' : ∀ f f' : Fin 2, f = f' ∨ f = 0 ∧ f' = 1 ∨ f = 1 ∧ f' = 0 := by decide
  obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h2' f f'
  · have := eq_of_side_eq hs
    simp_all
  · exact map_eq_of_glued hs hp hq h1 h2
  · exact (map_eq_of_glued hs.symm hq hp h2.symm h1.symm).symm

/-- Two points of the triangles have the same image exactly when they are equal or glued. -/
theorem map_eq_iff (p q : (_ : Fin 2 × ZMod N) × idealTriangle) :
    map p.1 (toSimplex p.2) = map q.1 (toSimplex q.2) ↔ p = q ∨ SideGlued side p q := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨⟨f, k⟩, x⟩ := p
    obtain ⟨⟨f', k'⟩, y⟩ := q
    have hb : torusMap f (toSimplex x) = torusMap f' (toSimplex y) :=
      (cover_map (f, k) _).symm.trans ((congrArg (cover N) h).trans (cover_map (f', k') _))
    rcases (torusMap_eq_iff ⟨f, x⟩ ⟨f', y⟩).1 hb with hxy | ⟨i, l, hne, hs, hp, hq, h1, h2⟩
    · rw [Sigma.mk.injEq] at hxy
      obtain ⟨rfl, hxy⟩ := hxy
      obtain rfl := eq_of_heq hxy
      obtain rfl := lift_injective h
      exact .inl rfl
    · have hg : SideGlued side ⟨(f, k), x⟩ ⟨(f', k + shift f i - shift f' l), y⟩ :=
        ⟨i, l, fun e => hne (by simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.1.1, e.2⟩),
          Prod.ext hs (sub_add_cancel _ _).symm, hp, hq, h1, h2⟩
      obtain rfl := lift_injective ((map_eq_of_sideGlued hg).symm.trans h)
      exact .inr hg
  · rintro (rfl | h)
    · rfl
    · exact map_eq_of_sideGlued h

variable (N) in
/-- The triangulation of the torus without the punctures by `2 N` ideal triangles. -/
def triangulation : IdealTriangulation ↥(punctures N)ᶜ (Fin 2 × ZMod N) (Fin 3 × ZMod N) :=
  ofClosed (punctures N) side (fun e => ⟨(0, e.2), e.1, side_lower e⟩) side_le_two map
    continuous_map (fun y _ => exists_map y) map_mem_punctures_iff map_eq_iff

/-- The puncture with a given number. -/
def puncture (k : ZMod N) : Circle × Circle :=
  (ZMod.toCircle k, 1)

/-- Different numbers belong to different punctures. -/
theorem puncture_injective : Function.Injective (puncture (N := N)) := fun _ _ h =>
  ZMod.injective_toCircle (congrArg Prod.fst h)

/-- The lifts of `(1, 1)` are the punctures. -/
theorem lift_eq_puncture (k : ZMod N) (i j : ℤ) :
    lift k i j = puncture (k + ((i + 2 * j : ℤ) : ZMod N)) := by
  have := lift_add k i j 0 0
  rw [zero_add, zero_add] at this
  rw [this]
  simp [lift, puncture]

/-- The numbers of the corners of the lower and of the upper triangle number `0`. -/
def cornerNumber : Fin 2 → Fin 3 → ℤ :=
  ![![0, 1, 3], ![0, 3, 2]]

/-- The corners of the triangles. -/
theorem map_corner (p : Fin 2 × ZMod N) (i : Fin 3) :
    map p (triangleCorner i) = puncture (p.2 + (cornerNumber p.1 i : ZMod N)) := by
  obtain ⟨f, k⟩ := p
  have h0 := lift_eq_puncture k 0 0
  have h1 := lift_eq_puncture k 1 0
  have h2 := lift_eq_puncture k 1 1
  have h3 := lift_eq_puncture k 0 1
  norm_num at h0 h1 h2 h3
  fin_cases f <;> fin_cases i <;>
    simp [map, (unitSquareMap_zero _).1, (unitSquareMap_zero _).2, (unitSquareMap_one _).1,
      (unitSquareMap_one _).2, triangleCorner_apply, cornerNumber, h0, h1, h2, h3]

/-- The punctures are numbered by the integers modulo `N`. -/
theorem punctures_eq : punctures N = range (puncture (N := N)) := by
  refine Subset.antisymm (fun y hy => ?_) ?_
  · obtain ⟨k, p, rfl⟩ := exists_lift (N := N) y
    rw [punctures, mem_preimage, cover_lift] at hy
    obtain ⟨i, hi⟩ := Circle.exp_eq_one.1 (congrArg Prod.fst hy)
    obtain ⟨j, hj⟩ := Circle.exp_eq_one.1 (congrArg Prod.snd hy)
    have hi' : (p.1 : ℝ) = i := mul_left_cancel₀ Real.two_pi_pos.ne' (hi.trans (mul_comm _ _))
    have hj' : (p.2 : ℝ) = j := mul_left_cancel₀ Real.two_pi_pos.ne' (hj.trans (mul_comm _ _))
    exact ⟨_, by rw [hi', hj', lift_eq_puncture]⟩
  · rintro _ ⟨k, rfl⟩
    have h := lift_eq_puncture k 0 0
    norm_num at h
    rw [← h, punctures, mem_preimage, cover_lift]
    simp

/-- **The torus with `N` punctures.** -/
theorem isPuncturedSurface_val :
    IsPuncturedSurface (Subtype.val : ↥(punctures N)ᶜ → Circle × Circle) 1 N := by
  have hr : (range (Subtype.val : ↥(punctures N)ᶜ → Circle × Circle))ᶜ = punctures N := by
    rw [Subtype.range_coe, compl_compl]
  have hfin : (punctures N).Finite := punctures_eq (N := N) ▸ finite_range _
  refine ⟨isOfType_torus, hfin.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal,
    by rw [hr]; exact hfin, ?_⟩
  rw [hr, punctures_eq, ← Nat.card_coe_set_eq, Nat.card_range_of_injective puncture_injective,
    Nat.card_zmod]

end FurtherNotions.CyclicTorus

end
