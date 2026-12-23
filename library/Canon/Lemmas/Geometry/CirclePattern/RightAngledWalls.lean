/-
Right-angled polyhedra with ideal vertices from their patterns.
-/
import Canon.Lemmas.Geometry.CirclePattern.Cover
import Canon.Lemmas.Geometry.CirclePattern.RectangleRadii
import Canon.Lemmas.Geometry.CirclePattern.RectangleDiscs
import Canon.Lemmas.Hyperbolic.Reflection.Orientation
import Canon.Lemmas.Hyperbolic.Reflection.Rectangle

/-!
# Right-angled polyhedra from patterns

A right-angled pattern on a triangulated sphere, with tangency along the diagonals `Z`, seen from
one of its ideal vertices, gives a right-angled family of planes, one for every vertex: planes of
adjacent vertices are orthogonal, or tangent at infinity across a diagonal, with the orientation
of the sphere at the vertices, planes of other pairs
are tangent or disjoint, and the family is a cusped pattern, so the chamber has finite volume.

## Main results

* `CirclePattern.Sphere.IdealQuad.exists_rightAngledWalls`.
-/

noncomputable section

open Real Complex ComplexConjugate Hyperbolic
open scoped Real

namespace CirclePattern

/-- The normals of the sides are the axes. -/
theorem sideNormal_eq_unitVec (i : Fin 4) : sideNormal i = unitVec (axisDir i) := by
  have e2 : (2 : ℝ) * (π / 2) = π := by ring
  have e3 : (3 : ℝ) * (π / 2) = π / 2 + π := by ring
  rw [axisDir, unitVec_coe]
  fin_cases i <;> simp [sideNormal, e2, e3]

/-- The coordinate along an axis is the product with the normal of that side. -/
theorem axisCoord_eq_re (i : Fin 4) (z : ℂ) :
    axisCoord i z = (conj (sideNormal i) * z).re := by
  fin_cases i <;> simp [axisCoord, sideNormal]

namespace Sphere

namespace IdealQuad

variable {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
  {S : Sphere V F} {Q : S.IdealQuad} {Z : Finset (Sym2 V)} {r : V → ℝ}

omit [Fintype V] in
/-- Neighbouring centres at a tangency or a right angle. -/
theorem dist_sq_rightAngle {x y d : ℝ} (a b : V)
    (h : d = x ^ 2 + y ^ 2 + 2 * x * y * Real.cos (rightAngle Z a b)) :
    d = if s(a, b) ∈ Z then (x + y) ^ 2 else x ^ 2 + y ^ 2 := by
  rw [h, rightAngle]
  split_ifs <;> simp only [Real.cos_zero, Real.cos_pi_div_two] <;> ring

omit [DecidableEq F] in
/-- A point of the closed rectangle is covered by an open disc or is a cusp. -/
theorem covered_or_cusp (hQ : Q.IsRectangleRadii (rightAngle Z) r)
    (P : Q.RectangleLayout (rightAngle Z) r)
    (hone : ∀ d, s(S.tail d, S.head d) ∈ Z → s(S.tail (next d), S.head (next d)) ∉ Z)
    {z : ℂ} (hz : ∀ j, axisCoord j z ≤ P.level j) :
    (∃ v, Q.IsDisc v ∧ dist z (P.pos v) < r v) ∨ ∀ ζ : ℂ, ζ ≠ 0 →
      (∃ v, Q.IsDisc v ∧ dist z (P.pos v) = r v ∧ (conj ((z - P.pos v) / r v) * ζ).re < 0) ∨
        ∃ k, (conj (sideNormal k) * z).re = P.level k ∧ (conj (-sideNormal k) * ζ).re < 0 := by
  obtain ⟨d₀, hd₀, a₀, b₀, c₀, ha₀, hb₀, hc₀, hsum₀, hz₀⟩ := P.exists_discFace_of_mem hQ hz
  obtain ⟨d, hd, a, b, c, ha, hb, hc, hsum, hzd, hZ1, hZ2⟩ : ∃ d, Q.IsDiscFace d ∧ ∃ a b c : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      z = a * P.pos (S.tail d) + b * P.pos (S.head d) + c * P.pos (S.third d) ∧
      s(S.tail (next d), S.head (next d)) ∉ Z ∧
      s(S.tail (next (next d)), S.head (next (next d))) ∉ Z := by
    have h1 := (Q.isDiscFace_next d₀).2 hd₀
    have h2 := (Q.isDiscFace_next (next d₀)).2 h1
    have n3 := next_next_next d₀
    by_cases e1 : s(S.tail (next d₀), S.head (next d₀)) ∈ Z
    · refine ⟨next d₀, h1, b₀, c₀, a₀, hb₀, hc₀, ha₀, by linarith, ?_, hone _ e1, ?_⟩
      · rw [hz₀]
        show _ = b₀ * P.pos (S.head d₀) + c₀ * P.pos (S.third d₀) +
          a₀ * P.pos (S.head (next (next d₀)))
        rw [head_next_next]; ring
      · rw [n3]; exact fun e => hone d₀ e e1
    by_cases e2 : s(S.tail (next (next d₀)), S.head (next (next d₀))) ∈ Z
    · refine ⟨next (next d₀), h2, c₀, a₀, b₀, hc₀, ha₀, hb₀, by linarith, ?_, hone _ e2, ?_⟩
      · rw [hz₀, third_next_next, head_next_next]
        show _ = c₀ * P.pos (S.third d₀) + a₀ * _ + b₀ * _
        ring
      · rw [n3]; exact e1
    exact ⟨d₀, hd₀, a₀, b₀, c₀, ha₀, hb₀, hc₀, hsum₀, hz₀, e1, e2⟩
  obtain ⟨hp, hq, hs⟩ := hd
  set p := P.pos (S.tail d)
  set q := P.pos (S.head d)
  set s := P.pos (S.third d)
  have hpq := dist_sq_rightAngle (Z := Z) _ _ (P.dist_sq hQ (d := d) hp hq)
  have hqs := dist_sq_rightAngle (Z := Z) _ _ (P.dist_sq hQ (d := next d) hq hs)
  have hsp := dist_sq_rightAngle (Z := Z) _ _ (P.dist_sq hQ (d := next (next d)) hs
    ((head_next_next (S := S) d).symm ▸ hp))
  rw [if_neg hZ1] at hqs
  rw [if_neg hZ2, head_next_next, dist_comm, add_comm] at hsp
  change dist q s ^ 2 = r (S.head d) ^ 2 + r (S.third d) ^ 2 at hqs
  change dist p s ^ 2 = r (S.tail d) ^ 2 + r (S.third d) ^ 2 at hsp
  have hx := hQ.pos (S.tail d)
  have hy := hQ.pos (S.head d)
  have hw := hQ.pos (S.third d)
  by_cases hmem : s(S.tail d, S.head d) ∈ Z
  swap
  · rw [if_neg hmem] at hpq
    exact Or.inl ((exists_dist_lt_of_orthogonal hx hy hw ha hb hc hsum hzd hpq hsp hqs).elim
      (fun h => ⟨_, hp, h⟩) (Or.rec (fun h => ⟨_, hq, h⟩) fun h => ⟨_, hs, h⟩))
  rw [if_pos hmem] at hpq
  rcases exists_dist_lt_or_eq_touchPoint hx hy hw ha hb hc hsum hzd hpq hsp hqs with
    (h | h | h) | ⟨-, hzt⟩
  · exact Or.inl ⟨_, hp, h⟩
  · exact Or.inl ⟨_, hq, h⟩
  · exact Or.inl ⟨_, hs, h⟩
  right
  set u : ℂ := (q - p) / ((r (S.tail d) + r (S.head d) : ℝ) : ℂ) with hu
  have hxy : 0 < r (S.tail d) + r (S.head d) := add_pos hx hy
  have hudir : u = unitVec (P.dir d) := by
    have hcos : Real.cos (rightAngle Z (S.tail d) (S.head d)) = 1 := by
      rw [rightAngle, if_pos hmem, Real.cos_zero]
    have e := P.pos_sub d hp hq
    rw [hcos, show sideSq 1 (r (S.tail d)) (r (S.head d)) = (r (S.tail d) + r (S.head d)) ^ 2 by
      simp only [sideSq]; ring, Real.sqrt_sq hxy.le] at e
    rw [hu, e, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hxy.ne')]
  have hu1 : ‖u‖ = 1 := by rw [hudir, unitVec, Circle.norm_coe]
  obtain ⟨hnp, hnq⟩ := sub_div_touchPoint hx hy p q
  rw [← hzt, ← hu] at hnp hnq
  have hdist : ∀ (w : ℂ) (t : ℝ) (v : ℂ), 0 < t → (z - w) / t = v → ‖v‖ = 1 → dist z w = t :=
    fun w t v ht e hv => by
      rw [← e, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, div_eq_one_iff_eq ht.ne']
        at hv
      rw [Complex.dist_eq, hv]
  have hIu : ‖I * u‖ = 1 := by rw [norm_mul, Complex.norm_I, hu1, one_mul]
  have hleft : 0 < (conj (q - p) * (s - p)).im := by
    have h := P.cross_pos hQ (d := d) ⟨hp, hq, hs⟩
    simp only [cross, mul_im, conj_re, conj_im, p, q, s] at h ⊢
    linarith
  have hns := sub_div_eq_I_mul hx hy hw hpq hsp hqs hleft
  rw [← hzt, ← hu] at hns
  intro ζ hζ
  have hu0 : u ≠ 0 := fun e => by simp [e] at hu1
  rcases exists_re_conj_mul_neg hu0 hζ with h | h | h | h
  · exact Or.inl ⟨_, hp, hdist _ _ _ hx hnp hu1, by rwa [hnp]⟩
  · exact Or.inl ⟨_, hq, hdist _ _ _ hy hnq (by rw [norm_neg, hu1]), by rwa [hnq]⟩
  · set e := S.mate d
    have het : S.tail e = S.head d := S.tail_mate d
    have heh : S.head e = S.tail d := S.head_mate d
    by_cases he : Q.IsDiscFace e
    · set m := P.pos (S.third e)
      have heZ : s(S.tail e, S.head e) ∈ Z := by rwa [het, heh, Sym2.eq_swap]
      have e1 := dist_sq_rightAngle (Z := Z) _ _ (P.dist_sq hQ (d := next e) he.2.1 he.2.2)
      have e2 := dist_sq_rightAngle (Z := Z) _ _ (P.dist_sq hQ (d := next (next e)) he.2.2
        ((head_next_next (S := S) e).symm ▸ he.1))
      rw [if_neg (hone e heZ), show S.tail (next e) = S.tail d from heh] at e1
      rw [if_neg fun h2 => hone _ h2 (by rwa [next_next_next]), head_next_next, het, dist_comm,
        add_comm] at e2
      change dist p m ^ 2 = r (S.tail d) ^ 2 + r (S.third e) ^ 2 at e1
      change dist q m ^ 2 = r (S.head d) ^ 2 + r (S.third e) ^ 2 at e2
      have hl : 0 < (conj (p - q) * (m - q)).im := by
        have h := P.cross_pos hQ (d := e) he
        rw [het, heh] at h
        simp only [cross, mul_im, conj_re, conj_im, p, q, m] at h ⊢
        linarith
      have hn := sub_div_eq_I_mul hy hx (hQ.pos (S.third e))
        (by rw [dist_comm, hpq, add_comm]) e2 e1 hl
      rw [show touchPoint q p (r (S.head d)) (r (S.tail d)) = z by
          rw [hzt, touchPoint, touchPoint, add_comm (r (S.head d)), add_comm],
        show (p - q) / ((r (S.head d) + r (S.tail d) : ℝ) : ℂ) = -u by
          rw [hu, add_comm, ← neg_div, neg_sub], mul_neg, neg_neg] at hn
      exact Or.inl ⟨_, he.2.2, hdist _ _ _ (hQ.pos _) hn hIu, by rwa [hn]⟩
    · obtain ⟨j, hj, hdir⟩ := P.boundary (d := e) (het.symm ▸ hq) (heh.symm ▸ hp) he
      obtain ⟨c1, c2⟩ := P.coord_eq_of_boundary (d := e) (het.symm ▸ hq) (heh.symm ▸ hp) hj
      rw [het] at c1
      rw [heh] at c2
      have hneg : -sideNormal j = I * u := by
        have h1 : -u = unitVec (P.dir e) := by rw [P.dir_mate, unitVec_add_pi, hudir]
        rw [hdir, unitVec_add, ← sideNormal_eq_unitVec, unitVec_coe, Real.cos_neg,
          Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two] at h1
        rw [show u = -(sideNormal j * ((0 : ℝ) + (-1 : ℝ) * I)) by rw [← h1, neg_neg]]
        push_cast
        linear_combination -(sideNormal j) * I_sq
      refine Or.inr ⟨j, ?_, by rwa [hneg]⟩
      rw [← axisCoord_eq_re, hzt, touchPoint, axisCoord_add, axisCoord_ofReal_mul,
        axisCoord_ofReal_mul]
      show _ * axisCoord j (P.pos (S.tail d)) + _ * axisCoord j (P.pos (S.head d)) = _
      rw [c1, c2]
      field_simp
      ring
  · exact Or.inl ⟨_, hs, hdist _ _ _ hw hns (by rw [norm_neg, hIu]), by rwa [hns]⟩

/-- **A right-angled polyhedron with ideal vertices.** The planes of a right-angled pattern: the
products are `0` across edges, `-1` across diagonals and at most `-1` for other pairs, triangles
without diagonal are positively oriented, and every point at infinity is covered or is a cusp. -/
theorem exists_rightAngledWalls (h : IsRightAngledPattern S.triangles Z Q.lines)
    (hcard : 6 ≤ Fintype.card V) (hdiag : s(S.tail Q.diag, S.head Q.diag) ∈ Z)
    (hone : ∀ d, s(S.tail d, S.head d) ∈ Z → s(S.tail (next d), S.head (next d)) ∉ Z) :
    ∃ W : RightAngledWalls V,
      (∀ d, (W.wall (S.tail d)).inner (W.wall (S.head d)) =
        if s(S.tail d, S.head d) ∈ Z then -1 else 0) ∧
      (∀ u v, u ≠ v → (∀ d, ¬(S.tail d = u ∧ S.head d = v)) →
        (W.wall u).inner (W.wall v) ≤ -1) ∧
      (∀ d, s(S.tail d, S.head d) ∉ Z → s(S.head d, S.third d) ∉ Z → s(S.third d, S.tail d) ∉ Z →
        0 < Wall.planeDet (W.wall (S.tail d)) (W.wall (S.head d)) (W.wall (S.third d))) ∧
      W.IsCuspedPattern := by
  classical
  obtain ⟨r, hQ⟩ := Q.exists_isRectangleRadii h hcard
  obtain ⟨P⟩ := Q.exists_rectangleLayout hQ
  let ι := {v : V // Q.IsDisc v}
  let c : ι → ℂ := fun v => P.pos v
  let ρ : ι → ℝ := fun v => r v
  have hne : 0 < P.level 0 + P.level 2 ∧ 0 < P.level 1 + P.level 3 :=
    ⟨P.level_add_pos hQ 0, P.level_add_pos hQ 1⟩
  have hnotZ : ∀ d, Q.IsDisc (S.tail d) → ¬Q.IsDisc (S.head d) →
      s(S.tail d, S.head d) ∉ Z := fun d h1 h2 =>
    h.notMem_diagonal _ (Finset.mem_image_of_mem _ (Finset.mem_univ d.1))
      ⟨_, S.mem_vertices_triangle.2 ⟨d.2, rfl⟩, Q.notMem_lines.2 h1⟩ _
      (S.mem_sides_triangle.2 ⟨d.2, rfl⟩) ⟨_, Q.mem_lines.2 h2, Sym2.mem_mk_right _ _⟩
  have hdd : ∀ i j : ι, i ≠ j →
      dist (c i) (c j) ^ 2 = ρ i ^ 2 + ρ j ^ 2 ∨ ρ i + ρ j ≤ dist (c i) (c j) := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
    have huv' : u ≠ v := fun e => huv (Subtype.ext e)
    by_cases hadj : ∃ d, S.tail d = u ∧ S.head d = v
    · obtain ⟨d, rfl, rfl⟩ := hadj
      have e := dist_sq_rightAngle (Z := Z) _ _ (P.dist_sq hQ hu hv)
      split_ifs at e
      · right
        exact le_of_eq ((pow_left_inj₀ dist_nonneg (add_pos (hQ.pos _) (hQ.pos _)).le
          two_ne_zero).1 e).symm
      · exact Or.inl e
    · push Not at hadj
      exact Or.inr (P.radius_add_le_dist hQ hu hv huv' fun d hd => hadj d hd.1 hd.2)
  have hside : ∀ k (i : ι), (conj (sideNormal k) * c i).re = P.level k ∨
      (conj (sideNormal k) * c i).re + ρ i ≤ P.level k := by
    rintro k ⟨v, hv⟩
    simp only [← axisCoord_eq_re, c, ρ]
    by_cases hadj : ∃ d, S.tail d = v ∧ S.head d = Q.line k
    · exact Or.inl ((P.coord_eq_iff hQ hv k).2 hadj)
    · exact Or.inr (P.coord_add_radius_le hQ hv hadj)
  let R := RightAngledWalls.ofRectangle c ρ (fun i => hQ.pos _) P.level hne hdd hside
  let e : V ≃ ι ⊕ Fin 4 := (Equiv.ofBijective (Sum.elim Subtype.val Q.line) (by
    refine ⟨?_, fun v => ?_⟩
    · rintro (⟨u, hu⟩ | i) (⟨v, hv⟩ | j) huv <;> simp only [Sum.elim_inl, Sum.elim_inr] at huv
      · exact congrArg Sum.inl (Subtype.ext huv)
      · exact absurd huv.symm (hu j)
      · exact absurd huv (hv i)
      · exact congrArg Sum.inr (Q.line_injective huv)
    · rcases Q.isDisc_or_line v with hv | ⟨i, hi⟩
      · exact ⟨Sum.inl ⟨v, hv⟩, rfl⟩
      · exact ⟨Sum.inr i, hi⟩)).symm
  have hel : ∀ i, e (Q.line i) = Sum.inr i := fun i => by
    rw [Equiv.symm_apply_eq]; rfl
  have hed : ∀ v (hv : Q.IsDisc v), e v = Sum.inl ⟨v, hv⟩ := fun v hv => by
    rw [Equiv.symm_apply_eq]; rfl
  let W : RightAngledWalls V :=
    { wall := fun v => R.wall (e v)
      inner_eq_zero_or_le := fun u v huv => R.inner_eq_zero_or_le _ _ (e.injective.ne huv)
      base := R.base
      value_base_pos := fun v => R.value_base_pos _ }
  have hll : ∀ i j : Fin 4, (W.wall (Q.line i)).inner (W.wall (Q.line j)) =
      (conj (sideNormal i) * sideNormal j).re := fun i j => by
    show (R.wall (e _)).inner (R.wall (e _)) = _
    rw [hel, hel]
    exact Wall.inner_line_line (normSq_sideNormal i) (normSq_sideNormal j) _ _
  have hld : ∀ i v, Q.IsDisc v → (W.wall (Q.line i)).inner (W.wall v) =
      (axisCoord i (P.pos v) - P.level i) / r v := fun i v hv => by
    show (R.wall (e _)).inner (R.wall (e _)) = _
    rw [hel, hed v hv, axisCoord_eq_re]
    exact Wall.inner_line_disc (normSq_sideNormal i) _ (hQ.pos v)
  refine ⟨W, fun d => ?_, fun u v huv hadj => ?_, fun d hZ₁ hZ₂ hZ₃ => ?_, ?_⟩
  · rcases Q.isDisc_or_line (S.tail d) with h1 | ⟨i, hi⟩ <;>
      rcases Q.isDisc_or_line (S.head d) with h2 | ⟨j, hj⟩
    · show (R.wall (e _)).inner (R.wall (e _)) = _
      rw [hed _ h1, hed _ h2]
      show (Wall.disc (P.pos (S.tail d)) _ (hQ.pos _)).inner
        (Wall.disc (P.pos (S.head d)) _ (hQ.pos _)) = _
      rw [Wall.inner_disc_disc, dist_sq_rightAngle (Z := Z) _ _ (P.dist_sq hQ h1 h2)]
      have := (hQ.pos (S.tail d)).ne'
      have := (hQ.pos (S.head d)).ne'
      split_ifs <;> field_simp <;> ring
    · rw [if_neg (hnotZ d h1 (by rw [← hj]; exact fun h => h j rfl)), Wall.inner_comm, ← hj,
        hld j _ h1, (P.coord_eq_iff hQ h1 j).2 ⟨d, rfl, hj.symm⟩, sub_self, zero_div]
    · have hnot : s(S.tail d, S.head d) ∉ Z := by
        have := hnotZ (S.mate d) (by rwa [S.tail_mate]) (by
          rw [S.head_mate, ← hi]; exact fun h => h i rfl)
        rwa [S.tail_mate, S.head_mate, Sym2.eq_swap] at this
      rw [if_neg hnot, ← hi, hld i _ h2,
        (P.coord_eq_iff hQ h2 i).2 ⟨S.mate d, S.tail_mate d, by rw [S.head_mate, hi]⟩,
        sub_self, zero_div]
    · rw [← hi, ← hj, hll]
      have asc : ∀ d' i', S.tail d' = Q.line i' → S.head d' = Q.line (i' + 1) →
          s(S.tail d', S.head d') ∉ Z := fun d' i' t1 t2 =>
        h.notMem_diagonal _ (Finset.mem_image_of_mem _ (Finset.mem_univ d'.1))
          ⟨_, S.mem_vertices_triangle.2 ⟨(next (next d')).2, rfl⟩,
            Q.notMem_lines.2 (Q.third_ascending t1 t2)⟩ _
          (S.mem_sides_triangle.2 ⟨d'.2, rfl⟩)
          ⟨_, Q.mem_lines.2 (by rw [t1]; exact fun h => h i' rfl), Sym2.mem_mk_left _ _⟩
      rw [hi, hj]
      rcases Q.line_line_cases hi.symm hj.symm with rfl | rfl | rfl | rfl
      · obtain rfl : i = 0 := Q.line_injective hi
        obtain rfl : j = 2 := Q.line_injective hj
        rw [if_pos hdiag]; simp [sideNormal]
      · obtain rfl : i = 2 := Q.line_injective (hi.trans (S.tail_mate _))
        obtain rfl : j = 0 := Q.line_injective (hj.trans (S.head_mate _))
        rw [if_pos (by rw [S.tail_mate, S.head_mate, Sym2.eq_swap]; exact hdiag)]
        simp [sideNormal]
      · rw [if_neg (asc d i hi.symm hj.symm)]
        fin_cases i <;> simp [sideNormal]
      · have := asc (S.mate d) j ((S.tail_mate d).trans hj.symm) ((S.head_mate d).trans hi.symm)
        rw [S.tail_mate, S.head_mate, Sym2.eq_swap] at this
        rw [if_neg this]
        fin_cases j <;> simp [sideNormal]
  · rcases Q.isDisc_or_line u with h1 | ⟨i, rfl⟩ <;> rcases Q.isDisc_or_line v with h2 | ⟨j, rfl⟩
    · show (R.wall (e _)).inner (R.wall (e _)) ≤ _
      rw [hed _ h1, hed _ h2]
      show (Wall.disc (P.pos u) _ (hQ.pos _)).inner (Wall.disc (P.pos v) _ (hQ.pos _)) ≤ _
      rw [Wall.inner_disc_disc, div_le_iff₀ (by
        have := hQ.pos u; have := hQ.pos v; positivity)]
      have := pow_le_pow_left₀ (add_pos (hQ.pos u) (hQ.pos v)).le
        (P.radius_add_le_dist hQ h1 h2 huv hadj) 2
      linarith
    · rw [Wall.inner_comm, hld j _ h1, div_le_iff₀ (hQ.pos u)]
      linarith [P.coord_add_radius_le hQ h1 (j := j) fun ⟨d, hd⟩ => hadj d hd]
    · rw [hld i _ h2, div_le_iff₀ (hQ.pos v)]
      linarith [P.coord_add_radius_le hQ h2 (j := i) fun ⟨d, hd1, hd2⟩ =>
        hadj (S.mate d) ⟨(S.tail_mate d).trans hd2, (S.head_mate d).trans hd1⟩]
    · rw [hll]
      have hij : i ≠ j := fun e => huv (congrArg _ e)
      have key : ∀ k, ¬(i = k ∧ j = k + 1) ∧ ¬(i = k + 1 ∧ j = k) := fun k => by
        obtain ⟨d, t1, t2⟩ := Q.exists_side k
        exact ⟨fun ⟨e1, e2⟩ => hadj d ⟨e1 ▸ t1, e2 ▸ t2⟩, fun ⟨e1, e2⟩ => hadj (S.mate d)
          ⟨(S.tail_mate d).trans (e1 ▸ t2), (S.head_mate d).trans (e2 ▸ t1)⟩⟩
      have hk := fun k => key k
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | (simp [sideNormal]; done)
        | exact absurd ⟨rfl, rfl⟩ (hk _).1
        | exact absurd ⟨rfl, rfl⟩ (hk _).2
  · have hwd : ∀ v (hv : Q.IsDisc v), W.wall v = Wall.disc (P.pos v) (r v) (hQ.pos v) :=
      fun v hv => by show R.wall (e v) = _; rw [hed v hv]; rfl
    have hwl : ∀ i, W.wall (Q.line i) =
        Wall.line (sideNormal i) (normSq_sideNormal i) (P.level i) :=
      fun i => by show R.wall (e _) = _; rw [hel]; rfl
    have hn : s(S.tail (next d), S.head (next d)) ∉ Z := hZ₂
    have hnn : s(S.tail (next (next d)), S.head (next (next d))) ∉ Z := by
      rw [head_next_next]; exact hZ₃
    have hpos3 : ∀ d', Q.IsDiscFace d' →
        0 < Wall.planeDet (W.wall (S.tail d')) (W.wall (S.head d')) (W.wall (S.third d')) := by
      rintro d' ⟨h1, h2, h3⟩
      have hc := P.cross_pos hQ (d := d') ⟨h1, h2, h3⟩
      have := hQ.pos (S.tail d')
      have := hQ.pos (S.head d')
      have := hQ.pos (S.third d')
      rw [hwd _ h1, hwd _ h2, hwd _ h3]
      simp only [Wall.planeDet, Wall.disc, neg_re, neg_im, div_ofReal_re, div_ofReal_im]
      simp only [cross, sub_re, sub_im] at hc
      field_simp
      nlinarith
    have hpos2 : ∀ d', Q.IsDisc (S.tail d') → Q.IsDisc (S.head d') → ¬Q.IsDiscFace d' →
        0 < Wall.planeDet (W.wall (S.tail d')) (W.wall (S.head d')) (W.wall (S.third d')) := by
      intro d' h1 h2 h3
      obtain ⟨j, hj, hdir⟩ := P.boundary h1 h2 h3
      have hd := P.pos_sub d' h1 h2
      have hℓ := RectangleLayout.sideLen_pos hQ d'
      have := hQ.pos (S.tail d')
      have := hQ.pos (S.head d')
      rw [hdir, unitVec_add, ← sideNormal_eq_unitVec, unitVec_coe, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_two, Real.sin_pi_div_two] at hd
      generalize √(sideSq (Real.cos (rightAngle Z (S.tail d') (S.head d'))) (r (S.tail d'))
        (r (S.head d'))) = ℓ at hd hℓ
      have hre := congrArg Complex.re hd
      have him := congrArg Complex.im hd
      have hu := normSq_sideNormal j
      simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, add_re, add_im, I_re,
        I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero, zero_add, zero_sub] at hre him
      rw [normSq_apply] at hu
      have key : ((P.pos (S.head d')).re - (P.pos (S.tail d')).re) * (sideNormal j).im -
          ((P.pos (S.head d')).im - (P.pos (S.tail d')).im) * (sideNormal j).re = ℓ := by
        rw [hre, him]; linear_combination ℓ * hu
      rw [hwd _ h1, hwd _ h2, hj, hwl]
      simp only [Wall.planeDet, Wall.disc, Wall.line, neg_re, neg_im, div_ofReal_re,
        div_ofReal_im]
      field_simp
      linarith
    have hpos1 : ∀ d', ¬Q.IsDisc (S.tail d') → ¬Q.IsDisc (S.head d') → Q.IsDisc (S.third d') →
        0 < Wall.planeDet (W.wall (S.tail d')) (W.wall (S.head d')) (W.wall (S.third d')) := by
      intro d' h1 h2 h3
      obtain ⟨i, hi⟩ := (Q.isDisc_or_line _).resolve_left h1
      obtain ⟨j, hj⟩ := (Q.isDisc_or_line _).resolve_left h2
      obtain rfl := Q.eq_succ_of_third hi.symm hj.symm h3
      have := hQ.pos (S.third d')
      rw [← hi, ← hj, hwd _ h3, hwl, hwl]
      fin_cases i <;> simp [Wall.planeDet, Wall.disc, Wall.line, sideNormal, this]
    have e1 := Wall.planeDet_rotate (W.wall (S.tail d)) (W.wall (S.head d)) (W.wall (S.third d))
    have e2 := Wall.planeDet_rotate (W.wall (S.head d)) (W.wall (S.third d)) (W.wall (S.tail d))
    have ht : S.third (next d) = S.tail d := head_next_next d
    have ht' : S.third (next (next d)) = S.head d := third_next_next d
    have hh : S.head (next (next d)) = S.tail d := head_next_next d
    have hd2 : ∀ x, Q.IsDisc (S.tail x) → Q.IsDisc (S.head x) →
        0 < Wall.planeDet (W.wall (S.tail x)) (W.wall (S.head x)) (W.wall (S.third x)) :=
      fun x h1 h2 => (em (Q.IsDiscFace x)).elim (hpos3 x) (hpos2 x h1 h2)
    rcases em (Q.IsDisc (S.tail d)) with a | a <;> rcases em (Q.IsDisc (S.head d)) with b | b
    · exact hd2 d a b
    · rcases em (Q.IsDisc (S.third d)) with c | c
      · have h := hd2 (next (next d)) c (hh.symm ▸ a)
        rw [hh, ht'] at h
        change 0 < Wall.planeDet (W.wall (S.third d)) _ _ at h
        linarith
      · have h := hpos1 (next d) b c (ht.symm ▸ a)
        rw [ht] at h
        change 0 < Wall.planeDet (W.wall (S.head d)) (W.wall (S.third d)) _ at h
        linarith
    · rcases em (Q.IsDisc (S.third d)) with c | c
      · have h := hd2 (next d) b c
        rw [ht] at h
        change 0 < Wall.planeDet (W.wall (S.head d)) (W.wall (S.third d)) _ at h
        linarith
      · have h := hpos1 (next (next d)) c (hh.symm ▸ a) (ht'.symm ▸ b)
        rw [hh, ht'] at h
        change 0 < Wall.planeDet (W.wall (S.third d)) _ _ at h
        linarith
    · rcases em (Q.IsDisc (S.third d)) with c | c
      · exact hpos1 d a b c
      · exfalso
        obtain ⟨i, hi⟩ := (Q.isDisc_or_line _).resolve_left a
        obtain ⟨j, hj⟩ := (Q.isDisc_or_line _).resolve_left b
        have hall : ∀ k, ¬Q.IsDisc (S.corner d.1 k) := fun k => by
          have : ∀ k m : Fin 3, k = m ∨ k = m + 1 ∨ k = m + 1 + 1 := by decide
          rcases this k d.2 with rfl | rfl | rfl
          exacts [a, b, c]
        have hmem : ∀ x : F × Fin 3, x.1 = d.1 → s(S.tail x, S.head x) ∉ Z := fun x hx => by
          have : ∀ k m : Fin 3, k = m ∨ k = m + 1 ∨ k = m + 1 + 1 := by decide
          obtain ⟨f, k⟩ := x
          obtain rfl : f = d.1 := hx
          rcases this k d.2 with rfl | rfl | rfl
          exacts [hZ₁, hn, hnn]
        rcases Q.eq_diag_face d.1 hall with hf | hf
        · exact hmem Q.diag hf.symm hdiag
        · exact hmem (S.mate Q.diag) hf.symm (by
            rw [S.tail_mate, S.head_mate, Sym2.eq_swap]; exact hdiag)
  · suffices hR : R.IsCuspedPattern by
      intro x
      exact (hR x).imp (fun ⟨i, hi⟩ => ⟨e.symm i, by simpa [W] using hi⟩)
        fun hc z hz => (hc z hz).elim fun i hi => ⟨e.symm i, by simpa [W] using hi⟩
    refine RightAngledWalls.isCuspedPattern_ofRectangle _ _ _ _ _ _ _ fun x hx => ?_
    rcases covered_or_cusp hQ P hone (z := x) (fun j => (axisCoord_eq_re j x).trans_le (hx j))
      with ⟨v, hv, hlt⟩ | hc
    · exact Or.inl ⟨⟨v, hv⟩, hlt⟩
    · exact Or.inr fun ζ hζ => (hc ζ hζ).imp_left fun ⟨v, hv, h'⟩ => ⟨⟨v, hv⟩, h'⟩

end IdealQuad

end Sphere

end CirclePattern
