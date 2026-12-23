import Canon.Lemmas.JonesRep.LastBraid
import Canon.Lemmas.JonesRep.SeedTen

/-!
# The seed of the density argument for `r = 10` in the path model

On four strands the commutator `g = σ₃ u σ₃⁻¹ u⁻¹` with `u = σ₂ σ₁ σ₁ σ₂` is taken in all sectors
of the path model at once (`JonesRep.seedTen`).

* On the walks of four steps to a vertex other than `3` the first Temperley–Lieb generator,
  which is diagonal (`tl_zero_apply`), coincides with the third one (`tl_four_zero_eq_two`), and
  on the walks to `3` the product of the two vanishes (`tl_four_three_zero_mul_two`,
  `tl_four_three_two_mul_zero`).
* Hence the seed is trivial away from the sector `3` (`seedTen_apply_of_ne`), and for `r = 10`
  it satisfies `(g - 1) (g + g⁻¹ - (2 - √5)) = 0` (`seedTen_cubic`).
* So for `r = 10` the matrix `g - g⁻¹`, which is concentrated in the sector `3`
  (`seedTen_sub_star_eq_single`), lies in the joint Lie algebra (`seedTen_sub_star_mem`).
* For `r = 10` its component `X` in the sector `3` does not commute with `σ₃⁻¹ X σ₃`
  (`seedTen_not_commute`).
-/

namespace JonesRep

open NormedSpace
open scoped Matrix.Norms.L2Operator

variable {r ℓ : ℕ}

/-! ### Walks of four steps -/

/-- The vertices of a walk of four steps: it starts with `1, 2`, it is at `1` or at `3` after
two steps, and its last two steps are steps of the line graph. -/
theorem vertex_path_four (q : Path r 4 ℓ) :
    q.vertex 0 = 1 ∧ q.vertex 1 = 2 ∧ (q.vertex 2 = 1 ∨ q.vertex 2 = 3) ∧
      (q.vertex 2 + 1 = q.vertex 3 ∨ q.vertex 3 + 1 = q.vertex 2) ∧
      (q.vertex 3 + 1 = ℓ ∨ ℓ + 1 = q.vertex 3) ∧ q.vertex 3 ≠ 0 ∧ q.vertex 4 = ℓ := by
  have h0 : q.vertex 0 = (q.1 ⟨0, by norm_num⟩ : ℕ) := q.vertex_eq _
  have h1 : q.vertex 1 = (q.1 ⟨1, by norm_num⟩ : ℕ) := q.vertex_eq _
  have h2 : q.vertex 2 = (q.1 ⟨2, by norm_num⟩ : ℕ) := q.vertex_eq _
  have h3 : q.vertex 3 = (q.1 ⟨3, by norm_num⟩ : ℕ) := q.vertex_eq _
  have h4 : q.vertex 4 = (q.1 ⟨4, by norm_num⟩ : ℕ) := q.vertex_eq _
  have e0 : (q.1 ⟨0, by norm_num⟩ : ℕ) = 1 := q.2.1
  have e4 : (q.1 ⟨4, by norm_num⟩ : ℕ) = ℓ := q.2.2.1
  have s0 := q.step (k := 0) (by norm_num)
  have s1 := q.step (k := 1) (by norm_num)
  have s2 := q.step (k := 2) (by norm_num)
  have s3 := q.step (k := 3) (by norm_num)
  have n1 := q.val_ne_zero ⟨1, by norm_num⟩
  have n2 := q.val_ne_zero ⟨2, by norm_num⟩
  have n3 := q.val_ne_zero ⟨3, by norm_num⟩
  rw [h0, h1, h2, h3, h4]
  change (q.1 ⟨0, _⟩ : ℕ) + 1 = (q.1 ⟨1, _⟩ : ℕ) ∨ (q.1 ⟨1, _⟩ : ℕ) + 1 = (q.1 ⟨0, _⟩ : ℕ) at s0
  change (q.1 ⟨1, _⟩ : ℕ) + 1 = (q.1 ⟨2, _⟩ : ℕ) ∨ (q.1 ⟨2, _⟩ : ℕ) + 1 = (q.1 ⟨1, _⟩ : ℕ) at s1
  change (q.1 ⟨2, _⟩ : ℕ) + 1 = (q.1 ⟨3, _⟩ : ℕ) ∨ (q.1 ⟨3, _⟩ : ℕ) + 1 = (q.1 ⟨2, _⟩ : ℕ) at s2
  change (q.1 ⟨3, _⟩ : ℕ) + 1 = (q.1 ⟨4, _⟩ : ℕ) ∨ (q.1 ⟨4, _⟩ : ℕ) + 1 = (q.1 ⟨3, _⟩ : ℕ) at s3
  omega

/-- Two walks of four steps to the same vertex that are at the same vertices after two and after
three steps are equal. -/
theorem path_four_ext {p q : Path r 4 ℓ} (h2 : p.vertex 2 = q.vertex 2)
    (h3 : p.vertex 3 = q.vertex 3) : p = q := by
  have hp := vertex_path_four p
  have hq := vertex_path_four q
  refine Path.ext_vertex fun j hj => ?_
  obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  · rw [hp.1, hq.1]
  · rw [hp.2.1, hq.2.1]
  · exact h2
  · exact h3
  · rw [hp.2.2.2.2.2.2, hq.2.2.2.2.2.2]

/-- The weight of the vertex `2` is nonnegative when there is a walk of four steps. -/
theorem weight_two_nonneg_of_path (q : Path r 4 ℓ) : 0 ≤ weight r 2 := by
  have h := q.val_lt ⟨1, by norm_num⟩
  have h1 : q.vertex 1 = (q.1 ⟨1, by norm_num⟩ : ℕ) := q.vertex_eq _
  rw [← h1, (vertex_path_four q).2.1] at h
  exact weight_nonneg h.le

/-- On walks of four steps to a vertex other than `3` the third Temperley–Lieb generator is
diagonal with the same entries as the first. -/
theorem tl_four_two_apply (hℓ : ℓ ≠ 3) (p q : Path r 4 ℓ) :
    tl r 4 ℓ 2 p q = if p = q ∧ q.vertex 2 = 1 then weight r 2 / weight r 1 else 0 := by
  have hp := vertex_path_four p
  have hq := vertex_path_four q
  have e2 : ((2 : Fin (4 - 1)) : ℕ) = 2 := rfl
  unfold tl
  rw [e2]
  by_cases h : p = q ∧ q.vertex 2 = 1
  · obtain ⟨rfl, h2⟩ := h
    have h3 : p.vertex 3 = 2 := by omega
    rw [if_pos ⟨fun _ _ => rfl, by rw [hp.2.2.2.2.2.2, h2]; omega⟩, if_pos ⟨rfl, h2⟩, h3, h2,
      Real.sqrt_mul_self (weight_two_nonneg_of_path p)]
  · rw [if_neg h, if_neg]
    rintro ⟨hagree, h24⟩
    have h24' : q.vertex 2 = q.vertex 4 := h24
    have hq2 : q.vertex 2 = 1 := by omega
    have hp2 : p.vertex 2 = q.vertex 2 := by
      rw [p.vertex_eq (by norm_num : 2 < 4 + 1), q.vertex_eq (by norm_num : 2 < 4 + 1),
        hagree ⟨2, by norm_num⟩ (by norm_num)]
    exact h ⟨path_four_ext hp2 (by omega), hq2⟩

/-- On walks of four steps to a vertex other than `3` the first and the third Temperley–Lieb
generators coincide. -/
theorem tl_four_zero_eq_two (hℓ : ℓ ≠ 3) : tl r 4 ℓ 0 = tl r 4 ℓ 2 := by
  ext p q
  rw [tl_four_two_apply hℓ]
  exact tl_zero_apply (by norm_num) p q

/-- The row of `tl` at a walk that is at different vertices after `i` and after `i + 2` steps
is zero. -/
theorem tl_eq_zero_of_vertex_ne' {n : ℕ} (i : Fin (n - 1)) (p q : Path r n ℓ)
    (h : p.vertex i ≠ p.vertex (i + 2)) : tl r n ℓ i p q = 0 := by
  rw [← tl_transpose i, Matrix.transpose_apply]
  exact tl_eq_zero_of_vertex_ne i q p h

/-- On walks of four steps to the vertex `3` the product of the first and the third
Temperley–Lieb generators vanishes. -/
theorem tl_four_three_zero_mul_two (hℓ : ℓ = 3) : tl r 4 ℓ 0 * tl r 4 ℓ 2 = 0 := by
  subst hℓ
  ext p q
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hm := vertex_path_four m
  by_cases h : m.vertex 2 = 1
  · have h24 : m.vertex 2 ≠ m.vertex 4 := by omega
    rw [tl_eq_zero_of_vertex_ne' 2 m q h24, mul_zero]
  · have h02 : m.vertex 0 ≠ m.vertex 2 := by omega
    rw [tl_eq_zero_of_vertex_ne 0 p m h02, zero_mul]

/-- On walks of four steps to the vertex `3` the product of the third and the first
Temperley–Lieb generators vanishes. -/
theorem tl_four_three_two_mul_zero (hℓ : ℓ = 3) : tl r 4 ℓ 2 * tl r 4 ℓ 0 = 0 := by
  subst hℓ
  ext p q
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hm := vertex_path_four m
  by_cases h : m.vertex 2 = 1
  · have h24 : m.vertex 2 ≠ m.vertex 4 := by omega
    rw [tl_eq_zero_of_vertex_ne 2 p m h24, zero_mul]
  · have h02 : m.vertex 0 ≠ m.vertex 2 := by omega
    rw [tl_eq_zero_of_vertex_ne' 0 m q h02, mul_zero]

/-! ### The seed in all sectors -/

/-- The braid `σ₂ σ₁ σ₁ σ₂` on four strands, in all sectors at once. -/
noncomputable def twistThree (r : ℕ) : JointAlg r 4 :=
  jointBraid r 4 1 * jointBraid r 4 0 * jointBraid r 4 0 * jointBraid r 4 1

/-- The commutator `σ₃ u σ₃⁻¹ u⁻¹` with `u = σ₂ σ₁ σ₁ σ₂` on four strands, in all sectors at
once. -/
noncomputable def seedTen (r : ℕ) : JointAlg r 4 :=
  jointBraid r 4 2 * twistThree r * star (jointBraid r 4 2) * star (twistThree r)

/-- The joint braid matrices are unitary. -/
theorem jointBraid_mem_unitary {n : ℕ} (i : Fin (n - 1)) :
    jointBraid r n i ∈ unitary (JointAlg r n) :=
  Unitary.mem_iff.2 ⟨star_mul_jointBraid i, jointBraid_mul_star i⟩

/-- The braid `σ₂ σ₁ σ₁ σ₂` is unitary in all sectors. -/
theorem twistThree_mem_unitary (r : ℕ) : twistThree r ∈ unitary (JointAlg r 4) :=
  mul_mem (mul_mem (mul_mem (jointBraid_mem_unitary 1) (jointBraid_mem_unitary 0))
    (jointBraid_mem_unitary 0)) (jointBraid_mem_unitary 1)

/-- The seed is unitary in all sectors. -/
theorem seedTen_mem_unitary (r : ℕ) : seedTen r ∈ unitary (JointAlg r 4) :=
  mul_mem (mul_mem (mul_mem (jointBraid_mem_unitary 2) (twistThree_mem_unitary r))
    (Unitary.star_mem (jointBraid_mem_unitary 2))) (Unitary.star_mem (twistThree_mem_unitary r))

/-- The adjoint of the braid `σ₂ σ₁ σ₁ σ₂` is the product of the adjoints. -/
theorem star_twistThree (r : ℕ) :
    star (twistThree r) = star (jointBraid r 4 1) * star (jointBraid r 4 0) *
      star (jointBraid r 4 0) * star (jointBraid r 4 1) := by
  unfold twistThree
  simp only [star_mul, mul_assoc]

/-- The adjoint of the seed is the commutator in the other order. -/
theorem star_seedTen (r : ℕ) :
    star (seedTen r) =
      twistThree r * jointBraid r 4 2 * star (twistThree r) * star (jointBraid r 4 2) := by
  unfold seedTen
  simp only [star_mul, star_star, mul_assoc]

/-- The braid `σ₂ σ₁ σ₁ σ₂` lies in the joint closure. -/
theorem twistThree_mem (r : ℕ) : twistThree r ∈ jointClosure r 4 :=
  mul_mem (mul_mem (mul_mem (jointBraid_mem 1) (jointBraid_mem 0)) (jointBraid_mem 0))
    (jointBraid_mem 1)

/-- The adjoint of the braid `σ₂ σ₁ σ₁ σ₂` lies in the joint closure. -/
theorem star_twistThree_mem (r : ℕ) : star (twistThree r) ∈ jointClosure r 4 := by
  rw [star_twistThree]
  exact mul_mem (mul_mem (mul_mem (star_jointBraid_mem 1) (star_jointBraid_mem 0))
    (star_jointBraid_mem 0)) (star_jointBraid_mem 1)

/-- The seed lies in the joint closure. -/
theorem seedTen_mem (r : ℕ) : seedTen r ∈ jointClosure r 4 :=
  mul_mem (mul_mem (mul_mem (jointBraid_mem 2) (twistThree_mem r)) (star_jointBraid_mem 2))
    (star_twistThree_mem r)

/-- The seed in one sector, in terms of the Temperley–Lieb generators. -/
theorem seedTen_apply (ℓ : Fin r) :
    seedTen r ℓ =
      (kauffmanA r • (tl r 4 ℓ 2).map Complex.ofReal + (kauffmanA r)⁻¹ • 1) *
        ((kauffmanA r • (tl r 4 ℓ 1).map Complex.ofReal + (kauffmanA r)⁻¹ • 1) *
          (kauffmanA r • (tl r 4 ℓ 0).map Complex.ofReal + (kauffmanA r)⁻¹ • 1) *
          (kauffmanA r • (tl r 4 ℓ 0).map Complex.ofReal + (kauffmanA r)⁻¹ • 1) *
          (kauffmanA r • (tl r 4 ℓ 1).map Complex.ofReal + (kauffmanA r)⁻¹ • 1)) *
        ((kauffmanA r)⁻¹ • (tl r 4 ℓ 2).map Complex.ofReal + kauffmanA r • 1) *
        (((kauffmanA r)⁻¹ • (tl r 4 ℓ 1).map Complex.ofReal + kauffmanA r • 1) *
          ((kauffmanA r)⁻¹ • (tl r 4 ℓ 0).map Complex.ofReal + kauffmanA r • 1) *
          ((kauffmanA r)⁻¹ • (tl r 4 ℓ 0).map Complex.ofReal + kauffmanA r • 1) *
          ((kauffmanA r)⁻¹ • (tl r 4 ℓ 1).map Complex.ofReal + kauffmanA r • 1)) := by
  have h : seedTen r = jointBraid r 4 2 * twistThree r * star (jointBraid r 4 2) *
      (star (jointBraid r 4 1) * star (jointBraid r 4 0) * star (jointBraid r 4 0) *
        star (jointBraid r 4 1)) := by
    rw [← star_twistThree]
    rfl
  rw [h, star_jointBraid, star_jointBraid, star_jointBraid]
  rfl

/-- The adjoint of the seed in one sector, in terms of the Temperley–Lieb generators. -/
theorem star_seedTen_apply (ℓ : Fin r) :
    star (seedTen r) ℓ =
      (kauffmanA r • (tl r 4 ℓ 1).map Complex.ofReal + (kauffmanA r)⁻¹ • 1) *
          (kauffmanA r • (tl r 4 ℓ 0).map Complex.ofReal + (kauffmanA r)⁻¹ • 1) *
          (kauffmanA r • (tl r 4 ℓ 0).map Complex.ofReal + (kauffmanA r)⁻¹ • 1) *
          (kauffmanA r • (tl r 4 ℓ 1).map Complex.ofReal + (kauffmanA r)⁻¹ • 1) *
        (kauffmanA r • (tl r 4 ℓ 2).map Complex.ofReal + (kauffmanA r)⁻¹ • 1) *
        (((kauffmanA r)⁻¹ • (tl r 4 ℓ 1).map Complex.ofReal + kauffmanA r • 1) *
          ((kauffmanA r)⁻¹ • (tl r 4 ℓ 0).map Complex.ofReal + kauffmanA r • 1) *
          ((kauffmanA r)⁻¹ • (tl r 4 ℓ 0).map Complex.ofReal + kauffmanA r • 1) *
          ((kauffmanA r)⁻¹ • (tl r 4 ℓ 1).map Complex.ofReal + kauffmanA r • 1)) *
        ((kauffmanA r)⁻¹ • (tl r 4 ℓ 2).map Complex.ofReal + kauffmanA r • 1) := by
  rw [star_seedTen, star_twistThree, star_jointBraid, star_jointBraid, star_jointBraid]
  rfl

/-- In the sectors other than `3` the seed is trivial. -/
theorem seedTen_apply_of_ne (ℓ : Fin r) (hℓ : (ℓ : ℕ) ≠ 3) :
    seedTen r ℓ = 1 ∧ star (seedTen r) ℓ = 1 := by
  rw [seedTen_apply, star_seedTen_apply, ← tl_four_zero_eq_two hℓ]
  exact eq_one_of_temperleyLieb_two (kauffmanA_ne_zero r) (kauffmanA_sq_add_inv_sq r)
    (tl_map_mul_self 0) (tl_map_mul_self 1) (tl_map_mul_mul_self rfl) (tl_map_mul_mul_self' rfl)
    rfl rfl

/-- The number `2 cos (π / 10)` is not zero. -/
theorem two_cos_pi_div_ten_ne_zero : ((2 * Real.cos (Real.pi / (10 : ℕ)) : ℝ) : ℂ) ≠ 0 := by
  have hpos : 0 < Real.cos (Real.pi / (10 : ℕ)) :=
    Real.cos_pos_of_mem_Ioo
      ⟨by push_cast; linarith [Real.pi_pos], by push_cast; linarith [Real.pi_pos]⟩
  exact_mod_cast (mul_pos two_pos hpos).ne'

/-- The cubic equation of the seed for `r = 10`. -/
theorem seedTen_cubic :
    (seedTen 10 - 1) * (seedTen 10 + star (seedTen 10) -
      ((2 - Real.sqrt 5 : ℝ) : ℂ) • (1 : JointAlg 10 4)) = 0 := by
  funext ℓ
  by_cases hℓ : (ℓ : ℕ) = 3
  · have key := (cubic_of_temperleyLieb_three (kauffmanA_ne_zero 10) two_cos_pi_div_ten_ne_zero
      (kauffmanA_sq_add_inv_sq 10) (tl_map_mul_self (ℓ := ℓ) (n := 4) 0) (tl_map_mul_self 1)
      (tl_map_mul_self 2) (tl_map_mul_mul_self' rfl) (tl_map_mul_mul_self' rfl)
      (by rw [← map_ofReal_mul, tl_four_three_zero_mul_two hℓ]; rfl)
      (by rw [← map_ofReal_mul, tl_four_three_two_mul_zero hℓ]; rfl) rfl rfl).2.2
    rw [two_sub_sq_mul_kauffmanA_ten] at key
    show (seedTen 10 ℓ - 1) * (seedTen 10 ℓ + star (seedTen 10) ℓ -
      ((2 - Real.sqrt 5 : ℝ) : ℂ) • 1) = 0
    rw [seedTen_apply, star_seedTen_apply]
    exact key
  · show (seedTen 10 ℓ - 1) * (seedTen 10 ℓ + star (seedTen 10) ℓ -
      ((2 - Real.sqrt 5 : ℝ) : ℂ) • 1) = 0
    rw [(seedTen_apply_of_ne ℓ hℓ).1, sub_self, zero_mul]

/-- If the seed satisfies the cubic equation with `2 - √5`, the difference of the seed and its
inverse lies in the joint Lie algebra. -/
theorem seedTen_sub_star_mem_of_cubic (r : ℕ)
    (h : (seedTen r - 1) * (seedTen r + star (seedTen r) -
      ((2 - Real.sqrt 5 : ℝ) : ℂ) • (1 : JointAlg r 4)) = 0) :
    seedTen r - star (seedTen r) ∈ jointLie r 4 :=
  sub_mem_lieSet_of_two_sub_sqrt_five isClosed_jointClosure
    (Unitary.mul_star_self_of_mem (seedTen_mem_unitary r))
    (Unitary.star_mul_self_of_mem (seedTen_mem_unitary r))
    (fun k => pow_mem (seedTen_mem r) k) h

/-- For `r = 10` the difference of the seed and its inverse lies in the joint Lie algebra. -/
theorem seedTen_sub_star_mem : seedTen 10 - star (seedTen 10) ∈ jointLie 10 4 :=
  seedTen_sub_star_mem_of_cubic 10 seedTen_cubic

/-- The difference of the seed and its inverse is concentrated in the sector `3`. -/
theorem seedTen_sub_star_eq_single {ℓ : Fin r} (hℓ : (ℓ : ℕ) = 3) :
    seedTen r - star (seedTen r) = Pi.single ℓ (seedTen r ℓ - star (seedTen r) ℓ) := by
  funext m
  by_cases hm : m = ℓ
  · subst hm
    rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne hm]
    have h3 : (m : ℕ) ≠ 3 := fun h => hm (Fin.ext (h.trans hℓ.symm))
    show seedTen r m - star (seedTen r) m = 0
    rw [(seedTen_apply_of_ne m h3).1, (seedTen_apply_of_ne m h3).2, sub_self]

/-- For `r = 10` the third Temperley–Lieb generator does not vanish on the walks of four steps
to the vertex `3`: its diagonal entry at the walk `1, 2, 3, 2, 3` is `λ₂ / λ₃`. -/
theorem tl_ten_four_three_two_ne_zero (hℓ : ℓ = 3) : tl 10 4 ℓ 2 ≠ 0 := by
  subst hℓ
  intro h
  obtain ⟨q, hq⟩ : ∃ q : Path 10 4 3, q.1 = ![1, 2, 3, 2, 3] :=
    ⟨⟨![1, 2, 3, 2, 3], by decide⟩, rfl⟩
  have h2 : q.vertex 2 = 3 := by
    rw [q.vertex_eq (by norm_num : 2 < 4 + 1), hq]
    rfl
  have h3 : q.vertex 3 = 2 := by
    rw [q.vertex_eq (by norm_num : 3 < 4 + 1), hq]
    rfl
  have h4 : q.vertex 4 = 3 := (vertex_path_four q).2.2.2.2.2.2
  have h24 : q.vertex ((2 : Fin (4 - 1)) : ℕ) = q.vertex (((2 : Fin (4 - 1)) : ℕ) + 2) := by
    show q.vertex 2 = q.vertex 4
    rw [h2, h4]
  have w : tl 10 4 3 2 q q = weight 10 2 / weight 10 3 := by
    rw [tl_diag _ _ h24]
    show weight 10 (q.vertex 3) / weight 10 (q.vertex 2) = _
    rw [h3, h2]
  rw [h] at w
  exact div_ne_zero (weight_pos (by norm_num) (by norm_num)).ne'
    (weight_pos (by norm_num) (by norm_num)).ne' w.symm

/-- For `r = 10`, in the sector `3` the difference `X` of the seed and its inverse does not
commute with its conjugate `σ₃⁻¹ X σ₃` by the third braid matrix. -/
theorem seedTen_not_commute {ℓ : Fin 10} (hℓ : (ℓ : ℕ) = 3) :
    (seedTen 10 ℓ - star (seedTen 10) ℓ) *
        (star (braidMatrix 10 4 ℓ 2) * (seedTen 10 ℓ - star (seedTen 10) ℓ) *
          braidMatrix 10 4 ℓ 2) ≠
      star (braidMatrix 10 4 ℓ 2) * (seedTen 10 ℓ - star (seedTen 10) ℓ) *
          braidMatrix 10 4 ℓ 2 *
        (seedTen 10 ℓ - star (seedTen 10) ℓ) := by
  have hE : (tl 10 4 ℓ 2).map Complex.ofReal ≠ 0 := by
    intro h
    apply tl_ten_four_three_two_ne_zero hℓ
    ext p q
    have := congrFun (congrFun h p) q
    simpa using this
  rw [seedTen_apply, star_seedTen_apply, star_braidMatrix]
  exact not_commute_of_temperleyLieb_three (kauffmanA_ne_zero 10) two_cos_pi_div_ten_ne_zero
    (kauffmanA_sq_add_inv_sq 10) (tl_map_mul_self (ℓ := ℓ) (n := 4) 0) (tl_map_mul_self 1)
    (tl_map_mul_self 2) (tl_map_mul_mul_self' rfl) (tl_map_mul_mul_self' rfl)
    (by rw [← map_ofReal_mul, tl_four_three_zero_mul_two hℓ]; rfl)
    (by rw [← map_ofReal_mul, tl_four_three_two_mul_zero hℓ]; rfl) rfl rfl hE
    kauffmanA_ten_pow_eight_ne_one kauffmanA_ten_pow_four_add_sub_one_ne_zero
    kauffmanA_ten_pow_four_add_sub_one_sq_ne_one

end JonesRep
