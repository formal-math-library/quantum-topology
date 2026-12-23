/-
`sl₂` triples in the complexified Lie algebras of the rotation group and of `SL(2, ℝ)`.
-/
import Canon.Lemmas.Gauge.RotationGroup

/-!
# `sl₂` triples in the Lie algebras of `SO(3)` and of `SL(2, ℝ)`

Two groups of matrices in which the values of `tr (h * h)` on the `sl₂` triples `h`, `e`, `f` of
the complex span of the Lie algebra are computed.

* `Gauge.trace_mul_self_of_isSl2Triple_of_mem_span_lieAlgebra_map_specialOrthogonalGroup_three`:
  for the rotation group, the real special orthogonal `3 × 3` matrices inside the complex
  matrices, every such triple has `tr (h * h) = 8`.
* `Gauge.exists_isSl2Triple_span_lieAlgebra_map_specialOrthogonalGroup_three_eq`: there is such
  a triple, and it spans the complex span of the Lie algebra.
* `Gauge.exists_mem_span_lieAlgebra_map_specialOrthogonalGroup_three_isSl2Triple`: with `e` and
  `f` taken among all `3 × 3` matrices there is a triple with `h` in the span and
  `tr (h * h) = 2`.
* `Gauge.exists_isSl2Triple_span_lieAlgebra_map_mker_det_two`: for the group `SL(2, ℝ)` of real
  `2 × 2` matrices of determinant one inside the complex matrices, written
  `(MonoidHom.mker Matrix.detMonoidHom).map Complex.ofRealHom.mapMatrix`, which is not compact,
  there is a triple with `tr (h * h) = 2`.
* `Gauge.not_exists_su2Triple_lieAlgebra_map_mker_det_two`: the Lie algebra of `SL(2, ℝ)` itself
  contains no copy of `su(2)`, no three elements with `⁅X₁, X₂⁆ = X₃`, `⁅X₂, X₃⁆ = X₁`,
  `⁅X₃, X₁⁆ = X₂` and `X₃ ≠ 0`, so that the `sl₂` triples of its complex span do not come from
  such copies.
-/

open scoped Matrix.Norms.L2Operator
open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Gauge

/-- The matrices in the complex span of the Lie algebra of the rotation group are
skew-symmetric. -/
theorem transpose_eq_neg_of_mem_span_lieAlgebra_map_specialOrthogonalGroup_three
    {X : Matrix (Fin 3) (Fin 3) ℂ}
    (hX : X ∈ Submodule.span ℂ (lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)))) :
    Xᵀ = -X := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨x, y, z, rfl⟩ := (mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists X).mp hX
    ext i j
    fin_cases i <;> fin_cases j <;> simp [so3Mat]
  | zero => simp
  | add X Y _ _ hX hY => rw [transpose_add, hX, hY, neg_add]
  | smul c X _ hX => rw [transpose_smul, hX, smul_neg]

/-- **The index of the rotation group.**  Every `sl₂` triple `h`, `e`, `f` of complex
skew-symmetric `3 × 3` matrices has `tr (h * h) = 8`: in coordinates the commutator is the
cross product of `ℂ³`, and `h × e = 2 e` with `e ≠ 0` gives `h · h = -4`. -/
theorem trace_mul_self_of_isSl2Triple_of_transpose_eq_neg {h e f : Matrix (Fin 3) (Fin 3) ℂ}
    (hh : hᵀ = -h) (he : eᵀ = -e) (t : IsSl2Triple h e f) : (h * h).trace = 8 := by
  have hh' : ∀ i j, h j i = -h i j := fun i j => congrFun (congrFun hh i) j
  have he' : ∀ i j, e j i = -e i j := fun i j => congrFun (congrFun he i) j
  have h00 : h 0 0 = 0 := by linear_combination (1 / 2 : ℂ) * hh' 0 0
  have h11 : h 1 1 = 0 := by linear_combination (1 / 2 : ℂ) * hh' 1 1
  have h22 : h 2 2 = 0 := by linear_combination (1 / 2 : ℂ) * hh' 2 2
  have e00 : e 0 0 = 0 := by linear_combination (1 / 2 : ℂ) * he' 0 0
  have e11 : e 1 1 = 0 := by linear_combination (1 / 2 : ℂ) * he' 1 1
  have e22 : e 2 2 = 0 := by linear_combination (1 / 2 : ℂ) * he' 2 2
  have hlie : h * e - e * h = e + e := by
    have := t.lie_h_e_nsmul
    rwa [Ring.lie_def, two_nsmul] at this
  -- the three coordinates of `h × e = 2 e`
  have E1 := congrFun (congrFun hlie 2) 1
  have E2 := congrFun (congrFun hlie 0) 2
  have E3 := congrFun (congrFun hlie 1) 0
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three, h00, h11,
    h22, e00, e11, e22, hh' 2 1, hh' 0 2, hh' 1 0, he' 2 1, he' 0 2, he' 1 0] at E1 E2 E3
  -- `(4 + h · h) e = 0`
  have K1 : (4 + (h 2 1 ^ 2 + h 0 2 ^ 2 + h 1 0 ^ 2)) * e 2 1 = 0 := by
    linear_combination (-2 - h 2 1 ^ 2 / 2) * E1 + (h 1 0 - h 2 1 * h 0 2 / 2) * E2 +
      (-h 0 2 - h 2 1 * h 1 0 / 2) * E3
  have K2 : (4 + (h 2 1 ^ 2 + h 0 2 ^ 2 + h 1 0 ^ 2)) * e 0 2 = 0 := by
    linear_combination (-h 1 0 - h 0 2 * h 2 1 / 2) * E1 + (-2 - h 0 2 ^ 2 / 2) * E2 +
      (h 2 1 - h 0 2 * h 1 0 / 2) * E3
  have K3 : (4 + (h 2 1 ^ 2 + h 0 2 ^ 2 + h 1 0 ^ 2)) * e 1 0 = 0 := by
    linear_combination (h 0 2 - h 1 0 * h 2 1 / 2) * E1 + (-h 2 1 - h 1 0 * h 0 2 / 2) * E2 +
      (-2 - h 1 0 ^ 2 / 2) * E3
  have hne : e 2 1 ≠ 0 ∨ e 0 2 ≠ 0 ∨ e 1 0 ≠ 0 := by
    by_contra hcon
    obtain ⟨c1, c2, c3⟩ : e 2 1 = 0 ∧ e 0 2 = 0 ∧ e 1 0 = 0 := by
      simpa only [not_or, not_not] using hcon
    apply t.e_ne_zero
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e00, e11, e22, c1, c2, c3, he' 2 1, he' 0 2, he' 1 0]
  have hdot : 4 + (h 2 1 ^ 2 + h 0 2 ^ 2 + h 1 0 ^ 2) = 0 := by
    rcases hne with hne | hne | hne
    · exact (mul_eq_zero.mp K1).resolve_right hne
    · exact (mul_eq_zero.mp K2).resolve_right hne
    · exact (mul_eq_zero.mp K3).resolve_right hne
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, h00, h11,
    h22, hh' 2 1, hh' 0 2, hh' 1 0]
  linear_combination (-2 : ℂ) * hdot

/-- **The index of the rotation group.**  Every `sl₂` triple in the complex span of the Lie
algebra of the rotation group has `tr (h * h) = 8`. -/
theorem trace_mul_self_of_isSl2Triple_of_mem_span_lieAlgebra_map_specialOrthogonalGroup_three
    {h e f : Matrix (Fin 3) (Fin 3) ℂ}
    (hh : h ∈ Submodule.span ℂ (lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))))
    (he : e ∈ Submodule.span ℂ (lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))))
    (t : IsSl2Triple h e f) : (h * h).trace = 8 :=
  trace_mul_self_of_isSl2Triple_of_transpose_eq_neg
    (transpose_eq_neg_of_mem_span_lieAlgebra_map_specialOrthogonalGroup_three hh)
    (transpose_eq_neg_of_mem_span_lieAlgebra_map_specialOrthogonalGroup_three he) t

/-- The complex span of the Lie algebra of the rotation group, the space of the complex
skew-symmetric `3 × 3` matrices, is the span of an `sl₂` triple: `h = -2 i L₃`, `e = L₁ - i L₂`,
`f = -L₁ - i L₂` for the infinitesimal rotations `L₁`, `L₂`, `L₃` about the coordinate axes. -/
theorem exists_isSl2Triple_span_lieAlgebra_map_specialOrthogonalGroup_three_eq :
    ∃ h e f : Matrix (Fin 3) (Fin 3) ℂ, IsSl2Triple h e f ∧
      Submodule.span ℂ (lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))) =
        Submodule.span ℂ {h, e, f} := by
  have hmem : ∀ x y z : ℝ, so3Mat x y z ∈ Submodule.span ℂ
      (lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map (Complex.ofRealHom.mapMatrix :
        Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))) := fun x y z =>
    Submodule.subset_span
      ((mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists _).mpr ⟨x, y, z, rfl⟩)
  have h12 : ⁅so3Mat 1 0 0, so3Mat 0 1 0⁆ = so3Mat 0 0 1 := by
    rw [Ring.lie_def, so3Mat_commutator]
    norm_num
  have h23 : ⁅so3Mat 0 1 0, so3Mat 0 0 1⁆ = so3Mat 1 0 0 := by
    rw [Ring.lie_def, so3Mat_commutator]
    norm_num
  have h31 : ⁅so3Mat 0 0 1, so3Mat 1 0 0⁆ = so3Mat 0 1 0 := by
    rw [Ring.lie_def, so3Mat_commutator]
    norm_num
  have h0 : so3Mat 0 0 1 ≠ 0 := by
    intro h
    have h' := congrFun (congrFun h 1) 0
    simp [so3Mat] at h'
  refine ⟨_, _, _, isSl2Triple_of_su2Triple h12 h23 h31 h0, le_antisymm ?_ ?_⟩
  · refine Submodule.span_le.mpr ?_
    intro X hX
    obtain ⟨x, y, z, rfl⟩ := (mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists X).mp hX
    refine Submodule.mem_span_triple.mpr ⟨(z : ℂ) * (Complex.I / 2),
      (x : ℂ) / 2 + (y : ℂ) * (Complex.I / 2), -(x : ℂ) / 2 + (y : ℂ) * (Complex.I / 2), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [so3Mat] <;> ring_nf <;> rw [Complex.I_sq] <;> ring
  · refine Submodule.span_le.mpr ?_
    rintro X (rfl | rfl | rfl)
    · exact Submodule.smul_mem _ _ (hmem 0 0 1)
    · exact sub_mem (hmem 1 0 0) (Submodule.smul_mem _ _ (hmem 0 1 0))
    · exact sub_mem (neg_mem (hmem 1 0 0)) (Submodule.smul_mem _ _ (hmem 0 1 0))

/-- The complex span of the Lie algebra of the rotation group contains an `sl₂` triple. -/
theorem exists_isSl2Triple_span_lieAlgebra_map_specialOrthogonalGroup_three :
    ∃ h ∈ Submodule.span ℂ (lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))),
      ∃ e ∈ Submodule.span ℂ (lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))),
      ∃ f ∈ Submodule.span ℂ (lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))),
        IsSl2Triple h e f := by
  obtain ⟨h, e, f, t, hspan⟩ :=
    exists_isSl2Triple_span_lieAlgebra_map_specialOrthogonalGroup_three_eq
  rw [hspan]
  exact ⟨h, Submodule.subset_span (by simp), e, Submodule.subset_span (by simp), f,
    Submodule.subset_span (by simp), t⟩

/-- The complex span of the Lie algebra of the rotation group contains the first element of an
`sl₂` triple of the algebra of all `3 × 3` matrices with `tr (h * h) = 2`: for
`h = i (E₂₁ - E₁₂)`, of eigenvalues `1`, `-1`, `0`, the matrices `e` and `f` are not
skew-symmetric. -/
theorem exists_mem_span_lieAlgebra_map_specialOrthogonalGroup_three_isSl2Triple :
    ∃ h ∈ Submodule.span ℂ (lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))),
      ∃ e f : Matrix (Fin 3) (Fin 3) ℂ, IsSl2Triple h e f ∧ (h * h).trace = 2 := by
  refine ⟨!![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0], ?_,
    !![1 / 2, Complex.I / 2, 0; Complex.I / 2, -1 / 2, 0; 0, 0, 0],
    !![1 / 2, -Complex.I / 2, 0; -Complex.I / 2, -1 / 2, 0; 0, 0, 0], ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have h : (!![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) =
        Complex.I • so3Mat 0 0 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [so3Mat]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ((mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists _).mpr ⟨0, 0, 1, rfl⟩))
  · intro h
    have h' := congrFun (congrFun h 1) 0
    simp at h'
  · rw [Ring.lie_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf
  · rw [Ring.lie_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [two_smul] <;> ring_nf <;> simp [Complex.I_sq]
  · rw [Ring.lie_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [two_smul] <;> ring_nf <;> simp [Complex.I_sq]
  · simp [Matrix.trace, Fin.sum_univ_three]
    norm_num

/-- The exponential of an element of square zero is `1 + x`. -/
theorem exp_eq_one_add_of_mul_self_eq_zero {𝔸 : Type*} [Ring 𝔸] [Algebra ℚ 𝔸]
    [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] [T2Space 𝔸] {x : 𝔸} (hx : x * x = 0) :
    NormedSpace.exp x = 1 + x := by
  rw [NormedSpace.exp_eq_tsum_rat]
  simp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k :=
      Nat.exists_eq_add_of_le (by simpa [Nat.succ_le_iff] using hn)
    rw [pow_add, pow_two, hx, zero_mul, smul_zero]

/-- A real matrix all of whose exponentials `exp (t R)` have determinant one gives, as a complex
matrix, an element of the Lie algebra of the group of real matrices of determinant one. -/
theorem map_mem_lieAlgebra_map_mker_det {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : ∀ t : ℝ, (NormedSpace.exp (t • R)).det = 1) :
    R.map Complex.ofRealHom ∈ lieAlgebra
      ((MonoidHom.mker (Matrix.detMonoidHom : Matrix n n ℝ →* ℝ)).map
        (Complex.ofRealHom.mapMatrix : Matrix n n ℝ →+* Matrix n n ℂ)) := by
  intro t
  refine ⟨NormedSpace.exp (t • R), MonoidHom.mem_mker.mpr (hR t), ?_⟩
  have hcont : Continuous (Complex.ofRealHom.mapMatrix : Matrix n n ℝ →+* Matrix n n ℂ) :=
    Continuous.matrix_map continuous_id Complex.continuous_ofReal
  have h := NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ)
    (Complex.ofRealHom.mapMatrix : Matrix n n ℝ →+* Matrix n n ℂ) hcont (t • R)
    ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix n n ℝ)).symm ▸ edist_lt_top _ _)
  change (Complex.ofRealHom.mapMatrix : Matrix n n ℝ →+* Matrix n n ℂ) (NormedSpace.exp (t • R)) =
    NormedSpace.exp (t • R.map Complex.ofRealHom)
  rw [h]
  congr 1
  ext i j
  simp

/-- **An `sl₂` triple of index one in `SL(2, ℝ)`.**  The Lie algebra of the group of real
`2 × 2` matrices of determinant one, which is not compact, contains the `sl₂` triple
`h = diag (1, -1)`, `e = E₁₂`, `f = E₂₁`, and `tr (h * h) = 2`. -/
theorem exists_isSl2Triple_span_lieAlgebra_map_mker_det_two :
    ∃ h ∈ Submodule.span ℂ (lieAlgebra
        ((MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℝ →* ℝ)).map
          (Complex.ofRealHom.mapMatrix :
            Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ))),
      ∃ e ∈ Submodule.span ℂ (lieAlgebra
        ((MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℝ →* ℝ)).map
          (Complex.ofRealHom.mapMatrix :
            Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ))),
      ∃ f ∈ Submodule.span ℂ (lieAlgebra
        ((MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℝ →* ℝ)).map
          (Complex.ofRealHom.mapMatrix :
            Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ))),
        IsSl2Triple h e f ∧ (h * h).trace = 2 := by
  have hH : ∀ t : ℝ, (NormedSpace.exp (t • (diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℝ))).det
      = 1 := by
    intro t
    rw [← diagonal_smul, Matrix.exp_diagonal, det_diagonal, Fin.prod_univ_two, Pi.coe_exp,
      Pi.coe_exp, ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    simp
  have hE : ∀ t : ℝ, (NormedSpace.exp (t • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ))).det
      = 1 := by
    intro t
    rw [exp_eq_one_add_of_mul_self_eq_zero (by ext i j; fin_cases i <;> fin_cases j <;> simp)]
    simp [Matrix.det_fin_two]
  have hF : ∀ t : ℝ, (NormedSpace.exp (t • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ))).det
      = 1 := by
    intro t
    rw [exp_eq_one_add_of_mul_self_eq_zero (by ext i j; fin_cases i <;> fin_cases j <;> simp)]
    simp [Matrix.det_fin_two]
  refine ⟨!![1, 0; 0, -1], Submodule.subset_span ?_, !![0, 1; 0, 0], Submodule.subset_span ?_,
    !![0, 0; 1, 0], Submodule.subset_span ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · convert map_mem_lieAlgebra_map_mker_det hH using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · convert map_mem_lieAlgebra_map_mker_det hE using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · convert map_mem_lieAlgebra_map_mker_det hF using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro h
    have h' := congrFun (congrFun h 0) 0
    simp at h'
  · rw [Ring.lie_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [Ring.lie_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    norm_num
  · rw [Ring.lie_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    norm_num
  · simp [Matrix.trace, Fin.sum_univ_two]
    norm_num

/-- **The real `2 × 2` matrices contain no copy of `su(2)`.**  Three real `2 × 2` matrices with
`⁅R₁, R₂⁆ = R₃`, `⁅R₂, R₃⁆ = R₁`, `⁅R₃, R₁⁆ = R₂` vanish: they have trace zero, are pairwise
orthogonal for the trace form and, unless they vanish, have `tr (Rᵢ * Rᵢ) = -1/2`, which is
impossible since the trace form of the real matrices of trace zero has signature `(2, 1)`. -/
theorem eq_zero_of_su2Triple_of_real_two {R₁ R₂ R₃ : Matrix (Fin 2) (Fin 2) ℝ}
    (h12 : R₁ * R₂ - R₂ * R₁ = R₃) (h23 : R₂ * R₃ - R₃ * R₂ = R₁)
    (h31 : R₃ * R₁ - R₁ * R₃ = R₂) : R₃ = 0 := by
  have A00 := congrFun (congrFun h12 0) 0
  have A01 := congrFun (congrFun h12 0) 1
  have A10 := congrFun (congrFun h12 1) 0
  have A11 := congrFun (congrFun h12 1) 1
  have B00 := congrFun (congrFun h23 0) 0
  have B01 := congrFun (congrFun h23 0) 1
  have B10 := congrFun (congrFun h23 1) 0
  have B11 := congrFun (congrFun h23 1) 1
  have C00 := congrFun (congrFun h31 0) 0
  have C01 := congrFun (congrFun h31 0) 1
  have C10 := congrFun (congrFun h31 1) 0
  have C11 := congrFun (congrFun h31 1) 1
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] at A00 A01 A10 A11
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] at B00 B01 B10 B11
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] at C00 C01 C10 C11
  generalize R₁ 0 0 = a₁ at *
  generalize R₁ 0 1 = b₁ at *
  generalize R₁ 1 0 = c₁ at *
  generalize R₁ 1 1 = d₁ at *
  generalize R₂ 0 0 = a₂ at *
  generalize R₂ 0 1 = b₂ at *
  generalize R₂ 1 0 = c₂ at *
  generalize R₂ 1 1 = d₂ at *
  generalize ha₃ : R₃ 0 0 = a₃ at *
  generalize hb₃ : R₃ 0 1 = b₃ at *
  generalize hc₃ : R₃ 1 0 = c₃ at *
  generalize hd₃ : R₃ 1 1 = d₃ at *
  have T3 : d₃ = -a₃ := by grind
  have F1a : (1 + 4 * (a₃ ^ 2 + b₃ * c₃)) * a₁ = 0 := by grind
  have F1b : (1 + 4 * (a₃ ^ 2 + b₃ * c₃)) * b₁ = 0 := by grind
  have F1c : (1 + 4 * (a₃ ^ 2 + b₃ * c₃)) * c₁ = 0 := by grind
  have F2a : (1 + 4 * (a₃ ^ 2 + b₃ * c₃)) * a₂ = 0 := by grind
  have F2b : (1 + 4 * (a₃ ^ 2 + b₃ * c₃)) * b₂ = 0 := by grind
  have F2c : (1 + 4 * (a₃ ^ 2 + b₃ * c₃)) * c₂ = 0 := by grind
  have F3a : (1 + 4 * (a₁ ^ 2 + b₁ * c₁)) * a₃ = 0 := by grind
  have F3b : (1 + 4 * (a₁ ^ 2 + b₁ * c₁)) * b₃ = 0 := by grind
  have F3c : (1 + 4 * (a₁ ^ 2 + b₁ * c₁)) * c₃ = 0 := by grind
  have F4 : 2 * a₁ * a₃ + b₁ * c₃ + c₁ * b₃ = 0 := by grind
  have key : a₃ = 0 ∧ b₃ = 0 ∧ c₃ = 0 := by
    by_cases hN : 1 + 4 * (a₃ ^ 2 + b₃ * c₃) = 0
    · by_contra hne
      have hN1 : 1 + 4 * (a₁ ^ 2 + b₁ * c₁) = 0 := by
        by_contra hN1
        exact hne ⟨(mul_eq_zero.mp F3a).resolve_left hN1, (mul_eq_zero.mp F3b).resolve_left hN1,
          (mul_eq_zero.mp F3c).resolve_left hN1⟩
      -- two orthogonal vectors of negative square in signature `(2, 1)`
      clear A00 A01 A10 A11 B00 B01 B10 B11 C00 C01 C10 C11 F1a F1b F1c F2a F2b F2c F3a F3b F3c
        T3 hne ha₃ hb₃ hc₃ hd₃
      have hcs : (a₁ * a₃ + (b₁ + c₁) / 2 * ((b₃ + c₃) / 2)) ^ 2 ≤
          (a₁ ^ 2 + ((b₁ + c₁) / 2) ^ 2) * (a₃ ^ 2 + ((b₃ + c₃) / 2) ^ 2) := by
        have h := sq_nonneg (a₁ * ((b₃ + c₃) / 2) - a₃ * ((b₁ + c₁) / 2))
        linarith
      have hq1 : ((b₁ - c₁) / 2) ^ 2 = a₁ ^ 2 + ((b₁ + c₁) / 2) ^ 2 + 1 / 4 := by
        linear_combination (-1 / 4 : ℝ) * hN1
      have hq3 : ((b₃ - c₃) / 2) ^ 2 = a₃ ^ 2 + ((b₃ + c₃) / 2) ^ 2 + 1 / 4 := by
        linear_combination (-1 / 4 : ℝ) * hN
      have horth : a₁ * a₃ + (b₁ + c₁) / 2 * ((b₃ + c₃) / 2) = (b₁ - c₁) / 2 * ((b₃ - c₃) / 2) := by
        linear_combination (1 / 2 : ℝ) * F4
      rw [horth, mul_pow, hq1, hq3] at hcs
      have h1 := sq_nonneg a₁
      have h2 := sq_nonneg ((b₁ + c₁) / 2)
      have h3 := sq_nonneg a₃
      have h4 := sq_nonneg ((b₃ + c₃) / 2)
      linarith
    · have ha₁ := (mul_eq_zero.mp F1a).resolve_left hN
      have hb₁ := (mul_eq_zero.mp F1b).resolve_left hN
      have hc₁ := (mul_eq_zero.mp F1c).resolve_left hN
      have ha₂ := (mul_eq_zero.mp F2a).resolve_left hN
      have hb₂ := (mul_eq_zero.mp F2b).resolve_left hN
      have hc₂ := (mul_eq_zero.mp F2c).resolve_left hN
      subst ha₁ hb₁ hc₁ ha₂ hb₂ hc₂
      refine ⟨?_, ?_, ?_⟩
      · linear_combination -A00
      · linear_combination -A01
      · linear_combination -A10
  obtain ⟨k1, k2, k3⟩ := key
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha₃, hb₃, hc₃, hd₃, T3, k1, k2, k3]

/-- The matrices of the Lie algebra of the group of real matrices of determinant one, a group of
complex matrices, have real entries. -/
theorem exists_map_eq_of_mem_lieAlgebra_map_mker_det {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ}
    (hX : X ∈ lieAlgebra ((MonoidHom.mker (Matrix.detMonoidHom : Matrix n n ℝ →* ℝ)).map
      (Complex.ofRealHom.mapMatrix : Matrix n n ℝ →+* Matrix n n ℂ))) :
    ∃ R : Matrix n n ℝ, R.map Complex.ofRealHom = X := by
  have hreal : X.map (starRingEnd ℂ) = X := by
    apply map_conj_eq_self_of_forall_exp
    intro t
    obtain ⟨R, -, hR⟩ := hX t
    rw [← hR]
    ext i j
    simp
  exact ⟨X.map Complex.re, by
    ext i j
    exact Complex.conj_eq_iff_re.mp (congrFun (congrFun hreal i) j)⟩

/-- **The Lie algebra of `SL(2, ℝ)` contains no copy of `su(2)`**: no three of its elements
have `⁅X₁, X₂⁆ = X₃`, `⁅X₂, X₃⁆ = X₁`, `⁅X₃, X₁⁆ = X₂` and `X₃ ≠ 0`. -/
theorem not_exists_su2Triple_lieAlgebra_map_mker_det_two :
    ¬∃ X₁ ∈ lieAlgebra ((MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℝ →* ℝ)).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ)),
      ∃ X₂ ∈ lieAlgebra ((MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℝ →* ℝ)).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ)),
      ∃ X₃ ∈ lieAlgebra ((MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℝ →* ℝ)).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ)),
        X₃ ≠ 0 ∧ ⁅X₁, X₂⁆ = X₃ ∧ ⁅X₂, X₃⁆ = X₁ ∧ ⁅X₃, X₁⁆ = X₂ := by
  rintro ⟨X₁, h₁, X₂, h₂, X₃, h₃, h0, h12, h23, h31⟩
  obtain ⟨R₁, rfl⟩ := exists_map_eq_of_mem_lieAlgebra_map_mker_det h₁
  obtain ⟨R₂, rfl⟩ := exists_map_eq_of_mem_lieAlgebra_map_mker_det h₂
  obtain ⟨R₃, rfl⟩ := exists_map_eq_of_mem_lieAlgebra_map_mker_det h₃
  have hinj : Function.Injective
      (fun R : Matrix (Fin 2) (Fin 2) ℝ => R.map Complex.ofRealHom) :=
    Matrix.map_injective Complex.ofReal_injective
  have hbr : ∀ R S T : Matrix (Fin 2) (Fin 2) ℝ,
      ⁅R.map Complex.ofRealHom, S.map Complex.ofRealHom⁆ = T.map Complex.ofRealHom →
        R * S - S * R = T := by
    intro R S T h
    apply hinj
    rw [Ring.lie_def] at h
    change (Complex.ofRealHom.mapMatrix : Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ)
      (R * S - S * R) = T.map Complex.ofRealHom
    rw [map_sub, map_mul, map_mul]
    exact h
  apply h0
  rw [eq_zero_of_su2Triple_of_real_two (hbr _ _ _ h12) (hbr _ _ _ h23) (hbr _ _ _ h31)]
  simp

end Gauge
