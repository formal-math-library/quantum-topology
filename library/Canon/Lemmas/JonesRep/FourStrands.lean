import Canon.Lemmas.JonesRep.SeedTenJoint
import Canon.Lemmas.QuantumSl2.TiltingBraidingUniversal
import Canon.QuantumSl2.SpinHalf

/-!
# Four strands at `r = 10`

The density theorem of Freedman, Larsen and Wang needs five strands when `r = 10`. On four strands
with trivial total charge the space of states is a plane, and up to scalars the braid group acts
on it through rotations of an icosahedron: conjugation permutes the reflections in the six axes, up
to sign (`JonesRep.PermutesAxes`). This is a closed condition, and some special unitary matrix
fails it.

* `JonesRep.not_closureContainsSU_sectorRep_ten_four_one`: the sector of the path model.
* `QuantumSl2.VerlindeCat.not_closureContainsSU_homRep_unit_four`: the morphisms from the unit
  object to the fourth tensor power of the anyon of spin `1/2`, for each fourth root `s` of
  `e^{2πi/10}`.
-/

namespace JonesRep

open Matrix Braid

/-! ### The axes of an icosahedron -/

/-- The reflections in the six axes of an icosahedron, as matrices with square one: for a
primitive fifth root of unity `ω` the number `1 + 2 ω + 2 ω⁴` is a square root of five. -/
noncomputable def icosahedronAxis (ω : ℂ) : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, -1], ((1 + 2 * ω + 2 * ω ^ 4) / 5) • !![1, -2; -2, -1],
    ((1 + 2 * ω + 2 * ω ^ 4) / 5) • !![1, -2 * ω; -2 * ω ^ 4, -1],
    ((1 + 2 * ω + 2 * ω ^ 4) / 5) • !![1, -2 * ω ^ 2; -2 * ω ^ 3, -1],
    ((1 + 2 * ω + 2 * ω ^ 4) / 5) • !![1, -2 * ω ^ 3; -2 * ω ^ 2, -1],
    ((1 + 2 * ω + 2 * ω ^ 4) / 5) • !![1, -2 * ω ^ 4; -2 * ω, -1]]

/-- Conjugation by the matrix `u` permutes the six axes, up to sign. -/
def PermutesAxes (ω : ℂ) (u : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ π : Equiv.Perm (Fin 6), ∀ k, u * icosahedronAxis ω k = icosahedronAxis ω (π k) * u ∨
    u * icosahedronAxis ω k = -(icosahedronAxis ω (π k) * u)

variable {ω : ℂ}

/-- The identity matrix permutes the axes. -/
theorem PermutesAxes.one : PermutesAxes ω 1 :=
  ⟨1, fun k => Or.inl (by simp)⟩

/-- Products of matrices that permute the axes permute the axes. -/
theorem PermutesAxes.mul {u v : Matrix (Fin 2) (Fin 2) ℂ} (hu : PermutesAxes ω u)
    (hv : PermutesAxes ω v) : PermutesAxes ω (u * v) := by
  obtain ⟨π, hπ⟩ := hu
  obtain ⟨τ, hτ⟩ := hv
  refine ⟨π * τ, fun k => ?_⟩
  rw [Equiv.Perm.mul_apply, Matrix.mul_assoc]
  rcases hτ k with h1 | h1 <;> rcases hπ (τ k) with h2 | h2 <;>
    simp [h1, ← Matrix.mul_assoc, h2]

/-- The inverse of a matrix that permutes the axes permutes the axes. -/
theorem PermutesAxes.of_mul_eq_one {u v : Matrix (Fin 2) (Fin 2) ℂ} (hu : PermutesAxes ω u)
    (huv : u * v = 1) : PermutesAxes ω v := by
  obtain ⟨π, hπ⟩ := hu
  have hvu : v * u = 1 := mul_eq_one_comm.1 huv
  refine ⟨π.symm, fun k => ?_⟩
  have e : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, v * (u * x * v) = x * v := fun x => by
    rw [Matrix.mul_assoc u, ← Matrix.mul_assoc v, hvu, Matrix.one_mul]
  have e' : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, v * (x * u * v) = v * x := fun x => by
    rw [Matrix.mul_assoc x, huv, Matrix.mul_one]
  rcases hπ (π.symm k) with h | h <;> rw [Equiv.apply_symm_apply] at h
  · left
    rw [← e, h, e']
  · right
    rw [← e, h, Matrix.neg_mul, Matrix.mul_neg, e', neg_neg]

/-- Multiples of a matrix that permutes the axes permute the axes. -/
theorem PermutesAxes.smul {u : Matrix (Fin 2) (Fin 2) ℂ} (hu : PermutesAxes ω u) (c : ℂ) :
    PermutesAxes ω (c • u) := by
  obtain ⟨π, hπ⟩ := hu
  refine ⟨π, fun k => ?_⟩
  rcases hπ k with h | h <;> simp [h]

/-- The matrices that permute the axes form a closed set. -/
theorem isClosed_permutesAxes (ω : ℂ) : IsClosed {u | PermutesAxes ω u} := by
  have h : {u | PermutesAxes ω u} = ⋃ π : Equiv.Perm (Fin 6), ⋂ k,
      ({u | u * icosahedronAxis ω k = icosahedronAxis ω (π k) * u} ∪
        {u | u * icosahedronAxis ω k = -(icosahedronAxis ω (π k) * u)}) := by
    ext u
    simp [PermutesAxes]
  rw [h]
  exact isClosed_iUnion_of_finite fun π => isClosed_iInter fun k =>
    (isClosed_eq (by fun_prop) (by fun_prop)).union (isClosed_eq (by fun_prop) (by fun_prop))

/-- Some special unitary matrix takes the first axis to a line that is no axis. -/
theorem exists_not_permutesAxes (ω : ℂ) :
    ∃ u ∈ specialUnitaryGroup (Fin 2) ℂ, ¬ PermutesAxes ω u := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := fun h => by simp [h] at h2
  refine ⟨((√2 / 2 : ℝ) : ℂ) • !![1, -1; 1, 1], ?_, ?_⟩
  · rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff']
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, -Complex.ofReal_div] <;>
        push_cast <;> grind
    · rw [Matrix.det_fin_two]
      simp
      grind
  · rintro ⟨π, hπ⟩
    have h := hπ 0
    generalize π 0 = k at h
    fin_cases k <;> rcases h with h | h <;>
      have h00 := congrFun (congrFun h 0) 0 <;> have h01 := congrFun (congrFun h 0) 1 <;>
      simp [icosahedronAxis, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 <;> grind

/-- The diagonal matrix with the entries `ω`, `1` permutes the axes. -/
theorem permutesAxes_diagonal (h : 1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0) :
    PermutesAxes ω !![ω, 0; 0, 1] := by
  refine ⟨⟨![0, 2, 3, 4, 5, 1], ![0, 5, 1, 2, 3, 4], by decide, by decide⟩, fun k => Or.inl ?_⟩
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [icosahedronAxis, Matrix.mul_apply, Fin.sum_univ_two] <;> grind

/-- The rotation by `ω` about the second axis permutes the axes. -/
theorem permutesAxes_rotation (h : 1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0) :
    PermutesAxes ω
      !![1 + (ω - 1) * (5 + (1 + 2 * ω + 2 * ω ^ 4)) / 10, -(ω - 1) * (1 + 2 * ω + 2 * ω ^ 4) / 5;
        -(ω - 1) * (1 + 2 * ω + 2 * ω ^ 4) / 5,
        1 + (ω - 1) * (5 - (1 + 2 * ω + 2 * ω ^ 4)) / 10] := by
  refine ⟨⟨![5, 1, 0, 4, 2, 3], ![2, 1, 4, 5, 3, 0], by decide, by decide⟩, fun k => ?_⟩
  fin_cases k
  iterate 4
    left
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [icosahedronAxis, Matrix.mul_apply, Fin.sum_univ_two] <;> grind
  all_goals
    right
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [icosahedronAxis, Matrix.mul_apply, Fin.sum_univ_two] <;> grind

/-! ### The sector of four strands with trivial total charge -/

/-- The two walks of four steps from `1` to `1`: half-way the first is back at `1` and the second
is at `3`. -/
noncomputable def pathTenFour : Fin 2 ≃ Path 10 4 1 :=
  Equiv.ofBijective
    ![⟨![1, 2, 1, 2, 1], by decide⟩, ⟨![1, 2, 3, 2, 1], by decide⟩] <| by
    constructor
    · decide
    · intro q
      have hq := vertex_path_four q
      rcases hq.2.2.1 with h | h
      · refine ⟨0, path_four_ext h.symm ?_⟩
        change 2 = q.vertex 3
        omega
      · refine ⟨1, path_four_ext h.symm ?_⟩
        change 2 = q.vertex 3
        omega

/-- The first Temperley–Lieb generator in the basis of the two walks. -/
theorem tl_ten_four_one_zero : (tl 10 4 1 0).submatrix pathTenFour pathTenFour =
    !![2 * Real.cos (Real.pi / (10 : ℕ)), 0; 0, 0] := by
  have h0 : (pathTenFour 0).vertex 2 = 1 := rfl
  have h3 : (pathTenFour 1).vertex 2 = 3 := rfl
  have h1 : weight 10 1 ≠ 0 := (weight_pos one_ne_zero (by norm_num)).ne'
  have h2 := weight_add 10 0
  rw [weight_zero, zero_add, zero_add, zero_add] at h2
  have h (p q : Path 10 4 1) : tl 10 4 1 0 p q =
      if p = q ∧ q.vertex 2 = 1 then weight 10 2 / weight 10 1 else 0 :=
    tl_zero_apply (by norm_num) p q
  ext i j
  rw [Matrix.submatrix_apply, h]
  fin_cases i <;> fin_cases j <;> simp [h0, h3, h1, h2]

/-- The second Temperley–Lieb generator in the basis of the two walks. -/
theorem tl_ten_four_one_one : (tl 10 4 1 1).submatrix pathTenFour pathTenFour =
    (2 * Real.cos (Real.pi / (10 : ℕ))) •
      !![(5 - √5) / 10, √5 / 5; √5 / 5, (5 + √5) / 10] := by
  have h1 : 0 < weight 10 1 := weight_pos one_ne_zero (by norm_num)
  have h2 : 0 < weight 10 2 := weight_pos two_ne_zero (by norm_num)
  have h02 := weight_add 10 0
  have h13 := weight_add 10 1
  have hd := two_cos_pi_div_ten_sq
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [weight_zero, zero_add, zero_add, zero_add] at h02
  set d := 2 * Real.cos (Real.pi / (10 : ℕ))
  have hd0 : 0 < d := by
    rw [h02] at h2
    exact pos_of_mul_pos_left h2 h1.le
  have hw (i : Fin 2) : weight 10 ((pathTenFour i).vertex 2) =
      weight 10 1 * (![1, (1 + √5) / 2] i) ^ 2 := by
    fin_cases i
    · change weight 10 1 = weight 10 1 * 1 ^ 2
      ring
    · change weight 10 3 = weight 10 1 * ((1 + √5) / 2) ^ 2
      linear_combination h13 + d * h02 + weight 10 1 * hd - weight 10 1 / 4 * h5
  have hc (i : Fin 2) : 0 ≤ (![1, (1 + √5) / 2] i : ℝ) := by
    fin_cases i
    · exact zero_le_one
    · change 0 ≤ (1 + √5) / 2
      positivity
  ext i j
  have h : tl 10 4 1 1 (pathTenFour i) (pathTenFour j) =
      √(weight 10 ((pathTenFour i).vertex 2) * weight 10 ((pathTenFour j).vertex 2)) /
        weight 10 2 := by
    fin_cases i <;> fin_cases j <;> exact if_pos ⟨by decide, rfl⟩
  have hs : weight 10 1 * ![1, (1 + √5) / 2] i ^ 2 * (weight 10 1 * ![1, (1 + √5) / 2] j ^ 2) =
      (weight 10 1 * (![1, (1 + √5) / 2] i * ![1, (1 + √5) / 2] j)) ^ 2 := by
    ring
  rw [Matrix.submatrix_apply, h, hw, hw, hs,
    Real.sqrt_sq (mul_nonneg h1.le (mul_nonneg (hc i) (hc j))), h02,
    mul_comm d, mul_div_mul_left _ _ h1.ne', div_eq_iff hd0.ne']
  fin_cases i <;> fin_cases j <;> simp <;> grind

/-- For `r = 10` the number `-A⁴` is a primitive fifth root of unity. -/
theorem sum_neg_kauffmanA_ten_pow_four :
    1 + -kauffmanA 10 ^ 4 + (-kauffmanA 10 ^ 4) ^ 2 + (-kauffmanA 10 ^ 4) ^ 3 +
      (-kauffmanA 10 ^ 4) ^ 4 = 0 := by
  have h := kauffmanA_ten_pow_four_add_sub_one
  have hA := kauffmanA_ne_zero 10
  have h5 : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  push_cast at h
  grind

/-- In the basis of the two walks the braid matrices permute the axes. -/
theorem permutesAxes_braidMatrix (i : Fin 3) :
    PermutesAxes (-kauffmanA 10 ^ 4)
      ((braidMatrix 10 4 1 i).submatrix pathTenFour pathTenFour) := by
  have hA := kauffmanA_ne_zero 10
  have hω := sum_neg_kauffmanA_ten_pow_four
  have hd := kauffmanA_sq_add_inv_sq 10
  have h5 := kauffmanA_ten_pow_four_add_sub_one
  set d : ℝ := 2 * Real.cos (Real.pi / (10 : ℕ)) with hd'
  have hAd : kauffmanA 10 ^ 2 * (d : ℂ) = -kauffmanA 10 ^ 4 - 1 := by grind
  have hw : 1 + 2 * -kauffmanA 10 ^ 4 + 2 * (-kauffmanA 10 ^ 4) ^ 4 = -((√5 : ℝ) : ℂ) := by
    push_cast at h5
    grind
  have h (M : Matrix (Fin 2) (Fin 2) ℝ)
      (hM : (tl 10 4 1 i).submatrix pathTenFour pathTenFour = M) :
      (braidMatrix 10 4 1 i).submatrix pathTenFour pathTenFour =
        (kauffmanA 10)⁻¹ • (1 + kauffmanA 10 ^ 2 • M.map Complex.ofReal) := by
    rw [← hM]
    ext a b
    simp only [braidMatrix, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, smul_eq_mul]
    split_ifs <;> field_simp <;> ring
  have h02 (hM : (tl 10 4 1 i).submatrix pathTenFour pathTenFour = !![d, 0; 0, 0]) :
      PermutesAxes (-kauffmanA 10 ^ 4)
        ((braidMatrix 10 4 1 i).submatrix pathTenFour pathTenFour) := by
    rw [h _ hM]
    refine PermutesAxes.smul ?_ _
    convert permutesAxes_diagonal hω using 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [hAd]
  fin_cases i
  · exact h02 tl_ten_four_one_zero
  · rw [h _ tl_ten_four_one_one]
    refine PermutesAxes.smul ?_ _
    convert permutesAxes_rotation hω using 1
    rw [hw, ← hd']
    ext a b
    fin_cases a <;> fin_cases b <;> simp
    · linear_combination (5 - (√5 : ℂ)) / 10 * hAd
    · linear_combination (√5 : ℂ) / 5 * hAd
    · linear_combination (√5 : ℂ) / 5 * hAd
    · linear_combination (5 + (√5 : ℂ)) / 10 * hAd
  · exact h02 ((congrArg (fun M => M.submatrix pathTenFour pathTenFour)
      (tl_four_zero_eq_two (by norm_num))).symm.trans tl_ten_four_one_zero)

/-- **The exception of the density theorem, in the path model.** For `r = 10` the closure of the
image of the braid group on four strands in the sector of the vertex `1` does not contain the
special unitary group. -/
theorem not_closureContainsSU_sectorRep_ten_four_one :
    ¬ ClosureContainsSU (sectorRep 10 4 1) := by
  let b : Module.Basis (Fin 2) ℂ (Path 10 4 1 → ℂ) :=
    (Pi.basisFun ℂ (Path 10 4 1)).reindex pathTenFour.symm
  have hb (g : BraidGroup 4) : LinearMap.toMatrix b b (sectorRep 10 4 1 g) =
      (sectorHom 10 4 1 g : Matrix (Path 10 4 1) (Path 10 4 1) ℂ).submatrix
        pathTenFour pathTenFour := by
    ext i j
    simp [b, LinearMap.toMatrix_apply, sectorRep_apply]
  have hu (g : BraidGroup 4) :
      LinearMap.toMatrix b b (sectorRep 10 4 1 g) ∈ unitaryGroup (Fin 2) ℂ := by
    rw [hb, mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_submatrix,
      submatrix_mul_equiv, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 (sectorHom 10 4 1 g).2,
      submatrix_one_equiv]
  have hp (g : BraidGroup 4) :
      PermutesAxes (-kauffmanA 10 ^ 4) (LinearMap.toMatrix b b (sectorRep 10 4 1 g)) := by
    have hg : g ∈ Subgroup.closure (Set.range (BraidGroup.σ : Fin (4 - 1) → BraidGroup 4)) := by
      rw [BraidGroup.closure_range_σ]
      trivial
    induction hg using Subgroup.closure_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      rw [hb, sectorHom_σ]
      exact permutesAxes_braidMatrix i
    | one =>
      rw [map_one, LinearMap.toMatrix_one]
      exact .one
    | mul x y _ _ hx hy =>
      rw [map_mul, LinearMap.toMatrix_mul]
      exact hx.mul hy
    | inv x _ hx =>
      refine hx.of_mul_eq_one ?_
      rw [← LinearMap.toMatrix_mul, ← map_mul, mul_inv_cancel, map_one, LinearMap.toMatrix_one]
  intro h
  obtain ⟨u, hu', hn⟩ := exists_not_permutesAxes (-kauffmanA 10 ^ 4)
  exact hn (closure_minimal (by rintro _ ⟨g, rfl⟩; exact hp g) (isClosed_permutesAxes _)
    ((closureContainsSU_iff_of_unitary _ b hu).1 h u hu'))

end JonesRep

namespace QuantumSl2

open CategoryTheory MonoidalCategory JonesRep BraidRep Braid

/-- For `s⁴ = e^{2πi/10}` the closure of the image of the braid group on the morphisms from the
unit object to the fourth tensor power of the fundamental object does not contain the special
unitary group, in the category generated by the fundamental module. -/
theorem FundamentalQuotient.not_closureContainsSU_homRep_unit_four (s : ℂˣ)
    (hs : (s : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / (10 : ℕ)))
    {Y : FundamentalQuotient s} (i : Y ≅ 𝟙_ (FundamentalQuotient s)) :
    ¬ ClosureContainsSU (homRep ℂ Y (fundamental s) 4) := by
  intro h
  let _ := exactPairing s
  have hr : 2 ≤ 10 := by norm_num
  have hs' : IsPrimitiveRoot ((s : ℂ) ^ 4) 10 := hs ▸ Complex.isPrimitiveRoot_exp 10 (by norm_num)
  obtain ⟨e, he⟩ :=
    exists_linearEquiv_comp_tl_weylSeq_of_pow_four s hr hs hs' 3 (m := 0) (by norm_num)
  obtain ⟨i'⟩ := nonempty_weylSeq_zero_iso hr hs'
  have hs0 : (s : ℂ) ≠ 0 := s.ne_zero
  have hA0 := kauffmanA_ne_zero 10
  have hζ := mul_kauffmanA_pow_four s hs
  refine not_closureContainsSU_sectorRep_ten_four_one
    (closureContainsSU_of_generators_rev_smul e.symm (ζ := ((s : ℂ) * kauffmanA 10)⁻¹) (k := 4)
      (by norm_num) (by rw [inv_pow, hζ, inv_one]) (fun j v => ?_)
      (ClosureContainsSU.of_equiv (homRepEquivOfIsoLeft (i ≪≫ i'.symm) (fundamental s) 4) h))
  obtain ⟨w, rfl⟩ := e.surjective v
  have hj := he j j.rev (by rw [Fin.val_rev]; omega) w
  rw [LinearEquiv.symm_apply_eq, e.symm_apply_apply, sectorRep_σ, Matrix.toLin'_apply, braidMatrix,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    homRep_σ_eq (braiding_fundamental s), hj]
  simp only [map_smul, map_add, smul_add, smul_smul]
  refine (add_comm _ _).trans ?_
  congr 1
  · congr 1
    field_simp
  · congr 1
    field_simp

/-- **The exception of the density theorem.** For `s⁴ = e^{2πi/10}` the closure of the image of the
braid group on the states of four anyons of spin `1/2` with trivial total charge, the morphisms
from the unit object to the fourth tensor power, does not contain the special unitary group. So the
hypothesis `n ≥ 5` of `JonesRep.closureContainsSU_homRep_and_isBraidingUniversal` at `r = 10` cannot
be weakened to `n ≥ 4`. -/
theorem VerlindeCat.not_closureContainsSU_homRep_unit_four (s : ℂˣ)
    (hs : (s : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / (10 : ℕ))) :
    ¬ ClosureContainsSU (homRep ℂ (𝟙_ (VerlindeCat s)) (spinHalf s) 4) := by
  intro h
  have hr : 2 ≤ 10 := by norm_num
  have hs' : IsPrimitiveRoot ((s : ℂ) ^ 4) 10 := hs ▸ Complex.isPrimitiveRoot_exp 10 (by norm_num)
  exact FundamentalQuotient.not_closureContainsSU_homRep_unit_four s hs
    (Functor.Monoidal.εIso (toFundamentalQuotient hr hs')).symm
    (ClosureContainsSU.of_equiv
      (homRepEquivOfFunctor (toFundamentalQuotient hr hs') (𝟙_ (VerlindeCat s)) (spinHalf s) 4) h)

end QuantumSl2
