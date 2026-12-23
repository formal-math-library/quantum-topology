/-
A faithful homomorphism of the group of the sphere with four punctures with the opposite sign.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Planar.GeneratorCentraliser
import Canon.Lemmas.FurtherNotions.TorusShears
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.FuchsianComponent

/-!
# The sphere with four punctures and the opposite sign

The group of the sphere with four punctures is free on three loops `a`, `b`, `c` round punctures,
and `a * b * c` is a loop round the fourth.  When the four loops go to parabolic elements of a
discrete real image and `a`, `b`, `c` are lifted to matrices of trace `2`, the product of the lifts
has trace `2` as well.  Here are real matrices `A`, `B`, `C` of trace `2` with product of trace `-2`
whose classes are free generators.

The group is the free product of two free groups of rank two with a common generator, the element
`a * b`.  The first pair of generators goes to integral matrices, and so does the second one after
conjugation by a diagonal matrix in a basis of eigenvectors of the common hyperbolic matrix.  Far
along this family of homomorphisms a product of factors in the two subgroups by turns grows, so
it is not in the kernel.  The entries are entire functions of the parameter, hence for all but
countably many parameters the homomorphism is injective.

## Main results

* `FurtherNotions.FuchsianComponent.exists_isByTurns`: every element is a product by turns.
* `FurtherNotions.FuchsianComponent.exists_injective_trace_neg`: the matrices.
-/

open Matrix Topology
open FareySet.Modular (mk)
open FurtherNotions.TorusGroup (injective_lift_pair shearPair injective_lift_shearPair injective_class)
open scoped MatrixGroups

namespace FurtherNotions.FuchsianComponent

/-- A homomorphism of free groups is injective when a homomorphism undoes it on the generators. -/
theorem injective_of_leftInverse {X Y : Type*} {f : FreeGroup X →* FreeGroup Y}
    {g : FreeGroup Y →* FreeGroup X} (h : ∀ i, g (f (FreeGroup.of i)) = FreeGroup.of i) :
    Function.Injective f :=
  Function.LeftInverse.injective (g := g) fun w =>
    DFunLike.congr_fun (FreeGroup.ext_hom (g.comp f) (MonoidHom.id _) h) w

/-- The homomorphism that sends the generators to the hyperbolic matrix with rows `(5, 2)`, `(2, 1)`
and to the translation by `n`. -/
def pairHom (n : ℤ) : FreeGroup (Fin 2) →* SL(2, ℤ) :=
  FreeGroup.lift ![mk 5 2 2 1 (by norm_num), mk 1 n 0 1 (by ring)]

/-- With the translation by `2` the generators are free. -/
theorem injective_pairHom_two : Function.Injective (pairHom 2) := by
  have h : pairHom 2 = (FreeGroup.lift shearPair).comp
      (FreeGroup.lift ![FreeGroup.of 0 * FreeGroup.of 1, FreeGroup.of 0]) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    fin_cases i <;> simp [pairHom] <;> decide
  rw [h]
  refine injective_lift_shearPair.comp (injective_of_leftInverse
    (g := FreeGroup.lift ![FreeGroup.of 1, (FreeGroup.of 1)⁻¹ * FreeGroup.of 0]) fun i => ?_)
  fin_cases i <;> simp

/-- With the translation by `-4` the generators are free. -/
theorem injective_pairHom_neg_four : Function.Injective (pairHom (-4)) := by
  refine injective_lift_pair
    (X := ![{v | 0 < v.2 ∧ 2 * v.2 ≤ v.1 ∧ v.1 < 3 * v.2 ∨
        v.2 < 0 ∧ v.1 ≤ 2 * v.2 ∧ 3 * v.2 < v.1},
      {v | v.2 = 0 ∨ 0 < v.2 ∧ v.1 + v.2 < 0 ∨ v.2 < 0 ∧ 0 < v.1 + v.2}])
    (Y := ![{v | 0 < v.2 ∧ v.1 < 0 ∧ 0 ≤ v.1 + v.2 ∨ v.2 < 0 ∧ 0 < v.1 ∧ v.1 + v.2 ≤ 0},
      {v | 0 < v.2 ∧ 3 * v.2 ≤ v.1 ∨ v.2 < 0 ∧ v.1 ≤ 3 * v.2}]) ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact ⟨(2, 1), by simp, by simp⟩
    · exact ⟨(1, 0), by simp, by simp⟩
  · refine Set.disjoint_left.2 fun v hv hv' => ?_
    simp at hv hv'
    omega
  · refine Set.disjoint_left.2 fun v hv hv' => ?_
    simp at hv hv'
    omega
  · intro i j
    refine Set.disjoint_left.2 fun v hv hv' => ?_
    fin_cases i <;> fin_cases j <;> simp at hv hv' <;> omega
  · rintro i ⟨m, n⟩ hv0 hv
    have h0 : ¬ (m = 0 ∧ n = 0) := fun h => hv0 (Prod.ext h.1 h.2)
    fin_cases i <;> simp [FareySet.Modular.act] at hv ⊢ <;> omega

/-- The number `√2`. -/
noncomputable abbrev rootTwo : ℂ := (√2 : ℝ)

/-- Its square. -/
theorem rootTwo_sq : rootTwo ^ 2 = 2 := by
  rw [rootTwo, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- It is irrational. -/
theorem eq_zero_of_add_mul_rootTwo {a b : ℤ} (h : (a : ℂ) + b * rootTwo = 0) : a = 0 ∧ b = 0 := by
  have h1 : (a : ℝ) + b * √2 = 0 := Complex.ofReal_injective (by push_cast; exact h)
  have hb : b = 0 := by
    by_contra hb
    refine irrational_sqrt_two ⟨-a / b, ?_⟩
    have : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    field_simp
    linear_combination -h1
  rw [hb, Int.cast_zero, zero_mul, add_zero] at h1
  exact ⟨by exact_mod_cast h1, hb⟩

/-- The matrix of two eigenvectors of the hyperbolic matrix. -/
noncomputable def eigenMatrix : SL(2, ℂ) :=
  ⟨!![(1 + rootTwo) / (2 * rootTwo), 1 - rootTwo; 1 / (2 * rootTwo), 1], by
    have h0 : rootTwo ≠ 0 := fun h => by simpa [h] using rootTwo_sq
    rw [det_fin_two_of]
    field_simp
    ring⟩

/-- An integral matrix in the basis of these eigenvectors. -/
noncomputable def eigenHom : SL(2, ℤ) →* SL(2, ℂ) :=
  (MulAut.conj eigenMatrix⁻¹).toMonoidHom.comp (SpecialLinearGroup.map (Int.castRingHom ℂ))

/-- The matrix in the basis of the eigenvectors, written out. -/
theorem coe_eigenHom (g : SL(2, ℤ)) : (eigenHom g).1 =
    !![1, rootTwo - 1; -(1 / (2 * rootTwo)), (1 + rootTwo) / (2 * rootTwo)] *
      !![((g 0 0 : ℤ) : ℂ), ((g 0 1 : ℤ) : ℂ); ((g 1 0 : ℤ) : ℂ), ((g 1 1 : ℤ) : ℂ)] *
      !![(1 + rootTwo) / (2 * rootTwo), 1 - rootTwo; 1 / (2 * rootTwo), 1] := by
  show (eigenMatrix⁻¹ * SpecialLinearGroup.map (Int.castRingHom ℂ) g * eigenMatrix⁻¹⁻¹ :
    SL(2, ℂ)).1 = _
  rw [inv_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
  congr 2
  · simp [eigenMatrix]
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl

/-- The entries off the diagonal. -/
theorem eigenHom_apply (g : SL(2, ℤ)) :
    eigenHom g 1 0 = (((3 * g 1 0 + g 1 1 - g 0 0 - g 0 1 : ℤ) : ℂ) +
        ((2 * g 1 0 + g 1 1 - g 0 0 : ℤ) : ℂ) * rootTwo) / 8 ∧
      eigenHom g 0 1 = ((g 0 0 + g 0 1 - 3 * g 1 0 - g 1 1 : ℤ) : ℂ) +
        ((2 * g 1 0 + g 1 1 - g 0 0 : ℤ) : ℂ) * rootTwo := by
  have h0 : rootTwo ≠ 0 := fun h => by simpa [h] using rootTwo_sq
  have h2 := rootTwo_sq
  rw [coe_eigenHom]
  constructor
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    linear_combination (8 * (g 1 0 : ℂ) - 4 * (3 * (g 1 0 : ℂ) + g 1 1 - g 0 0 - g 0 1 +
      rootTwo * (2 * g 1 0 + g 1 1 - g 0 0))) * h2
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -(g 1 0 : ℂ) * h2

/-- The hyperbolic matrix is diagonal in this basis. -/
theorem eigenHom_hyperbolic : eigenHom (mk 5 2 2 1 (by norm_num)) 1 0 = 0 ∧
    eigenHom (mk 5 2 2 1 (by norm_num)) 0 1 = 0 := by
  rw [(eigenHom_apply _).1, (eigenHom_apply _).2]
  norm_num

/-- An integral matrix that is triangular in this basis commutes with the hyperbolic matrix. -/
theorem commute_of_eigenHom {g : SL(2, ℤ)} (h : eigenHom g 1 0 = 0 ∨ eigenHom g 0 1 = 0) :
    Commute g (mk 5 2 2 1 (by norm_num)) := by
  have key : g 0 0 = 2 * g 1 0 + g 1 1 ∧ g 0 1 = g 1 0 := by
    rcases h with h | h
    · rw [(eigenHom_apply g).1, div_eq_zero_iff, or_iff_left (by norm_num)] at h
      have := eq_zero_of_add_mul_rootTwo h
      omega
    · rw [(eigenHom_apply g).2] at h
      have := eq_zero_of_add_mul_rootTwo h
      omega
  refine Subtype.ext ?_
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, key.1, key.2, mk] <;>
    ring

/-- A word that becomes triangular in this basis is a power of the first generator. -/
theorem mem_zpowers_of_eigenHom {n : ℤ} (hn : Function.Injective (pairHom n))
    {w : FreeGroup (Fin 2)}
    (h : eigenHom (pairHom n w) 1 0 = 0 ∨ eigenHom (pairHom n w) 0 1 = 0) :
    w ∈ Subgroup.zpowers (FreeGroup.of 0) := by
  obtain ⟨j, hj⟩ := FloerTheory.AbsoluteGrading.exists_eq_zpow_of_commute_of
    (x := (0 : Fin 2)) (w := w) (hn (by
      have := (commute_of_eigenHom h).eq
      rw [map_mul, map_mul]
      simpa [pairHom] using this))
  exact ⟨j, hj.symm⟩

/-- The subgroup of the first two of three generators. -/
def firstPair : FreeGroup (Fin 2) →* FreeGroup (Fin 3) :=
  FreeGroup.lift ![FreeGroup.of 0, FreeGroup.of 1]

/-- The subgroup of the first and the third generator. -/
def secondPair : FreeGroup (Fin 2) →* FreeGroup (Fin 3) :=
  FreeGroup.lift ![FreeGroup.of 0, FreeGroup.of 2]

/-- The diagonal matrix with the entries `exp u` and `exp (-u)`. -/
noncomputable def stretch (u : ℂ) : SL(2, ℂ) :=
  ⟨!![Complex.exp u, 0; 0, Complex.exp (-u)], by
    rw [det_fin_two_of, ← Complex.exp_add]
    simp⟩

/-- Conjugation by the diagonal matrix. -/
theorem coe_stretch_conj (u : ℂ) (M : SL(2, ℂ)) : (stretch u * M * (stretch u)⁻¹).1 =
    !![M 0 0, Complex.exp (2 * u) * M 0 1; Complex.exp (-(2 * u)) * M 1 0, M 1 1] := by
  have h1 : Complex.exp u * Complex.exp (-u) = 1 := by rw [← Complex.exp_add]; simp
  have h2 : Complex.exp (2 * u) = Complex.exp u * Complex.exp u := by
    rw [← Complex.exp_add, two_mul]
  have h3 : Complex.exp (-(2 * u)) = Complex.exp (-u) * Complex.exp (-u) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two, h2, h3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stretch, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  · linear_combination M 0 0 * h1
  · ring
  · ring
  · linear_combination M 1 1 * h1

/-- The homomorphism that sends the first two generators to integral matrices, and the third one to
an integral matrix conjugated by the diagonal matrix, in the basis of the eigenvectors. -/
noncomputable def family (u : ℂ) : FreeGroup (Fin 3) →* SL(2, ℂ) :=
  FreeGroup.lift ![eigenHom (mk 5 2 2 1 (by norm_num)), eigenHom (mk 1 2 0 1 (by norm_num)),
    stretch u * eigenHom (mk 1 (-4) 0 1 (by norm_num)) * (stretch u)⁻¹]

/-- The family on the first two generators. -/
theorem family_firstPair (u : ℂ) (w : FreeGroup (Fin 2)) :
    family u (firstPair w) = eigenHom (pairHom 2 w) := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom ((family u).comp firstPair)
    (eigenHom.comp (pairHom 2)) fun i => ?_) w
  fin_cases i <;> simp [family, firstPair, pairHom]

/-- The family on the first and the third generator. -/
theorem family_secondPair (u : ℂ) (w : FreeGroup (Fin 2)) :
    family u (secondPair w) = stretch u * eigenHom (pairHom (-4) w) * (stretch u)⁻¹ := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom ((family u).comp secondPair)
    ((MulAut.conj (stretch u)).toMonoidHom.comp (eigenHom.comp (pairHom (-4)))) fun i => ?_) w
  fin_cases i
  · simp [family, secondPair, pairHom]
    refine Subtype.ext ?_
    rw [coe_stretch_conj, eigenHom_hyperbolic.1, eigenHom_hyperbolic.2, mul_zero, mul_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eigenHom_hyperbolic]
  · simp [family, secondPair, pairHom]

/-- The products of factors in the two subgroups by turns, the last one in the second subgroup, of
which only the first one may be a power of the common generator. -/
inductive IsByTurns : FreeGroup (Fin 3) → Prop
  | single (k h : FreeGroup (Fin 2)) (hh : h ∉ Subgroup.zpowers (FreeGroup.of 0)) :
      IsByTurns (firstPair k * secondPair h)
  | append {x : FreeGroup (Fin 3)} (hx : IsByTurns x) (k h : FreeGroup (Fin 2))
      (hk : k ∉ Subgroup.zpowers (FreeGroup.of 0)) (hh : h ∉ Subgroup.zpowers (FreeGroup.of 0)) :
      IsByTurns (x * firstPair k * secondPair h)

/-- The two subgroups meet in the powers of the common generator. -/
theorem secondPair_eq_firstPair {w : FreeGroup (Fin 2)}
    (h : w ∈ Subgroup.zpowers (FreeGroup.of 0)) : secondPair w = firstPair w := by
  obtain ⟨j, rfl⟩ := h
  simp [firstPair, secondPair]

/-- Every element is a product by turns, up to a last factor in the first subgroup. -/
theorem exists_isByTurns (g : FreeGroup (Fin 3)) :
    (∃ k, g = firstPair k) ∨ ∃ x k, IsByTurns x ∧ g = x * firstPair k := by
  have hfirst : ∀ {y : FreeGroup (Fin 3)}, ((∃ k, y = firstPair k) ∨
      ∃ x k, IsByTurns x ∧ y = x * firstPair k) → ∀ l, (∃ k, y * firstPair l = firstPair k) ∨
      ∃ x k, IsByTurns x ∧ y * firstPair l = x * firstPair k := by
    rintro y (⟨k, rfl⟩ | ⟨x, k, hx, rfl⟩) l
    · exact Or.inl ⟨k * l, (map_mul _ _ _).symm⟩
    · exact Or.inr ⟨x, k * l, hx, by rw [map_mul, mul_assoc]⟩
  have hsecond : ∀ {y : FreeGroup (Fin 3)}, ((∃ k, y = firstPair k) ∨
      ∃ x k, IsByTurns x ∧ y = x * firstPair k) → ∀ h, (∃ k, y * secondPair h = firstPair k) ∨
      ∃ x k, IsByTurns x ∧ y * secondPair h = x * firstPair k := by
    intro y hy h
    by_cases hh : h ∈ Subgroup.zpowers (FreeGroup.of 0)
    · rw [secondPair_eq_firstPair hh]
      exact hfirst hy h
    obtain ⟨k, rfl⟩ | ⟨x, k, hx, rfl⟩ := hy
    · exact Or.inr ⟨_, 1, .single k h hh, by simp⟩
    by_cases hk : k ∈ Subgroup.zpowers (FreeGroup.of 0)
    · rw [← secondPair_eq_firstPair hk, mul_assoc, ← map_mul]
      cases hx with
      | single k₀ h₀ _ =>
        rw [mul_assoc, ← map_mul]
        by_cases h1 : h₀ * (k * h) ∈ Subgroup.zpowers (FreeGroup.of 0)
        · exact Or.inl ⟨k₀ * (h₀ * (k * h)), by rw [secondPair_eq_firstPair h1, ← map_mul]⟩
        · exact Or.inr ⟨_, 1, .single k₀ _ h1, by simp⟩
      | append hx k₀ h₀ hk₀ _ =>
        rw [mul_assoc, ← map_mul]
        by_cases h1 : h₀ * (k * h) ∈ Subgroup.zpowers (FreeGroup.of 0)
        · exact Or.inr ⟨_, k₀ * (h₀ * (k * h)), hx, by
            rw [secondPair_eq_firstPair h1, mul_assoc, ← map_mul]⟩
        · exact Or.inr ⟨_, 1, .append hx k₀ _ hk₀ h1, by simp⟩
    · exact Or.inr ⟨_, 1, .append hx k h hk hh, by simp⟩
  have hg : g ∈ Subgroup.closure (Set.range FreeGroup.of) := by
    rw [FreeGroup.closure_range_of]
    trivial
  induction hg using Subgroup.closure_induction_right with
  | one => exact Or.inl ⟨1, (map_one _).symm⟩
  | mul_right y _ x hx ih =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · simpa [firstPair] using hfirst ih (FreeGroup.of 0)
    · simpa [firstPair] using hfirst ih (FreeGroup.of 1)
    · simpa [secondPair] using hsecond ih (FreeGroup.of 1)
  | mul_inv_cancel y _ x hx ih =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · simpa [firstPair] using hfirst ih (FreeGroup.of 0)⁻¹
    · simpa [firstPair] using hfirst ih (FreeGroup.of 1)⁻¹
    · simpa [secondPair] using hsecond ih (FreeGroup.of 1)⁻¹

/-- Far along the family a factor in the second subgroup takes its second eigenvector to the
first. -/
theorem tendsto_secondPair (h : FreeGroup (Fin 2)) :
    Filter.Tendsto (fun u : ℝ => Complex.exp (-(2 * u)) • (family u (secondPair h)).1) Filter.atTop
      (𝓝 !![0, eigenHom (pairHom (-4) h) 0 1; 0, 0]) := by
  set M := eigenHom (pairHom (-4) h)
  have h0 : Filter.Tendsto (fun u : ℝ => Complex.exp (-(2 * u))) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun u : ℝ => Real.exp (-(2 * u))) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop two_pos)
    refine ((Complex.continuous_ofReal.tendsto 0).comp h1).congr fun u => ?_
    simp
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [family_secondPair, coe_stretch_conj, Matrix.smul_apply]
  fin_cases i <;> fin_cases j
  · simpa using h0.mul_const (M 0 0)
  · refine tendsto_const_nhds.congr fun u => ?_
    simp [M, ← mul_assoc, ← Complex.exp_add]
  · simpa using h0.mul (h0.mul_const (M 1 0))
  · simpa using h0.mul_const (M 1 1)

/-- Far along the family a product by turns grows like a power of `exp (2 * u)`. -/
theorem IsByTurns.exists_tendsto {x : FreeGroup (Fin 3)} (hx : IsByTurns x) :
    ∃ (n : ℕ) (v : Fin 2 → ℂ), v ≠ 0 ∧
      Filter.Tendsto (fun u : ℝ => Complex.exp (-(2 * u)) ^ (n + 1) • (family u x).1) Filter.atTop
        (𝓝 !![0, v 0; 0, v 1]) := by
  induction hx with
  | single k h hh =>
    have hc : eigenHom (pairHom (-4) h) 0 1 ≠ 0 := fun h0 =>
      hh (mem_zpowers_of_eigenHom injective_pairHom_neg_four (Or.inr h0))
    set K := eigenHom (pairHom 2 k) with hK
    refine ⟨0, fun i => K i 0 * eigenHom (pairHom (-4) h) 0 1, fun h0 => ?_, ?_⟩
    · have h1 : K 0 0 = 0 := by simpa [hc] using congrFun h0 0
      have h2 : K 1 0 = 0 := by simpa [hc] using congrFun h0 1
      have h3 := K.2
      rw [det_fin_two, h1, h2] at h3
      simp at h3
    · convert (tendsto_const_nhds (x := K.1)).mul (tendsto_secondPair h) using 2
      · rename_i u
        rw [map_mul, family_firstPair, Matrix.SpecialLinearGroup.coe_mul, zero_add, pow_one,
          Matrix.mul_smul]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  | append hx k h hk hh ih =>
    obtain ⟨n, v, hv, ih⟩ := ih
    have hc : eigenHom (pairHom (-4) h) 0 1 ≠ 0 := fun h0 =>
      hh (mem_zpowers_of_eigenHom injective_pairHom_neg_four (Or.inr h0))
    have hd : eigenHom (pairHom 2 k) 1 0 ≠ 0 := fun h0 =>
      hk (mem_zpowers_of_eigenHom injective_pairHom_two (Or.inl h0))
    refine ⟨n + 1, (eigenHom (pairHom 2 k) 1 0 * eigenHom (pairHom (-4) h) 0 1) • v,
      smul_ne_zero (mul_ne_zero hd hc) hv, ?_⟩
    convert (ih.mul (tendsto_const_nhds (x := (eigenHom (pairHom 2 k)).1))).mul
      (tendsto_secondPair h) using 2
    · rename_i u
      rw [map_mul, map_mul, family_firstPair, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
        smul_smul, ← pow_succ']
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring

/-- The class of a matrix of determinant `1` is trivial when the matrix is scalar. -/
theorem mk_eq_one_iff (M : SL(2, ℂ)) :
    QuotientGroup.mk' (Subgroup.center SL(2, ℂ)) M = 1 ↔ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, -, hr⟩
    have h (i j : Fin 2) : M i j = Matrix.scalar (Fin 2) r i j := congrFun₂ hr.symm i j
    simp [h]
  · rintro ⟨h1, h2, h3⟩
    have h4 := M.2
    rw [det_fin_two, h1, h2] at h4
    refine ⟨M 0 0, ?_, ?_⟩
    · simp [sq]
      linear_combination h4 + M 0 0 * h3
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]

/-- Every element other than `1` survives somewhere along the family. -/
theorem exists_family_ne_one {g : FreeGroup (Fin 3)} (hg : g ≠ 1) :
    ∃ u : ℂ, QuotientGroup.mk' (Subgroup.center SL(2, ℂ)) (family u g) ≠ 1 := by
  by_contra! hall
  obtain ⟨k, rfl⟩ | ⟨x, k, hx, rfl⟩ := exists_isByTurns g
  · have h := hall 0
    rw [family_firstPair, eigenHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, map_mul, map_mul, map_inv _ eigenMatrix⁻¹, conj_eq_one_iff] at h
    exact hg (by rw [(injective_iff_map_eq_one _).1 (injective_class injective_pairHom_two) k h,
      map_one])
  · obtain ⟨n, v, hv, hlim⟩ := hx.exists_tendsto
    set K := eigenHom (pairHom 2 k)
    have hK := hlim.mul (tendsto_const_nhds (x := K.1))
    have hval (u : ℝ) : Complex.exp (-(2 * u)) ^ (n + 1) • (family u x).1 * K.1 =
        Complex.exp (-(2 * u)) ^ (n + 1) • (family u (x * firstPair k)).1 := by
      rw [map_mul, family_firstPair, Matrix.SpecialLinearGroup.coe_mul, Matrix.smul_mul]
    simp only [hval] at hK
    have hcoord (i j : Fin 2) := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hK i) j
    have hone (u : ℝ) := (mk_eq_one_iff _).1 (hall u)
    have h01 := tendsto_nhds_unique (hcoord 0 1) (tendsto_const_nhds.congr fun u => by
      rw [Matrix.smul_apply, (hone u).1, smul_zero])
    have h10 := tendsto_nhds_unique (hcoord 1 0) (tendsto_const_nhds.congr fun u => by
      rw [Matrix.smul_apply, (hone u).2.1, smul_zero])
    have h00 := tendsto_nhds_unique (hcoord 0 0) ((hcoord 1 1).congr fun u => by
      rw [Matrix.smul_apply, Matrix.smul_apply, (hone u).2.2])
    simp [Matrix.vecMul, dotProduct] at h01 h10 h00
    have hdet := K.2
    rw [det_fin_two] at hdet
    refine hv (funext fun i => ?_)
    rcases h01 with h01 | h01 <;> rcases h10 with h10 | h10
    · fin_cases i <;> simp [h01, h10]
    · have h1 : K 1 1 ≠ 0 := fun h1 => by simp [h1, h10] at hdet
      have h2 : v 1 = 0 := by simpa [h01, h1] using h00
      fin_cases i <;> simp [h01, h2]
    · have h1 : K 1 0 ≠ 0 := fun h1 => by simp [h1, h01] at hdet
      have h2 : v 0 = 0 := by simpa [h10, h1] using h00
      fin_cases i <;> simp [h10, h2]
    · simp [h01, h10] at hdet

/-- The entries of the family are entire functions. -/
theorem analyticAt_family (g : FreeGroup (Fin 3)) (i j : Fin 2) (z : ℂ) :
    AnalyticAt ℂ (fun u => family u g i j) z := by
  induction g using FreeGroup.induction_on generalizing i j with
  | C1 => simpa using analyticAt_const
  | of x =>
    fin_cases x
    · simpa [family] using analyticAt_const
    · simpa [family] using analyticAt_const
    · have h : secondPair (FreeGroup.of 1) = FreeGroup.of 2 := by simp [secondPair]
      simp only [Fin.reduceFinMk, ← h, family_secondPair, coe_stretch_conj]
      generalize eigenHom (pairHom (-4) (FreeGroup.of 1)) = M
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  | inv_of x ih =>
    simp only [map_inv, Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact ih 1 1
    · exact (ih 0 1).neg
    · exact (ih 1 0).neg
    · exact ih 0 0
  | mul x y ihx ihy =>
    simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((ihx i 0).mul (ihy 0 j)).add ((ihx i 1).mul (ihy 1 j))

/-- Every element other than `1` survives except at countably many places of the family. -/
theorem countable_family_eq_one {g : FreeGroup (Fin 3)} (hg : g ≠ 1) :
    {u : ℂ | QuotientGroup.mk' (Subgroup.center SL(2, ℂ)) (family u g) = 1}.Countable := by
  obtain ⟨u₀, hu⟩ := exists_family_ne_one hg
  have ha (i j : Fin 2) : AnalyticOnNhd ℂ (fun u => family u g i j) Set.univ := fun z _ =>
    analyticAt_family g i j z
  rw [Ne, mk_eq_one_iff] at hu
  by_cases h1 : family u₀ g 0 1 = 0
  · by_cases h2 : family u₀ g 1 0 = 0
    · refine (((ha 0 0).sub (ha 1 1)).countable_preimage_zero (t := u₀) fun h3 =>
        hu ⟨h1, h2, sub_eq_zero.1 h3⟩).mono fun u hu => ?_
      exact sub_eq_zero.2 ((mk_eq_one_iff _).1 hu).2.2
    · exact ((ha 1 0).countable_preimage_zero h2).mono fun u hu => ((mk_eq_one_iff _).1 hu).2.1
  · exact ((ha 0 1).countable_preimage_zero h1).mono fun u hu => ((mk_eq_one_iff _).1 hu).1

/-- At some real place of the family every element other than `1` survives. -/
theorem exists_injective_family : ∃ u : ℝ, Function.Injective
    ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (family u)) := by
  have h : (⋃ g : {g : FreeGroup (Fin 3) // g ≠ 1},
      {u : ℝ | QuotientGroup.mk' (Subgroup.center SL(2, ℂ)) (family u g.1) = 1}).Countable :=
    Set.countable_iUnion fun g =>
      (countable_family_eq_one g.2).preimage_of_injOn Complex.ofReal_injective.injOn
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u ∉ ⋃ g : {g : FreeGroup (Fin 3) // g ≠ 1},
      {u : ℝ | QuotientGroup.mk' (Subgroup.center SL(2, ℂ)) (family u g.1) = 1} := by
    by_contra! hall
    exact Cardinal.not_countable_real (h.mono fun u _ => hall u)
  refine ⟨u, (injective_iff_map_eq_one _).2 fun g hg => ?_⟩
  by_contra hg1
  exact hu (Set.mem_iUnion.2 ⟨⟨g, hg1⟩, hg⟩)

/-- A matrix with real entries comes from `SL(2, ℝ)`. -/
theorem mem_range_map_of_im {M : SL(2, ℂ)} (h : ∀ i j, (M i j).im = 0) :
    M ∈ (SpecialLinearGroup.map (n := Fin 2) (algebraMap ℝ ℂ)).range := by
  have h' (i j) : ((M i j).re : ℂ) = M i j := Complex.ext rfl (by simp [h])
  refine ⟨⟨!![(M 0 0).re, (M 0 1).re; (M 1 0).re, (M 1 1).re], Complex.ofReal_injective ?_⟩, ?_⟩
  · have hM := M.2
    rw [det_fin_two] at hM
    rw [det_fin_two_of]
    push_cast
    simpa only [h'] using hM
  · ext i j
    fin_cases i <;> fin_cases j <;> exact h' _ _

/-- At the real places the family is real. -/
theorem family_mem_range (u : ℝ) (w : FreeGroup (Fin 3)) :
    family u w ∈ (SpecialLinearGroup.map (n := Fin 2) (algebraMap ℝ ℂ)).range := by
  set R := (SpecialLinearGroup.map (n := Fin 2) (algebraMap ℝ ℂ)).range
  have he (g : SL(2, ℤ)) : eigenHom g ∈ R := by
    have h1 : eigenMatrix ∈ R := mem_range_map_of_im fun i j => by
      fin_cases i <;> fin_cases j <;> simp [eigenMatrix]
      rw [show (1 + rootTwo) / (2 * rootTwo) = (((1 + √2) / (2 * √2) : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_im _
    have h2 : SpecialLinearGroup.map (Int.castRingHom ℂ) g ∈ R := mem_range_map_of_im fun i j => by
      simp
    exact mul_mem (mul_mem (inv_mem h1) h2) (inv_mem (inv_mem h1))
  have hs : stretch u ∈ R := mem_range_map_of_im fun i j => by
    fin_cases i <;> fin_cases j <;> simp [stretch]
    exact Complex.ofReal_neg u ▸ Complex.exp_ofReal_im _
  induction w using FreeGroup.induction_on with
  | C1 => exact map_one (family u) ▸ one_mem R
  | of x =>
    rw [family, FreeGroup.lift_apply_of]
    fin_cases x
    exacts [he _, he _, mul_mem (mul_mem hs (he _)) (inv_mem hs)]
  | inv_of x ih => exact map_inv (family u) _ ▸ inv_mem ih
  | mul x y hx hy => exact map_mul (family u) x y ▸ mul_mem hx hy

/-- Conjugate matrices have the same trace. -/
theorem trace_conj (g M : SL(2, ℂ)) : (g * M * g⁻¹).1.trace = M.1.trace := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← Matrix.SpecialLinearGroup.coe_mul,
    inv_mul_cancel_left]

/-- The trace of an integral matrix does not depend on the basis. -/
theorem trace_eigenHom (g : SL(2, ℤ)) : (eigenHom g).1.trace = ((g.1.trace : ℤ) : ℂ) := by
  rw [eigenHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, trace_conj,
    trace_fin_two, trace_fin_two]
  simp

/-- **A faithful homomorphism with the opposite sign.**  There are real matrices of trace `2` whose
classes are free generators and whose product has trace `-2`. -/
theorem exists_injective_trace_neg : ∃ A B C : SL(2, ℝ), A.1.trace = 2 ∧ B.1.trace = 2 ∧
    C.1.trace = 2 ∧ (A * B * C).1.trace = -2 ∧ Function.Injective
      (((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp
        (SpecialLinearGroup.map (algebraMap ℝ ℂ))).comp (FreeGroup.lift ![A, B, C])) := by
  obtain ⟨u, hu⟩ := exists_injective_family
  have h1 (w : FreeGroup (Fin 2)) : (family u (firstPair w)).1.trace =
      (((pairHom 2 w).1.trace : ℤ) : ℂ) := by
    rw [family_firstPair, trace_eigenHom]
  have h2 (w : FreeGroup (Fin 2)) : (family u (secondPair w)).1.trace =
      (((pairHom (-4) w).1.trace : ℤ) : ℂ) := by
    rw [family_secondPair, trace_conj, trace_eigenHom]
  obtain ⟨A, hA⟩ := family_mem_range u (firstPair (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹))
  obtain ⟨B, hB⟩ := family_mem_range u (firstPair (FreeGroup.of 1))
  obtain ⟨C, hC⟩ := family_mem_range u (secondPair (FreeGroup.of 1))
  have htr (M : SL(2, ℝ)) :
      (M.1.trace : ℂ) = (SpecialLinearGroup.map (algebraMap ℝ ℂ) M).1.trace := by
    simp [trace_fin_two]
  refine ⟨A, B, C, Complex.ofReal_injective ?_, Complex.ofReal_injective ?_,
    Complex.ofReal_injective ?_, Complex.ofReal_injective ?_, ?_⟩
  · rw [htr, hA, h1, show (pairHom 2 (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹)).1.trace = 2 by decide]
    norm_num
  · rw [htr, hB, h1, show (pairHom 2 (FreeGroup.of 1)).1.trace = 2 by decide]
    norm_num
  · rw [htr, hC, h2, show (pairHom (-4) (FreeGroup.of 1)).1.trace = 2 by decide]
    norm_num
  · have h3 : firstPair (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) * firstPair (FreeGroup.of 1) *
        secondPair (FreeGroup.of 1) = secondPair (FreeGroup.of 0 * FreeGroup.of 1) := by
      simp [firstPair, secondPair]
    rw [htr, map_mul, map_mul, hA, hB, hC, ← map_mul, ← map_mul, h3, h2,
      show (pairHom (-4) (FreeGroup.of 0 * FreeGroup.of 1)).1.trace = -2 by decide]
    norm_num
  · have h3 : (SpecialLinearGroup.map (algebraMap ℝ ℂ)).comp (FreeGroup.lift ![A, B, C]) =
        (family u).comp (FreeGroup.lift ![FreeGroup.of 0 * (FreeGroup.of 1)⁻¹, FreeGroup.of 1,
          FreeGroup.of 2]) := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      fin_cases i <;> simp [hA, hB, hC, firstPair, secondPair]
    rw [MonoidHom.comp_assoc, h3, ← MonoidHom.comp_assoc, MonoidHom.coe_comp]
    refine hu.comp (injective_of_leftInverse (g := FreeGroup.lift ![FreeGroup.of 0 * FreeGroup.of 1,
      FreeGroup.of 1, FreeGroup.of 2]) fun i => ?_)
    fin_cases i <;> simp

end FurtherNotions.FuchsianComponent
