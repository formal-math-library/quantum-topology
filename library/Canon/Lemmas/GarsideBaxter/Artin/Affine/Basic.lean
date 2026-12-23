import Canon.Coxeter.ArtinTypes
import Canon.Lemmas.GarsideBaxter.Artin.FiniteType

/-!
# Coxeter matrices of irreducible affine type

The radical of the form is a line spanned by a vector `δ` with positive coordinates, fixed by the
group; the form is positive definite on every coordinate hyperplane, and the interior of the Tits
cone is the half-space `{f | 0 < f δ}`.

* `GarsideBaxter.nullVector`: the vector `δ`.
* `GarsideBaxter.cartanForm_self_eq_zero_iff`, `GarsideBaxter.ker_cartanForm_eq_span_nullVector`:
  the radical.
* `GarsideBaxter.finite_restrict_group`, `GarsideBaxter.not_finite_group`: the proper standard
  subgroups are finite and the group is infinite.
* `GarsideBaxter.finite_of_bounded_of_separated_mod`: bounded separated families modulo `δ`.
* `GarsideBaxter.mem_interior_titsCone_iff_pos`: the interior of the Tits cone.
-/

open Matrix Module

namespace GarsideBaxter

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

omit [Fintype B] [DecidableEq B] in
/-- The off-diagonal Cartan entries are non-positive. -/
theorem geometricCartanMatrix_nonpos (M : CoxeterMatrix B) {a b : B} (hab : a ≠ b) :
    M.geometricCartanMatrix a b ≤ 0 := by
  by_cases h0 : M a b = 0
  · simp [CoxeterMatrix.geometricCartanMatrix, h0]
  have h2 : (2 : ℝ) ≤ M a b := by
    have := M.off_diagonal a b hab
    exact_mod_cast show 2 ≤ M a b by omega
  have : 0 ≤ Real.cos (Real.pi / M a b) := by
    refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (le_trans (by linarith [Real.pi_pos]) (div_nonneg Real.pi_pos.le (by linarith))) ?_
    exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos h2
  simp [CoxeterMatrix.geometricCartanMatrix, h0]
  linarith

omit [Fintype B] [DecidableEq B] in
/-- The Cartan entry along an edge of the Coxeter graph is not zero. -/
theorem geometricCartanMatrix_ne_zero_of_adj {a b : B} (hab : M.graph.Adj a b) :
    M.geometricCartanMatrix a b ≠ 0 := fun h => by
  obtain ⟨hab, h2⟩ := (M.graph_adj a b).1 hab
  by_cases h0 : M a b = 0
  · simp [CoxeterMatrix.geometricCartanMatrix, h0] at h
  have h3 : (3 : ℝ) ≤ M a b := by
    have := M.off_diagonal a b hab
    exact_mod_cast show 3 ≤ M a b by omega
  have : 0 < Real.cos (Real.pi / M a b) := by
    refine Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le (by linarith [Real.pi_pos])
      (div_nonneg Real.pi_pos.le (by linarith)), ?_⟩
    exact div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  simp [CoxeterMatrix.geometricCartanMatrix, h0] at h
  linarith

/-- A kernel vector with no negative coordinate and a vanishing one is zero. -/
theorem eq_zero_of_nonneg_of_mulVec_eq_zero (hM : M.IsIrreducibleAffine) {y : B → ℝ} (hy : 0 ≤ y)
    (hAy : M.geometricCartanMatrix *ᵥ y = 0) {s : B} (hs : y s = 0) : y = 0 := by
  have step : ∀ a b, M.graph.Adj a b → y a = 0 → y b = 0 := fun a b hab ha => by
    have hsum : ∑ r, M.geometricCartanMatrix a r * y r = 0 := congrFun hAy a
    have hnp : ∀ r ∈ Finset.univ, M.geometricCartanMatrix a r * y r ≤ 0 := fun r _ => by
      by_cases hr : a = r
      · simp [← hr, ha]
      · exact mul_nonpos_of_nonpos_of_nonneg (geometricCartanMatrix_nonpos M hr) (hy r)
    exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonpos hnp).1 hsum b (Finset.mem_univ b)))
      |>.resolve_left (geometricCartanMatrix_ne_zero_of_adj hab)
  funext t
  obtain ⟨p⟩ := hM.1.preconnected s t
  induction p with
  | nil => exact hs
  | cons hab p ih => exact ih (step _ _ hab hs)

/-- A vector of square length zero lies in the kernel. -/
theorem mulVec_eq_zero_of_cartanForm_self_eq_zero (hM : M.IsIrreducibleAffine) {x : B → ℝ}
    (hx : cartanForm M x x = 0) : M.geometricCartanMatrix *ᵥ x = 0 := by
  funext t
  have := sq_mulVec_apply_le hM.2.1 x t
  rw [← cartanForm_eq_dotProduct, hx, mul_zero] at this
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))

/-- The absolute values of a kernel vector form a kernel vector. -/
theorem mulVec_abs_eq_zero (hM : M.IsIrreducibleAffine) {x : B → ℝ}
    (hx : M.geometricCartanMatrix *ᵥ x = 0) :
    M.geometricCartanMatrix *ᵥ (fun s => |x s|) = 0 := by
  refine mulVec_eq_zero_of_cartanForm_self_eq_zero hM (le_antisymm ?_ ?_)
  · calc cartanForm M (fun s => |x s|) (fun s => |x s|) ≤ cartanForm M x x := by
          simp only [cartanForm, toBilin'_apply]
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          by_cases hab : a = b
          · subst hab
            rw [M.geometricCartanMatrix_self]
            nlinarith [abs_mul_abs_self (x a)]
          · have h := geometricCartanMatrix_nonpos M hab
            nlinarith [le_abs_self (x a * x b), abs_mul (x a) (x b)]
      _ = 0 := by rw [cartanForm_eq_dotProduct, hx, dotProduct_zero]
  · simpa [cartanForm_eq_dotProduct] using hM.2.1.dotProduct_mulVec_nonneg fun s => |x s|

/-- There is a kernel vector with positive coordinates. -/
theorem exists_pos_mulVec_eq_zero (hM : M.IsIrreducibleAffine) :
    ∃ δ : B → ℝ, (∀ s, 0 < δ s) ∧ M.geometricCartanMatrix *ᵥ δ = 0 := by
  obtain ⟨x, hx0, hx⟩ : ∃ x, x ≠ 0 ∧ ¬0 < x ⬝ᵥ M.geometricCartanMatrix *ᵥ x := by
    by_contra h
    push Not at h
    exact hM.2.2 (PosDef.of_dotProduct_mulVec_pos hM.2.1.1 fun x hx => by simpa using h x hx)
  have hAx : M.geometricCartanMatrix *ᵥ x = 0 :=
    mulVec_eq_zero_of_cartanForm_self_eq_zero hM <| le_antisymm
      (by simpa [cartanForm_eq_dotProduct] using hx)
      (by simpa [cartanForm_eq_dotProduct] using hM.2.1.dotProduct_mulVec_nonneg x)
  refine ⟨_, fun s => lt_of_le_of_ne (abs_nonneg (x s)) fun h => hx0 ?_, mulVec_abs_eq_zero hM hAx⟩
  have h0 := eq_zero_of_nonneg_of_mulVec_eq_zero hM (fun r => abs_nonneg (x r))
    (mulVec_abs_eq_zero hM hAx) h.symm
  exact funext fun r => abs_eq_zero.1 (congrFun h0 r)

variable (M) in
/-- The vector `δ` of an irreducible affine matrix: a vector with positive coordinates in the
radical of the form (`0` for other matrices). -/
noncomputable def nullVector : B → ℝ :=
  open Classical in
  if hM : M.IsIrreducibleAffine then (exists_pos_mulVec_eq_zero hM).choose else 0

/-- The coordinates of `δ` are positive. -/
theorem nullVector_pos (hM : M.IsIrreducibleAffine) (s : B) : 0 < nullVector M s := by
  rw [nullVector, dif_pos hM]
  exact (exists_pos_mulVec_eq_zero hM).choose_spec.1 s

/-- The vector `δ` lies in the kernel. -/
@[simp] theorem mulVec_nullVector : M.geometricCartanMatrix *ᵥ nullVector M = 0 := by
  by_cases hM : M.IsIrreducibleAffine
  · rw [nullVector, dif_pos hM]
    exact (exists_pos_mulVec_eq_zero hM).choose_spec.2
  · simp [nullVector, hM]

/-- The vector `δ` is orthogonal to everything, on the right. -/
@[simp] theorem cartanForm_nullVector_right (x : B → ℝ) :
    cartanForm M x (nullVector M) = 0 := by
  simp [cartanForm_eq_dotProduct]

/-- The vector `δ` is orthogonal to everything, on the left. -/
@[simp] theorem cartanForm_nullVector_left (x : B → ℝ) :
    cartanForm M (nullVector M) x = 0 := by
  rw [cartanForm_comm, cartanForm_nullVector_right]

/-- The group fixes `δ`. -/
@[simp] theorem titsRepresentation_nullVector (w : M.Group) :
    M.titsRepresentation w (nullVector M) = nullVector M := by
  induction w using M.toCoxeterSystem.simple_induction_left with
  | one => simp
  | mul_simple_left g i ih =>
    simp [M.toCoxeterSystem_simple, titsRepresentation_simple, rootReflection_apply, ih]

/-- The group preserves the value of a form at `δ`. -/
@[simp] theorem dualTitsRepresentation_dotProduct_nullVector (w : M.Group) (f : B → ℝ) :
    M.dualTitsRepresentation w f ⬝ᵥ nullVector M = f ⬝ᵥ nullVector M := by
  rw [dualTitsRepresentation_dotProduct, titsRepresentation_nullVector]

/-- The form is positive semidefinite. -/
theorem cartanForm_self_nonneg (hM : M.IsIrreducibleAffine) (x : B → ℝ) :
    0 ≤ cartanForm M x x := by
  simpa [cartanForm_eq_dotProduct] using hM.2.1.dotProduct_mulVec_nonneg x

/-- The kernel is the line of `δ`. -/
theorem eq_smul_nullVector_of_mulVec_eq_zero (hM : M.IsIrreducibleAffine) {x : B → ℝ}
    (hx : M.geometricCartanMatrix *ᵥ x = 0) (s : B) :
    x = (x s / nullVector M s) • nullVector M := by
  set y := x - (x s / nullVector M s) • nullVector M with hy
  have hAy : M.geometricCartanMatrix *ᵥ y = 0 := by simp [hy, mulVec_sub, mulVec_smul, hx]
  have h := eq_zero_of_nonneg_of_mulVec_eq_zero hM (fun r => abs_nonneg (y r))
    (mulVec_abs_eq_zero hM hAy) (s := s) (by simp [hy, (nullVector_pos hM s).ne'])
  exact sub_eq_zero.1 (funext fun r => abs_eq_zero.1 (congrFun h r))

/-- A vector of square length zero is a multiple of `δ`. -/
theorem cartanForm_self_eq_zero_iff (hM : M.IsIrreducibleAffine) {x : B → ℝ} :
    cartanForm M x x = 0 ↔ ∃ c : ℝ, x = c • nullVector M := by
  obtain ⟨s⟩ := hM.1.nonempty
  refine ⟨fun h => ⟨_, eq_smul_nullVector_of_mulVec_eq_zero hM
    (mulVec_eq_zero_of_cartanForm_self_eq_zero hM h) s⟩, ?_⟩
  rintro ⟨c, rfl⟩
  simp

/-- The radical of the form of an irreducible affine matrix is the line of `δ`. -/
theorem ker_cartanForm_eq_span_nullVector (hM : M.IsIrreducibleAffine) :
    LinearMap.ker (cartanForm M) = Submodule.span ℝ {nullVector M} := by
  refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · obtain ⟨a, ha⟩ := (cartanForm_self_eq_zero_iff hM (x := x)).1
      (by rw [LinearMap.mem_ker.1 hx]; simp)
    exact Submodule.mem_span_singleton.2 ⟨a, ha.symm⟩
  · exact LinearMap.mem_ker.2 (LinearMap.ext fun y => by simp)

/-- The form is positive definite on every coordinate hyperplane. -/
theorem eq_zero_of_cartanForm_self_eq_zero (hM : M.IsIrreducibleAffine) {x : B → ℝ}
    (hx : cartanForm M x x = 0) {s : B} (hs : x s = 0) : x = 0 := by
  simpa [hs] using eq_smul_nullVector_of_mulVec_eq_zero hM
    (mulVec_eq_zero_of_cartanForm_self_eq_zero hM hx) s

/-- A vector supported in `T` has the same square length in the subsystem on `T`. -/
theorem dotProduct_mulVec_submatrix {T : Set B} [Fintype T] {x : B → ℝ}
    (hx : ∀ r ∉ T, x r = 0) :
    (fun r : T => x r) ⬝ᵥ
        (M.geometricCartanMatrix.submatrix ((↑) : T → B) ((↑) : T → B)) *ᵥ (fun r : T => x r) =
      cartanForm M x x := by
  have e : ∀ f : B → ℝ, (∀ r ∉ T, f r = 0) → ∑ r : T, f r = ∑ r, f r := fun f hf => by
    refine Finset.sum_of_injOn (↑) Subtype.val_injective.injOn (fun _ _ => Finset.mem_coe.2
      (Finset.mem_univ _)) (fun r _ hr => hf r fun h => hr ⟨⟨r, h⟩, by simp, rfl⟩) fun _ _ => rfl
  simp only [cartanForm_eq_dotProduct, dotProduct, mulVec, submatrix_apply]
  refine Eq.trans (Finset.sum_congr rfl fun r _ => congrArg (x r * ·)
    (e (fun q => M.geometricCartanMatrix r q * x q) fun q hq => by simp [hx q hq])) ?_
  exact e (fun r => x r * ∑ q, M.geometricCartanMatrix r q * x q) fun r hr => by simp [hx r hr]

/-- A proper principal submatrix is positive definite. -/
theorem posDef_submatrix (hM : M.IsIrreducibleAffine) {T : Set B} [Fintype T]
    (hT : T ≠ Set.univ) :
    (M.geometricCartanMatrix.submatrix ((↑) : T → B) ((↑) : T → B)).PosDef := by
  classical
  obtain ⟨t, ht⟩ := (Set.ne_univ_iff_exists_notMem _).1 hT
  refine PosDef.of_dotProduct_mulVec_pos
    ((isHermitian_geometricCartanMatrix M).submatrix _) fun x hx => ?_
  set y : B → ℝ := fun r => if h : r ∈ T then x ⟨r, h⟩ else 0 with hy
  have hxy : x = fun r : T => y r := funext fun r => by simp [hy]
  rw [star_trivial, hxy, dotProduct_mulVec_submatrix (x := y) fun r hr => dif_neg hr]
  refine (cartanForm_self_nonneg hM y).lt_of_ne fun h => hx ?_
  rw [hxy, eq_zero_of_cartanForm_self_eq_zero hM h.symm (dif_neg ht)]
  rfl

/-- The proper standard subgroups are finite. -/
theorem finite_restrict_group (hM : M.IsIrreducibleAffine) {T : Set B} (hT : T ≠ Set.univ) :
    Finite (M.restrict T).Group := by
  classical
  let := Fintype.ofFinite T
  exact finite_group_of_posDef (M.restrict T) (posDef_submatrix hM hT)

/-- The proper standard parabolic subgroups are finite. -/
theorem finite_parabolicSubgroup (hM : M.IsIrreducibleAffine) {T : Set B} (hT : T ≠ Set.univ) :
    Finite (M.toCoxeterSystem.parabolicSubgroup T) := by
  classical
  let := Fintype.ofFinite T
  exact (M.finite_parabolicSubgroup_iff T).2 (finite_restrict_group hM hT)

/-- The group of an irreducible affine matrix is infinite. -/
theorem not_finite_group (hM : M.IsIrreducibleAffine) : ¬Finite M.Group := fun _ => by
  obtain ⟨s⟩ := hM.1.nonempty
  have h := M.eq_zero_of_forall_titsRepresentation_eq (v := nullVector M)
    fun w => titsRepresentation_nullVector w
  exact (nullVector_pos hM s).ne' (congrFun h s)

/-- A family that is bounded for the form and separated for it is finite. -/
theorem finite_of_bounded_of_separated_mod (hM : M.IsIrreducibleAffine) {α : Type*}
    (f : α → B → ℝ) {C ε : ℝ} (hε : 0 < ε) (hC : ∀ a, cartanForm M (f a) (f a) ≤ C)
    (hsep : ∀ a b, cartanForm M (f a - f b) (f a - f b) < ε → a = b) : Finite α := by
  classical
  obtain ⟨s⟩ := hM.1.nonempty
  set T : Set B := {s}ᶜ
  set g : α → B → ℝ := fun a => f a - (f a s / nullVector M s) • nullVector M with hg
  have hgs : ∀ a, ∀ r ∉ T, g a r = 0 := fun a r hr => by
    obtain rfl : r = s := by simpa [T] using hr
    simp [hg, (nullVector_pos hM r).ne']
  have hq : ∀ a b, cartanForm M (g a - g b) (g a - g b) =
      cartanForm M (f a - f b) (f a - f b) := fun a b => by
    simp [hg, map_sub, map_smul]
  refine finite_of_bounded_of_separated (posDef_submatrix hM (T := T) (by simp [T]))
    (fun a r => g a r) (C := C) hε (fun a => ?_) fun a b hab => hsep a b ?_
  · rw [dotProduct_mulVec_submatrix (hgs a)]
    simpa [hg, map_sub, map_smul] using hC a
  · have e : ((fun r : T => g a r) - fun r : T => g b r) = fun r : T => (g a - g b) r := rfl
    rwa [e, dotProduct_mulVec_submatrix fun r hr => by simp [hgs a r hr, hgs b r hr], hq] at hab

/-- A form vanishing at `δ` is the image of a vector under the Cartan matrix. -/
theorem exists_mulVec_eq (hM : M.IsIrreducibleAffine) {f : B → ℝ}
    (hf : f ⬝ᵥ nullVector M = 0) : ∃ x, M.geometricCartanMatrix *ᵥ x = f := by
  classical
  obtain ⟨s⟩ := hM.1.nonempty
  set T : Set B := {s}ᶜ
  set A := M.geometricCartanMatrix.submatrix ((↑) : T → B) ((↑) : T → B)
  set y : T → ℝ := A⁻¹ *ᵥ fun r => f r
  have hy : A *ᵥ y = fun r : T => f r := by
    rw [mulVec_mulVec, mul_nonsing_inv _
      (isUnit_iff_isUnit_det _ |>.1 (posDef_submatrix hM (T := T) (by simp [T])).isUnit),
      one_mulVec]
  set x : B → ℝ := fun r => if h : r ∈ T then y ⟨r, h⟩ else 0 with hx
  have hxT : ∀ r : B, r ∈ T → (M.geometricCartanMatrix *ᵥ x) r = f r := fun r hr => by
    have := congrFun hy ⟨r, hr⟩
    simp only [mulVec, dotProduct, A, submatrix_apply] at this ⊢
    rw [← this]
    exact (Finset.sum_of_injOn (↑) Subtype.val_injective.injOn
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      (fun q _ hq => by simp [hx, show q ∉ T from fun h => hq ⟨⟨q, h⟩, by simp, rfl⟩])
      fun q _ => by simp [hx]).symm
  refine ⟨x, funext fun r => ?_⟩
  by_cases hr : r ∈ T
  · exact hxT r hr
  obtain rfl : r = s := by simpa [T] using hr
  have h1 : (M.geometricCartanMatrix *ᵥ x) ⬝ᵥ nullVector M = f ⬝ᵥ nullVector M := by
    rw [hf, dotProduct_comm, dotProduct_mulVec_comm hM.2.1.1, mulVec_nullVector, dotProduct_zero]
  simp only [dotProduct] at h1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at h1
  rw [Finset.sum_congr rfl fun q hq => by rw [hxT q (by simpa [T] using Finset.ne_of_mem_erase hq)],
    add_left_inj] at h1
  exact mul_right_cancel₀ (nullVector_pos hM r).ne' h1

/-- Vectors with the same image have the same square length. -/
theorem cartanForm_self_eq_of_mulVec_eq {x y : B → ℝ}
    (h : M.geometricCartanMatrix *ᵥ x = M.geometricCartanMatrix *ᵥ y) :
    cartanForm M x x = cartanForm M y y := by
  rw [cartanForm_eq_dotProduct M y y, ← h, ← cartanForm_eq_dotProduct, cartanForm_comm M y x,
    cartanForm_eq_dotProduct, cartanForm_eq_dotProduct, h]

/-- Every form with a positive value at `δ` has a translate in the closed chamber. -/
theorem exists_dualTitsRepresentation_nonneg (hM : M.IsIrreducibleAffine) {f : B → ℝ}
    (hf : 0 < f ⬝ᵥ nullVector M) : ∃ w : M.Group, 0 ≤ M.dualTitsRepresentation w f := by
  set A := M.geometricCartanMatrix
  obtain ⟨s₀⟩ := hM.1.nonempty
  have hδ : 0 < ∑ s, nullVector M s :=
    Finset.sum_pos (fun s _ => nullVector_pos hM s) ⟨s₀, Finset.mem_univ _⟩
  set c := (∑ s, nullVector M s) / (f ⬝ᵥ nullVector M) with hc
  have hx : ∀ w : M.Group, ∃ x, A *ᵥ x = M.dualTitsRepresentation w (fun _ => 1) - c • f :=
    fun w => exists_mulVec_eq hM <| by
      rw [sub_dotProduct, smul_dotProduct, dualTitsRepresentation_dotProduct_nullVector, hc,
        smul_eq_mul, div_mul_cancel₀ _ hf.ne']
      simp [dotProduct]
  choose x hx using hx
  set D := fun w => cartanForm M (x w) (x w)
  have hfin : {w | D w ≤ D 1}.Finite := by
    refine Set.finite_coe_iff.1 (finite_of_bounded_of_separated_mod hM
      (fun w : {w | D w ≤ D 1} => x w.1) (ε := 1 / 2) (by norm_num) (fun w => w.2)
      fun w v h => Subtype.ext ?_)
    refine eq_of_cartanForm_sub_lt M hM.2.1 (fun _ => le_rfl) ?_ h
    rw [mulVec_sub, hx, hx]
    abel
  obtain ⟨w, hw, hmin⟩ := Set.exists_min_image _ D hfin ⟨1, le_refl (D 1)⟩
  have hmin' : ∀ v, D w ≤ D v := fun v => by
    by_cases hv : D v ≤ D 1
    · exact hmin v hv
    · exact le_trans hw (le_of_not_ge hv)
  refine ⟨w⁻¹, fun s => ?_⟩
  by_contra hs
  have hs' : M.dualTitsRepresentation w⁻¹ (c • f) s < 0 := by
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (div_pos hδ hf) (not_le.1 hs)
  set h := M.dualTitsRepresentation w⁻¹ (c • f)
  set u := M.titsRepresentation w⁻¹ (x w)
  have hu : A *ᵥ u = (fun _ => 1) - h := by
    rw [mulVec_titsRepresentation, hx, map_sub]
    simp [h, ← End.mul_apply, ← map_mul]
  have hstep : A *ᵥ x (w * M.simple s) = A *ᵥ M.titsRepresentation w (u - Pi.single s 1) := by
    rw [hx, mulVec_titsRepresentation, mulVec_sub, hu, mulVec_single_one, map_sub, map_sub]
    simp only [h, ← End.mul_apply, ← map_mul, mul_inv_cancel, map_one, End.one_apply]
    rw [map_mul, End.mul_apply, show M.dualTitsRepresentation (M.simple s) (fun _ => 1) =
      (fun _ => (1 : ℝ)) - A.col s from funext fun r => by
        simp [M.dualTitsRepresentation_simple_apply', A], map_sub]
    abel
  have h2 := hmin' (w * M.simple s)
  simp only [D] at h2
  rw [cartanForm_self_eq_of_mulVec_eq hstep, cartanForm_titsRepresentation] at h2
  have huu : cartanForm M u u = cartanForm M (x w) (x w) := cartanForm_titsRepresentation ..
  have hus : cartanForm M (Pi.single s 1) u = 1 - h s := by
    rw [cartanForm_eq_dotProduct, hu, single_one_dotProduct, Pi.sub_apply]
  simp only [map_sub, LinearMap.sub_apply, cartanForm_single, M.geometricCartanMatrix_self,
    cartanForm_comm M u (Pi.single s 1), hus, huu] at h2
  linarith

/-- **The interior of the Tits cone** is the half-space where the value at `δ` is positive. -/
theorem mem_interior_titsCone_iff_pos (hM : M.IsIrreducibleAffine) {f : B → ℝ} :
    f ∈ interior M.titsCone ↔ 0 < f ⬝ᵥ nullVector M := by
  rw [M.mem_interior_titsCone_iff]
  refine ⟨fun ⟨w, hw, hJ⟩ => ?_, fun h => ?_⟩
  · rw [← dualTitsRepresentation_dotProduct_nullVector w f]
    obtain ⟨s, hs⟩ : ∃ s, M.dualTitsRepresentation w f s ≠ 0 := by
      by_contra h
      push Not at h
      rw [show CoxeterMatrix.zeroSet (M.dualTitsRepresentation w f) = Set.univ from
        Set.eq_univ_of_forall h] at hJ
      refine not_finite_group hM ?_
      rw [CoxeterSystem.parabolicSubgroup, Set.image_univ,
        M.toCoxeterSystem.subgroup_closure_range_simple] at hJ
      exact Finite.of_equiv _ Subgroup.topEquiv.toEquiv
    exact Finset.sum_pos' (fun r _ => mul_nonneg (hw r) (nullVector_pos hM r).le)
      ⟨s, Finset.mem_univ s, mul_pos ((hw s).lt_of_ne' hs) (nullVector_pos hM s)⟩
  · obtain ⟨w, hw⟩ := exists_dualTitsRepresentation_nonneg hM h
    refine ⟨w, hw, finite_parabolicSubgroup hM fun hu => ?_⟩
    rw [← dualTitsRepresentation_dotProduct_nullVector w f] at h
    refine h.ne' (Finset.sum_eq_zero fun s _ => ?_)
    rw [show M.dualTitsRepresentation w f s = 0 from (Set.eq_univ_iff_forall.1 hu) s, zero_mul]

end GarsideBaxter
