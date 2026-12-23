/-
Balanced conjugates of irreducible families of matrices.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Stable complements for an irreducible family of matrices

A finite irreducible family of real square matrices is conjugate to a balanced one, one with
`∑ (X Xᵀ - Xᵀ X) = 0`: the sum of the squared norms attains its minimum on the conjugacy class.
For a balanced family the orthogonal complement of a space of matrices that is stable under all
commutators is stable again.  Hence the adjoint action of an irreducible family is completely
reducible.

## Main statements

* `GarsideBaxter.HigherTeichmuller.exists_isCompl_commutator_stable`
-/

open Matrix
open scoped RealInnerProductSpace

namespace GarsideBaxter.HigherTeichmuller

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]

/-- If `∑ T T' = ∑ T' T` for operators `T` with adjoints `T'`, then a subspace stable under all
the `T` is stable under all the `T'`. -/
lemma adjoint_mem_of_sum_comp_eq (T T' : ι → E →ₗ[ℝ] E)
    (hadj : ∀ j x y, ⟪T j x, y⟫ = ⟪x, T' j y⟫)
    (hbal : ∀ x, ∑ j, T j (T' j x) = ∑ j, T' j (T j x))
    {W : Submodule ℝ E} (hW : ∀ j, ∀ x ∈ W, T j x ∈ W) :
    ∀ j, ∀ x ∈ W, T' j x ∈ W := by
  let b := stdOrthonormalBasis ℝ W
  let P := W.orthogonalProjectionOnto
  have hnorm : ∀ y : E, ‖P y‖ ^ 2 = ∑ i, ⟪(b i : E), y⟫ ^ 2 := fun y => by
    rw [← b.sum_sq_inner_right (P y)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hfix : ∀ j i, ‖P (T j (b i))‖ ^ 2 = ‖T j (b i)‖ ^ 2 := fun j i => by
    rw [W.norm_orthogonalProjectionOnto_apply (hW j _ (b i).2)]
  have hflip : ∀ j, ∑ i, ‖P (T' j (b i))‖ ^ 2 = ∑ i, ‖P (T j (b i))‖ ^ 2 := fun j => by
    simp only [hnorm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [← hadj, real_inner_comm]
  have htot : ∑ j, ∑ i, ‖T' j (b i)‖ ^ 2 = ∑ j, ∑ i, ‖T j (b i)‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun j i => ‖T j (b i)‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← real_inner_self_eq_norm_sq]
    calc ∑ j, ⟪T' j (b i), T' j (b i)⟫
        = ⟪∑ j, T j (T' j (b i)), (b i : E)⟫ := by simp only [sum_inner, hadj]
      _ = ∑ j, ⟪T j (b i), T j (b i)⟫ := by
          rw [hbal, sum_inner]
          exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm, ← hadj]
  have hle : ∀ j i, ‖P (T' j (b i))‖ ^ 2 ≤ ‖T' j (b i)‖ ^ 2 := fun j i => by
    gcongr
    exact W.norm_orthogonalProjectionOnto_apply_le _
  have heq : ∀ j i, T' j (b i) ∈ W := fun j i => by
    have hsum : ∑ j, ∑ i, (‖T' j (b i)‖ ^ 2 - ‖P (T' j (b i))‖ ^ 2) = 0 := by
      simp only [Finset.sum_sub_distrib, hflip, hfix, htot, sub_self]
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
      sub_nonneg.mpr (hle k l)).mp hsum j (Finset.mem_univ j)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sub_nonneg.mpr (hle j l)).mp hj i
      (Finset.mem_univ i)
    refine (W.mem_iff_norm_starProjection _).mpr ?_
    rw [Submodule.starProjection_apply, ← Submodule.coe_norm]
    exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
      (sub_eq_zero.mp h0)).symm
  intro j x hx
  have : (⟨x, hx⟩ : W) ∈ (W.comap (T' j)).comap W.subtype := by
    rw [← b.toBasis.sum_repr ⟨x, hx⟩]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (by simpa using heq j i)
  simpa using this

end InnerProduct

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- An irreducible family of matrices is conjugate to a balanced one. -/
lemma exists_balanced_conj (L : ι → Matrix n n ℝ)
    (hL : ∀ U : Submodule ℝ (n → ℝ), (∀ j, ∀ v ∈ U, L j *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∃ h : GL n ℝ,
      ∑ j, ((h * L j * h⁻¹ : Matrix n n ℝ) * (h * L j * h⁻¹ : Matrix n n ℝ)ᵀ -
        (h * L j * h⁻¹ : Matrix n n ℝ)ᵀ * (h * L j * h⁻¹ : Matrix n n ℝ)) = 0 := by
  let q : Matrix n n ℝ → ℝ := fun M => ∑ i, ∑ k, M i k ^ 2
  let f : (ι → Matrix n n ℝ) → ℝ := fun X => ∑ j, q (X j)
  have hq : Continuous q := by fun_prop
  have hf : Continuous f := by fun_prop
  have hqsmul : ∀ (c : ℝ) (M : Matrix n n ℝ), q (c • M) = c ^ 2 * q M := fun c M => by
    simp [q, Finset.mul_sum, mul_pow]
  let K : Set (Matrix n n ℝ × (ι → Matrix n n ℝ)) :=
    {p | q p.1 = 1 ∧ f p.2 ≤ f L ∧ ∀ j, p.1 * L j = p.2 j * p.1}
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, Subsingleton.elim _ _⟩
  have hK : IsCompact K := by
    have hbox : IsCompact ((Set.univ.pi fun _ : n => Set.univ.pi fun _ : n => Set.Icc (-1 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : n => Set.univ.pi fun _ : n =>
          Set.Icc (-(f L + 1)) (f L + 1)) : Set (Matrix n n ℝ × (ι → Matrix n n ℝ))) :=
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
        (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
          isCompact_Icc)
    refine hbox.of_isClosed_subset ?_ fun p hp => ?_
    · simp only [K, Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_eq (by fun_prop) continuous_const).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)))
    · have hentry : ∀ (M : Matrix n n ℝ) i k, M i k ^ 2 ≤ q M := fun M i k =>
        (Finset.single_le_sum (f := fun k => M i k ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun i => ∑ k, M i k ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ i))
      refine ⟨fun i _ k _ => ?_, fun j _ i _ k _ => ?_⟩
      · have := hentry p.1 i k
        rw [hp.1] at this
        exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp this)
      · have h1 : p.2 j i k ^ 2 ≤ f L := (hentry _ i k).trans
          ((Finset.single_le_sum (f := fun j => q (p.2 j)) (fun _ _ => by positivity)
            (Finset.mem_univ j)).trans hp.2.1)
        constructor <;> nlinarith
  have hq1 : 0 < q 1 := by
    obtain ⟨i⟩ := hn
    refine Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ i,
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩⟩
    simp
  have hne : K.Nonempty := ⟨((Real.sqrt (q 1))⁻¹ • 1, L), by
    rw [hqsmul, inv_pow, Real.sq_sqrt hq1.le, inv_mul_cancel₀ hq1.ne'], le_rfl, fun j => by simp⟩
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne (f := fun p => f p.2) (by fun_prop)
  have hker : LinearMap.ker p.1.mulVecLin = ⊥ := by
    refine (hL _ fun j v hv => ?_).resolve_right fun htop => ?_
    · simp only [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
      rw [mulVec_mulVec, hp.2.2 j, ← mulVec_mulVec, hv, mulVec_zero]
    · have : p.1 = 0 := Matrix.ext_of_mulVec_single fun i => by
        have := LinearMap.ker_eq_top.mp htop
        simpa [funext_iff] using LinearMap.congr_fun this (Pi.single i 1)
      have h1 := hp.1
      simp [q, this] at h1
  have hu : IsUnit p.1 :=
    mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hker)
  obtain ⟨h, hh⟩ := hu
  refine ⟨h, ?_⟩
  have hX : ∀ j, (h * L j * h⁻¹ : Matrix n n ℝ) = p.2 j := fun j => by
    rw [hh, hp.2.2 j, mul_assoc, ← hh, Units.mul_inv, mul_one]
  simp only [hX]
  -- minimality against elementary conjugations
  have hconj : ∀ g : GL n ℝ, f p.2 ≤ f fun j => (g : Matrix n n ℝ) * p.2 j * (g⁻¹ : GL n ℝ) := by
    intro g
    by_cases hbig : f L ≤ f fun j => (g : Matrix n n ℝ) * p.2 j * (g⁻¹ : GL n ℝ)
    · exact hp.2.1.trans hbig
    have hpos : 0 < q ((g : Matrix n n ℝ) * p.1) := by
      refine (Finset.sum_nonneg fun _ _ => by positivity).lt_of_ne' fun h0 => ?_
      have : (g : Matrix n n ℝ) * p.1 = 0 := by
        ext i k
        exact pow_eq_zero_iff two_ne_zero |>.mp ((Finset.sum_eq_zero_iff_of_nonneg
          fun _ _ => sq_nonneg _).mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by
            positivity).mp h0 i (Finset.mem_univ i)) k (Finset.mem_univ k))
      rw [← hh, ← Units.val_mul] at this
      exact (g * h).ne_zero this
    refine hmin (a := ((Real.sqrt (q ((g : Matrix n n ℝ) * p.1)))⁻¹ • ((g : Matrix n n ℝ) * p.1),
      fun j => (g : Matrix n n ℝ) * p.2 j * (g⁻¹ : GL n ℝ))) ⟨?_, (not_le.mp hbig).le, fun j => ?_⟩
    · rw [hqsmul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    · rw [Matrix.smul_mul, Matrix.mul_smul, mul_assoc, hp.2.2 j]
      simp [mul_assoc]
  ext a b
  -- the derivative along `t ↦ 1 + t E_ab`
  set E : Matrix n n ℝ := Matrix.single a b 1
  set d : ℝ := if a = b then 1 else 0
  have hEE : E * E = d • E := by
    rcases eq_or_ne a b with rfl | hab
    · simp [E, d]
    · simp [E, d, hab, Ne.symm hab]
  let u : ℝ → ℝ := fun t => -t / (1 + t * d)
  let F : ℝ → ℝ := fun t => ∑ j, ∑ i, ∑ k, (p.2 j i k + t * (E * p.2 j) i k +
    u t * (p.2 j * E) i k + t * u t * (E * p.2 j * E) i k) ^ 2
  have hu' : HasDerivAt u (-1) 0 := by
    have hden : HasDerivAt (fun t : ℝ => 1 + t * d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add 1
    simpa [u] using (hasDerivAt_id (0 : ℝ)).neg.fun_div hden (by simp)
  have hF : HasDerivAt F
      (∑ j, ∑ i, ∑ k, 2 * p.2 j i k * ((E * p.2 j) i k - (p.2 j * E) i k)) 0 := by
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun i _ =>
      HasDerivAt.fun_sum fun k _ => ?_
    have h1 := ((((hasDerivAt_id (0 : ℝ)).mul_const ((E * p.2 j) i k)).const_add
      (p.2 j i k)).fun_add (hu'.mul_const ((p.2 j * E) i k))).fun_add
      (((hasDerivAt_id (0 : ℝ)).fun_mul hu').mul_const ((E * p.2 j * E) i k))
    refine (h1.fun_pow 2).congr_deriv ?_
    simp only [u, Nat.cast_ofNat, id_eq, zero_mul, add_zero, Nat.add_one_sub_one, pow_one, one_mul,
      neg_mul, mul_neg, mul_one, neg_zero]
    ring
  have hloc : IsLocalMin F 0 := by
    have hev : ∀ᶠ t : ℝ in nhds 0, 1 + t * d ≠ 0 := by
      have : Continuous fun t : ℝ => 1 + t * d := by fun_prop
      exact this.continuousAt.eventually_ne (by simp)
    filter_upwards [hev] with t ht
    have hinv : (1 + t • E) * (1 + u t • E) = 1 := by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hEE, smul_smul]
      rw [smul_add, smul_smul, show 1 + t • E + (u t • E + (u t * (t * d)) • E) =
        1 + (u t + (t + u t * t * d)) • E by simp only [add_smul, mul_assoc]; abel]
      have : u t + (t + u t * t * d) = 0 := by
        simp only [u]
        field_simp
        ring
      simp [this]
    let g : GL n ℝ := ⟨1 + t • E, 1 + u t • E, hinv, mul_eq_one_comm.mp hinv⟩
    have hF0 : F 0 = f p.2 := by simp [F, f, q, u]
    have hFt : F t = f fun j => (g : Matrix n n ℝ) * p.2 j * (g⁻¹ : GL n ℝ) := by
      simp only [F, f, q]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => ?_
      change _ = ((1 + t • E) * p.2 j * (1 + u t • E)) i k ^ 2
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hF0, hFt]
    exact hconj g
  have h0 := hloc.hasDerivAt_eq_zero hF
  simp only [mul_assoc, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib] at h0
  have hEX : ∀ X : Matrix n n ℝ, ∑ i, ∑ k, X i k * (E * X) i k = (X * Xᵀ) a b := fun X => by
    rw [Finset.sum_eq_single a (fun i _ hi => by simp [E, hi]) (by simp)]
    refine Eq.trans ?_ (mul_apply (M := X) (N := Xᵀ) (i := a) (k := b)).symm
    simp [E, mul_apply, Matrix.single_apply]
  have hXE : ∀ X : Matrix n n ℝ, ∑ i, ∑ k, X i k * (X * E) i k = (Xᵀ * X) a b := fun X => by
    rw [mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single b (fun k _ hk => by simp [E, hk]) (by simp)]
    simp [E, mul_comm]
  simp only [hEX, hXE] at h0
  simp only [Matrix.sum_apply, Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.zero_apply]
  linarith

omit [Fintype ι] [DecidableEq n] in
/-- **Complete reducibility of the adjoint action of an irreducible family.**  A space of matrices
stable under the commutators with an irreducible family of real matrices has a complement that
is stable under them. -/
theorem exists_isCompl_commutator_stable [Finite ι] (L : ι → Matrix n n ℝ)
    (hL : ∀ U : Submodule ℝ (n → ℝ), (∀ j, ∀ v ∈ U, L j *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (W : Submodule ℝ (Matrix n n ℝ)) (hW : ∀ j, ∀ Y ∈ W, L j * Y - Y * L j ∈ W) :
    ∃ W' : Submodule ℝ (Matrix n n ℝ),
      IsCompl W W' ∧ ∀ j, ∀ Y ∈ W', L j * Y - Y * L j ∈ W' := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨h, hbal⟩ := exists_balanced_conj L hL
  set X : ι → Matrix n n ℝ := fun j => h * L j * h⁻¹
  -- conjugation by `h`, read in the Euclidean space of matrices
  let v : Matrix n n ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (n × n) :=
    (LinearEquiv.curry ℝ ℝ n n).symm.trans (WithLp.linearEquiv 2 ℝ (n × n → ℝ)).symm
  let c : Matrix n n ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (n × n) :=
    (LinearEquiv.ofLinearMap ((LinearMap.mulRight ℝ (↑h⁻¹ : Matrix n n ℝ)).comp
        (LinearMap.mulLeft ℝ (h : Matrix n n ℝ)))
      ((LinearMap.mulRight ℝ (h : Matrix n n ℝ)).comp
        (LinearMap.mulLeft ℝ (↑h⁻¹ : Matrix n n ℝ)))
      (by ext Y : 1; simp [mul_assoc]) (by ext Y : 1; simp [mul_assoc]) :
        Matrix n n ℝ ≃ₗ[ℝ] Matrix n n ℝ).trans v
  have hv : ∀ Y Z, ⟪v Y, v Z⟫ = (Yᵀ * Z).trace := fun Y Z => by
    have hvi : ∀ (Y : Matrix n n ℝ) i k, v Y (i, k) = Y i k := fun _ _ _ => rfl
    rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp [hvi, Matrix.trace, mul_apply, mul_comm]
  let br : Matrix n n ℝ → EuclideanSpace ℝ (n × n) →ₗ[ℝ] EuclideanSpace ℝ (n × n) := fun M =>
    v.conj (LinearMap.mulLeft ℝ M - LinearMap.mulRight ℝ M)
  have hbr : ∀ M Y, br M (v Y) = v (M * Y - Y * M) := fun M Y => by simp [br]
  have hc : ∀ j Y, br (X j) (c Y) = c (L j * Y - Y * L j) := fun j Y => by
    simp [c, hbr, X, mul_assoc]
  have hadj : ∀ M x y, ⟪br M x, y⟫ = ⟪x, br Mᵀ y⟫ := fun M x y => by
    obtain ⟨Y, rfl⟩ := v.surjective x
    obtain ⟨Z, rfl⟩ := v.surjective y
    simp only [hbr, hv, transpose_sub, transpose_mul, sub_mul, mul_sub, trace_sub, mul_assoc]
    rw [trace_mul_comm Mᵀ (Yᵀ * Z), mul_assoc]
  have hsum : ∀ x, ∑ j, br (X j) (br (X j)ᵀ x) = ∑ j, br (X j)ᵀ (br (X j) x) := fun x => by
    obtain ⟨Y, rfl⟩ := v.surjective x
    simp only [hbr, ← map_sum]
    congr 1
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    calc _ = ∑ j, ((X j * (X j)ᵀ - (X j)ᵀ * X j) * Y - Y * (X j * (X j)ᵀ - (X j)ᵀ * X j)) :=
          Finset.sum_congr rfl fun j _ => by noncomm_ring
      _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hbal]; simp
  have hWc : ∀ j, ∀ x ∈ W.map c.toLinearMap, br (X j) x ∈ W.map c.toLinearMap := by
    rintro j _ ⟨Y, hY, rfl⟩
    exact ⟨_, hW j Y hY, (hc j Y).symm⟩
  have hWt := adjoint_mem_of_sum_comp_eq (fun j => br (X j)) (fun j => br (X j)ᵀ)
    (fun j => hadj (X j)) hsum hWc
  refine ⟨(W.map c.toLinearMap)ᗮ.map c.symm.toLinearMap, ?_, ?_⟩
  · have := (Submodule.orderIsoMapComap c.symm).isCompl
      (W.map c.toLinearMap).isCompl_orthogonal
    simpa [← Submodule.map_comp] using this
  · intro j Y hY
    rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap] at hY ⊢
    simp only [LinearEquiv.symm_symm, LinearEquiv.coe_coe] at hY ⊢
    rw [← hc, Submodule.mem_orthogonal]
    intro x hx
    rw [real_inner_comm, hadj, real_inner_comm]
    exact Submodule.mem_orthogonal _ _ |>.mp hY _ (hWt j x hx)

end GarsideBaxter.HigherTeichmuller
