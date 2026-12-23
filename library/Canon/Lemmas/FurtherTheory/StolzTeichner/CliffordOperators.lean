import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.Star.LinearMap

/-!
# Bounded operators with the relations of a Clifford algebra

The creation operators of a Fock space, whose orthonormal basis is indexed by finite sets, and their
adjoints have the canonical anticommutation relations.

## Main definitions

* `FurtherTheory.creation`: the creation operators.

## Main results

* `FurtherTheory.exists_hasSum_of_anticommute`: operators with the canonical anticommutation
  relations extend to a Hilbert space.
* `FurtherTheory.exists_clifford_continuousMap`: a nontrivial `C⋆`-algebra with the relations of the
  Clifford algebra of the continuous functions on a compact space, with the bilinear form `∫ f h g`.
-/

open MeasureTheory
open scoped symmDiff lp InnerProductSpace

noncomputable section

namespace FurtherTheory

section

variable {ι F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {e : ι → F →L[ℂ] F} (h : ∀ i, star (e i) * e i + e i * star (e i) = 1)
  (h' : ∀ i j, i ≠ j → star (e i) * e j + e j * star (e i) = 0)

include h h'

theorem norm_sum_le_of_anticommute (c : ι → ℂ) (s : Finset ι) :
    ‖∑ i ∈ s, c i • e i‖ ^ 2 ≤ ∑ i ∈ s, ‖c i‖ ^ 2 := by
  classical
  set x := ∑ i ∈ s, c i • e i with hx
  have h' (i j) : star (c i • e i) * c j • e j + c j • e j * star (c i • e i) =
      if i = j then ((‖c i‖ ^ 2 : ℝ) : ℂ) • 1 else 0 := by
    rw [star_smul, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (c j), ← smul_add]
    split_ifs with hij
    · rw [← hij, h, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    · rw [h' i j hij, smul_zero]
  have hN : star x * x + x * star x = ((∑ i ∈ s, ‖c i‖ ^ 2 : ℝ) : ℂ) • 1 := by
    rw [hx, star_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := s) (t := s)
      (f := fun i j => c i • e i * star (c j • e j))]
    simp only [← Finset.sum_add_distrib, h', Finset.sum_ite_eq, Complex.ofReal_sum,
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun i hi => if_pos hi
  have hN0 : 0 ≤ ∑ i ∈ s, ‖c i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine (Real.le_sqrt (norm_nonneg _) hN0).1 (ContinuousLinearMap.opNorm_le_bound _
    (Real.sqrt_nonneg _) fun v => le_of_sq_le_sq ?_ (by positivity))
  have e1 : ‖x v‖ ^ 2 + ‖star x v‖ ^ 2 = RCLike.re ⟪(star x * x + x * star x) v, v⟫_ℂ := by
    rw [x.apply_norm_sq_eq_inner_adjoint_left, (star x).apply_norm_sq_eq_inner_adjoint_left,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_star,
      add_apply, inner_add_left, map_add]
    rfl
  have e2 : RCLike.re ⟪(star x * x + x * star x) v, v⟫_ℂ = (∑ i ∈ s, ‖c i‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [hN, smul_apply, one_apply_eq_self, inner_smul_left, Complex.conj_ofReal,
      inner_self_eq_norm_sq_to_K]
    exact (Complex.re_ofReal_mul _ _).trans (congrArg _ (by exact_mod_cast Complex.ofReal_re _))
  rw [mul_pow, Real.sq_sqrt hN0, ← e2, ← e1]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Operators with these relations are the images of the unit vectors under a continuous linear map,
for which the relations hold as well. -/
theorem exists_hasSum_of_anticommute :
    ∃ φ : ℓ²(ι, ℂ) →L[ℂ] F →L[ℂ] F, (∀ x, HasSum (fun i => x i • e i) (φ x)) ∧
      ∀ x y, star (φ x) * φ y + φ y * star (φ x) = ⟪x, y⟫_ℂ • 1 := by
  classical
  have h2 : 0 < (2 : ENNReal).toReal := by simp
  have hb (x : ℓ²(ι, ℂ)) : HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
    simpa using lp.hasSum_norm h2 x
  have hs (x : ℓ²(ι, ℂ)) : Summable fun i => x i • e i := by
    refine summable_iff_vanishing_norm.2 fun ε hε => ?_
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 (hb x).summable (ε ^ 2) (by positivity)
    refine ⟨s, fun t ht => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    exact ((norm_sum_le_of_anticommute h h' _ _).trans (le_abs_self _)).trans_lt (hs t ht)
  refine ⟨LinearMap.mkContinuous
    { toFun x := ∑' i, x i • e i
      map_add' x y := by
        rw [← (hs x).tsum_add (hs y)]
        exact tsum_congr fun i => add_smul _ _ _
      map_smul' r x := by
        rw [RingHom.id_apply, ← (hs x).tsum_const_smul]
        exact tsum_congr fun i => mul_smul _ _ _ } 1 fun x => ?_, fun x => (hs x).hasSum,
          fun x y => ?_⟩
  · rw [one_mul]
    refine le_of_tendsto (hs x).hasSum.norm (.of_forall fun s => le_of_sq_le_sq ?_ (norm_nonneg _))
    exact (norm_sum_le_of_anticommute h h' _ _).trans
      (sum_le_hasSum s (fun _ _ => sq_nonneg _) (hb x))
  · change star (∑' i, x i • e i) * ∑' i, y i • e i + (∑' i, y i • e i) * star (∑' i, x i • e i) = _
    have h1 (i) : HasSum (fun j => star (x i • e i) * y j • e j + y j • e j * star (x i • e i))
        (star (x i • e i) * (∑' j, y j • e j) + (∑' j, y j • e j) * star (x i • e i)) :=
      ((hs y).hasSum.mul_left _).add ((hs y).hasSum.mul_right _)
    have h3 (i) : star (x i • e i) * (∑' j, y j • e j) + (∑' j, y j • e j) * star (x i • e i) =
        ⟪x i, y i⟫_ℂ • 1 := by
      refine (h1 i).unique ?_
      convert hasSum_ite_eq i (⟪x i, y i⟫_ℂ • (1 : F →L[ℂ] F)) using 2 with j
      rw [star_smul, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (y j), ← smul_add]
      split_ifs with hij
      · rw [hij, h, RCLike.inner_apply, mul_comm, Complex.star_def]
      · rw [h' i j (Ne.symm hij), smul_zero]
    have h4 := (hs x).hasSum.star
    refine ((h4.mul_right _).add (h4.mul_left _)).unique ?_
    simp only [h3]
    exact (lp.hasSum_inner x y).smul_const _

end

section

variable {ι : Type*}

/-- The operator that multiplies the coordinates by bounded numbers. -/
def diagonal (d : ι → ℂ) (hd : ∀ s, ‖d s‖ ≤ 1) :
    ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) :=
  have h (f : ℓ²(ι, ℂ)) (s) : ‖d s * f s‖ ≤ ‖f s‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hd s)
  LinearMap.mkContinuous
    { toFun f := ⟨fun s => d s * f s, (lp.memℓp f).mono' (h f)⟩
      map_add' f g := lp.ext <| funext fun s => mul_add _ _ _
      map_smul' c f := lp.ext <| funext fun s => mul_left_comm _ _ _ } 1 fun f => by
    rw [one_mul]
    exact lp.norm_mono (by simp) (h f)

theorem diagonal_apply {d : ι → ℂ} (hd : ∀ s, ‖d s‖ ≤ 1) (f : ℓ²(ι, ℂ))
    (s : ι) : diagonal d hd f s = d s * f s :=
  rfl

end

section

variable {ι : Type*} [LinearOrder ι]

/-- The sign of moving `i` past the smaller elements of `s`. -/
def movingSign (i : ι) (s : Finset ι) : ℂ :=
  ∏ j ∈ s, if j < i then -1 else 1

theorem movingSign_symmDiff (i j : ι) (s : Finset ι) :
    movingSign i (s ∆ {j}) = movingSign i s * if j < i then -1 else 1 := by
  have h : (if j < i then (-1 : ℂ) else 1) * (if j < i then -1 else 1) = 1 := by split_ifs <;> simp
  by_cases hj : j ∈ s
  · have e : s ∆ {j} = s.erase j := by
      ext x
      by_cases hx : x = j <;> simp_all [Finset.mem_symmDiff]
    rw [e, movingSign, movingSign, ← Finset.prod_erase_mul s _ hj, mul_assoc, h, mul_one]
  · have e : s ∆ {j} = insert j s := by
      ext x
      by_cases hx : x = j <;> simp_all [Finset.mem_symmDiff]
    rw [e, movingSign, movingSign, Finset.prod_insert hj, mul_comm]

theorem movingSign_mul_self (i : ι) (s : Finset ι) : movingSign i s * movingSign i s = 1 := by
  rw [movingSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => by split_ifs <;> simp

theorem norm_movingSign (i : ι) (s : Finset ι) : ‖movingSign i s‖ = 1 := by
  rw [movingSign, norm_prod]
  exact Finset.prod_eq_one fun j _ => by split_ifs <;> simp

/-- The generators of the Clifford algebra, as isometries of the Fock space: up to a sign they add
an element to a finite set, or remove it. -/
def cliffordGenerator (i : ι) : ℓ²(Finset ι, ℂ) →ₗᵢ[ℂ] ℓ²(Finset ι, ℂ) :=
  let τ : Equiv.Perm (Finset ι) := Function.Involutive.toPerm _ (symmDiff_left_involutive {i})
  have h (f : ℓ²(Finset ι, ℂ)) : (fun s => ‖movingSign i s * f (s ∆ {i})‖ ^ (2 : ENNReal).toReal) =
      fun s => ‖f (τ s)‖ ^ (2 : ENNReal).toReal :=
    funext fun s => by rw [norm_mul, norm_movingSign, one_mul]; rfl
  { toFun f := ⟨fun s => movingSign i s * f (s ∆ {i}), memℓp_gen <| by
      rw [h]
      exact (τ.summable_iff (f := fun s => ‖f s‖ ^ (2 : ENNReal).toReal)).2
        ((lp.memℓp f).summable (by simp))⟩
    map_add' f g := lp.ext <| funext fun s => mul_add _ _ _
    map_smul' c f := lp.ext <| funext fun s => mul_left_comm _ _ _
    norm_map' f := by
      have h2 : 0 < (2 : ENNReal).toReal := by simp
      rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
      congr 1
      exact (congrArg tsum (h f)).trans (τ.tsum_eq fun s => ‖f s‖ ^ (2 : ENNReal).toReal) }

theorem cliffordGenerator_apply (i : ι) (f : ℓ²(Finset ι, ℂ)) (s : Finset ι) :
    cliffordGenerator i f s = movingSign i s * f (s ∆ {i}) :=
  rfl

theorem cliffordGenerator_self (i : ι) (f : ℓ²(Finset ι, ℂ)) :
    cliffordGenerator i (cliffordGenerator i f) = f := lp.ext <| funext fun s => by
  rw [cliffordGenerator_apply, cliffordGenerator_apply, movingSign_symmDiff, if_neg (lt_irrefl i),
    mul_one, ← mul_assoc, movingSign_mul_self, one_mul, symmDiff_symmDiff_cancel_right]

/-- The creation operators: up to a sign they add an element to a finite set. -/
def creation (i : ι) : ℓ²(Finset ι, ℂ) →L[ℂ] ℓ²(Finset ι, ℂ) :=
  diagonal (fun s => if i ∈ s then 1 else 0) (fun s => by split_ifs <;> simp) *
    (cliffordGenerator i).toContinuousLinearMap

theorem creation_apply (i : ι) (f : ℓ²(Finset ι, ℂ)) (s : Finset ι) :
    creation i f s = (if i ∈ s then 1 else 0) * (movingSign i s * f (s ∆ {i})) :=
  rfl

theorem star_creation_apply (i : ι) (f : ℓ²(Finset ι, ℂ)) (s : Finset ι) :
    star (creation i) f s = (if i ∈ s then 0 else 1) * (movingSign i s * f (s ∆ {i})) := by
  have h1 : IsSelfAdjoint (cliffordGenerator i).toContinuousLinearMap := by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun f g => ?_
    have := (cliffordGenerator i).inner_map_map f (cliffordGenerator i g)
    rwa [cliffordGenerator_self] at this
  have h2 : IsSelfAdjoint (diagonal (fun s : Finset ι => if i ∈ s then 1 else 0)
      (fun s => by split_ifs <;> simp)) := by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun f g => ?_
    refine (lp.inner_eq_tsum _ _).trans ((tsum_congr fun s => ?_).trans (lp.inner_eq_tsum _ _).symm)
    change inner ℂ (_ * f s) (g s) = inner ℂ (f s) (_ * g s)
    dsimp only
    split_ifs <;> simp
  rw [creation, star_mul, h1.star_eq, h2.star_eq]
  change movingSign i s * ((if i ∈ s ∆ {i} then 1 else 0) * f (s ∆ {i})) = _
  by_cases hi : i ∈ s <;> simp [hi, Finset.mem_symmDiff]

theorem creation_mul_add (i j : ι) : creation i * creation j + creation j * creation i = 0 :=
  ContinuousLinearMap.ext fun f => lp.ext <| funext fun s => by
    change creation i (creation j f) s + creation j (creation i f) s = 0
    simp only [creation_apply, movingSign_symmDiff, Finset.mem_symmDiff, Finset.mem_singleton,
      symmDiff_right_comm s {j} {i}]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt, h.ne, h.ne']
      split_ifs <;> ring
    · by_cases hi : i ∈ s <;> simp [hi]
    · simp [h, h.not_gt, h.ne, h.ne']
      split_ifs <;> ring

theorem star_creation_mul_add (i j : ι) :
    star (creation i) * creation j + creation j * star (creation i) = if i = j then 1 else 0 :=
  ContinuousLinearMap.ext fun f => lp.ext <| funext fun s => by
    have e : (star (creation i) * creation j + creation j * star (creation i)) f s =
      star (creation i) (creation j f) s + creation j (star (creation i) f) s := rfl
    rw [e]
    simp only [star_creation_apply, creation_apply, movingSign_symmDiff, Finset.mem_symmDiff,
      Finset.mem_singleton, symmDiff_right_comm s {j} {i}]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt, h.ne, h.ne']
      split_ifs <;> ring
    · have := movingSign_mul_self i s
      by_cases hi : i ∈ s <;> simp [hi, ← mul_assoc, this]
    · simp [h, h.not_gt, h.ne, h.ne']
      split_ifs <;> ring

end

section

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {μ : Measure K} [IsFiniteMeasure μ]

open WithConv in
/-- Creation operators and their adjoints, the annihilation operators, combine to a representation
of the Clifford algebra of the continuous functions. -/
theorem exists_clifford_of_creation {A : Type*} [CStarAlgebra A] {c : C(K, ℂ) →L[ℂ] A}
    (h₀ : ∀ f h, c f * c h + c h * c f = 0)
    (h₁ : ∀ f h, star (c f) * c h + c h * star (c f) = (∫ t, h t * star (f t) ∂μ) • (1 : A))
    (g : C(K, ℂ)) : ∃ ψ : C(K, ℂ) →L[ℂ] A,
      ∀ f h, ψ f * ψ h + ψ h * ψ f = (∫ t, f t * h t * g t ∂μ) • (1 : A) := by
  refine ⟨c + (star (toConv c)).ofConv ∘L ContinuousLinearMap.mul ℂ C(K, ℂ) ((2⁻¹ : ℂ) • g),
    fun f h => ?_⟩
  change (c f + star (c (star ((2⁻¹ : ℂ) • g * f)))) * (c h + star (c (star ((2⁻¹ : ℂ) • g * h)))) +
    (c h + star (c (star ((2⁻¹ : ℂ) • g * h)))) * (c f + star (c (star ((2⁻¹ : ℂ) • g * f)))) = _
  set u := star ((2⁻¹ : ℂ) • g * f) with hu
  set v := star ((2⁻¹ : ℂ) • g * h) with hv
  have h₂ : star (c u) * star (c v) + star (c v) * star (c u) = 0 := by
    rw [← star_mul, ← star_mul, ← star_add, h₀, star_zero]
  have e : (c f + star (c u)) * (c h + star (c v)) + (c h + star (c v)) * (c f + star (c u)) =
      (c f * c h + c h * c f) + (star (c u) * star (c v) + star (c v) * star (c u)) +
        ((star (c u) * c h + c h * star (c u)) + (star (c v) * c f + c f * star (c v))) := by
    noncomm_ring
  have hi (f : C(K, ℂ)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [e, h₀, h₂, h₁, h₁, add_zero, zero_add, ← add_smul]
  refine congrArg (· • 1) ((integral_add (hi (h * star u)) (hi (f * star v))).symm.trans
    (integral_congr_ae (.of_forall fun t => ?_)))
  simp [hu, hv]
  ring

end

/-- There is a nontrivial `C⋆`-algebra with the relations of the Clifford algebra of the continuous
functions on a compact space, with the bilinear form `∫ f h g` for a function `g`. -/
theorem exists_clifford_continuousMap {K : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] (g : C(K, ℂ)) :
    ∃ (A : Type) (_ : CStarAlgebra A) (_ : Nontrivial A) (ψ : C(K, ℂ) →L[ℂ] A),
      ∀ f h, ψ f * ψ h + ψ h * ψ f = (∫ t, f t * h t * g t ∂μ) • (1 : A) := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  let : LinearOrder w := linearOrderOfSTO WellOrderingRel
  have h0 : Nontrivial ℓ²(Finset w, ℂ) := ⟨⟨lp.single 2 ∅ 1, 0, fun h => by
    simpa using congrArg (fun f : ℓ²(Finset w, ℂ) => f ∅) h⟩⟩
  obtain ⟨φ, hφ, hφ'⟩ := exists_hasSum_of_anticommute (e := creation (ι := w))
    (fun i => (star_creation_mul_add i i).trans (if_pos rfl)) fun i j hij =>
      (star_creation_mul_add i j).trans (if_neg hij)
  have hφ0 (x y) : φ x * φ y + φ y * φ x = 0 := by
    have h1 (i) : creation i * φ y + φ y * creation i = 0 :=
      (((hφ y).mul_left _).add ((hφ y).mul_right _)).unique (by
        simp only [mul_smul_comm, smul_mul_assoc, ← smul_add, creation_mul_add, smul_zero]
        exact hasSum_zero)
    refine (((hφ x).mul_right _).add ((hφ x).mul_left _)).unique ?_
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_add, h1, smul_zero]
    exact hasSum_zero
  refine ⟨_, inferInstance, inferInstance, exists_clifford_of_creation (c := φ ∘L
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap ∘L ContinuousMap.toLp 2 μ ℂ)
    (fun f h => hφ0 _ _) (fun f h => ?_) g⟩
  refine (hφ' _ _).trans (congrArg (· • 1) ((b.repr.inner_map_map _ _).trans ?_))
  exact ContinuousMap.inner_toLp μ f h

end FurtherTheory
