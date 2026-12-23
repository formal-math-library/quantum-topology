import Canon.Lemmas.LatticeDynamics.FlowedTerm
import Canon.Lemmas.LatticeDynamics.GroundDecomposition
import Canon.Lemmas.LatticeDynamics.QuasiLocalGenerator
import Canon.Lemmas.Analysis.FilterFunction
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# A gapped perturbed commuting projector Hamiltonian, up to a unitary

If commuting projectors of range `r` have ground projections that cannot be told apart on small
balls, and the segment from their sum to a perturbation with exponentially decaying terms keeps a
gap, the perturbed Hamiltonian is unitarily a scalar plus the unperturbed one plus a relatively
bounded term plus a remainder below every power of the size of the balls, all linear in the
strength and with constants that depend only on the geometry, the range, the rate and the gap.

* `LatticeDynamics.isQuasiLocal_sum_exp_decay`: a sum of decaying local terms.
* `LatticeDynamics.exists_heisenberg_spread`: the evolutions along the segment spread polynomially.
* `LatticeDynamics.exists_flow_decomposition_of_le`: the decomposition, for commuting terms that are
  at least the projectors.
* `LatticeDynamics.exists_flow_decomposition`: the decomposition for the projectors themselves.
-/

open MeasureTheory Real Finset
open scoped ComplexOrder

namespace LatticeDynamics

/-- A weight integrable against the powers of the time is integrable against those of one plus the
time. -/
theorem integrable_one_add_pow_mul_abs {g : ℝ → ℝ}
    (hg : ∀ k : ℕ, Integrable fun t => |t| ^ k * |g t|) :
    ∀ k : ℕ, Integrable fun t => (1 + |t|) ^ k * |g t| := fun k => by
  have h : (fun t => (1 + |t|) ^ k * |g t|) = fun t =>
      ∑ i ∈ range (k + 1), (k.choose i : ℝ) * (|t| ^ i * |g t|) := funext fun t => by
    rw [add_comm, add_pow, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one]
    ring
  rw [h]
  exact integrable_finsetSum _ fun i _ => (hg i).const_mul _

section

variable {V : Type*} {A : Type*} [CStarAlgebra A] {P : Finset V → StarSubalgebra ℂ A}
  {G : SiteGeometry V} {u : V}

/-- The sum of quasi-local elements has the sum of their profiles. -/
theorem isQuasiLocal_sum {ι : Type*} (s : Finset ι) {a : ι → A} {C : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, IsQuasiLocal P G u (a i) (C i)) :
    IsQuasiLocal P G u (∑ i ∈ s, a i) fun k => ∑ i ∈ s, C i k := by
  refine ⟨(norm_sum_le _ _).trans (sum_le_sum fun i hi => (h i hi).1),
    fun k => sum_nonneg fun i hi => (h i hi).nonneg k, fun k R Y hY b hb => ?_⟩
  rw [sum_mul, mul_sum, ← sum_sub_distrib, sum_div, sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => (h i hi).commutator_le k R hY hb)

/-- Terms in the balls around a site with exponentially decaying norms sum to a quasi-local
element. -/
theorem isQuasiLocal_sum_exp_decay [DecidableEq V] (hP : IsLocalNet P) {μ η : ℝ} (hη : 0 ≤ η)
    {Bd : ℕ → ℝ} (hB : ∀ (k n : ℕ), (1 + n : ℝ) ^ (k + 2) * exp (-(μ * n)) ≤ Bd k)
    (N : ℕ) {v : ℕ → A} (hv : ∀ n < N, v n ∈ P (G.ball u n) ∧ ‖v n‖ ≤ η * exp (-(μ * n))) :
    IsQuasiLocal P G u (∑ n ∈ range N, v n) fun k => η * (2 * Bd k * inverseSquareSum) := by
  refine (isQuasiLocal_sum (range N) fun n hn => isQuasiLocal_of_mem hP (hv n (mem_range.1 hn)).1
    (hv n (mem_range.1 hn)).2).mono fun k => ?_
  have hBk : 0 ≤ Bd k := le_trans (by positivity) (hB k 0)
  calc ∑ n ∈ range N, 2 * (η * exp (-(μ * n))) * (1 + n : ℝ) ^ k
      ≤ ∑ n ∈ range N, η * (2 * Bd k) * ((1 + n : ℝ) ^ 2)⁻¹ := by
        refine sum_le_sum fun n _ => ?_
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        calc 2 * (η * exp (-(μ * n))) * (1 + n : ℝ) ^ k * (1 + n : ℝ) ^ 2
            = η * (2 * ((1 + n : ℝ) ^ (k + 2) * exp (-(μ * n)))) := by ring
          _ ≤ η * (2 * Bd k) := by gcongr; exact hB k n
    _ ≤ η * (2 * Bd k) * inverseSquareSum := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_inv_one_add_sq_le _) (by positivity)
    _ = _ := by ring

end

/-- The pair-sum bound of a generator is linear in the profile. -/
theorem generatorPairBound_smul (growth : ℝ) (dim Q : ℕ) (η : ℝ) (C : ℕ → ℝ) (k : ℕ) :
    generatorPairBound growth dim Q (fun j => η * C j) k =
      η * generatorPairBound growth dim Q C k := by
  simp only [generatorPairBound]
  ring

/-- The spreading constants of a commutator are linear in the pair sums. -/
theorem commutatorSpread_smul (growth : ℝ) (dim : ℕ) (η : ℝ) (K : ℕ → ℝ) (k : ℕ) :
    commutatorSpread growth dim (fun j => η * K j) k = η * commutatorSpread growth dim K k := by
  simp only [commutatorSpread]
  ring

/-- A spread profile is nonnegative for nonnegative constants and profile. -/
theorem spreadProfile_nonneg {M : ℕ → ℝ} (hM : ∀ k, 0 ≤ M k) (q : ℕ → ℕ) {C : ℕ → ℝ}
    (hC : ∀ k, 0 ≤ C k) (k : ℕ) : 0 ≤ spreadProfile M q C k := by
  have := hC 0
  have := hC (q k + 2)
  have := hM k
  have := inverseSquareSum_nonneg
  simp only [spreadProfile]
  positivity

/-- The spreading constants of a commutator are nonnegative for nonnegative pair sums. -/
theorem commutatorSpread_nonneg {growth : ℝ} (hgr : 0 ≤ growth) (dim : ℕ) {K : ℕ → ℝ}
    (hK : ∀ k, 0 ≤ K k) (k : ℕ) : 0 ≤ commutatorSpread growth dim K k := by
  have := hK 0
  have := hK k
  have := crossConst_nonneg growth dim k
  simp only [commutatorSpread]
  positivity

/-- The evolutions along segments from a sum of terms of range `r` and norm at most `J` to
perturbations with exponentially decaying terms spread local elements polynomially, uniformly. -/
theorem exists_heisenberg_spread (growth : ℝ) (hgr : 0 ≤ growth) (dim r : ℕ) {J μ : ℝ}
    (hJ : 0 ≤ J) (hμ : 0 < μ) :
    ∃ Mh : ℕ → ℝ, (∀ k, 0 ≤ Mh k) ∧ ∀ {A : Type} [CStarAlgebra A] {X : Type} [Fintype X]
      [DecidableEq X] (G : SiteGeometry X), G.growth = growth → G.dim = dim →
      ∀ {P : Finset X → StarSubalgebra ℂ A}, IsLocalNet P →
      ∀ {q : X → A}, (∀ x, IsSelfAdjoint (q x)) → (∀ x, ‖q x‖ ≤ J) → (∀ x, q x ∈ P (G.ball x r)) →
      ∀ (N : ℕ) (v : X → ℕ → A),
      (∀ x, ∀ n < N, IsSelfAdjoint (v x n) ∧ v x n ∈ P (G.ball x n) ∧
        ‖v x n‖ ≤ exp (-(μ * n))) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t u,
        IsSpreading P G u (heisenberg ((∑ x, q x) + s • ∑ x, ∑ n ∈ range N, v x n) t)
          (fun k => (1 + |t|) ^ k * Mh k) fun k => k := by
  set deg : ℕ → ℕ := fun k => dim + 2 + (k + dim) + dim + 2 with hdeg
  have hdecay : ∀ k : ℕ, ∃ b, 0 < b ∧
      ∀ n : ℕ, (1 + n : ℝ) ^ k * exp (-(μ / 2 * n)) ≤ b := fun k => by
    obtain ⟨b, hb, hbd⟩ := exists_one_add_pow_mul_exp_neg_le k (half_pos hμ)
    exact ⟨b, hb, fun n => le_trans (by gcongr; exact logDampedExponent_le_self (Nat.cast_nonneg n))
      (hbd n (Nat.cast_nonneg n))⟩
  choose A' hA'0 hA' using hdecay
  set α := μ / 4 with hα
  have hα0 : 0 < α := by positivity
  set Mb : ℕ → ℝ := fun k => J * (exp (2 * α * r) * (1 + r : ℝ) ^ deg k) + A' (deg k) with hMb
  have hMb0 : ∀ k, 0 ≤ Mb k := fun k => by have := hA'0 (deg k); positivity
  set Kh : ℕ → ℝ := fun k =>
    2 * growth * 2 ^ (dim + 2 + (k + dim)) * inverseSquareSum * Mb k with hKh
  have hI0 := inverseSquareSum_nonneg
  have hKh0 : ∀ k, 0 ≤ Kh k := fun k => by have := hMb0 k; positivity
  refine ⟨heisenbergSpread growth dim Kh α, fun k => ?_, ?_⟩
  · have := hKh0 k
    have := convConst_pos hgr (dim + 2 + (k + dim))
    have := crossConst_nonneg growth dim k
    simp only [heisenbergSpread, spreadVelocity]
    positivity
  intro A _ X _ _ G hG1 hG2 P hP q hq hqJ hqmem N v hv s hs t u
  subst hG1 hG2
  set rad : X ⊕ X × Fin N → ℕ := Sum.elim (fun _ => r) fun x => (x.2 : ℕ) with hrad
  set ctr : X ⊕ X × Fin N → X := Sum.elim id Prod.fst with hctr
  set h : X ⊕ X × Fin N → A := Sum.elim q fun x => s • v x.1 x.2 with hh
  have hsum : ∑ i, h i = (∑ x, q x) + s • ∑ x, ∑ n ∈ range N, v x n := by
    simp only [hh, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
      smul_sum]
    exact congrArg _ (sum_congr rfl fun x _ => Fin.sum_univ_eq_sum_range (fun n => s • v x n) N)
  rw [← hsum]
  refine isSpreading_heisenberg hP G hKh0 (S := fun i => G.ball (ctr i) (rad i)) (h := h)
    (b := fun k i => Mb k * exp (-(2 * α * rad i)) / (1 + rad i : ℝ) ^ deg k)
    ?_ ?_ ?_ hα0 ?_ t u
  · rintro (x | x)
    · exact hqmem x
    · show s • v x.1 x.2 ∈ P (G.ball x.1 x.2)
      rw [← Complex.coe_smul]
      exact SMulMemClass.smul_mem _ (hv x.1 x.2 x.2.2).2.1
  · rintro (x | x)
    · exact hq x
    · exact IsSelfAdjoint.smul (IsSelfAdjoint.all s) (hv x.1 x.2 x.2.2).1
  · intro k i
    rw [le_div_iff₀ (by positivity), hMb, add_mul]
    rcases i with x | x
    · refine le_add_of_le_of_nonneg ?_ (by have := hA'0 (deg k); positivity)
      simp only [hh, hrad, Sum.elim_inl]
      rw [mul_assoc J, mul_right_comm, ← exp_add, add_neg_cancel, exp_zero, one_mul]
      exact mul_le_mul_of_nonneg_right (hqJ x) (by positivity)
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      simp only [hh, hrad, Sum.elim_inr]
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      calc s * ‖v x.1 x.2‖ * (1 + (x.2 : ℕ) : ℝ) ^ deg k
          ≤ 1 * exp (-(μ * (x.2 : ℕ))) * (1 + (x.2 : ℕ) : ℝ) ^ deg k := by
            gcongr
            exacts [hs.2, (hv x.1 x.2 x.2.2).2.2]
        _ = (1 + (x.2 : ℕ) : ℝ) ^ deg k * exp (-(μ / 2 * (x.2 : ℕ))) *
            exp (-(2 * α * (x.2 : ℕ))) := by
          rw [one_mul, mul_assoc ((1 + (x.2 : ℕ) : ℝ) ^ deg k), ← exp_add, hα]
          ring_nf
        _ ≤ _ := by gcongr; exact hA' (deg k) x.2
  · intro k x y
    refine le_trans (pairSum_le_decayWeight G hα0.le (G.dim + 2 + (k + G.dim)) (Q := 2) (hMb0 k)
      (anchor := ctr) (rad := rad) (fun i => Finset.Subset.rfl) (fun x n => ?_) (fun i => le_rfl)
      x y) (le_of_eq (by simp only [hKh]; push_cast; ring))
    refine le_trans (Finset.card_le_card_of_injOn Sum.isLeft
      (fun i _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_) (le_of_eq Fintype.card_bool)
    rintro (a | a) ha (b | b) hb hab <;>
      simp only [hctr, hrad, Finset.coe_filter, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr,
        id_eq, Finset.mem_univ, true_and] at ha hb <;> simp at hab
    · rw [ha.1, hb.1]
    · rw [Prod.ext (ha.1.trans hb.1.symm) (Fin.ext (ha.2.trans hb.2.symm))]

section

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Type*} [CStarAlgebra A]
  {P : Finset X → StarSubalgebra ℂ A} {G : SiteGeometry X}

/-- The commutator of a sum of quasi-local elements, of profile linear in a strength, with a
quasi-local element is quasi-local with a profile linear in the strength. -/
theorem isQuasiLocal_commutator_sum (hP : IsLocalNet P) (htop : P Finset.univ = ⊤) {η : ℝ}
    (hη : 0 ≤ η) {a : X → A} {C : ℕ → ℝ} (hC : ∀ k, 0 ≤ C k)
    (ha : ∀ i, IsQuasiLocal P G i (a i) fun k => η * C k) {u : X} {b : A} {C' : ℕ → ℝ}
    (hb : IsQuasiLocal P G u b C') :
    IsQuasiLocal P G u (Complex.I • ((∑ i, a i) * b - b * ∑ i, a i)) fun k =>
      η * spreadProfile (commutatorSpread G.growth G.dim (generatorPairBound G.growth G.dim 1 C))
        (fun j => j + G.dim) C' k := by
  let T : A →+ A := AddMonoidHom.mulLeft (∑ i, a i) - AddMonoidHom.mulRight (∑ i, a i)
  have hQ1 : ∀ x : X, (univ.filter fun i : X => i = x).card ≤ 1 := fun x => by
    simp [Finset.filter_eq']
  have hspread := isSpreading_commutator_of_isQuasiLocal hP htop G (anchor := fun i : X => i)
    (Q := 1) hQ1 (fun k => mul_nonneg hη (hC k)) ha u
  have hMnn : ∀ k, 0 ≤ commutatorSpread G.growth G.dim
      (generatorPairBound G.growth G.dim 1 fun j => η * C j) k :=
    commutatorSpread_nonneg G.growth_nonneg _
      fun k => generatorPairBound_nonneg G.growth_nonneg fun j => mul_nonneg hη (hC j)
  have h := (hb.map hP htop (T := T) hMnn hspread).smul Complex.I
  simp only [Complex.norm_I, one_mul, T, AddMonoidHom.sub_apply, AddMonoidHom.coe_mulLeft,
    AddMonoidHom.coe_mulRight] at h
  refine h.mono fun k => le_of_eq ?_
  have e : commutatorSpread G.growth G.dim (generatorPairBound G.growth G.dim 1 fun j => η * C j) =
      fun k => η * commutatorSpread G.growth G.dim (generatorPairBound G.growth G.dim 1 C) k :=
    funext fun k => by
      rw [← commutatorSpread_smul]
      exact congrArg (commutatorSpread G.growth G.dim · k)
        (funext fun j => generatorPairBound_smul _ _ _ η C j)
  rw [e, spreadProfile_mul_left (fun _ => η)]

end

/-- **A gapped perturbed Hamiltonian of commuting terms, up to a unitary.** The terms have range
`r` and norm at most `J`, and each is at least a projection; the projections commute with one
another and with the terms. -/
theorem exists_flow_decomposition_of_le {growth : ℝ} (hgr : 0 ≤ growth) (dim r w : ℕ)
    {J μ γ : ℝ} (hJ : 0 ≤ J) (hμ : 0 < μ) (hγ : 0 < γ) :
    ∃ (B : ℝ) (CE : ℕ → ℝ), 0 ≤ B ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
        [CompleteSpace E] {X : Type} [Fintype X] [DecidableEq X] (G : SiteGeometry X),
        G.growth = growth → G.dim = dim →
        ∀ {P : Finset X → StarSubalgebra ℂ (E →L[ℂ] E)}, IsLocalNet P → P Finset.univ = ⊤ →
        ∀ {q : X → E →L[ℂ] E}, (∀ u, IsStarProjection (q u)) → ∀ hc : ∀ i j, Commute (q i) (q j),
        groundProjection q hc Finset.univ ≠ 0 →
        ∀ {h : X → E →L[ℂ] E}, (∀ u, IsSelfAdjoint (h u)) → (∀ u, ‖h u‖ ≤ J) →
        (∀ u, h u ∈ P (G.ball u r)) → (∀ i j, Commute (h i) (h j)) → (∀ i j, Commute (h i) (q j)) →
        (∀ u, q u ≤ h u) → ∀ (M : ℕ), 1 ≤ M →
        (∀ u, ∀ R ≤ M, ∀ a ∈ P (G.ball u R), ∃ c : ℂ,
          groundProjection q hc (G.ball u (R + w)) * a * groundProjection q hc (G.ball u (R + w))
            = c • groundProjection q hc (G.ball u (R + w))) →
        ∀ (N : ℕ) (v : X → ℕ → E →L[ℂ] E) (η : ℝ), 0 ≤ η → η ≤ 1 →
        (∀ u, ∀ n < N, IsSelfAdjoint (v u n) ∧ v u n ∈ P (G.ball u n) ∧
          ‖v u n‖ ≤ η * exp (-(μ * n))) →
        ∀ m : ℝ → ℝ, ContinuousOn m (Set.Icc 0 1) →
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          spectrum ℝ ((∑ u, h u) + s • ∑ u, ∑ n ∈ range N, v u n) ∩
            Set.Ioo (m s) (m s + γ) = ∅) →
        gapProjection (∑ u, h u) (m 0) = groundProjection q hc Finset.univ →
        ∃ (e : ℝ) (U W R : E →L[ℂ] E), U ∈ unitary (E →L[ℂ] E) ∧
          star U * ((∑ u, h u) + ∑ u, ∑ n ∈ range N, v u n) * U =
            (e : ℂ) • 1 + (∑ u, h u) + W + R ∧
          -((η * B) • ∑ u, h u) ≤ W ∧ W ≤ (η * B) • ∑ u, h u ∧
          IsSelfAdjoint W ∧ IsSelfAdjoint R ∧
          ∀ k, ‖R‖ ≤ Fintype.card X * (η * CE k) / (1 + M : ℝ) ^ k := by
  have hdecay : ∀ k : ℕ, ∃ b, 0 < b ∧ ∀ n : ℕ, (1 + n : ℝ) ^ k * exp (-(μ * n)) ≤ b :=
    fun k => by
    obtain ⟨b, hb, hbd⟩ := exists_one_add_pow_mul_exp_neg_le k hμ
    exact ⟨b, hb, fun n => le_trans (by gcongr; exact logDampedExponent_le_self (Nat.cast_nonneg n))
      (hbd n (Nat.cast_nonneg n))⟩
  choose A hA0 hA using hdecay
  obtain ⟨Wt, hWt, -, -, hWtmom, hWtF⟩ := exists_odd_filter_fourier_eq_neg_I_div hγ
  obtain ⟨g, hgc, -, -, hgmom, hg1, hgF⟩ := exists_even_kernel_fourier_eq_zero hγ
  have hWm := integrable_one_add_pow_mul_abs hWtmom
  have hgm := integrable_one_add_pow_mul_abs hgmom
  have hgI : Integrable g := by
    refine (hgmom 0).mono' hgc.aestronglyMeasurable (.of_forall fun t => ?_)
    simp
  have hI0 := inverseSquareSum_nonneg
  obtain ⟨Mh, hMh, hspreadH⟩ := exists_heisenberg_spread growth hgr dim r hJ hμ
  set Cv : ℕ → ℝ := fun k => 2 * A (k + 2) * inverseSquareSum with hCv
  set CD : ℕ → ℝ := fun k => (∫ t, (1 + |t|) ^ k * |Wt t|) * spreadProfile Mh (fun j => j) Cv k
    with hCD
  set MU := evolutionSpread growth dim (generatorPairBound growth dim 1 CD) 1 with hMUdef
  set Cq : ℕ → ℝ := fun k => 2 * J * (1 + r : ℝ) ^ k with hCq
  set C₁ := spreadProfile (commutatorSpread growth dim (generatorPairBound growth dim 1 Cv))
    (fun j => j + dim) Cq with hC₁
  set C₃ := spreadProfile (commutatorSpread growth dim (generatorPairBound growth dim 1 CD))
    (fun j => j + dim) Cq with hC₃
  set CΔ : ℕ → ℝ := fun k =>
    spreadProfile MU (fun j => j) (fun j => (∫ t, (1 + |t|) ^ (j + 1) * |g t|) *
      spreadProfile Mh (fun i => i) C₁ j +
      (∫ t, (1 + |t|) ^ j * |g t|) * spreadProfile Mh (fun i => i) Cv j) k +
    spreadProfile MU (fun j => j) C₃ k with hCΔ
  refine ⟨|6 * growth * (2 + w : ℝ) ^ dim * tailProfile CΔ (dim + 2) * inverseSquareSum|,
    fun k => 5 * tailProfile CΔ k, abs_nonneg _, ?_⟩
  intro E _ _ _ _ X _ _ G hG1 hG2 P hP htop q hq hc hne h hsa hJh hmem hhc hhq hle M hM hloc N v η
    hη0 hη1 hv m hm hgap hp0
  subst hG1 hG2
  set V := ∑ u, ∑ n ∈ range N, v u n with hV
  set H₀ := ∑ u, h u with hH₀def
  have h₀ : IsSelfAdjoint H₀ := isSelfAdjoint_sum _ fun u _ => hsa u
  have hVu : ∀ u, IsSelfAdjoint (∑ n ∈ range N, v u n) := fun u =>
    isSelfAdjoint_sum _ fun n hn => (hv u n (mem_range.1 hn)).1
  have hVsa : IsSelfAdjoint V := isSelfAdjoint_sum _ fun u _ => hVu u
  have hevol : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t u,
      IsSpreading P G u (heisenberg (H₀ + s • V) t) (fun k => (1 + |t|) ^ k * Mh k) fun k => k :=
    hspreadH G rfl rfl hP hsa hJh hmem N v fun x n hn => ⟨(hv x n hn).1, (hv x n hn).2.1,
      (hv x n hn).2.2.trans (mul_le_of_le_one_left (exp_pos _).le hη1)⟩
  have hCvq : ∀ u, IsQuasiLocal P G u (∑ n ∈ range N, v u n) fun k => η * Cv k := fun u =>
    isQuasiLocal_sum_exp_decay hP hη0 (Bd := fun k => A (k + 2)) (fun k n => hA (k + 2) n) N
      fun n hn => ⟨(hv u n hn).2.1, (hv u n hn).2.2⟩
  have hCv0 : ∀ k, 0 ≤ Cv k := fun k => by have := hA0 (k + 2); positivity
  have hsp0 : ∀ {C : ℕ → ℝ}, (∀ k, 0 ≤ C k) → ∀ k, 0 ≤ spreadProfile Mh (fun j => j) C k :=
    fun hC k => spreadProfile_nonneg hMh _ hC k
  have hCD0 : ∀ k, 0 ≤ CD k := fun k =>
    mul_nonneg (integral_nonneg fun t => by positivity) (hsp0 hCv0 k)
  have hDq : ∀ (u : X) (s : ℝ), IsQuasiLocal P G u
      (smearedEvolution Wt (H₀ + (max 0 (min s 1)) • V) (∑ n ∈ range N, v u n))
      fun k => η * CD k := fun u s => by
    have hs : max 0 (min s 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    refine ((hCvq u).smearedEvolution hP htop hWt hWm (isSelfAdjoint_segment h₀ hVsa _) hMh
      (fun t => hevol _ hs t u)).mono fun k => le_of_eq ?_
    rw [spreadProfile_smul]
    simp only [hCD]
    ring
  have hgen : ∀ s : ℝ, segmentGenerator Wt H₀ V s =
      ∑ u, smearedEvolution Wt (H₀ + (max 0 (min s 1)) • V) (∑ n ∈ range N, v u n) := fun s =>
    smearedEvolution_sum _ hWt (isSelfAdjoint_segment h₀ hVsa _) _
  have hQ1 : ∀ x : X, (univ.filter fun i : X => i = x).card ≤ 1 := fun x => by
    simp [Finset.filter_eq']
  have hpair0 : ∀ {C : ℕ → ℝ}, (∀ k, 0 ≤ C k) → ∀ k, 0 ≤ generatorPairBound G.growth G.dim 1 C k :=
    fun hC k => generatorPairBound_nonneg G.growth_nonneg hC
  obtain ⟨U, hU0, hUu, hU, hflow⟩ := exists_segmentFlow h₀ hVsa hWt hγ hWtF hm hgap
  have hMU : ∀ k, 0 ≤ MU k := fun k => by
    have := convConst_pos (G.growth_nonneg) (G.dim + 2 + (k + G.dim))
    have := crossConst_nonneg G.growth G.dim k
    simp only [hMUdef, evolutionSpread]
    positivity
  have hprop : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u,
      IsSpreading P G u (fun a => star (U s) * a * U s) MU fun k => k := fun s hs u =>
    isSpreading_propagator_of_isQuasiLocal hP htop G (anchor := fun i : X => i) (Q := 1) hQ1 hCD0
      (D := fun i s => smearedEvolution Wt (H₀ + (max 0 (min s 1)) • V) (∑ n ∈ range N, v i n))
      (fun i s => isSelfAdjoint_smearedEvolution Wt (isSelfAdjoint_segment h₀ hVsa _) (hVu i))
      (fun i => continuous_smearedEvolution hWt
        (continuous_const.add (((continuous_const.max (continuous_id.min continuous_const))).smul
          continuous_const)) (fun s => isSelfAdjoint_segment h₀ hVsa _) continuous_const)
      (fun i s => (hDq i s).mono fun k => mul_le_of_le_one_left (hCD0 k) hη1)
      (U := U) (s := 0) hU0 hUu
      (fun s => (hU s).congr_deriv (by simp only [generatorField, hgen s]))
      (by rw [sub_zero, abs_of_nonneg hs.1]; exact hs.2) u
  have hgap1 : spectrum ℝ (H₀ + V) ∩ Set.Ioo (m 1) (m 1 + γ) = ∅ := by
    simpa using hgap 1 (Set.right_mem_Icc.2 zero_le_one)
  set Y : X → E →L[ℂ] E := fun u =>
    star (U 1) * smearedEvolution g (H₀ + V) (h u + ∑ n ∈ range N, v u n) * U 1 with hY
  have hYsa : ∀ u, IsSelfAdjoint (Y u) := fun u => by
    have h' := (isSelfAdjoint_smearedEvolution g (h₀.add hVsa) ((hsa u).add (hVu u))).conjugate'
      (U 1)
    exact h'
  have hYp : ∀ u, Commute (Y u) (groundProjection q hc Finset.univ) := fun u =>
    commute_flowedTerm h₀ hVsa hgI hgF hgap1 (hUu 1) (by rw [hflow, hp0]) ((hsa u).add (hVu u))
  have hqp : ∀ u, Commute (h u) (groundProjection q hc Finset.univ) := fun u =>
    Finset.noncommProd_commute _ _ _ _ fun i _ => (Commute.one_right _).sub_right (hhq u i)
  have hqC : ∀ u, IsQuasiLocal P G u (h u) Cq := fun u =>
    isQuasiLocal_of_mem hP (hmem u) (hJh u)
  have hZ : ∀ u, IsQuasiLocal P G u (Y u - h u) fun k => η * CΔ k := fun u => by
    have h1 := isQuasiLocal_commutator_sum hP htop hη0 hCv0 hCvq (hqC u)
    have h3 := fun s (_ : s ∈ Set.Icc (0 : ℝ) 1) =>
      isQuasiLocal_commutator_sum hP htop hη0 hCD0 (fun i => hDq i s) (hqC u)
    simp only [← hgen] at h3
    refine (isQuasiLocal_flowedTerm_sub hP htop h₀ hVsa hgI hg1 hgm hMh hMU
      (fun t => by simpa using hevol 1 (Set.right_mem_Icc.2 zero_le_one) t u) hU0 hU
      (fun s hs => hprop s hs u) (Commute.sum_left _ _ _ fun i _ => hhc i u) h1 (hCvq u) h3).mono
      fun k => le_of_eq ?_
    simp only [hCΔ, hC₁, hC₃, spreadProfile_smul, mul_left_comm _ η, ← mul_add]
  have hCq0 : ∀ k, 0 ≤ Cq k := fun k => by positivity
  have hC₁0 : ∀ k, 0 ≤ C₁ k := spreadProfile_nonneg
    (commutatorSpread_nonneg G.growth_nonneg _ (hpair0 hCv0)) _ hCq0
  have hC₃0 : ∀ k, 0 ≤ C₃ k := spreadProfile_nonneg
    (commutatorSpread_nonneg G.growth_nonneg _ (hpair0 hCD0)) _ hCq0
  have hCΔ0 : ∀ k, 0 ≤ η * CΔ k := fun k => mul_nonneg hη0 <| add_nonneg
    (spreadProfile_nonneg hMU _ (fun j => add_nonneg
      (mul_nonneg (integral_nonneg fun t => by positivity) (hsp0 hC₁0 j))
      (mul_nonneg (integral_nonneg fun t => by positivity) (hsp0 hCv0 j))) k)
    (spreadProfile_nonneg hMU _ hC₃0 k)
  obtain ⟨e, W, R, hsum, hW1, hW2, hWsa, hRsa, hRbd⟩ :=
    exists_relBound_decomposition hP htop hq hc hne hM hloc
      (Z := fun u => Y u - h u) (fun u => (hYsa u).sub (hsa u))
      (fun u => (hYp u).sub_left (hqp u)) hCΔ0 hZ
  have hbound : (6 * G.growth * (2 + w : ℝ) ^ G.dim * (η * tailProfile CΔ (G.dim + 2)) *
      inverseSquareSum) • ∑ u, q u ≤ (η * |6 * G.growth * (2 + w : ℝ) ^ G.dim *
        tailProfile CΔ (G.dim + 2) * inverseSquareSum|) • ∑ u, h u := by
    refine (smul_le_smul_of_nonneg_right ?_ (sum_nonneg fun u _ => (hq u).nonneg)).trans
      (smul_le_smul_of_nonneg_left (sum_le_sum fun u _ => hle u) (mul_nonneg hη0 (abs_nonneg _)))
    calc _ = η * (6 * G.growth * (2 + w : ℝ) ^ G.dim * tailProfile CΔ (G.dim + 2) *
          inverseSquareSum) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) hη0
  refine ⟨e, U 1, W, R, hUu 1, ?_, ?_, ?_, hWsa, hRsa, fun k => ?_⟩
  · have hself : smearedEvolution g (H₀ + V) (H₀ + V) = H₀ + V := by
      rw [smearedEvolution_self, hg1, one_smul]
    calc star (U 1) * (H₀ + V) * U 1
        = star (U 1) * smearedEvolution g (H₀ + V) (∑ u, (h u + ∑ n ∈ range N, v u n)) * U 1 := by
          rw [sum_add_distrib, ← hH₀def, ← hV, hself]
      _ = ∑ u, Y u := by
          rw [smearedEvolution_sum _ hgI (h₀.add hVsa), mul_sum, sum_mul]
      _ = H₀ + ∑ u, (Y u - h u) := by rw [sum_sub_distrib, hH₀def]; abel
      _ = _ := by rw [hsum]; abel
  all_goals simp only [tailProfile_smul] at *
  · refine le_trans (neg_le_neg ?_) hW1
    exact hbound
  · exact hW2.trans hbound
  · refine (hRbd k).trans_eq ?_
    ring

/-- **A gapped perturbed commuting projector Hamiltonian, up to a unitary.** -/
theorem exists_flow_decomposition {growth : ℝ} (hgr : 0 ≤ growth) (dim r w : ℕ) {μ γ : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) :
    ∃ (B : ℝ) (CE : ℕ → ℝ), 0 ≤ B ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
        [CompleteSpace E] {X : Type} [Fintype X] [DecidableEq X] (G : SiteGeometry X),
        G.growth = growth → G.dim = dim →
        ∀ {P : Finset X → StarSubalgebra ℂ (E →L[ℂ] E)}, IsLocalNet P → P Finset.univ = ⊤ →
        ∀ {q : X → E →L[ℂ] E}, (∀ u, IsStarProjection (q u)) → ∀ hc : ∀ i j, Commute (q i) (q j),
        (∀ u, q u ∈ P (G.ball u r)) → groundProjection q hc Finset.univ ≠ 0 →
        ∀ (M : ℕ), 1 ≤ M →
        (∀ u, ∀ R ≤ M, ∀ a ∈ P (G.ball u R), ∃ c : ℂ,
          groundProjection q hc (G.ball u (R + w)) * a * groundProjection q hc (G.ball u (R + w))
            = c • groundProjection q hc (G.ball u (R + w))) →
        ∀ (N : ℕ) (v : X → ℕ → E →L[ℂ] E) (η : ℝ), 0 ≤ η → η ≤ 1 →
        (∀ u, ∀ n < N, IsSelfAdjoint (v u n) ∧ v u n ∈ P (G.ball u n) ∧
          ‖v u n‖ ≤ η * exp (-(μ * n))) →
        ∀ m : ℝ → ℝ, ContinuousOn m (Set.Icc 0 1) →
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          spectrum ℝ ((∑ u, q u) + s • ∑ u, ∑ n ∈ range N, v u n) ∩
            Set.Ioo (m s) (m s + γ) = ∅) →
        gapProjection (∑ u, q u) (m 0) = groundProjection q hc Finset.univ →
        ∃ (e : ℝ) (U W R : E →L[ℂ] E), U ∈ unitary (E →L[ℂ] E) ∧
          star U * ((∑ u, q u) + ∑ u, ∑ n ∈ range N, v u n) * U =
            (e : ℂ) • 1 + (∑ u, q u) + W + R ∧
          -((η * B) • ∑ u, q u) ≤ W ∧ W ≤ (η * B) • ∑ u, q u ∧
          IsSelfAdjoint W ∧ IsSelfAdjoint R ∧
          ∀ k, ‖R‖ ≤ Fintype.card X * (η * CE k) / (1 + M : ℝ) ^ k := by
  obtain ⟨B, CE, hB, h⟩ := exists_flow_decomposition_of_le hgr dim r w zero_le_one hμ hγ
  exact ⟨B, CE, hB, fun G h1 h2 _ hP htop _ hq hc hmem hne => h G h1 h2 hP htop hq hc hne
    (fun u => (hq u).isSelfAdjoint) (fun u => norm_projection_le_one (hq u)) hmem hc hc
    fun _ => le_rfl⟩

end LatticeDynamics
