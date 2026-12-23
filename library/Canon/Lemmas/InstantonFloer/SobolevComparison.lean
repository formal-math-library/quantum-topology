/-
Comparison of the covariant derivatives of two metrics and connections on a compact set.
-/
import Canon.Lemmas.InstantonFloer.CovDerivNatural
import Mathlib.Analysis.Matrix.Order

/-!
# Comparison of iterated covariant derivatives

For smooth metrics and connections `(G, A)` and `(G', A')` on an open set and a linear operator
`T` of order zero with smooth coefficients, each component of `∇'^l (T a)` is a combination with
smooth coefficients of the components of `∇^j a` for `j ≤ l`.  On a compact set the squared
lengths are equivalent to the sums of the squares of the components, so the squared length of
`∇'^l (T a)` is at most a constant times the sum of those of `∇^j a`.

## Main results

* `InstantonFloer.exists_isJetCombination`: the combinations.
* `InstantonFloer.exists_sum_sq_le_tensorLengthSq`: squares of components are bounded by lengths.
* `InstantonFloer.exists_tensorLengthSq_iterCovDeriv_le`: the comparison of lengths.
-/

open Matrix Filter Set
open scoped ContDiff Topology

noncomputable section

namespace InstantonFloer

variable {p p' : ℕ} {D : Set Coord} {G G' : Coord → Matrix (Fin 4) (Fin 4) ℝ}
  {A A' : Coord → Fin 4 → Fin 3 → ℝ}

/-- The operators on tensor fields that are combinations, with coefficients smooth on `D`, of the
components of the iterated covariant derivatives of order at most `l`. -/
inductive IsJetCombination (D : Set Coord) (G : Coord → Matrix (Fin 4) (Fin 4) ℝ)
    (A : Coord → Fin 4 → Fin 3 → ℝ) : ℕ → (TensorField p → Coord → ℝ) → Prop
  | component {l j : ℕ} (hj : j ≤ l) (idx : Fin (p + j) → Fin 4) (s : Fin 3) :
      IsJetCombination D G A l fun a r => iterCovDeriv G A a j r idx s
  | zero (l : ℕ) : IsJetCombination D G A l fun _ _ => 0
  | add {l : ℕ} {Φ Ψ : TensorField p → Coord → ℝ} :
      IsJetCombination D G A l Φ → IsJetCombination D G A l Ψ →
        IsJetCombination D G A l fun a r => Φ a r + Ψ a r
  | mul {l : ℕ} {Φ : TensorField p → Coord → ℝ} {c : Coord → ℝ} :
      ContDiffOn ℝ ∞ c D → IsJetCombination D G A l Φ →
        IsJetCombination D G A l fun a r => c r * Φ a r

/-- A finite sum of combinations is one. -/
theorem IsJetCombination.sum {l : ℕ} {ι : Type*} (t : Finset ι)
    {Φ : ι → TensorField p → Coord → ℝ} (h : ∀ i ∈ t, IsJetCombination D G A l (Φ i)) :
    IsJetCombination D G A l fun a r => ∑ i ∈ t, Φ i a r := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using IsJetCombination.zero l
  | insert i t hi ih =>
    simpa [Finset.sum_insert hi] using (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A combination of order `l` is one of every higher order. -/
theorem IsJetCombination.succ {l : ℕ} {Φ : TensorField p → Coord → ℝ}
    (h : IsJetCombination D G A l Φ) : IsJetCombination D G A (l + 1) Φ := by
  induction h with
  | component hj idx s => exact .component (hj.trans (Nat.le_succ _)) idx s
  | zero => exact .zero _
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul hc _ h₁ => exact h₁.mul hc

/-- The cross product of a smooth field with a combination is a combination. -/
theorem isJetCombination_cross {l : ℕ} {u : Coord → Fin 3 → ℝ}
    (hu : ∀ s, ContDiffOn ℝ ∞ (fun x => u x s) D) {v : TensorField p → Coord → Fin 3 → ℝ}
    (hv : ∀ s, IsJetCombination D G A l fun a r => v a r s) (s : Fin 3) :
    IsJetCombination D G A l fun a r => crossProduct (u r) (v a r) s := by
  have hsub : ∀ i j i' j',
      IsJetCombination D G A l fun a r => u r i * v a r j + (-u r i') * v a r j' :=
    fun i j i' j' => ((hv j).mul (hu i)).add ((hv j').mul (hu i').neg)
  fin_cases s <;> simp only [cross_apply, sub_eq_add_neg, ← neg_mul]
  · exact hsub 1 2 2 1
  · exact hsub 2 0 0 2
  · exact hsub 0 1 1 0

/-- On the fields that are smooth on `D`, a derivative of a combination of order `l` is one of
order `l + 1`. -/
theorem IsJetCombination.exists_partialDeriv (hD : IsOpen D)
    (hG : ∀ a b, ContDiffOn ℝ ∞ (fun x => G x a b) D) (hpos : ∀ x ∈ D, (G x).PosDef)
    (hA : ∀ μ s, ContDiffOn ℝ ∞ (fun x => A x μ s) D) {l : ℕ}
    {Φ : TensorField p → Coord → ℝ} (h : IsJetCombination D G A l Φ) (μ : Fin 4) :
    ∃ Ψ, IsJetCombination D G A (l + 1) Ψ ∧ ∀ a : TensorField p,
      (∀ idx, ContDiffOn ℝ ∞ (fun x => a x idx) D) →
        ContDiffOn ℝ ∞ (Φ a) D ∧ ∀ r ∈ D, partialDeriv μ (Φ a) r = Ψ a r := by
  induction h with
  | @component j hj idx s =>
    refine ⟨fun a r => iterCovDeriv G A a (j + 1) r (Fin.cons μ idx) s +
        ((-1) * crossProduct (A r μ) (iterCovDeriv G A a j r idx) s +
          ∑ t, ∑ ρ, christoffel G r μ (idx t) ρ *
            iterCovDeriv G A a j r (Function.update idx t ρ) s), ?_, fun a ha => ?_⟩
    · refine (IsJetCombination.component (Nat.succ_le_succ hj) _ s).add (IsJetCombination.add ?_ ?_)
      · exact (isJetCombination_cross (hA μ)
          (fun u => .component (hj.trans (Nat.le_succ l)) idx u) s).mul contDiffOn_const
      · exact IsJetCombination.sum _ fun t _ => IsJetCombination.sum _ fun ρ _ =>
          (IsJetCombination.component (hj.trans (Nat.le_succ l)) _ s).mul
            (contDiffOn_christoffel hD hG hpos _ _ _)
    · have hd := contDiffOn_iterCovDeriv hD hG hpos hA ha j idx
      refine ⟨contDiffOn_pi.1 hd s, fun r hr => ?_⟩
      rw [← partialDeriv_component (differentiableAt_of_contDiffOn hD hd hr)]
      simp only [iterCovDeriv, covDeriv, Fin.cons_zero, Fin.tail_cons, Fin.cons_succ,
        Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      ring_nf
      exact (sub_add_cancel _ _).symm
  | zero =>
    exact ⟨_, .zero _, fun a _ => ⟨contDiffOn_const, fun r _ => by simp [partialDeriv]⟩⟩
  | add _ _ ihΦ ihΨ =>
    obtain ⟨Φ', hΦ', hΦ⟩ := ihΦ
    obtain ⟨Ψ', hΨ', hΨ⟩ := ihΨ
    refine ⟨_, hΦ'.add hΨ', fun a ha => ⟨(hΦ a ha).1.add (hΨ a ha).1, fun r hr => ?_⟩⟩
    change partialDeriv μ (fun x => _ + _) r = _
    rw [← (hΦ a ha).2 r hr, ← (hΨ a ha).2 r hr, partialDeriv,
      fderiv_fun_add (differentiableAt_of_contDiffOn hD (hΦ a ha).1 hr)
        (differentiableAt_of_contDiffOn hD (hΨ a ha).1 hr)]
    rfl
  | @mul Φ c hc hΦ₀ ihΦ =>
    obtain ⟨Φ', hΦ', hΦ⟩ := ihΦ
    refine ⟨_, (hΦ₀.succ.mul (contDiffOn_partialDeriv hD hc μ)).add (hΦ'.mul hc),
      fun a ha => ⟨hc.mul (hΦ a ha).1, fun r hr => ?_⟩⟩
    rw [← (hΦ a ha).2 r hr, partialDeriv_mul (differentiableAt_of_contDiffOn hD hc hr)
      (differentiableAt_of_contDiffOn hD (hΦ a ha).1 hr)]

/-- A linear operator of order zero with coefficients smooth on `D`. -/
def IsSmoothOperator (D : Set Coord) (T : TensorField p → TensorField p') : Prop :=
  ∃ c : (Fin p' → Fin 4) → Fin 3 → (Fin p → Fin 4) → Fin 3 → Coord → ℝ,
    (∀ u t u' t', ContDiffOn ℝ ∞ (c u t u' t') D) ∧
      ∀ a, ∀ r ∈ D, ∀ u t, T a r u t = ∑ u', ∑ t', c u t u' t' r * a r u' t'

/-- The identity is a smooth operator. -/
theorem isSmoothOperator_id (D : Set Coord) :
    IsSmoothOperator (p := p) (p' := p) D fun a => a := by
  classical
  refine ⟨fun u t u' t' _ => if u = u' ∧ t = t' then 1 else 0,
    fun _ _ _ _ => contDiffOn_const, fun a r _ u t => ?_⟩
  simp only [ite_mul, one_mul, zero_mul, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_const_zero]

/-- The components of `∇'^l (T a)` are combinations of those of `∇^j a`, `j ≤ l`. -/
theorem exists_isJetCombination (hD : IsOpen D) (hG : ∀ a b, ContDiffOn ℝ ∞ (fun x => G x a b) D)
    (hpos : ∀ x ∈ D, (G x).PosDef) (hA : ∀ μ s, ContDiffOn ℝ ∞ (fun x => A x μ s) D)
    (hG' : ∀ a b, ContDiffOn ℝ ∞ (fun x => G' x a b) D) (hpos' : ∀ x ∈ D, (G' x).PosDef)
    (hA' : ∀ μ s, ContDiffOn ℝ ∞ (fun x => A' x μ s) D) {T : TensorField p → TensorField p'}
    (hT : IsSmoothOperator D T) (l : ℕ) (idx : Fin (p' + l) → Fin 4) (s : Fin 3) :
    ∃ Φ, IsJetCombination D G A l Φ ∧ ∀ a : TensorField p,
      (∀ idx, ContDiffOn ℝ ∞ (fun x => a x idx) D) →
        ∀ r ∈ D, iterCovDeriv G' A' (T a) l r idx s = Φ a r := by
  obtain ⟨c, hc, hTc⟩ := hT
  induction l generalizing s with
  | zero =>
    exact ⟨fun a r => ∑ u', ∑ t', c idx s u' t' r * iterCovDeriv G A a 0 r u' t',
      .sum _ fun u' _ => .sum _ fun t' _ => (IsJetCombination.component (j := 0) le_rfl u' t').mul
        (hc _ _ _ _), fun a _ r hr => hTc a r hr idx s⟩
  | succ l ih =>
    choose Φ hΦ hΦ' using fun (u : Fin (p' + l) → Fin 4) (t : Fin 3) => ih u t
    choose D₁ hD₁ hD₁' using fun (u : Fin (p' + l) → Fin 4) (t : Fin 3) (μ : Fin 4) =>
      (hΦ u t).exists_partialDeriv hD hG hpos hA μ
    refine ⟨fun a r => D₁ (Fin.tail idx) s (idx 0) a r +
        (crossProduct (A' r (idx 0)) (fun t => Φ (Fin.tail idx) t a r) s +
          (-1) * ∑ t, ∑ ρ, christoffel G' r (idx 0) (idx t.succ) ρ *
            Φ (Function.update (Fin.tail idx) t ρ) s a r), ?_, fun a ha r hr => ?_⟩
    · refine (hD₁ _ _ _).add (IsJetCombination.add ?_ ?_)
      · exact isJetCombination_cross (hA' _) (v := fun a r t => Φ (Fin.tail idx) t a r)
          (fun t => (hΦ _ t).succ) s
      · exact (IsJetCombination.sum _ fun t _ => IsJetCombination.sum _ fun ρ _ =>
          (hΦ _ _).succ.mul (contDiffOn_christoffel hD hG' hpos' _ _ _)).mul contDiffOn_const
    · have hTa : ∀ u, ContDiffOn ℝ ∞ (fun x => T a x u) D := fun u =>
        contDiffOn_pi.2 fun t => (ContDiffOn.sum fun u' _ => ContDiffOn.sum fun t' _ =>
          (hc u t u' t').mul (contDiffOn_pi.1 (ha u') t')).congr fun x hx => hTc a x hx u t
      have hd := contDiffOn_iterCovDeriv hD hG' hpos' hA' hTa l (Fin.tail idx)
      have hev : (fun x => iterCovDeriv G' A' (T a) l x (Fin.tail idx) s) =ᶠ[𝓝 r]
          Φ (Fin.tail idx) s a := by
        filter_upwards [hD.mem_nhds hr] with x hx using hΦ' _ _ a ha x hx
      simp only [iterCovDeriv, covDeriv, Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [partialDeriv_component (differentiableAt_of_contDiffOn hD hd hr), partialDeriv,
        hev.fderiv_eq, ← partialDeriv, (hD₁' _ _ _ a ha).2 r hr,
        show iterCovDeriv G' A' (T a) l r (Fin.tail idx) = fun t => Φ (Fin.tail idx) t a r from
          funext fun t => hΦ' _ t a ha r hr]
      simp only [hΦ' _ _ a ha r hr, neg_one_mul, add_assoc, sub_eq_add_neg]
      rfl

/-- On a compact set a combination is bounded by the squares of the components it combines. -/
theorem IsJetCombination.exists_sq_le {K : Set Coord} (hK : IsCompact K) (hKD : K ⊆ D) {l : ℕ}
    {Φ : TensorField p → Coord → ℝ} (h : IsJetCombination D G A l Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ∀ r ∈ K, Φ a r ^ 2 ≤
      C * ∑ j ∈ Finset.range (l + 1), ∑ idx, ∑ s, iterCovDeriv G A a j r idx s ^ 2 := by
  induction h with
  | @component j hj idx s =>
    refine ⟨1, zero_le_one, fun a r _ => ?_⟩
    rw [one_mul]
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
    exact le_trans (Finset.single_le_sum (fun t _ => sq_nonneg (iterCovDeriv G A a j r idx t))
      (Finset.mem_univ s)) (Finset.single_le_sum (f := fun u => ∑ t,
        iterCovDeriv G A a j r u t ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ idx))
  | zero => exact ⟨0, le_rfl, fun a r _ => by simp⟩
  | add _ _ ihΦ ihΨ =>
    obtain ⟨C, hC, hΦ⟩ := ihΦ
    obtain ⟨E, hE, hΨ⟩ := ihΨ
    refine ⟨2 * (C + E), by positivity, fun a r hr => ?_⟩
    refine add_sq_le.trans ?_
    nlinarith [hΦ a r hr, hΨ a r hr]
  | @mul Φ c hc _ ih =>
    obtain ⟨C, hC, hΦ⟩ := ih
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.continuousOn.mono hKD)
    refine ⟨M ^ 2 * C, by positivity, fun a r hr => ?_⟩
    rw [mul_pow, mul_assoc]
    refine mul_le_mul ?_ (hΦ a r hr) (sq_nonneg _) (sq_nonneg _)
    have := hM r hr
    rw [Real.norm_eq_abs] at this
    nlinarith [sq_abs (c r), abs_nonneg (c r)]

/-! ### Lengths and components -/

open scoped MatrixOrder in
/-- In a positive metric the squared length is nonnegative and vanishes only at zero. -/
theorem tensorLengthSq_eq_sum_sq {q : ℕ} {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.PosDef) :
    ∃ M : Matrix (Fin 4) (Fin 4) ℝ, IsUnit M.det ∧ ∀ v : (Fin q → Fin 4) → Fin 3 → ℝ,
      tensorLengthSq g v = ∑ k : Fin q → Fin 4, ∑ s,
        (∑ idx : Fin q → Fin 4, (∏ t, M (k t) (idx t)) * v idx s) ^ 2 := by
  obtain ⟨M, hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hg.inv.posSemidef.nonneg
  have hMM : g⁻¹ = Mᵀ * M := by
    rw [hM, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨M, isUnit_iff_ne_zero.2 fun h0 => hg.inv.det_pos.ne' (by simp [hMM, h0]), fun v => ?_⟩
  have hentry : ∀ a b, g⁻¹ a b = ∑ k, M k a * M k b := fun a b => by
    rw [hMM]
    rfl
  let F : (Fin q → Fin 4) → Fin 3 → (Fin q → Fin 4) → (Fin q → Fin 4) → ℝ := fun k s i i' =>
    (∏ t, M (k t) (i t)) * v i s * ((∏ t, M (k t) (i' t)) * v i' s)
  calc tensorLengthSq g v = ∑ i, ∑ i', ∑ k, ∑ s, F k s i i' := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
        simp only [hentry, Fintype.prod_sum, Finset.prod_mul_distrib, dotProduct,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => by
          simp only [F]; ring
    _ = ∑ i, ∑ k, ∑ i', ∑ s, F k s i i' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ s, ∑ i', F k s i i' := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ s, ∑ i, ∑ i', F k s i i' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp only [F, pow_two, Finset.sum_mul_sum]

/-- In a positive metric a squared length is nonnegative. -/
theorem tensorLengthSq_nonneg {q : ℕ} {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.PosDef)
    (v : (Fin q → Fin 4) → Fin 3 → ℝ) : 0 ≤ tensorLengthSq g v := by
  obtain ⟨M, -, hM⟩ := tensorLengthSq_eq_sum_sq (q := q) hg
  rw [hM]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- In a positive metric the squared length of a nonzero tensor is positive. -/
theorem tensorLengthSq_pos {q : ℕ} {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.PosDef)
    {v : (Fin q → Fin 4) → Fin 3 → ℝ} (hv : v ≠ 0) : 0 < tensorLengthSq g v := by
  obtain ⟨M, hdet, hM⟩ := tensorLengthSq_eq_sum_sq (q := q) hg
  refine (tensorLengthSq_nonneg hg v).lt_of_ne fun h0 => hv ?_
  rw [hM, eq_comm] at h0
  have h1 : ∀ (k : Fin q → Fin 4) (s : Fin 3), ∑ idx : Fin q → Fin 4, (∏ t, M (k t) (idx t)) * v idx s = 0 := fun k s =>
    pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).1 h0 k (Finset.mem_univ k)) s (Finset.mem_univ s))
  funext idx s
  have key : ∀ i : Fin q → Fin 4, ∑ k : Fin q → Fin 4,
      (∏ t, M⁻¹ (idx t) (k t)) * ∏ t, M (k t) (i t) = if idx = i then 1 else 0 := by
    intro i
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun t j => M⁻¹ (idx t) j * M j (i t)]
    have e : ∀ t, ∑ j, M⁻¹ (idx t) j * M j (i t) = if idx t = i t then 1 else 0 := fun t => by
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply]
    simp only [e, Finset.prod_boole, Finset.mem_univ, forall_true_left, funext_iff]
  calc v idx s = ∑ k : Fin q → Fin 4, (∏ t, M⁻¹ (idx t) (k t)) *
      ∑ i : Fin q → Fin 4, (∏ t, M (k t) (i t)) * v i s := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => show _ = (if idx = i then (1 : ℝ)
          else 0) * v i s by rw [← key i, Finset.sum_mul]; simp only [mul_assoc]]
        simp
    _ = 0 := by simp [h1]

/-- The squared length is homogeneous of degree two. -/
theorem tensorLengthSq_smul {q : ℕ} (g : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ)
    (v : (Fin q → Fin 4) → Fin 3 → ℝ) : tensorLengthSq g (c • v) = c ^ 2 * tensorLengthSq g v := by
  simp only [tensorLengthSq, Pi.smul_apply, smul_dotProduct, dotProduct_smul, Finset.mul_sum,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The squared length is continuous in the point and the tensor. -/
theorem continuousOn_tensorLengthSq {q : ℕ} (hG : ∀ a b, ContDiffOn ℝ ∞ (fun x => G x a b) D)
    (hpos : ∀ x ∈ D, (G x).PosDef) :
    ContinuousOn (fun z : Coord × ((Fin q → Fin 4) → Fin 3 → ℝ) => tensorLengthSq (G z.1) z.2)
      (D ×ˢ univ) := by
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun i' _ => ?_
  refine (continuousOn_finsetProd _ fun t _ => ((contDiffOn_inv_entry hG
    (fun x hx => (hpos x hx).det_pos.ne') _ _).continuousOn.comp continuous_fst.continuousOn
      fun z hz => hz.1)).mul (Continuous.continuousOn ?_)
  exact ((continuous_apply i).comp continuous_snd).dotProduct
    ((continuous_apply i').comp continuous_snd)

/-- On a compact set the squares of the components are bounded by the squared lengths. -/
theorem exists_sum_sq_le_tensorLengthSq {q : ℕ}
    (hG : ∀ a b, ContDiffOn ℝ ∞ (fun x => G x a b) D) (hpos : ∀ x ∈ D, (G x).PosDef)
    {K : Set Coord} (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ K, ∀ v : (Fin q → Fin 4) → Fin 3 → ℝ,
      ∑ idx, ∑ s, v idx s ^ 2 ≤ C * tensorLengthSq (G r) v := by
  let S : Set (Coord × ((Fin q → Fin 4) → Fin 3 → ℝ)) := K ×ˢ Metric.sphere 0 1
  have hpos' : ∀ z ∈ S, 0 < tensorLengthSq (G z.1) z.2 := fun z hz =>
    tensorLengthSq_pos (hpos _ (hKD hz.1)) fun h0 => by simpa [h0] using hz.2
  have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
  obtain ⟨m, hm0, hm⟩ : ∃ m > 0, ∀ z ∈ S, m ≤ tensorLengthSq (G z.1) z.2 := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hS.exists_isMinOn hne
        ((continuousOn_tensorLengthSq hG hpos).mono (prod_mono hKD (subset_univ _)))
      exact ⟨_, hpos' z₀ hz₀, fun z hz => hmin hz⟩
  refine ⟨(Fintype.card (Fin q → Fin 4) * 3 : ℕ) / m, by positivity, fun r hr v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp [tensorLengthSq]
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 := hm (r, ‖v‖⁻¹ • v) ⟨hr, by simp [norm_smul, inv_mul_cancel₀ hn.ne']⟩
  rw [tensorLengthSq_smul] at h1
  have h2 : ‖v‖ ^ 2 ≤ tensorLengthSq (G r) v / m := by
    rw [le_div_iff₀ hm0]
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖v‖)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, one_mul] at h3
    exact h3
  have h4 : ∀ idx s, v idx s ^ 2 ≤ ‖v‖ ^ 2 := fun idx s => by
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_pi_norm (v idx) s).trans (norm_le_pi_norm v idx)) 2
  calc ∑ idx, ∑ s, v idx s ^ 2 ≤ ∑ _idx : Fin q → Fin 4, ∑ _s : Fin 3, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun idx _ => Finset.sum_le_sum fun s _ => h4 idx s
    _ = (Fintype.card (Fin q → Fin 4) * 3 : ℕ) * ‖v‖ ^ 2 := by simp; ring
    _ ≤ (Fintype.card (Fin q → Fin 4) * 3 : ℕ) * (tensorLengthSq (G r) v / m) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = _ := by ring

/-- On a compact set the squared lengths are bounded by the squares of the components. -/
theorem exists_tensorLengthSq_le_sum_sq {q : ℕ}
    (hG : ∀ a b, ContDiffOn ℝ ∞ (fun x => G x a b) D) (hpos : ∀ x ∈ D, (G x).PosDef)
    {K : Set Coord} (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ K, ∀ v : (Fin q → Fin 4) → Fin 3 → ℝ,
      tensorLengthSq (G r) v ≤ C * ∑ idx, ∑ s, v idx s ^ 2 := by
  have hb : ∀ i i' : Fin q → Fin 4, ∃ M, ∀ r ∈ K, ‖∏ t, (G r)⁻¹ (i t) (i' t)‖ ≤ M :=
    fun i i' => hK.exists_bound_of_continuousOn ((continuousOn_finsetProd _ fun t _ =>
      (contDiffOn_inv_entry hG (fun x hx => (hpos x hx).det_pos.ne') _ _).continuousOn).mono hKD)
  choose M hM using hb
  refine ⟨∑ i, ∑ i', |M i i'|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    abs_nonneg _, fun r hr v => ?_⟩
  simp only [tensorLengthSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  refine mul_le_mul (((Real.norm_eq_abs _).ge.trans (hM i i' r hr)).trans (le_abs_self _)) ?_
    (abs_nonneg _) (abs_nonneg _)
  have hle : ∀ j : Fin q → Fin 4, ∑ s, v j s ^ 2 ≤ ∑ idx, ∑ s, v idx s ^ 2 := fun j =>
    Finset.single_le_sum (f := fun idx => ∑ s, v idx s ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hi := hle i
  have hi' := hle i'
  have h := Finset.abs_sum_le_sum_abs (fun s => v i s * v i' s) Finset.univ
  have h2 : ∑ s, |v i s * v i' s| ≤ ∑ s, (v i s ^ 2 + v i' s ^ 2) / 2 :=
    Finset.sum_le_sum fun s _ => by
      rw [abs_mul, ← sq_abs (v i s), ← sq_abs (v i' s)]
      nlinarith [sq_nonneg (|v i s| - |v i' s|)]
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h2
  rw [dotProduct]
  linarith

/-- On a compact set the squared length of `∇'^l (T a)` is at most a constant times the sum of
the squared lengths of `∇^j a`, `j ≤ l`. -/
theorem exists_tensorLengthSq_iterCovDeriv_le (hD : IsOpen D)
    (hG : ∀ a b, ContDiffOn ℝ ∞ (fun x => G x a b) D) (hpos : ∀ x ∈ D, (G x).PosDef)
    (hA : ∀ μ s, ContDiffOn ℝ ∞ (fun x => A x μ s) D)
    (hG' : ∀ a b, ContDiffOn ℝ ∞ (fun x => G' x a b) D) (hpos' : ∀ x ∈ D, (G' x).PosDef)
    (hA' : ∀ μ s, ContDiffOn ℝ ∞ (fun x => A' x μ s) D) {T : TensorField p → TensorField p'}
    (hT : IsSmoothOperator D T) {K : Set Coord} (hK : IsCompact K) (hKD : K ⊆ D) (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : TensorField p, (∀ idx, ContDiffOn ℝ ∞ (fun x => a x idx) D) →
      ∀ r ∈ K, tensorLengthSq (G' r) (iterCovDeriv G' A' (T a) l r) ≤
        C * ∑ j ∈ Finset.range (l + 1), tensorLengthSq (G r) (iterCovDeriv G A a j r) := by
  choose Φ hΦ hΦ' using fun (idx : Fin (p' + l) → Fin 4) (s : Fin 3) =>
    exists_isJetCombination hD hG hpos hA hG' hpos' hA' hT l idx s
  choose C hC hC' using fun idx s => (hΦ idx s).exists_sq_le hK hKD
  choose E hE hE' using fun j =>
    exists_sum_sq_le_tensorLengthSq (q := p + j) hG hpos hK hKD
  obtain ⟨M, hM0, hM⟩ := exists_tensorLengthSq_le_sum_sq (q := p' + l) hG' hpos' hK hKD
  refine ⟨M * ((∑ idx, ∑ s, C idx s) * ∑ j ∈ Finset.range (l + 1), E j),
    mul_nonneg hM0 (mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hC _ _)
      (Finset.sum_nonneg fun j _ => hE j)), fun a ha r hr => (hM r hr _).trans ?_⟩
  simp only [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hM0
  have hN : ∑ j ∈ Finset.range (l + 1), ∑ u, ∑ t, iterCovDeriv G A a j r u t ^ 2 ≤
      (∑ j ∈ Finset.range (l + 1), E j) *
        ∑ j ∈ Finset.range (l + 1), tensorLengthSq (G r) (iterCovDeriv G A a j r) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => (hE' j r hr _).trans
      (mul_le_mul_of_nonneg_left ?_ (hE j))
    exact Finset.single_le_sum (f := fun j => tensorLengthSq (G r) (iterCovDeriv G A a j r))
      (fun j _ => tensorLengthSq_nonneg (hpos r (hKD hr)) _) hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hN
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hC _ _))
  simp only [Finset.sum_mul (Finset.univ)]
  refine Finset.sum_le_sum fun idx _ => Finset.sum_le_sum fun s _ => ?_
  rw [hΦ' idx s a ha r (hKD hr)]
  exact hC' idx s a r hr

end InstantonFloer
