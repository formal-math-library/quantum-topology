/-
Lines of vector bundles of rank two on finite covers of a curve.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.CoverDegree
import Canon.Lemmas.FurtherProofs.SemistableCriterion.LineDegree
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Binary forms

The binary forms of degree `N` in the vectors of a vector bundle of rank two are a vector bundle of
rank `N + 1`, and `N + 1` times `N / 2` times its degree. So for large `N` it has a line of almost
`N` times the slope. Over a splitting field its form is a product of `N` linear forms, which are
lines of the inverse image of the bundle, and one of these has almost the slope.

## Main definitions

* `CurveField.HasLine`: lines on finite extensions.

## Main results

* `CurveField.hasLine_of_finrank_eq_two`: lines of almost the slope.
-/

open AlgebraicSet Module Polynomial TensorProduct

universe u

namespace CurveField

/-- **The triangular basis of the binary forms** of degree `N`: the products of powers of two linear
forms. -/
theorem exists_binaryForm_basis {K : Type*} [Field K] (N : ℕ) {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (c : K) :
    ∃ m : Basis (Fin (N + 1)) K (degreeLT K (N + 1)),
      (∀ i, (m i : K[X]) = C (α ^ (N - i) * β ^ (i : ℕ)) * (X + C c) ^ (i : ℕ)) ∧
      (degreeLT.basis K (N + 1)).det m = (α * β) ^ ∑ i ∈ Finset.range (N + 1), i := by
  have hw : ∀ i : Fin (N + 1), IsUnit (α ^ (N - i) * β ^ (i : ℕ)) := fun i =>
    (mul_ne_zero (pow_ne_zero _ hα) (pow_ne_zero _ hβ)).isUnit
  refine ⟨((degreeLT.basis K (N + 1)).isUnitSMul hw).map (taylorLinearEquiv c (N + 1)), fun i => ?_,
    ?_⟩
  · rw [Basis.map_apply, Basis.isUnitSMul_apply, map_smul, Submodule.coe_smul, smul_eq_C_mul,
      show (taylorLinearEquiv c (N + 1) (degreeLT.basis K (N + 1) i) : K[X]) =
        taylor c (degreeLT.basis K (N + 1) i) from rfl, degreeLT.basis_val, taylor_X_pow]
  · rw [show ⇑(((degreeLT.basis K (N + 1)).isUnitSMul hw).map (taylorLinearEquiv c (N + 1))) =
      (taylorLinearEquiv c (N + 1)).toLinearMap ∘ (degreeLT.basis K (N + 1)).isUnitSMul hw from rfl,
      Basis.det_comp, det_taylorLinearEquiv_toLinearMap, Basis.det_isUnitSMul, one_mul,
      Fin.prod_univ_eq_prod_range (fun i => α ^ (N - i) * β ^ i), Finset.prod_mul_distrib,
      ← Finset.prod_range_reflect, ← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [mul_pow, show N - (N + 1 - 1 - i) = i by omega]

/-- **A binary form of degree `N` over a splitting field** is a product of `N` linear forms. -/
theorem exists_linear_factors {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {f : K[X]}
    (hf : f ≠ 0) {N : ℕ} (hN : f.natDegree ≤ N) (hs : (f.map (algebraMap K K')).Splits) :
    ∃ (a : K') (c d : Fin N → K'), a ≠ 0 ∧ (∀ i, c i ≠ 0 ∨ d i ≠ 0) ∧
      ∀ s t : K', s ≠ 0 → s ^ N * aeval (t / s) f = a * ∏ i, (c i * s + d i * t) := by
  set F := f.map (algebraMap K K')
  set l := F.roots.toList with hl
  have hcard : l.length ≤ N := by
    rwa [Multiset.length_toList, ← hs.natDegree_eq_card_roots, natDegree_map]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hcard
  have hx : ∀ z : K', aeval z f = F.leadingCoeff * ∏ i : Fin l.length, (z - l[i]) := fun z => by
    have h1 := Fin.prod_univ_fun_getElem l fun x => z - x
    rw [← Multiset.prod_coe, ← Multiset.map_coe, hl, Multiset.coe_toList] at h1
    rw [← eval_map_algebraMap, hs.eval_eq_prod_roots, ← h1]
    rfl
  refine ⟨F.leadingCoeff, Fin.append (fun i => -l[i]) fun _ => 1,
    Fin.append (fun _ => 1) fun _ => 0, leadingCoeff_ne_zero.2
      ((Polynomial.map_ne_zero_iff (algebraMap K K').injective).2 hf),
    fun i => ?_, fun s t hs0 => ?_⟩
  · induction i using Fin.addCases with
    | left i => simp
    | right i => simp
  · have h1 : ∀ i : Fin l.length, -l[i] * s + t = s * (t / s - l[i]) := fun i => by
      field_simp
      ring
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, one_mul, zero_mul, add_zero,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1, Finset.prod_mul_distrib]
    rw [hx, pow_add]
    ring

section Form

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : Type*} [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V] {L : Place k K → Submodule k V}

/-- **Triangular bases** of the lattices of a bundle of rank two. -/
theorem exists_triangular (hL : IsLatticeFamily L) (e : Basis (Fin 2) K V) (x : Place k K) :
    ∃ (b : Basis (Fin 2) K V) (α β c : K), α ≠ 0 ∧ β ≠ 0 ∧ L x = basisLattice b x ∧
      b 0 = α • e 0 ∧ b 1 = β • (e 1 + c • e 0) ∧
      (L x = basisLattice e x → α = 1 ∧ β = 1 ∧ c = 0) := by
  have : FiniteDimensional K V := .of_basis e
  by_cases hx : L x = basisLattice e x
  · exact ⟨e, 1, 1, 0, one_ne_zero, one_ne_zero, hx, by simp, by simp, fun _ => ⟨rfl, rfl, rfl⟩⟩
  have h1 : finrank K (K ∙ e 0) = 1 := finrank_span_singleton (e.ne_zero 0)
  have h2 : finrank K (V ⧸ (K ∙ e 0)) = 1 := by
    have := Submodule.finrank_quotient_add_finrank (K ∙ e 0)
    rw [h1, finrank_eq_card_basis e, Fintype.card_fin] at this
    omega
  have h3 := hL.exists_isAdapted (K ∙ e 0) x
  rw [h1, h2] at h3
  obtain ⟨b, hb, hbx⟩ := h3
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1 (hb.inl_mem 0)
  have h4 : b (Sum.inr 0) = e.repr (b (Sum.inr 0)) 0 • e 0 + e.repr (b (Sum.inr 0)) 1 • e 1 := by
    conv_lhs => rw [← e.sum_repr (b (Sum.inr 0)), Fin.sum_univ_two]
  have h5 : e.repr (b (Sum.inr 0)) 1 ≠ 0 := fun h => by
    rw [h, zero_smul, add_zero] at h4
    have := (hb _).1 (h4 ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (e 0))) 0
    simp at this
  refine ⟨b.reindex finSumFinEquiv, α, e.repr (b (Sum.inr 0)) 1,
    (e.repr (b (Sum.inr 0)) 1)⁻¹ * e.repr (b (Sum.inr 0)) 0, fun h => ?_, h5, ?_, ?_, ?_,
    fun h => (hx h).elim⟩
  · rw [h, zero_smul] at hα
    exact b.ne_zero _ hα.symm
  · rw [hbx]
    ext v
    simp only [mem_basisLattice, Basis.repr_reindex, Finsupp.mapDomain_equiv_apply]
    exact finSumFinEquiv.symm.forall_congr_right.symm
  · rw [Basis.reindex_apply]
    exact hα.symm
  · rw [Basis.reindex_apply, smul_add, smul_smul, mul_inv_cancel_left₀ h5, add_comm]
    exact h4

variable [IsAlgClosed k] [IsCurveField k K]

/-- **The bundle of binary forms** of degree `N`: its degree, and the values of its forms. -/
theorem exists_binaryForm_lattice (hL : IsLatticeFamily L) (e : Basis (Fin 2) K V) (N : ℕ) :
    ∃ M : Place k K → Submodule k (degreeLT K (N + 1)), IsLatticeFamily M ∧
      2 * bundleDegree M = (N + 1) * N * bundleDegree L ∧
      ∀ x, ∀ f ∈ M x, ∀ {K' : Type u} [Field K'] [Algebra K K'] (A : ValuationSubring K')
        (s t : K'), (∀ c ∈ x.ring, algebraMap K K' c ∈ A) → s ≠ 0 →
        (∀ a b : K, a • e 0 + b • e 1 ∈ L x → algebraMap K K' a * s + algebraMap K K' b * t ∈ A) →
        s ^ N * aeval (t / s) (f : K[X]) ∈ A := by
  choose b α β c hα hβ hb hb0 hb1 hbe using exists_triangular hL e
  choose m hm hmdet using fun x => exists_binaryForm_basis N (hα x) (hβ x) (c x)
  have hfin : {x | L x ≠ basisLattice e x}.Finite := hL.finite_setOf_ne e
  have hfin' : {x | basisLattice (m x) x ≠
      basisLattice (k := k) (degreeLT.basis K (N + 1)) x}.Finite := by
    refine hfin.subset fun x hx h => hx ?_
    congr 1
    refine Basis.eq_of_apply_eq fun i => Subtype.ext ?_
    rw [hm, (hbe x h).1, (hbe x h).2.1, (hbe x h).2.2]
    simp
  refine ⟨fun x => basisLattice (m x) x, ⟨fun x =>
    (isLatticeFamily_basisLattice (k := k) (m x)).exists_basis x, ?_⟩, ?_, ?_⟩
  · obtain ⟨b₀, hb₀⟩ := (isLatticeFamily_basisLattice (k := k)
      (degreeLT.basis K (N + 1))).exists_generic
    refine ⟨b₀, (hfin'.union hb₀).subset fun x hx => ?_⟩
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hx (hn.1.trans hn.2)
  · have h1 := (chi_eq e b hb hfin).2.2
    have h2 := (chi_eq _ m (fun _ => rfl) hfin').2.2
    have h3 : ∀ x, e.det (b x) = α x * β x := fun x => by
      rw [Basis.det_apply, Matrix.det_fin_two]
      simp [Basis.toMatrix_apply, hb0, hb1]
    have h4 : ∀ x : Place k K, ord x ((degreeLT.basis K (N + 1)).det (m x)) =
        (∑ i ∈ Finset.range (N + 1), i : ℕ) * ord x (e.det (b x)) := fun x => by
      rw [hmdet, h3, ord_pow]
    have h5 : ((∑ i ∈ Finset.range (N + 1), i : ℕ) : ℤ) * 2 = (N + 1) * N := by
      exact_mod_cast Finset.sum_range_id_mul_two (N + 1)
    simp only [h4] at h2
    rw [← mul_finsum] at h2
    rw [bundleDegree, bundleDegree, h1, h2, finrank_eq_card_basis e,
      finrank_eq_card_basis (degreeLT.basis K (N + 1))]
    linear_combination (-∑ᶠ x : Place k K, ord x (e.det (b x))) * h5
  · intro x f hf K' _ _ A s t hA hs hL'
    have h1 : algebraMap K K' (α x) * s ∈ A := by
      have := hL' (α x) 0 (by
        rw [zero_smul, add_zero, ← hb0, hb]
        exact self_mem_basisLattice _ _ _)
      rwa [map_zero, zero_mul, add_zero] at this
    have h2 : algebraMap K K' (β x) * (t + algebraMap K K' (c x) * s) ∈ A := by
      have := hL' (β x * c x) (β x) (by
        rw [mul_smul, add_comm, ← smul_add, ← hb1, hb]
        exact self_mem_basisLattice _ _ _)
      rw [map_mul] at this
      convert this using 1
      ring
    rw [← (m x).sum_repr f]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    have h3 : s ^ N * aeval (t / s) ((m x).repr f i • (m x i : K[X])) =
        algebraMap K K' ((m x).repr f i) * ((algebraMap K K' (α x) * s) ^ (N - i : ℕ) *
          (algebraMap K K' (β x) * (t + algebraMap K K' (c x) * s)) ^ (i : ℕ)) := by
      rw [map_smul, Algebra.smul_def, hm]
      simp only [map_mul, aeval_C, map_pow, map_add, aeval_X]
      rw [show t + algebraMap K K' (c x) * s = s * (t / s + algebraMap K K' (c x)) by field_simp,
        show s ^ N = s ^ (N - i : ℕ) * s ^ (i : ℕ) by
          rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2)]]
      generalize t / s + algebraMap K K' (c x) = r
      ring
    rw [h3]
    exact mul_mem (hA _ (hf i)) (mul_mem (pow_mem h1 _) (pow_mem h2 _))

end Form

section Lines

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsCurveField k K] [IsAlgClosed k]
  {V : Type u} [AddCommGroup V] [Module k V] [Module K V]

/-- On some finite extension the bundle has a line of relative degree at least `q`. -/
def HasLine (L : Place k K → Submodule k V) (q : ℚ) : Prop :=
  ∃ (K' V' : Type u) (_ : Field K') (_ : Algebra k K') (_ : Algebra K K') (_ : IsScalarTower k K K')
    (_ : FiniteDimensional K K') (_ : AddCommGroup V') (_ : Module k V') (_ : Module K V')
    (_ : Module K' V') (_ : IsScalarTower k K' V') (_ : IsScalarTower K K' V') (ι : V →ₗ[K] V')
    (v : V'), IsBaseChange K' ι ∧ v ≠ 0 ∧ finrank K K' * q ≤
      bundleDegree (restrict (pull ι L : Place k K' → Submodule k V') (Submodule.span K' {v}))

variable [IsScalarTower k K V] {L : Place k K → Submodule k V}

/-- **The factors of a binary form** are lines, whose degrees add up to at least that of the line of
the form. -/
theorem finrank_mul_degree_le_sum [CharZero k] {K' V' : Type u} [Field K'] [Algebra k K']
    [Algebra K K'] [IsScalarTower k K K'] [FiniteDimensional K K'] [AddCommGroup V'] [Module k V']
    [Module K V'] [Module K' V'] [IsScalarTower k K' V'] [IsScalarTower K K' V'] {ι : V →ₗ[K] V'}
    (hL : IsLatticeFamily L) (hι : IsBaseChange K' ι) (e : Basis (Fin 2) K V) {D : Place k K →₀ ℤ}
    {σ : Type*} [Fintype σ] {a : K'} (ha : a ≠ 0) {c d : σ → K'} (hcd : ∀ i, c i ≠ 0 ∨ d i ≠ 0)
    (h : ∀ (y : Place k K') (s t : K'), s ≠ 0 →
      (∀ p q : K, p • e 0 + q • e 1 ∈ L (below K y) →
        algebraMap K K' p * s + algebraMap K K' q * t ∈ y.ring) →
      ∀ r ∈ ordGE (below K y) (-D (below K y)),
        algebraMap K K' r * (a * ∏ i, (c i * s + d i * t)) ∈ y.ring) :
    finrank K K' * degree D ≤ ∑ i, bundleDegree (restrict
      (pull ι L : Place k K' → Submodule k V') (K' ∙ (c i • ι (e 0) + d i • ι (e 1)))) := by
  have : FiniteDimensional K V := .of_basis e
  have : IsCurveField k K' := isCurveField_of_finiteDimensional k K K'
  let e' : Basis (Fin 2) K' V' := hι.basis e
  have he : ∀ i, e' i = ι (e i) := hι.basis_apply e
  have : FiniteDimensional K' V' := .of_basis e'
  have hL' := hL.pull hι
  -- the line of the form
  have hD := isLatticeFamily_divisorLattice D
  have hlin : IsBaseChange K' (Algebra.linearMap K K') := IsBaseChange.linearMap K K'
  obtain ⟨E, hE⟩ := (hD.pull hlin).exists_eq_divisorLattice
  have hE' : degree E = finrank K K' * degree D := by
    rw [← bundleDegree_divisorLattice, ← bundleDegree_divisorLattice, ← hE,
      bundleDegree_pull hD hlin]
  -- the lines of the factors
  let w : Option σ → V' := fun i => i.elim (e' 0) fun i => c i • e' 0 + d i • e' 1
  have hw : ∀ i, w i ≠ 0 := fun i => by
    rcases i with - | i
    · exact e'.ne_zero 0
    · intro h0
      have h1 := congrArg e'.repr h0
      simp only [w, Option.elim_some, map_add, map_smul, Basis.repr_self, map_zero] at h1
      rcases hcd i with h2 | h2
      · exact h2 (by simpa using DFunLike.congr_fun h1 0)
      · exact h2 (by simpa using DFunLike.congr_fun h1 1)
  choose Dl hDl hDl' using fun i => exists_divisor_restrict hL' (hw i)
  have h1 : ∀ y, (E - principal a : Place k K' →₀ ℤ) y ≤ (∑ i, Dl (some i)) y := fun y => by
    obtain ⟨b, hb⟩ := hL'.exists_basis y
    obtain ⟨l, hl, hlw⟩ := exists_functional b y hw
    obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one y
    have hpow : ∀ n : ℤ, ord y (π ^ n) = n := fun n => by rw [ord_zpow, hπ, mul_one]
    have h2 : ∀ i, Dl i y = ord y (l (w i)) := fun i => by
      have h3 : ∀ n : ℤ, -Dl i y ≤ n ↔ 0 ≤ n + ord y (l (w i)) := fun n => by
        rw [← hpow n, ← ord_mul y (zpow_ne_zero n hπ0) (hlw i).1,
          ← mem_ring_iff y (mul_ne_zero (zpow_ne_zero n hπ0) (hlw i).1), ← (hlw i).2, ← hb, hDl',
          mem_ordGE, or_iff_right (zpow_ne_zero n hπ0)]
      have h4 := (h3 _).1 le_rfl
      have h5 := (h3 (-ord y (l (w i)))).2 (by omega)
      omega
    have h3 : ∀ i, c i * l (e' 0) + d i * l (e' 1) = l (w (some i)) := fun i => by
      simp [w]
    have h4 := h y (l (e' 0)) (l (e' 1)) (hlw none).1 fun p q hpq => by
      have h5 := hl (ι (p • e 0 + q • e 1)) (by
        rw [← hb, ← one_smul K' (ι _)]
        exact smul_mem_pull (one_mem _) hpq)
      rw [map_add, map_smul, map_smul, ← he, ← he, ← algebraMap_smul K' p, ← algebraMap_smul K' q,
        map_add, map_smul, map_smul] at h5
      exact h5
    simp only [h3] at h4
    have h5 : ∀ z ∈ divisorLattice E y, z * (a * ∏ i, l (w (some i))) ∈ y.ring := fun z hz => by
      rw [← hE] at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨f, hf, r, hr, rfl⟩ := hz
        rw [smul_eq_mul, mul_assoc]
        exact mul_mem hf (h4 r hr)
      | zero => rw [zero_mul]; exact zero_mem _
      | add z z' _ _ hz hz' => rw [add_mul]; exact add_mem hz hz'
      | smul f z _ hz =>
        rw [Algebra.smul_def, mul_assoc]
        exact mul_mem (y.algebraMap_mem f) hz
    have h6 : ∀ S : Finset σ, ∏ i ∈ S, l (w (some i)) ≠ 0 ∧
        ord y (∏ i ∈ S, l (w (some i))) = (∑ i ∈ S, Dl (some i)) y := fun S => by
      classical
      induction S using Finset.induction_on with
      | empty => exact ⟨one_ne_zero, ord_one y⟩
      | insert i S hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, ord_mul y (hlw _).1 ih.1, ih.2,
          Finsupp.add_apply, h2]
        exact ⟨mul_ne_zero (hlw _).1 ih.1, rfl⟩
    obtain ⟨h7, h8⟩ := h6 Finset.univ
    have h9 := h5 (π ^ (-E y)) (Or.inr (hpow _).ge)
    rw [mem_ring_iff y (mul_ne_zero (zpow_ne_zero _ hπ0) (mul_ne_zero ha h7)),
      ord_mul y (zpow_ne_zero _ hπ0) (mul_ne_zero ha h7), hpow, ord_mul y ha h7, h8] at h9
    rw [Finsupp.sub_apply, principal_apply]
    omega
  have h2 := degree_mono h1
  rw [degree_sub, degree_principal, sub_zero, hE'] at h2
  refine h2.trans_eq ((Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl).symm.trans
    (Finset.sum_congr rfl fun i _ => ?_))
  rw [← he, ← he]
  exact (hDl (some i)).symm

/-- **Rank two**: lines of almost the slope. -/
theorem hasLine_of_finrank_eq_two [CharZero k] (hL : IsLatticeFamily L) (h2 : finrank K V = 2)
    {q : ℚ} (hq : q < bundleDegree L / 2) : HasLine L q := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have e : Basis (Fin 2) K V := finBasisOfFinrankEq K V h2
  obtain ⟨N, hN⟩ := exists_nat_gt (genus k K / (bundleDegree L / 2 - q))
  rw [div_lt_iff₀ (sub_pos.2 hq)] at hN
  obtain ⟨M, hM, hMd, hMe⟩ := exists_binaryForm_lattice.{u} hL e N
  have : Nontrivial (degreeLT K (N + 1)) := ⟨_, 0, (degreeLT.basis K (N + 1)).ne_zero 0⟩
  obtain ⟨f, hf, hfd⟩ := exists_bundleDegree_le hM
  have hf0 : (f : K[X]) ≠ 0 := fun h => hf (Subtype.ext h)
  obtain ⟨D, hD, hD'⟩ := exists_divisor_restrict hM hf
  let K' := (f : K[X]).SplittingField
  let ι : V →ₗ[K] K' ⊗[K] V := TensorProduct.mk K K' V 1
  have hι : IsBaseChange K' ι := TensorProduct.isBaseChange K V K'
  obtain ⟨a, c, d, ha, hcd, hfac⟩ := exists_linear_factors (K' := K') hf0 (Nat.lt_succ_iff.1
    ((natDegree_lt_iff_degree_lt hf0).2 (mem_degreeLT.1 f.2))) (SplittingField.splits (f : K[X]))
  have h3 := finrank_mul_degree_le_sum hL hι e (D := D) ha hcd fun y s t hs h r hr => by
    rw [← hfac s t hs]
    have h4 := hMe (below K y) (r • f) ((hD' _ r).2 hr) y.ring s t (fun c hc => hc) hs h
    rwa [Submodule.coe_smul, map_smul, Algebra.smul_def, mul_left_comm] at h4
  by_contra hcon
  have h4 : ∀ i, (bundleDegree (restrict (pull ι L : Place k K' → Submodule k (K' ⊗[K] V))
      (K' ∙ (c i • ι (e 0) + d i • ι (e 1)))) : ℚ) ≤ finrank K K' * q := fun i => by
    by_contra h5
    refine hcon ⟨K', K' ⊗[K] V, _, _, _, inferInstance, inferInstance, _, _, _, _, inferInstance,
      inferInstance, ι, _, hι, fun h0 => ?_, (not_le.1 h5).le⟩
    have h1 := congrArg (hι.basis e).repr h0
    rw [← hι.basis_apply e 0, ← hι.basis_apply e 1] at h1
    simp only [map_add, map_smul, Basis.repr_self, map_zero] at h1
    rcases hcd i with h2 | h2
    · exact h2 (by simpa using DFunLike.congr_fun h1 0)
    · exact h2 (by simpa using DFunLike.congr_fun h1 1)
  have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h4 i
  have h6 : (0 : ℚ) < finrank K K' := Nat.cast_pos.2 finrank_pos
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  have h7 : (finrank K K' : ℚ) * degree D ≤ N * (finrank K K' * q) := by
    refine le_trans ?_ h5
    exact_mod_cast h3
  have h8 : (degree D : ℚ) ≤ N * q := by
    refine le_of_mul_le_mul_left ?_ h6
    linarith
  rw [hD, finrank_eq_card_basis (degreeLT.basis K (N + 1)), Fintype.card_fin] at hfd
  have h9 : (N + 1 : ℤ) * (N * bundleDegree L) ≤ (N + 1) * (2 * (degree D + genus k K)) := by
    push_cast at hfd
    linarith
  have h10 : (N : ℚ) * bundleDegree L ≤ 2 * (degree D + genus k K) := by
    exact_mod_cast le_of_mul_le_mul_left h9 (by positivity)
  linarith

end Lines

end CurveField
