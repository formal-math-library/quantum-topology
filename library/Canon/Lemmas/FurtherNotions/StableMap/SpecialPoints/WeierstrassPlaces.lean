import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.SpecialValues
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.Wronskian

/-!
# Weierstrass places

A Weierstrass place of a function field of genus `g` is the only pole, of order at most `g`, of an
element that is not constant.  By the Riemann–Roch theorem these are the places where a regular
differential vanishes to the order `g`, and so the zeros of the Wronskian of a basis of the regular
differentials.  There are finitely many, and at least one if `g` is at least two.

## Main definitions

* `FurtherNotions.StableMap.IsWeierstrassPlace`: the Weierstrass places.

## Main results

* `FurtherNotions.StableMap.isWeierstrassPlace_iff`: by the orders of the regular differentials.
* `FurtherNotions.StableMap.finite_and_nonempty_weierstrassPlaces`: there are some, finitely many.
-/

open AlgebraicSet Module KaehlerDifferential CurveField Checks.IdealPointModel

namespace FurtherNotions.StableMap

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- There is a derivation whose values are the coefficients of the differentials at `η`. -/
theorem exists_derivation [IsCurveField k K] [CharZero k] {η : Ω[K⁄k]} (hη : η ≠ 0) :
    ∃ δ : Derivation k K K, ∀ f, δ f • η = D k K f := by
  have h : Function.Bijective (LinearMap.toSpanSingleton K Ω[K⁄k] η) :=
    ⟨smul_left_injective K hη, fun ω => (exists_smul_eq_of_ne_zero hη ω).imp fun _ h => h⟩
  exact ⟨(LinearEquiv.ofBijective _ h).symm.toLinearMap.compDer (D k K),
    fun f => (LinearEquiv.ofBijective _ h).apply_symm_apply (D k K f)⟩

/-- The iterated derivatives vanish at a place as long as the order is large. -/
theorem forall_iterate_mem_iff {p : Place k K} {δ : Derivation k K K}
    (hδ : ∀ f, ord p f ≠ 0 → δ f ≠ 0 ∧ ord p (δ f) = ord p f - 1) {f : K} (hf0 : f ≠ 0)
    (hf : f ∈ p.ring) (m : ℕ) : (∀ j < m, δ^[j] f ∈ ordGE p 1) ↔ (m : ℤ) ≤ ord p f := by
  induction m generalizing f with
  | zero => simpa using (mem_ring_iff p hf0).1 hf
  | succ m ih =>
    have hpos : f ∈ ordGE p 1 ↔ 1 ≤ ord p f := by rw [mem_ordGE, or_iff_right hf0]
    constructor
    · intro h
      have h1 := hpos.1 (h 0 (by omega))
      obtain ⟨h2, h3⟩ := hδ f (by omega)
      have h4 := (ih h2 (mem_ring_of_ord_nonneg p (by omega))).1 fun j hj => by
        simpa using h (j + 1) (by omega)
      push_cast
      omega
    · intro h j hj
      push_cast at h
      rcases j with - | j
      · exact hpos.2 (by omega)
      obtain ⟨h2, h3⟩ := hδ f (by omega)
      rw [Function.iterate_succ_apply]
      exact (ih h2 (mem_ring_of_ord_nonneg p (by omega))).2 (by omega) j (by omega)

/-- The elements that vanish at a place form the maximal ideal. -/
theorem mem_maximalIdeal_iff (p : Place k K) (a : p.ring) :
    a ∈ IsLocalRing.maximalIdeal p.ring ↔ (a : K) ∈ ordGE p 1 := by
  rcases eq_or_ne (a : K) 0 with h0 | h0
  · rw [h0, show a = 0 from Subtype.ext h0]
    simp
  have h1 := (mem_ring_iff p h0).1 a.2
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_ordGE, or_iff_right h0]
  refine ⟨fun h => ?_, fun h hu => ?_⟩
  · by_contra h2
    have h3 : (a : K)⁻¹ ∈ p.ring := mem_ring_of_ord_nonneg p (by rw [ord_inv]; omega)
    exact h (IsUnit.of_mul_eq_one ⟨_, h3⟩ (Subtype.ext (mul_inv_cancel₀ h0)))
  · obtain ⟨b, hb⟩ := hu.exists_right_inv
    have hb' : (a : K) * b = 1 := congrArg Subtype.val hb
    have hb0 : (b : K) ≠ 0 := right_ne_zero_of_mul_eq_one hb'
    have h2 := ord_mul p h0 hb0
    rw [hb', ord_one] at h2
    have h3 := (mem_ring_iff p hb0).1 b.2
    omega

/-- The determinant of a matrix of regular elements vanishes at a place if and only if a
combination of its rows with constant coefficients does. -/
theorem det_mem_iff [IsAlgClosed k] [IsCurveField k K] (p : Place k K) {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} (hM : ∀ i j, M i j ∈ p.ring) :
    M.det ∈ ordGE p 1 ↔ ∃ c : Fin n → k, c ≠ 0 ∧ ∀ j, ∑ i, c i • M i j ∈ ordGE p 1 := by
  let A : Matrix (Fin n) (Fin n) p.ring := Matrix.of fun i j => ⟨M i j, hM i j⟩
  choose m hm using fun i j => exists_sub_algebraMap_mem_maximalIdeal p (A i j)
  let r := IsLocalRing.residue p.ring
  have hr (i j) : r (A i j) = r (algebraMap k p.ring (m i j)) := by
    rw [← sub_eq_zero, ← map_sub]
    exact (IsLocalRing.residue_eq_zero_iff _).2 (hm i j)
  have hA : (A.det : K) = M.det := by
    have h := RingHom.map_det (p.ring.subtype) A
    exact h
  have hrc (c : k) : r (algebraMap k p.ring c) = 0 ↔ c = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).trans (algebraMap_mem_maximalIdeal_iff p)
  have hdet : r A.det = r (algebraMap k p.ring (Matrix.of m).det) := by
    rw [RingHom.map_det, RingHom.map_det (algebraMap k p.ring), RingHom.map_det]
    congr 1
    ext i j
    exact hr i j
  rw [← hA, ← mem_maximalIdeal_iff, ← IsLocalRing.residue_eq_zero_iff]
  refine (show r A.det = 0 ↔ _ from hdet ▸ (hrc _)).trans ?_
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  have h1 : r (algebraMap k p.ring (Matrix.vecMul c (Matrix.of m) j)) =
      r (∑ i, algebraMap k p.ring (c i) * A i j) := by
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, map_sum, map_mul, hr]
  have h2 : ((∑ i, algebraMap k p.ring (c i) * A i j : p.ring) : K) = ∑ i, c i • M i j := by
    simp only [AddSubmonoidClass.coe_finsetSum, Algebra.smul_def]
    rfl
  rw [← h2, ← mem_maximalIdeal_iff, ← IsLocalRing.residue_eq_zero_iff]
  exact (hrc _).symm.trans (by rw [h1])

variable [IsAlgClosed k] [IsCurveField k K]

/-- A place is a Weierstrass place when an element that is not constant has its only pole there,
of order at most the genus. -/
def IsWeierstrassPlace (p : Place k K) : Prop :=
  ∃ f : K, (∀ c : k, f ≠ algebraMap k K c) ∧ (∀ x ≠ p, f ∈ x.ring) ∧ -(genus k K : ℤ) ≤ ord p f

omit [IsAlgClosed k] [IsCurveField k K] in
/-- Automorphisms preserve the Weierstrass places. -/
theorem IsWeierstrassPlace.map {p : Place k K} (h : IsWeierstrassPlace p) (σ : K ≃ₐ[k] K) :
    IsWeierstrassPlace (placeMap σ p) := by
  obtain ⟨f, hf, hfp, hfn⟩ := h
  refine ⟨σ f, fun c hc => hf c (σ.injective (by rw [hc, AlgEquiv.commutes])), fun x hx => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := (placeMap_bijective σ).2 x
    exact (apply_mem_placeMap_ring_iff σ y f).2 (hfp y fun h => hx (by rw [h]))
  · rwa [ord_placeMap]

variable [CharZero k]

/-- Weierstrass places by the orders of the regular differentials. -/
theorem isWeierstrassPlace_iff {η : Ω[K⁄k]} (hη : η ≠ 0) (p : Place k K) :
    IsWeierstrassPlace p ↔ ∃ h ∈ H0 (divisorLattice (formDivisor η)), h ≠ 0 ∧
      (genus k K : ℤ) ≤ ord p h + formOrder p η := by
  set D : Place k K →₀ ℤ := Finsupp.single p (genus k K : ℤ) with hD
  have hdeg : degree D = genus k K := by rw [degree, hD, Finsupp.sum_single_index rfl]
  have hchi := chi_divisorLattice D
  rw [hdeg, chi, finrank_H1_divisorLattice hη] at hchi
  have := (isLatticeFamily_divisorLattice (k := k) (formDivisor η - D)).isFiniteFamily.1
  rw [IsWeierstrassPlace, exists_ne_algebraMap_iff, ← hD,
    show 2 ≤ finrank k (H0 (divisorLattice D)) ↔
      0 < finrank k (H0 (divisorLattice (formDivisor η - D))) by omega, Module.finrank_pos_iff,
    Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
  refine exists_congr fun h => ?_
  rw [and_left_comm, and_comm (b := h ≠ 0)]
  refine and_congr_right fun h0 => ?_
  simp only [mem_H0, divisorLattice, mem_ordGE, or_iff_right h0, Finsupp.sub_apply,
    formDivisor_apply]
  refine ⟨fun h1 => ⟨fun x => ?_, ?_⟩, fun h1 x => ?_⟩
  · have := h1 x
    have : 0 ≤ D x := (Finsupp.single_nonneg.2 (Nat.cast_nonneg _) : 0 ≤ D) x
    omega
  · have := h1 p
    rw [hD, Finsupp.single_eq_same] at this
    omega
  · rcases eq_or_ne x p with rfl | hx
    · rw [hD, Finsupp.single_eq_same]
      omega
    · rw [hD, Finsupp.single_eq_of_ne hx]
      have := h1.1 x
      omega

/-- The regular differentials have a basis with as many members as the genus. -/
theorem exists_basis_sections {η : Ω[K⁄k]} (hη : η ≠ 0) {n : ℕ} (hn : genus k K = n) :
    ∃ b : Fin n → K, LinearIndependent k b ∧
      ∀ h, h ∈ H0 (divisorLattice (formDivisor η)) ↔ ∃ c : Fin n → k, ∑ i, c i • b i = h := by
  have hfin := (isLatticeFamily_divisorLattice (k := k) (formDivisor η)).isFiniteFamily.1
  have hrank : finrank k (H0 (divisorLattice (formDivisor η))) = n := by
    have h := finrank_H1_divisorLattice hη 0
    rw [sub_zero, show divisorLattice (0 : Place k K →₀ ℤ) = regular from
      funext fun x => by simp [divisorLattice, ordGE_zero]] at h
    exact h.symm.trans hn
  obtain ⟨b⟩ : Nonempty (Basis (Fin n) k (H0 (divisorLattice (formDivisor η)))) :=
    ⟨finBasisOfFinrankEq k _ hrank⟩
  refine ⟨Submodule.subtype _ ∘ b, b.linearIndependent.map' _ (Submodule.ker_subtype _), fun h =>
    ⟨fun hh => ⟨b.repr ⟨h, hh⟩, ?_⟩, ?_⟩⟩
  · have h1 := congrArg Subtype.val (b.sum_repr ⟨h, hh⟩)
    rwa [AddSubmonoidClass.coe_finsetSum] at h1
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2

/-- An element with differential zero is constant. -/
theorem exists_eq_algebraMap_of_D_eq_zero {f : K} (hf : D k K f = 0) :
    ∃ c : k, f = algebraMap k K c := by
  by_contra! hne
  obtain ⟨p, hp⟩ : ∃ p : Place k K, f ∉ p.ring := by
    by_contra! hall
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_forall_mem hall
    exact hne c hc
  exact (formOrder_D p (ord_neg_of_notMem p hp).ne).1 hf

/-- **The Weierstrass places are the zeros of a Wronskian**: here the differentials are the
multiples of that of `t` by the combinations of the `b i`, and `W` is the Wronskian of these. -/
theorem isWeierstrassPlace_iff_wronskian {t : K} (ht : D k K t ≠ 0) {δ : Derivation k K K}
    (hδ : ∀ f, δ f • D k K t = D k K f) {n : ℕ} (hn : genus k K = n) {b : Fin n → K}
    (hb : LinearIndependent k b) (hb' : ∀ h, h ∈ H0 (divisorLattice (formDivisor (D k K t))) ↔
      ∃ c : Fin n → k, ∑ i, c i • b i = h) (p : Place k K) :
    IsWeierstrassPlace p ↔
      0 < (n + ∑ j ∈ Finset.range n, j : ℕ) * formOrder p (D k K t) + ord p (wronskian δ b) := by
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one p
  have hDπ := D_ne_zero_of_ord_eq_one p hπ
  obtain ⟨φ, hφ⟩ := exists_smul_eq_of_ne_zero hDπ (D k K t)
  have hφ0 : φ ≠ 0 := fun h => ht (by rw [← hφ, h, zero_smul])
  have hφt : formOrder p (D k K t) = ord p φ := by
    rw [← hφ, formOrder_smul_D_uniformiser p hπ hφ0]
  have hδφ (f : K) : (φ • δ) f • D k K π = D k K f := by
    rw [Derivation.smul_apply, smul_eq_mul, mul_comm, mul_smul, hφ, hδ]
  have hord (f : K) (hf : ord p f ≠ 0) : (φ • δ) f ≠ 0 ∧ ord p ((φ • δ) f) = ord p f - 1 := by
    have h1 := formOrder_D p hf
    have h2 : (φ • δ) f ≠ 0 := fun h => h1.1 (by rw [← hδφ, h, zero_smul])
    rw [← hδφ, formOrder_smul_D_uniformiser p hπ h2] at h1
    exact ⟨h2, h1.2⟩
  have hring (f : K) (hf : f ∈ p.ring) : (φ • δ) f ∈ p.ring := by
    rw [← smul_D_mem_regularForms_iff p hπ, hδφ]
    exact D_mem_regularForms hf
  have hW0 : wronskian δ b ≠ 0 := wronskian_ne_zero (fun f hf =>
    exists_eq_algebraMap_of_D_eq_zero (by rw [← hδ, hf, zero_smul])) hb
  have hφb (h : K) (hh : h ∈ H0 (divisorLattice (formDivisor (D k K t)))) : φ * h ∈ p.ring := by
    rcases eq_or_ne h 0 with rfl | h0
    · rw [mul_zero]
      exact zero_mem p.ring
    · have h1 := (mem_H0.1 hh p).resolve_left h0
      rw [formDivisor_apply, hφt] at h1
      exact mem_ring_of_ord_nonneg p (by rw [ord_mul p hφ0 h0]; omega)
  have hbi (i) : b i ∈ H0 (divisorLattice (formDivisor (D k K t))) :=
    (hb' _).2 ⟨Pi.single i 1, by simp [Pi.single_apply]⟩
  have hmat (i j : Fin n) : (φ • δ)^[j] (φ * b i) ∈ p.ring :=
    Function.Iterate.rec (· ∈ p.ring) (hφb _ (hbi i)) hring j
  have hlin (c : Fin n → k) (j : ℕ) :
      ∑ i, c i • (φ • δ)^[j] (φ * b i) = (φ • δ)^[j] (φ * ∑ i, c i • b i) := by
    have h1 := Module.End.coe_pow ((φ • δ : Derivation k K K) : K →ₗ[k] K) j
    have h2 : ∀ f, (φ • δ)^[j] f = (((φ • δ : Derivation k K K) : K →ₗ[k] K) ^ j) f :=
      fun f => congrFun h1.symm f
    simp only [h2, Finset.mul_sum, map_sum, mul_smul_comm, map_smul]
  have hdet : wronskian (φ • δ) (fun i => φ * b i) ≠ 0 ∧
      ord p (wronskian (φ • δ) fun i => φ * b i) =
        (n + ∑ j ∈ Finset.range n, j : ℕ) * formOrder p (D k K t) + ord p (wronskian δ b) := by
    rw [wronskian_smul_mul, ← pow_add]
    refine ⟨mul_ne_zero (pow_ne_zero _ hφ0) hW0, ?_⟩
    rw [ord_mul p (pow_ne_zero _ hφ0) hW0, ord_pow, hφt]
  rw [isWeierstrassPlace_iff ht, ← hdet.2, hn,
    show 0 < ord p (wronskian (φ • δ) fun i => φ * b i) ↔
      wronskian (φ • δ) (fun i => φ * b i) ∈ ordGE p 1 from (or_iff_right hdet.1).symm,
    wronskian,
    det_mem_iff p (M := Matrix.of fun i j : Fin n => (φ • δ)^[j] (φ * b i)) hmat]
  simp only [Matrix.of_apply, hlin]
  have hh0 (c : Fin n → k) : ∑ i, c i • b i = 0 ↔ c = 0 :=
    ⟨fun h => funext (Fintype.linearIndependent_iff.1 hb c h), fun h => by simp [h]⟩
  have hiff (h : K) (hh : h ∈ H0 (divisorLattice (formDivisor (D k K t)))) (h0 : h ≠ 0) :
      (∀ j : Fin n, (φ • δ)^[j] (φ * h) ∈ ordGE p 1) ↔
        (n : ℤ) ≤ ord p h + formOrder p (D k K t) := by
    have h1 := forall_iterate_mem_iff hord (mul_ne_zero hφ0 h0) (hφb h hh) n
    rw [ord_mul p hφ0 h0, add_comm, ← hφt] at h1
    exact (Fin.forall_iff (p := fun j => (φ • δ)^[j] (φ * h) ∈ ordGE p 1)).trans h1
  constructor
  · rintro ⟨h, hh, h0, hn⟩
    obtain ⟨c, rfl⟩ := (hb' h).1 hh
    exact ⟨c, fun hc => h0 ((hh0 c).2 hc), (hiff _ hh h0).2 hn⟩
  · rintro ⟨c, hc, h1⟩
    have h2 := (hb' _).2 ⟨c, rfl⟩
    have h3 : ∑ i, c i • b i ≠ 0 := fun h => hc ((hh0 c).1 h)
    exact ⟨_, h2, h3, (hiff _ h2 h3).1 h1⟩

/-- **A curve of genus at least two has Weierstrass places, and finitely many.** -/
theorem finite_and_nonempty_weierstrassPlaces (hg : 2 ≤ genus k K) :
    {p : Place k K | IsWeierstrassPlace p}.Finite ∧ ∃ p : Place k K, IsWeierstrassPlace p := by
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  have hDt : D k K t ≠ 0 := fun h => by
    obtain ⟨c, rfl⟩ := exists_eq_algebraMap_of_D_eq_zero h
    exact ht (isAlgebraic_algebraMap c)
  obtain ⟨δ, hδ⟩ := exists_derivation hDt
  obtain ⟨b, hb, hb'⟩ := exists_basis_sections hDt rfl
  simp only [isWeierstrassPlace_iff_wronskian hDt hδ rfl hb hb']
  set N := genus k K + ∑ j ∈ Finset.range (genus k K), j
  set W := wronskian δ b
  constructor
  · refine ((finite_setOf_formOrder_ne_zero (D k K t)).union
      (finite_setOf_ord_ne_zero (k := k) W)).subset fun p hp => ?_
    by_contra! h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h hp
    rw [h.1, h.2] at hp
    omega
  · by_contra! hcon
    have h1 : degree (N • formDivisor (D k K t) + principal W) = N * (2 * genus k K - 2) := by
      have e1 := degree_formDivisor hDt
      have e2 := degree_principal (k := k) W
      rw [degree] at e1 e2
      rw [degree, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, e2, add_zero, ← e1,
        Finsupp.sum_smul_index' fun _ => rfl, Finsupp.mul_sum]
      exact Finsupp.sum_congr fun p _ => nsmul_eq_mul _ _
    have h2 : degree (N • formDivisor (D k K t) + principal W) ≤ 0 :=
      Finset.sum_nonpos fun p _ => by simpa using hcon p
    rw [h1] at h2
    have h3 : 2 ≤ N := by omega
    nlinarith

end FurtherNotions.StableMap
