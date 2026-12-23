import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Basic
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionDegree
import Canon.Lemmas.LanglandsStatement.LocalSystems.PlaceValuation
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Bundles with connection on a curve are bounded

A bundle with connection on a curve is a lattice family `L` of `V` with an additive map on `V`
satisfying the Leibniz rule for the derivation dual to a differential `η` of divisor `c`, which
sends each lattice into its multiples by that differential. The twist of `L` by a divisor has no
sections in low degree and no first cohomology in high degree, with bounds that depend only on
the rank and the degree of `c`. This is what bounds the image of local systems among bundles,
hence the quasi-compactness of their stack.

## Main results

* `CurveField.degree_eq_zero_of_line_connection`: line bundles with connection have degree zero.
* `CurveField.H0_twist_eq_bot`, `CurveField.subsingleton_H1_twist`.
-/

open AlgebraicSet Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  [CharZero k]

omit [CharZero k] in
variable (k K) in
/-- There is a nonzero differential. -/
theorem exists_form_ne_zero : ∃ η : Ω[K⁄k], η ≠ 0 := by
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  obtain ⟨x, -⟩ := exists_notMem_ring (K := K) ht
  obtain ⟨π, -, hπ⟩ := exists_ord_eq_one x
  exact ⟨_, D_ne_zero_of_ord_eq_one x hπ⟩

variable {η : Ω[K⁄k]}

omit [IsAlgClosed k] in
/-- The derivation dual to a nonzero differential. -/
theorem exists_formDerivation (hη : η ≠ 0) :
    ∃ δ : Derivation k K K, ∀ g, δ g • η = KaehlerDifferential.D k K g := by
  let e : K →ₗ[K] Ω[K⁄k] := LinearMap.toSpanSingleton K _ η
  have he : Function.Bijective e :=
    ⟨smul_left_injective K hη, fun ω => exists_smul_eq_of_ne_zero hη ω⟩
  refine ⟨(LinearEquiv.ofBijective e he).symm.toLinearMap.compDer (KaehlerDifferential.D k K),
    fun g => ?_⟩
  exact (LinearEquiv.ofBijective e he).apply_symm_apply _

/-- The divisor of a differential. -/
theorem exists_formDivisor (hη : η ≠ 0) :
    ∃ c : Place k K →₀ ℤ, ∀ x h, h • η ∈ regularForms x ↔
      ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x h := by
  classical
  choose n hn using fun x : Place k K => exists_smul_mem_regularForms_iff x hη
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  have hbad := finite_setOf_notMem_regularForms (k := k) η
  have hneg : ∀ x, η ∈ regularForms x → n x ≤ 0 := fun x hx => by
    have h := (hn x 1).1 (by rwa [one_smul])
    rw [mem_ordGE, or_iff_right one_ne_zero, ord_one] at h
    exact h
  have hfin : (Function.support n).Finite := by
    by_contra hinf
    have hinf' : {x | η ∈ regularForms x ∧ n x < 0}.Infinite := fun hf =>
      hinf ((hf.union hbad).subset fun x hx => by
        by_cases h : η ∈ regularForms x
        · exact Or.inl ⟨h, lt_of_le_of_ne (hneg x h) hx⟩
        · exact Or.inr h)
    -- many zeros of `η` would give more regular forms than the genus
    set B := hbad.toFinset
    set M := (∑ x ∈ B, n x).natAbs + 2 * genus k K + 1
    obtain ⟨S, hSsub, hScard⟩ := hinf'.exists_subset_card_eq M
    let E : Place k K →₀ ℤ := Finsupp.onFinset (B ∪ S)
      (fun x => (if x ∈ S then 1 else 0) - if x ∈ B then n x else 0) fun x hx => by
        by_contra h
        rw [Finset.mem_union, not_or] at h
        simp [h.1, h.2] at hx
    have hdisj : ∀ x ∈ S, x ∉ B := fun x hx hB => hbad.mem_toFinset.1 hB (hSsub hx).1
    have hE : ∀ x f, f ∈ ordGE x (-E x) → f • η ∈ regularForms x := fun x f hf => by
      refine (hn x f).2 (hf.imp_right fun h => le_trans ?_ h)
      rw [Finsupp.onFinset_apply]
      by_cases hS : x ∈ S
      · rw [if_pos hS, if_neg (hdisj x hS)]
        have := (hSsub hS).2
        omega
      · by_cases hB : x ∈ B
        · rw [if_neg hS, if_pos hB]
          omega
        · rw [if_neg hS, if_neg hB]
          have := hneg x (not_not.1 fun h => hB (hbad.mem_toFinset.2 h))
          omega
    let T : H0 (divisorLattice E) →ₗ[k] dualForms (regular : Place k K → Submodule k K) :=
      { toFun := fun f => ⟨LinearMap.toSpanSingleton K _ ((f : K) • η), fun x v hv =>
          smul_mem_regularForms (mem_regular.1 hv) (hE x f (mem_H0.1 f.2 x))⟩
        map_add' := fun f g => Subtype.ext (LinearMap.ext fun v => by simp [add_smul])
        map_smul' := fun a f => Subtype.ext (LinearMap.ext fun v => by
          simp [smul_assoc, smul_comm v a]) }
    have hT : Function.Injective T := fun f g h => Subtype.ext (smul_left_injective K hη (by
      simpa [T] using LinearMap.congr_fun (congrArg Subtype.val h) 1))
    have hL := isLatticeFamily_regular (k := k) (K := K)
    have := hL.isFiniteFamily.2
    have : FiniteDimensional k (dualForms (regular : Place k K → Submodule k K)) :=
      Module.Finite.equiv (LinearEquiv.ofBijective _ (bijective_dualityPairing hL)).symm
    have hle := LinearMap.finrank_le_finrank_of_injective hT
    rw [finrank_dualForms hL] at hle
    have hchi := chi_divisorLattice E
    have hdeg : degree E = (M : ℤ) - ∑ x ∈ B, n x := by
      rw [degree, Finsupp.onFinset_sum _ fun _ => rfl, Finset.sum_sub_distrib,
        Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_right,
        Finset.union_inter_cancel_left]
      simp [hScard]
    rw [chi] at hchi
    have hg : genus k K = finrank k (H1 (regular : Place k K → Submodule k K)) := rfl
    have hM : M = (∑ x ∈ B, n x).natAbs + 2 * genus k K + 1 := rfl
    omega
  refine ⟨-Finsupp.ofSupportFinite n hfin, fun x h => ?_⟩
  rw [hn x h, le_placeOrd_iff, Finsupp.neg_apply, neg_neg, Finsupp.ofSupportFinite_coe]

variable {δ : Derivation k K K} {c : Place k K →₀ ℤ}

omit [CharZero k] in
/-- The derivation has poles bounded by the divisor of the differential. -/
theorem neg_le_formDerivation (hδ : ∀ g, δ g • η = KaehlerDifferential.D k K g)
    (hc : ∀ x h, h • η ∈ regularForms x ↔ ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x h)
    (x : Place k K) (a : K) (ha : 0 ≤ placeOrd x a) :
    ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x (δ a) := by
  rw [← hc, hδ]
  exact D_mem_regularForms ((nonneg_placeOrd_iff x a).1 ha)

/-- **A line bundle with connection has degree zero**: if `θ` becomes regular at each place after
adding the logarithmic derivative of an element of order `z x`, then the `z x` add up to zero. -/
theorem degree_eq_zero_of_line_connection (hδ : ∀ g, δ g • η = KaehlerDifferential.D k K g)
    (hc : ∀ x h, h • η ∈ regularForms x ↔ ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x h)
    (θ : K) (z : Place k K → ℤ) (hz : ∀ x, ∃ f : K, placeOrd x f = z x ∧
      ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x (θ + δ f / f)) :
    (Function.support z).Finite ∧ ∑ᶠ x, z x = 0 := by
  have hres : ∀ x, placeResidue x (θ • η) = -(z x : k) := fun x => by
    obtain ⟨f, hf, hreg⟩ := hz x
    have hf0 : f ≠ 0 := (placeOrd x).ne_top_iff.1 (hf ▸ WithTop.coe_ne_top)
    rw [placeOrd_apply x hf0, WithTop.coe_eq_coe] at hf
    obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
    set u := f * π ^ (-z x) with hu
    have hu0 : u ≠ 0 := mul_ne_zero hf0 (zpow_ne_zero _ hπ0)
    have humem : u ∈ x.ring ∧ u⁻¹ ∈ x.ring := by
      have hord : ord x u = 0 := by rw [hu, ← hf]; exact ord_mul_zpow_neg x hf0 hπ0 hπ
      exact ⟨mem_ring_of_ord_nonneg x hord.ge,
        mem_ring_of_ord_nonneg x (by rw [ord_inv, hord, neg_zero])⟩
    have hlog : (δ f / f) • η = (z x : k) • (π⁻¹ • KaehlerDifferential.D k K π) +
        u⁻¹ • KaehlerDifferential.D k K u := by
      have hfu : f = u * π ^ z x := by
        rw [hu, mul_assoc, ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, mul_one]
      have hquot : δ f / f = (z x : K) * (π⁻¹ * δ π) + u⁻¹ * δ u := by
        rw [hfu, δ.leibniz, δ.leibniz_zpow, zpow_sub_one₀ hπ0]
        simp only [zsmul_eq_mul, smul_eq_mul]
        field_simp
      rw [hquot, add_smul, mul_smul, mul_smul, mul_smul, hδ, hδ, ← map_intCast (algebraMap k K),
        algebraMap_smul]
    have h0 := placeResidue_eq_zero ((hc x _).2 hreg)
    rw [add_smul, map_add, hlog, map_add, map_smul (placeResidue x) (z x : k),
      placeResidue_inv_smul_D x hπ,
      placeResidue_eq_zero (smul_mem_regularForms humem.2 (D_mem_regularForms humem.1)),
      smul_eq_mul, mul_one, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hfin : (Function.support z).Finite := by
    refine (finite_setOf_placeResidue_ne_zero (θ • η)).subset fun x hx => ?_
    show placeResidue x (θ • η) ≠ 0
    rw [hres, neg_ne_zero, Int.cast_ne_zero]
    exact hx
  refine ⟨hfin, Int.cast_injective (α := k) ?_⟩
  rw [Int.cast_zero, show ((∑ᶠ x, z x : ℤ) : k) = ∑ᶠ x, (z x : k) from
      (Int.castAddHom k).map_finsum hfin, ← neg_eq_zero, ← finsum_neg_distrib,
    ← finsum_placeResidue_eq_zero (k := k) (θ • η)]
  exact finsum_congr fun x => (hres x).symm

omit [IsAlgClosed k] [IsCurveField k K] [CharZero k] in
/-- The degree of the difference of two divisors, as sums. -/
theorem sum_sub_eq (D E : Place k K →₀ ℤ) :
    ((D - E).sum fun _ z => z) = degree D - degree E :=
  Finsupp.sum_sub_index fun _ _ _ => rfl

variable {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]

/-- The twist of a family by a divisor: at `x` the vectors with pole of order at most `E x`. -/
def twist (L : Place k K → Submodule k V) (E : Place k K →₀ ℤ) (x : Place k K) :
    Submodule k V where
  carrier := {v | ∀ f ∈ ordGE x (E x), f • v ∈ L x}
  add_mem' hv hw f hf := by rw [smul_add]; exact (L x).add_mem (hv f hf) (hw f hf)
  zero_mem' f _ := by rw [smul_zero]; exact (L x).zero_mem
  smul_mem' a v hv f hf := by rw [smul_comm]; exact (L x).smul_mem a (hv f hf)

omit [IsAlgClosed k] [IsCurveField k K] [CharZero k] in
/-- In a basis of the lattice the twist bounds the orders of the coordinates. -/
theorem mem_twist_iff {L : Place k K → Submodule k V} {E : Place k K →₀ ℤ} {x : Place k K}
    {ι : Type*} {b : Basis ι K V} (hb : L x = basisLattice b x) {v : V} :
    v ∈ twist L E x ↔ ∀ i, ((-E x : ℤ) : WithTop ℤ) ≤ placeOrd x (b.repr v i) := by
  have hcoord : ∀ f i, b.repr (f • v) i = f * b.repr v i := fun f i => by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  constructor
  · intro hv i
    obtain ⟨f, hf⟩ := exists_placeOrd_eq x (E x)
    have h := hv f ((le_placeOrd_iff x _ _).1 hf.ge)
    rw [hb, mem_basisLattice] at h
    have hi := (nonneg_placeOrd_iff x _).2 (h i)
    rw [hcoord, (placeOrd x).map_mul, hf] at hi
    rcases eq_or_ne (placeOrd x (b.repr v i)) ⊤ with htop | htop
    · rw [htop]; exact le_top
    · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 htop
      rw [← ha, ← WithTop.coe_add, WithTop.coe_nonneg] at hi
      rw [← ha, WithTop.coe_le_coe]
      omega
  · intro h f hf
    rw [hb, mem_basisLattice]
    intro i
    rw [hcoord, ← nonneg_placeOrd_iff, (placeOrd x).map_mul]
    refine le_trans (le_of_eq ?_) (add_le_add ((le_placeOrd_iff x _ _).2 hf) (h i))
    rw [← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]

omit [IsAlgClosed k] [IsCurveField k K] [CharZero k] in
/-- The twist of the lattice of a basis is that of the basis scaled by an element
of order `-E x`. -/
theorem twist_eq_basisLattice {L : Place k K → Submodule k V} {E : Place k K →₀ ℤ}
    {x : Place k K} {ι : Type*} {b : Basis ι K V} (hb : L x = basisLattice b x) {f : K}
    (hf0 : f ≠ 0) (hf : ord x f = -E x) :
    twist L E x = basisLattice (b.map (LinearEquiv.smulOfUnit (Units.mk0 f hf0))) x := by
  refine Submodule.ext fun v => ?_
  rw [mem_twist_iff hb, mem_basisLattice]
  refine forall_congr' fun i => ?_
  rw [show (b.map (LinearEquiv.smulOfUnit (Units.mk0 f hf0))).repr v i = b.repr (f⁻¹ • v) i
    from rfl, map_smul, Finsupp.smul_apply, smul_eq_mul, le_placeOrd_iff, mem_ordGE]
  rcases eq_or_ne (b.repr v i) 0 with h0 | h0
  · simp [h0]
  rw [mem_ring_iff x (mul_ne_zero (inv_ne_zero hf0) h0), ord_mul x (inv_ne_zero hf0) h0, ord_inv,
    hf, or_iff_right h0]
  omega

omit [IsAlgClosed k] [IsCurveField k K] [CharZero k] in
/-- Off the divisor the twist changes nothing. -/
theorem twist_eq_of_apply_eq_zero {L : Place k K → Submodule k V} {E : Place k K →₀ ℤ}
    {x : Place k K} {ι : Type*} {b : Basis ι K V} (hb : L x = basisLattice b x) (hx : E x = 0) :
    twist L E x = basisLattice b x := by
  refine Submodule.ext fun v => ?_
  rw [mem_twist_iff hb, hx, mem_basisLattice]
  exact forall_congr' fun i => by rw [neg_zero, WithTop.coe_zero, nonneg_placeOrd_iff]

omit [IsAlgClosed k] [IsCurveField k K] [CharZero k] in
/-- The twist of a lattice family is one. -/
theorem IsLatticeFamily.twist {L : Place k K → Submodule k V} (hL : IsLatticeFamily L)
    (E : Place k K →₀ ℤ) : IsLatticeFamily (CurveField.twist L E) := by
  obtain ⟨b₀, hb₀⟩ := hL.exists_generic
  refine ⟨fun x => ?_, b₀, (hb₀.union E.hasFiniteSupport).subset fun x hx => ?_⟩
  · obtain ⟨b, hb⟩ := hL.exists_basis x
    obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
    exact ⟨_, twist_eq_basisLattice hb (zpow_ne_zero (-E x) hπ0)
      (by rw [ord_zpow, hπ, mul_one])⟩
  · by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Function.mem_support] at hn
    exact hx (twist_eq_of_apply_eq_zero hn.1 hn.2)

variable {L : Place k K → Submodule k V} {nabla : V →+ V}

omit [IsAlgClosed k] [IsCurveField k K] [CharZero k] in
/-- The matrix of a regular connection in the basis of a lattice has poles bounded by `c`. -/
theorem neg_le_repr_connection (hreg : ∀ x, ∀ v ∈ L x, ∀ h ∈ ordGE x (c x), h • nabla v ∈ L x)
    {x : Place k K} {n : ℕ} {b : Basis (Fin n) K V} (hb : L x = basisLattice b x) (i l : Fin n) :
    ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x (b.repr (nabla (b i)) l) := by
  have h : nabla (b i) ∈ twist L c x := fun h hh =>
    hreg x _ (hb ▸ self_mem_basisLattice b x i) h hh
  exact (mem_twist_iff hb).1 h l

variable [FiniteDimensional K V]

/-- **No sections in low degree.** -/
theorem H0_twist_eq_bot (hδ : ∀ g, δ g • η = KaehlerDifferential.D k K g)
    (hc : ∀ x h, h • η ∈ regularForms x ↔ ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x h)
    (hL : IsLatticeFamily L) (hnabla : ∀ (a : K) (v : V), nabla (a • v) = δ a • v + a • nabla v)
    (hreg : ∀ x, ∀ v ∈ L x, ∀ h ∈ ordGE x (c x), h • nabla v ∈ L x) {E : Place k K →₀ ℤ}
    (hE : 2 * degree E < -((finrank K V - 1 : ℕ) * max (degree c) 0)) :
    H0 (twist L E) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => by_contra fun hv0 => ?_
  choose b hb using hL.exists_basis
  have h := Canon.LanglandsStatement.LocalSystems.two_mul_degree_le (ord := placeOrd) v
    exists_placeOrd_eq (neg_le_formDerivation hδ hc) (degree_eq_zero_of_line_connection hδ hc)
    hnabla b (fun x => neg_le_repr_connection hreg (hb x)) hv0 (0 - E) fun x l => by
      rw [zero_sub, Finsupp.neg_apply]
      exact (mem_twist_iff (hb x)).1 (mem_H0.1 hv x) l
  rw [sum_sub_eq, show degree (0 : Place k K →₀ ℤ) = 0 from rfl] at h
  change 2 * (0 - degree E) ≤ (finrank K V - 1 : ℕ) * max (degree c) 0 at h
  omega

/-- **No first cohomology in high degree.** -/
theorem subsingleton_H1_twist (hη : η ≠ 0) (hδ : ∀ g, δ g • η = KaehlerDifferential.D k K g)
    (hc : ∀ x h, h • η ∈ regularForms x ↔ ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x h)
    (hL : IsLatticeFamily L) (hnabla : ∀ (a : K) (v : V), nabla (a • v) = δ a • v + a • nabla v)
    (hreg : ∀ x, ∀ v ∈ L x, ∀ h ∈ ordGE x (c x), h • nabla v ∈ L x) {E : Place k K →₀ ℤ}
    (hE : 2 * degree c + (finrank K V - 1 : ℕ) * max (degree c) 0 < 2 * degree E) :
    Subsingleton (H1 (twist L E)) := by
  have hLE := hL.twist E
  choose b hb using hL.exists_basis
  let nablaDual : Dual K V →+ Dual K V := AddMonoidHom.mk'
    (fun ψ =>
      { toFun := fun v => δ (ψ v) - ψ (nabla v)
        map_add' := fun v w => by simp only [map_add]; ring
        map_smul' := fun a v => by
          simp only [map_smul, map_add, hnabla, δ.leibniz, smul_eq_mul, RingHom.id_apply]
          ring })
    fun ψ φ => LinearMap.ext fun v => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
      ring
  have hdual : dualForms (twist L E) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun φ hφ => by_contra fun hφ0 => ?_
    let e : K →ₗ[K] Ω[K⁄k] := LinearMap.toSpanSingleton K _ η
    have he : Function.Bijective e :=
      ⟨smul_left_injective K hη, fun ω => exists_smul_eq_of_ne_zero hη ω⟩
    let ψ : Dual K V := (LinearEquiv.ofBijective e he).symm.toLinearMap ∘ₗ φ
    have hψ : ∀ v, ψ v • η = φ v := fun v => (LinearEquiv.ofBijective e he).apply_symm_apply _
    have h := Canon.LanglandsStatement.LocalSystems.two_mul_degree_le (ord := placeOrd)
      (nabla := nablaDual) ψ exists_placeOrd_eq (neg_le_formDerivation hδ hc)
      (degree_eq_zero_of_line_connection hδ hc)
      (fun a ρ => LinearMap.ext fun v => by
        simp only [nablaDual, AddMonoidHom.mk'_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, LinearMap.add_apply, δ.leibniz, smul_eq_mul]
        ring)
      (fun x => (b x).dualBasis)
      (fun x i l => by
        simp only [Basis.dualBasis_repr, nablaDual, AddMonoidHom.mk'_apply, LinearMap.coe_mk,
          AddHom.coe_mk, Basis.dualBasis_apply_self]
        refine le_trans (le_of_eq ?_)
          ((placeOrd x).map_le_sub (g := ((-c x : ℤ) : WithTop ℤ)) ?_ ?_)
        · rfl
        · split_ifs <;> simp [δ.map_one_eq_zero]
        · rw [Basis.dualBasis_apply]
          exact neg_le_repr_connection hreg (hb x) l i)
      (fun h0 => hφ0 (LinearMap.ext fun v => by rw [← hψ, h0]; simp)) (E - c) fun x l => by
        rw [Basis.dualBasis_repr, Finsupp.sub_apply]
        obtain ⟨f, hf⟩ := exists_placeOrd_eq x (-E x)
        have hmem : f • b x l ∈ twist L E x := (mem_twist_iff (hb x)).2 fun i => by
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply]
          split_ifs <;> simp [hf]
        have h := mem_dualForms.1 hφ x _ hmem
        rw [← hψ, hc, map_smul, smul_eq_mul, (placeOrd x).map_mul, hf] at h
        rcases eq_or_ne (placeOrd x (ψ (b x l))) ⊤ with htop | htop
        · rw [htop]; exact le_top
        · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 htop
          rw [← ha, ← WithTop.coe_add, WithTop.coe_le_coe] at h
          rw [← ha, WithTop.coe_le_coe]
          omega
    rw [sum_sub_eq, Subspace.dual_finrank_eq] at h
    change 2 * (degree E - degree c) ≤ (finrank K V - 1 : ℕ) * max (degree c) 0 at h
    omega
  have := hLE.isFiniteFamily.2
  refine Module.finrank_zero_iff (R := k).1 ?_
  rw [← finrank_dualForms hLE, hdual, finrank_bot]

end CurveField
