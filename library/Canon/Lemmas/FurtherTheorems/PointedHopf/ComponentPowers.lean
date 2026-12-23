import Canon.Lemmas.FurtherTheorems.PointedHopf.PowerBasis
import Canon.Lemmas.FurtherTheorems.PointedHopf.PowerCoproduct
import Canon.Lemmas.FurtherTheorems.PointedHopf.PowerFamily

/-!
# The powers of the root vectors of several components

Let skew primitive elements of a bialgebra satisfy the Serre relations inside the components of a
datum.  When the powers of the root vectors commute up to scalars, the coproduct of such a power is
made of ordered monomials in the powers for smaller roots.  So the powers are a power family when
their ordered monomials are linearly independent.

## Main definitions

* `PositiveComponents.powerDegree`: the degree of a power in the group.
* `IsPrimitiveFamily`: the skew primitive elements.
* `IsPrimitiveFamily.powerFamily`: the power family.

## Main statements

* `IsPrimitiveFamily.exists_comul_eq`: the coproduct of a power.
-/

noncomputable section

open Coalgebra FreeAlgebra GarsideBaxter.FiniteGeneration.Pointed
open scoped TensorProduct

namespace FurtherTheorems.PointedHopf

section Reorder

variable {k E : Type*} [CommRing k] [Ring E] [Algebra k E] {m : ℕ} {z : Fin m → E}
  {c : Fin m → Fin m → k}

/-- An ordered monomial times a power of one of the elements. -/
theorem exists_prod_mul_pow (h : ∀ r s, z r * z s = c r s • (z s * z r)) {y : E} {s : Fin m} {d : k}
    (hy : y = d • z s) (α : Fin m → ℕ) (e : ℕ) :
    ∃ b : k, (List.ofFn fun r => z r ^ α r).prod * y ^ e =
      b • (List.ofFn fun r => z r ^ (α + Pi.single s e : Fin m → ℕ) r).prod := by
  induction e with
  | zero => exact ⟨1, by simp⟩
  | succ e ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨b', hb'⟩ := exists_prod_mul h (α + Pi.single s e) s
    refine ⟨b * d * b', ?_⟩
    rw [pow_succ, ← mul_assoc, hb, hy, smul_mul_assoc, mul_smul_comm, hb', smul_smul, smul_smul,
      add_assoc, ← Pi.single_add]

/-- An ordered monomial times a product of powers in any order. -/
theorem exists_prod_mul_prod (h : ∀ r s, z r * z s = c r s • (z s * z r)) {n : ℕ} {y : Fin n → E}
    {τ : Fin n → Fin m} {d : Fin n → k} (hy : ∀ t, y t = d t • z (τ t)) (α : Fin m → ℕ)
    (e : Fin n → ℕ) : ∃ b : k,
      (List.ofFn fun r => z r ^ α r).prod * (List.ofFn fun t => y t ^ e t).prod =
        b • (List.ofFn fun r => z r ^ (α + ∑ t, Pi.single (τ t) (e t) : Fin m → ℕ) r).prod := by
  induction n generalizing α with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := exists_prod_mul_pow h (hy 0) α (e 0)
    obtain ⟨b', hb'⟩ := ih (fun t => hy t.succ) (α + Pi.single (τ 0) (e 0)) fun t => e t.succ
    refine ⟨b * b', ?_⟩
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, hb, smul_mul_assoc, hb', smul_smul,
      Fin.sum_univ_succ, ← add_assoc]

/-- An element that commutes up to scalars with others commutes so with products of their
powers. -/
theorem exists_mul_prod {g : E} {η : Fin m → k} (h : ∀ r, g * z r = η r • (z r * g))
    (α : Fin m → ℕ) : ∃ b : k, g * (List.ofFn fun r => z r ^ α r).prod =
      b • ((List.ofFn fun r => z r ^ α r).prod * g) := by
  let S : Submonoid E :=
    { carrier := {y | ∃ b : k, g * y = b • (y * g)}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro y y' ⟨b, hb⟩ ⟨b', hb'⟩
        exact ⟨b * b', by
          rw [← mul_assoc, hb, smul_mul_assoc, mul_assoc, hb', mul_smul_comm, smul_smul,
            mul_assoc]⟩ }
  refine (list_prod_mem fun y hy => ?_ : (List.ofFn fun r => z r ^ α r).prod ∈ S)
  obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hy
  exact pow_mem (show z r ∈ S from ⟨η r, h r⟩) _

/-- A product of powers whose exponents are collected from a map. -/
theorem prod_pow_sum_single {M : Type*} [CommMonoid M] {n : ℕ} (g : Fin m → M) (τ : Fin n → Fin m)
    (e : Fin n → ℕ) : ∏ s, g s ^ (∑ t, Pi.single (τ t) (e t) : Fin m → ℕ) s =
      ∏ t, g (τ t) ^ e t := by
  simp_rw [Finset.sum_apply, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun t _ => (Finset.prod_eq_single (τ t) (fun s _ hs => ?_)
    (by simp)).trans (by rw [Pi.single_eq_same])
  rw [Pi.single_eq_of_ne hs, pow_zero]

/-- A sum of multiples whose coefficients are collected from a map. -/
theorem sum_sum_single_mul {n : ℕ} (f : Fin m → ℕ) (τ : Fin n → Fin m) (e : Fin n → ℕ) :
    ∑ s, (∑ t, Pi.single (τ t) (e t) : Fin m → ℕ) s * f s = ∑ t, e t * f (τ t) := by
  simp_rw [Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [Pi.single_apply]

end Reorder

variable {k ι Γ A : Type*} [Field k] [Fintype ι] [DecidableEq ι] [CommGroup Γ] [Ring A]
  [Bialgebra k A] {D : Datum k Γ ι}

omit [Fintype ι] [DecidableEq ι] in
/-- The value of a word in the letters with a property. -/
theorem lift_incl {E : Type*} [Semiring E] [Algebra k E] {p : ι → Prop} (x : ι → E)
    (u : FreeAlgebra k {i // p i}) : lift k x (incl u) = lift k (fun i : {i // p i} => x i) u :=
  DFunLike.congr_fun (f := (lift k x).comp incl) (FreeAlgebra.hom_ext (funext fun i => by simp)) u

/-- Skew primitive elements of a bialgebra with the Serre relations of the components. -/
structure IsPrimitiveFamily (C : PositiveComponents D) (K : Γ →* A) (x : ι → A) : Prop where
  /-- The group-like elements. -/
  isGroupLikeElem : ∀ a, IsGroupLikeElem k (K a)
  /-- The coproduct. -/
  comul_x : ∀ i, comul (x i) = x i ⊗ₜ[k] 1 + K (D.g i) ⊗ₜ x i
  /-- The action of the group. -/
  K_mul_x : ∀ a i, K a * x i = (D.χ i a : k) • (x i * K a)
  /-- The Serre relations. -/
  rel : ∀ u ∈ C.serreRelations, lift k x u = 0

namespace PositiveComponents

variable (C : PositiveComponents D)

/-- The degree of the power of a root vector in the group. -/
def powerDegree (r : C.Position) : Γ :=
  ∏ i, D.g i ^ C.powerDeg r i

/-- The exponents of the coproduct of a power. -/
def powerExponents {m : ℕ} (σ : Fin m ≃ C.Position) (r : Fin m) :
    Set ((Fin m → ℕ) × (Fin m → ℕ)) :=
  {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
    ∀ i, ∑ s, (p.1 s + p.2 s) * C.rootDeg (σ s) i = C.rootDeg (σ r) i}

/-- The weights of monomials of one component in terms of the degrees. -/
theorem sum_rootDeg {n : Fin C.bound} {b e : Fin (C.part n).w.length → ℕ} {t}
    (h : QuantumGroup.Uq.posWeight (C.part n).C (C.part n).w b +
      QuantumGroup.Uq.posWeight (C.part n).C (C.part n).w e = (C.part n).C.wordRoot (C.part n).w t)
    (i : ι) : ∑ s, (b s + e s) * C.rootDeg ⟨n, s⟩ i = C.rootDeg ⟨n, t⟩ i := by
  by_cases hi : C.comp i = n
  · have h1 := DFunLike.congr_fun h ⟨i, hi⟩
    change (∑ t, b t • (C.part n).C.wordRoot (C.part n).w t +
      ∑ t, e t • (C.part n).C.wordRoot (C.part n).w t) _ = _ at h1
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, ← Finset.sum_add_distrib, ← add_smul,
      ← PositiveDatum.cast_rootDegree, nsmul_eq_mul] at h1
    simp only [PositiveComponents.rootDeg, dif_pos hi]
    exact_mod_cast h1
  · simp [PositiveComponents.rootDeg, hi]

/-- The powers in the coproduct have smaller height. -/
theorem sum_rootDeg_lt {m : ℕ} {σ : Fin m ≃ C.Position} {r : Fin m} {p : (Fin m → ℕ) × (Fin m → ℕ)}
    (hp : p ∈ C.powerExponents σ r) {s : Fin m} (hs : p.1 s ≠ 0 ∨ p.2 s ≠ 0) :
    ∑ i, C.rootDeg (σ s) i < ∑ i, C.rootDeg (σ r) i := by
  obtain ⟨h1, h2, h⟩ := hp
  have hle : ∀ (a : Fin m → ℕ) s, a s ≠ 0 →
      ∑ i, C.rootDeg (σ s) i ≤ ∑ s, a s * ∑ i, C.rootDeg (σ s) i := fun a s ha =>
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha)).trans
      (Finset.single_le_sum (f := fun s => a s * ∑ i, C.rootDeg (σ s) i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ s))
  have hpos : ∀ a : Fin m → ℕ, a ≠ 0 → 0 < ∑ s, a s * ∑ i, C.rootDeg (σ s) i := fun a ha => by
    obtain ⟨s, hs⟩ := Function.ne_iff.1 ha
    refine (Nat.pos_of_ne_zero fun h0 => C.rootDeg_ne_zero (σ s) ?_).trans_le (hle a s hs)
    exact funext fun i => Finset.sum_eq_zero_iff.1 h0 i (Finset.mem_univ i)
  have hsum : ∑ s, p.1 s * ∑ i, C.rootDeg (σ s) i + ∑ s, p.2 s * ∑ i, C.rootDeg (σ s) i =
      ∑ i, C.rootDeg (σ r) i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl fun i _ => h i, Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by rw [← add_mul, Finset.mul_sum]
  have := hpos _ h1
  have := hpos _ h2
  rcases hs with hs | hs
  · have := hle _ s hs
    omega
  · have := hle _ s hs
    omega

end PositiveComponents

namespace IsPrimitiveFamily

variable {C : PositiveComponents D} {K : Γ →* A} {x : ι → A} (h : IsPrimitiveFamily C K x)

/-- The elements of one component. -/
def family (n : ℕ) : PositiveFamily (C.part n) A Γ where
  g i := D.g i
  χ i := D.χ i
  group := K
  isGroupLikeElem := h.isGroupLikeElem
  x i := x i
  comul_x i := h.comul_x i
  group_mul_x a i := h.K_mul_x a i
  q_eq i j := (C.q_eq n i j).symm
  serre i j hij := by
    have h1 := h.rel _ ⟨n, i, j, hij, rfl⟩
    rwa [← incl_adString (C.q_eq n), lift_incl] at h1

/-- The power of a root vector of one component. -/
theorem power_family {n : Fin C.bound} (r : Fin (C.part n).w.length) :
    (h.family n).power r = lift k x (C.rootPower ⟨n, r⟩) := by
  rw [C.rootPower_eq_incl, lift_incl]
  rfl

/-- The monomials in the powers of one component. -/
theorem powerMonomial_family {n : Fin C.bound} (b : Fin (C.part n).w.length → ℕ) :
    (h.family n).powerMonomial b =
      (List.ofFn fun t => lift k x (C.rootPower ⟨n, t⟩) ^ b t).prod := by
  rw [PositiveFamily.powerMonomial, PositiveDatum.monomial, map_list_prod, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun t => ?_)
  rw [← h.power_family, PositiveFamily.power, ← map_pow, PositiveDatum.z, ← pow_mul]
  rfl

/-- The group-like elements of the degrees of the monomials. -/
theorem torus_family {n : Fin C.bound} (b : Fin (C.part n).w.length → ℕ) :
    (h.family n).torus (⇑((C.part n).l • QuantumGroup.Uq.posWeight (C.part n).C (C.part n).w b)) =
      K (∏ t, C.powerDegree ⟨n, t⟩ ^ b t) := by
  have h1 : ∀ t, C.powerDegree ⟨n, t⟩ = ∏ i : {i // C.comp i = n},
      D.g i ^ ((C.part n).l * (C.part n).rootDegree t i) := fun t =>
    (Fintype.prod_of_injective _ Subtype.val_injective _ _ (fun i hi => by
      rw [PositiveComponents.powerDeg, PositiveComponents.rootDeg,
        dif_neg fun hn => hi ⟨⟨i, hn⟩, rfl⟩, mul_zero, pow_zero])
        fun i => by rw [PositiveComponents.powerDeg, PositiveComponents.rootDeg,
          dif_pos i.2]).symm
  have h2 : ∀ i, ((C.part n).l • QuantumGroup.Uq.posWeight (C.part n).C (C.part n).w b) i =
      ((∑ t, (C.part n).l * (C.part n).rootDegree t i * b t : ℕ) : ℤ) := fun i => by
    change ((C.part n).l • ∑ t, b t • (C.part n).C.wordRoot (C.part n).w t) i = _
    simp only [Finsupp.smul_apply, Finsupp.finsetSum_apply, Finset.smul_sum, Nat.cast_sum,
      Nat.cast_mul, PositiveDatum.cast_rootDegree, nsmul_eq_mul, mul_assoc, mul_comm (b _ : ℤ)]
  refine congrArg K ?_
  rw [Finset.prod_congr rfl fun t _ => congrArg (· ^ b t) (h1 t),
    Finset.prod_congr rfl fun i _ => by rw [h2, zpow_natCast, ← Finset.prod_pow_eq_pow_sum]]
  simp_rw [← Finset.prod_pow, ← pow_mul]
  exact Finset.prod_comm

/-- The group-like element of the degree of a power. -/
theorem torus_wordRoot {n : Fin C.bound} (r : Fin (C.part n).w.length) :
    (h.family n).torus (⇑((C.part n).l • (C.part n).C.wordRoot (C.part n).w r)) =
      K (C.powerDegree ⟨n, r⟩) := by
  have h1 := h.torus_family (Pi.single r 1)
  rw [QuantumGroup.Uq.posWeight_single, one_smul, Finset.prod_eq_single r (fun t _ ht => by
    rw [Pi.single_eq_of_ne ht, pow_zero]) (by simp), Pi.single_eq_same, pow_one] at h1
  exact h1

include h in
/-- **The coproduct of a power of a root vector.** -/
theorem comul_sub_mem [CharZero k] {m : ℕ} {σ : Fin m ≃ C.Position} {z : Fin m → A}
    (hz : ∀ r, ∃ c : kˣ, z r = (c : k) • lift k x (C.rootPower (σ r))) {c : Fin m → Fin m → k}
    {η : Fin m → Γ → k} (hs : IsSkewCommuting c η K z) (r : Fin m) :
    comul (R := k) (z r) - z r ⊗ₜ[k] 1 - K (C.powerDegree (σ r)) ⊗ₜ z r ∈
      Submodule.span k ((fun p => skewMonomial K z (p.1, ∏ s, C.powerDegree (σ s) ^ p.2 s) ⊗ₜ[k]
        skewMonomial K z (p.2, 1)) '' C.powerExponents σ r) := by
  choose u hu using hz
  obtain ⟨⟨n, t⟩, ht⟩ : ∃ s, σ r = s := ⟨_, rfl⟩
  have h0 := (h.family n).comul_power_sub_mem t
  rw [h.torus_wordRoot, h.power_family] at h0
  rw [hu, ht, map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← smul_sub, ← smul_sub]
  refine Submodule.smul_mem _ _ ((Submodule.span_le.2 ?_) h0)
  rintro _ ⟨b, e, hb, he, hbe, rfl⟩
  let τ : Fin (C.part n).w.length → Fin m := fun s => σ.symm ⟨n, s⟩
  have hσ : ∀ s, σ (τ s) = ⟨n, s⟩ := fun s => σ.apply_symm_apply _
  have hτ : ∀ s, lift k x (C.rootPower ⟨n, s⟩) = ((u (τ s))⁻¹ : k) • z (τ s) := fun s => by
    rw [hu, hσ, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
  have h1 : ∀ e, ∃ a : k, (h.family n).powerMonomial e =
      a • (List.ofFn fun r => z r ^ (∑ t, Pi.single (τ t) (e t) : Fin m → ℕ) r).prod := fun e => by
    obtain ⟨a, ha⟩ := exists_prod_mul_prod hs.mul_mul hτ 0 e
    refine ⟨a, ?_⟩
    simpa [h.powerMonomial_family] using ha
  obtain ⟨b₁, hb₁⟩ := h1 b
  obtain ⟨e₁, he₁⟩ := h1 e
  set β : Fin m → ℕ := ∑ t, Pi.single (τ t) (b t)
  set γ : Fin m → ℕ := ∑ t, Pi.single (τ t) (e t)
  obtain ⟨d, hd⟩ := exists_mul_prod (hs.group_mul (∏ s, C.powerDegree (σ s) ^ β s)) γ
  have h2 : (h.family n).torus
      (⇑((C.part n).l • QuantumGroup.Uq.posWeight (C.part n).C (C.part n).w b)) =
        K (∏ s, C.powerDegree (σ s) ^ β s) := by
    rw [h.torus_family, prod_pow_sum_single]
    simp only [hσ]
  have h3 : ∀ e : Fin (C.part n).w.length → ℕ, e ≠ 0 →
      (∑ t, Pi.single (τ t) (e t) : Fin m → ℕ) ≠ 0 := fun e he h0 => he <| by
    have h5 := sum_sum_single_mul (fun _ => 1) τ e
    simp only [h0, Pi.zero_apply, Finset.sum_const_zero, mul_one] at h5
    exact funext fun t => Finset.sum_eq_zero_iff.1 h5.symm t (Finset.mem_univ t)
  have h4 : (γ, β) ∈ C.powerExponents σ r := ⟨h3 e he, h3 b hb, fun i => by
    have h5 := C.sum_rootDeg ((add_comm _ _).trans hbe) i
    have h6 := sum_sum_single_mul (fun s => C.rootDeg (σ s) i) τ
    simp only [hσ] at h6
    simp only [add_mul, Finset.sum_add_distrib] at h5 ⊢
    rw [h6, h6, h5, ht]⟩
  rw [h2, hb₁, he₁, mul_smul_comm, hd, smul_smul, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h4, ?_⟩)
  simp [skewMonomial]

include h in
/-- The coefficients of the coproduct of a power. -/
theorem exists_comul_eq [CharZero k] {m : ℕ} {σ : Fin m ≃ C.Position} {z : Fin m → A}
    (hz : ∀ r, ∃ c : kˣ, z r = (c : k) • lift k x (C.rootPower (σ r))) {c : Fin m → Fin m → k}
    {η : Fin m → Γ → k} (hs : IsSkewCommuting c η K z) (r : Fin m) :
    ∃ t : (Fin m → ℕ) × (Fin m → ℕ) →₀ k, (t.support : Set _) ⊆ C.powerExponents σ r ∧
      comul (z r) = z r ⊗ₜ[k] 1 + K (C.powerDegree (σ r)) ⊗ₜ z r + t.sum fun p c => c •
        (skewMonomial K z (p.1, ∏ s, C.powerDegree (σ s) ^ p.2 s) ⊗ₜ[k]
          skewMonomial K z (p.2, 1)) := by
  obtain ⟨t, ht, e⟩ :=
    (Finsupp.mem_span_image_iff_linearCombination k).1 (h.comul_sub_mem hz hs r)
  exact ⟨t, ht, by rw [← sub_eq_iff_eq_add', ← sub_sub]; exact e.symm⟩

end IsPrimitiveFamily

/-- **The powers of the root vectors as a power family.** -/
def IsPrimitiveFamily.powerFamily {U : Type*} [Ring U] [HopfAlgebra k U] [CharZero k]
    {C : PositiveComponents D} {K : Γ →* U} {x : ι → U} (h : IsPrimitiveFamily C K x) {m : ℕ}
    {σ : Fin m ≃ C.Position} {z : Fin m → U}
    (hz : ∀ r, ∃ c : kˣ, z r = (c : k) • lift k x (C.rootPower (σ r))) {χ : Fin m → Γ →* kˣ}
    (hs : IsSkewCommuting (fun r s => (χ s (C.powerDegree (σ r)) : k)) (fun r a => (χ r a : k)) K z)
    (hli : LinearIndependent k (skewMonomial K z)) : PowerFamily k U Γ m where
  K := K
  isGroupLikeElem := h.isGroupLikeElem
  z := z
  g r := C.powerDegree (σ r)
  χ := χ
  ht r := ∑ i, C.rootDeg (σ r) i
  isSkewCommuting := hs
  linearIndependent := hli
  coeff r := (h.exists_comul_eq hz hs r).choose
  comul_z r := (h.exists_comul_eq hz hs r).choose_spec.2
  ne_zero r _ hp := ((h.exists_comul_eq hz hs r).choose_spec.1 hp).1
  ht_lt r _ hp _ := C.sum_rootDeg_lt ((h.exists_comul_eq hz hs r).choose_spec.1 hp)

end FurtherTheorems.PointedHopf
