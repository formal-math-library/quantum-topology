/-
The values of the root vectors in type A₂.
-/
import Canon.Lemmas.Algebra.QOscillatorChebyshev
import Canon.Lemmas.Export.QuantumGroup.LongestWordGeneration
import Canon.Lemmas.FurtherTheorems.PointedHopf.SimpleRoot
import Canon.Lemmas.QuantumGroup.CartanProduct
import Canon.Lemmas.QuantumGroup.TypeATwoRootVector
import Canon.Lemmas.RootSystem.LongestWords

/-!
# Type `A₂`

The coproduct of a power of a braided commutator of two skew primitive elements.
-/

noncomputable section

open scoped TensorProduct

namespace FurtherTheorems.PointedHopf

section Commute

variable {k U : Type*} [Field k] [Ring U] [Algebra k U] {g x y : U} {p r : k}

/-- An element that commutes with two others up to scalars commutes with their product. -/
theorem mul_mul_of_smul (hx : g * x = p • (x * g)) (hy : g * y = r • (y * g)) :
    g * (x * y) = (p * r) • (x * y * g) := by
  rw [← mul_assoc, hx, smul_mul_assoc, mul_assoc, hy, mul_smul_comm, smul_smul, mul_assoc]

/-- An element that commutes with two others up to scalars commutes with their braided
commutator. -/
theorem mul_sub_of_smul (hx : g * x = p • (x * g)) (hy : g * y = r • (y * g)) (a : k) :
    g * (x * y - a • (y * x)) = (p * r) • ((x * y - a • (y * x)) * g) := by
  rw [mul_sub, mul_smul_comm, mul_mul_of_smul hx hy, mul_mul_of_smul hy hx, sub_mul,
    smul_mul_assoc, smul_sub, smul_smul, smul_smul, mul_comm r p, mul_comm a]

/-- Powers of a product of two elements that commute up to a scalar. -/
theorem mul_pow_of_smul (hx : g * x = p • (x * g)) (n : ℕ) :
    (x * g) ^ n = p ^ n.choose 2 • (x ^ n * g ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h (m : ℕ) : g ^ m * x = p ^ m • (x * g ^ m) := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, mul_assoc, hx, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc,
          smul_smul, mul_assoc, ← pow_succ, ← pow_succ']
    rw [pow_succ, ih, smul_mul_assoc, mul_assoc, ← mul_assoc (g ^ n), h, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← pow_add, Nat.choose_succ_succ' n 1, Nat.choose_one_right,
      add_comm n, mul_assoc, ← pow_succ, ← mul_assoc, ← pow_succ]

/-- Powers of a sum of three elements that commute up to a root of unity. -/
theorem add_add_pow {N : ℕ} (hp : IsPrimitiveRoot p N) (hN : 0 < N) {z : U}
    (hyx : y * x = p • (x * y)) (hzx : z * x = p • (x * z)) (hzy : z * y = p • (y * z)) :
    (x + y + z) ^ N = x ^ N + y ^ N + z ^ N := by
  rw [QOscillator.add_pow_of_isPrimitiveRoot (x := x + y) (y := z)
    (by rw [mul_add, hzx, hzy, add_mul, smul_add]) hp hN,
    QOscillator.add_pow_of_isPrimitiveRoot hyx hp hN]

end Commute

/-- A Serre relation for one order of two elements gives one for the other order. -/
theorem mul_commutator_of_serre {k U : Type*} [Field k] [Ring U] [Algebra k U] {x y : U} {q a b : k}
    (habq : a * b * q = 1)
    (h : y * (y * x - b • (x * y)) = (q * b) • ((y * x - b • (x * y)) * y)) :
    y * (x * y - a • (y * x)) = b • ((x * y - a • (y * x)) * y) := by
  have h1 : y * (y * x) = (b + q * b) • (y * (x * y)) - (q * b * b) • (x * (y * y)) := by
    rw [mul_sub, mul_smul_comm, sub_mul, smul_mul_assoc, mul_assoc, mul_assoc,
      sub_eq_iff_eq_add] at h
    rw [h]
    module
  rw [mul_sub, mul_smul_comm, sub_mul, smul_mul_assoc, mul_assoc, mul_assoc, h1]
  match_scalars
  · linear_combination -habq
  · linear_combination b * habq

section Commutator

variable {k U : Type*} [Field k] [Ring U] [Algebra k U] {x y g h : U} {q a b : k}
  (hgx : g * x = q • (x * g)) (hgy : g * y = a • (y * g)) (hhx : h * x = b • (x * h))
  (hhy : h * y = q • (y * h)) (hgh : g * h = h * g) (habq : a * b * q = 1)
  (hx : x * (x * y - a • (y * x)) = (q * a) • ((x * y - a • (y * x)) * x))
  (hy : y * (x * y - a • (y * x)) = b • ((x * y - a • (y * x)) * y))

include hgx hgy hhx hhy hgh habq hx hy

/-- **The power of the coproduct of a braided commutator** at a root of unity. -/
theorem comul_commutator_pow {N : ℕ} (hq : IsPrimitiveRoot q N) (hN : 0 < N) :
    ((x * y - a • (y * x)) ⊗ₜ[k] (1 : U) + (1 - a * b) • ((x * h) ⊗ₜ[k] y) +
        (g * h) ⊗ₜ[k] (x * y - a • (y * x))) ^ N =
      ((x * y - a • (y * x)) ^ N) ⊗ₜ[k] (1 : U) +
        ((1 - a * b) ^ N * b ^ N.choose 2) • ((x ^ N * h ^ N) ⊗ₜ[k] (y ^ N)) +
          (g ^ N * h ^ N) ⊗ₜ[k] ((x * y - a • (y * x)) ^ N) := by
  set z := x * y - a • (y * x) with hz
  have hhz : h * z = (b * q) • (z * h) := mul_sub_of_smul hhx hhy a
  have hgz : g * z = (q * a) • (z * g) := mul_sub_of_smul hgx hgy a
  rw [add_add_pow hq hN]
  · rw [smul_pow, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_pow, one_pow, mul_pow_of_smul hhx, ← TensorProduct.smul_tmul',
      smul_smul, Commute.mul_pow hgh]
  · rw [smul_mul_assoc, mul_smul_comm, smul_comm q, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_assoc, hhz, mul_smul_comm, ← mul_assoc, hx,
      smul_mul_assoc, smul_smul, mul_one, one_mul, ← TensorProduct.smul_tmul', mul_assoc z]
    congr 2
    linear_combination q * habq
  · rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc, hhz,
      mul_smul_comm, ← mul_assoc, hgz, smul_mul_assoc, smul_smul, mul_one, one_mul,
      ← TensorProduct.smul_tmul', mul_assoc z]
    congr 1
    linear_combination q * habq
  · have e : g * h * (x * h) = (q * b) • (x * h * (g * h)) := by
      rw [mul_assoc g, ← mul_assoc h, hhx, smul_mul_assoc, mul_smul_comm, mul_assoc x,
        ← mul_assoc g, hgx, smul_mul_assoc, smul_smul, mul_comm b, mul_assoc x, mul_assoc x h,
        ← mul_assoc h g, ← hgh, mul_assoc g]
    rw [mul_smul_comm, smul_mul_assoc, smul_comm q, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, hy, e, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_smul q]

end Commutator

/-- A sum over two exponents one. -/
theorem sum_single_add_single {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι → M) (r s : ι) :
    ∑ i, ((Pi.single r 1 : ι → ℕ) i + (Pi.single s 1 : ι → ℕ) i) • f i = f r + f s := by
  simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]

/-- A product with a single exponent one. -/
theorem prod_pow_single {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M] (f : ι → M)
    (r : ι) : ∏ i, f i ^ (Pi.single r 1 : ι → ℕ) i = f r := by
  simp [Pi.single_apply, pow_ite]

section TypeATwo

open FreeAlgebra QuantumGroup FiniteCartanDatum LinkedHopfAlgebra
open GarsideBaxter.FiniteGeneration.Pointed

variable {Γ k : Type*} [CommGroup Γ] [Field k] {D : FiniteCartanDatum 2 Γ k}
  (hD : D.toCartanDatum = CartanDatum.typeA 2) (lam : D.LinkingParameters)

include hD

/-- The scalars of a datum of type `A₂`. -/
theorem χ_typeATwo : D.χ 1 (D.g 1) = D.χ 0 (D.g 0) ∧
    D.χ 1 (D.g 0) * D.χ 0 (D.g 1) * D.χ 0 (D.g 0) = 1 := by
  have h01 : D.cartan 0 1 = -1 := by rw [hD]; decide
  have h10 : D.cartan 1 0 = -1 := by rw [hD]; decide
  have h1 := D.cartan_condition 0 1
  have h2 := D.cartan_condition 1 0
  rw [h01, zpow_neg_one] at h1
  rw [h10, zpow_neg_one, mul_comm, h1] at h2
  exact ⟨(inv_injective h2).symm, by rw [h1, inv_mul_cancel]⟩

/-- The Serre relations of a datum of type `A₂`. -/
theorem x_mul_commutator {i j : Fin 2} (hij : i ≠ j) :
    x lam i * (x lam i * x lam j - (D.χ j (D.g i) : k) • (x lam j * x lam i)) =
      ((D.χ i (D.g i) : k) * D.χ j (D.g i)) •
        ((x lam i * x lam j - (D.χ j (D.g i) : k) • (x lam j * x lam i)) * x lam i) := by
  have ha : D.cartan i j = -1 := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    all_goals rw [hD]; decide
  have h := iterate_ad_eq_zero (lam := lam) hij (Quot.sound (by rw [ha]; decide))
  have hact := group_mul_of_action group_mul_x_mul_group (K := group lam)
  rw [CartanDatum.serreExp, ha] at h
  change D.ad _ _ i (D.ad _ _ i (x lam j)) = 0 at h
  rw [ad_eq hact, ad, conj_eq_smul (group lam)
    (mul_sub_of_smul (hact (D.g i) i) (hact (D.g i) j) _), sub_eq_zero, smul_mul_assoc] at h
  exact h

/-- The coproduct of the powers of the braided commutator. -/
theorem comul_commutator_pow_typeATwo [D.HasOddOrders] :
    Coalgebra.comul (R := k) ((x lam 0 * x lam 1 - (D.χ 1 (D.g 0) : k) • (x lam 1 * x lam 0)) ^
        orderOf (D.χ 0 (D.g 0))) =
      ((x lam 0 * x lam 1 - (D.χ 1 (D.g 0) : k) • (x lam 1 * x lam 0)) ^
        orderOf (D.χ 0 (D.g 0))) ⊗ₜ 1 +
      ((1 - (D.χ 1 (D.g 0) * D.χ 0 (D.g 1) : k)) ^ orderOf (D.χ 0 (D.g 0)) *
        (D.χ 0 (D.g 1) : k) ^ (orderOf (D.χ 0 (D.g 0))).choose 2) •
          ((x lam 0 ^ orderOf (D.χ 0 (D.g 0)) * group lam (D.g 1) ^ orderOf (D.χ 0 (D.g 0))) ⊗ₜ
            (x lam 1 ^ orderOf (D.χ 0 (D.g 0)))) +
      (group lam (D.g 0) ^ orderOf (D.χ 0 (D.g 0)) * group lam (D.g 1) ^ orderOf (D.χ 0 (D.g 0))) ⊗ₜ
        ((x lam 0 * x lam 1 - (D.χ 1 (D.g 0) : k) • (x lam 1 * x lam 0)) ^
          orderOf (D.χ 0 (D.g 0))) := by
  have hact := group_mul_of_action group_mul_x_mul_group (K := group lam)
  have hN := (HasOddOrders.odd (D := D) 0).pos
  have habq : (D.χ 1 (D.g 0) : k) * D.χ 0 (D.g 1) * D.χ 0 (D.g 0) = 1 := by
    rw [← Units.val_mul, ← Units.val_mul, (χ_typeATwo hD).2, Units.val_one]
  have h11 := (χ_typeATwo hD).1
  have h := comul_commutator_pow (hact (D.g 0) 0) (hact (D.g 0) 1) (hact (D.g 1) 0)
    (h11 ▸ hact (D.g 1) 1) (by rw [← map_mul, mul_comm, map_mul]) habq
    (x_mul_commutator hD lam zero_ne_one)
    (mul_commutator_of_serre habq (by simpa only [h11] using x_mul_commutator hD lam one_ne_zero))
    (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf (D.χ 0 (D.g 0)))) hN
  rw [← h]
  change comulHom lam _ = _
  rw [map_pow]
  congr 1
  rw [map_sub, map_smul, map_mul, map_mul, comulHom_x, comulHom_x]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hact,
    ← TensorProduct.smul_tmul', TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    TensorProduct.tmul_smul]
  rw [show group lam (D.g 1) * group lam (D.g 0) = group lam (D.g 0) * group lam (D.g 1) by
    rw [← map_mul, mul_comm, map_mul]]
  module

/-- The braided commutator `[x_1, x_2]`, divided by `χ_2(g_1) ζ`, gives the root vector of
`α_1 + α_2`.  Here `ζ` has odd order and the square `χ_1(g_1)`. -/
theorem FiniteCartanDatum.isRootVector_typeATwo {ζ : kˣ} (hodd : Odd (orderOf ζ))
    (hζ : ∀ i, D.χ i (D.g i) = ζ ^ 2) :
    D.IsRootVector [0, 1, 0] (1 : Fin 3) ((((D.χ 1 (D.g 0) * ζ)⁻¹ : kˣ) : k) •
      (ι k 0 * ι k 1 - (D.χ 1 (D.g 0) : k) • (ι k 1 * ι k 0))) := by
  have h01 : D.cartan 0 1 = -1 := by rw [hD]; decide
  have hroot : ⇑(D.wordRoot [0, 1, 0] (1 : Fin 3)) = Pi.single 0 1 + Pi.single 1 1 := by
    rw [hD, CartanDatum.typeA2_wordRoot.2.1, Finsupp.coe_add, Finsupp.single_eq_pi_single,
      Finsupp.single_eq_pi_single]
  have hmem (i j : Fin 2) : ι k i * ι k j ∈ freePiece k (Pi.single i 1 + Pi.single j 1) :=
    mul_mem_freePiece (ι_mem_freePiece i) (ι_mem_freePiece j)
  have : D.HasOddOrders :=
    { odd := fun i => by rwa [hζ, Nat.Coprime.orderOf_pow hodd.coprime_two_right]
      coprime_three := fun i j h =>
        absurd h (by rw [hD]; fin_cases i <;> fin_cases j <;> decide) }
  have hζ' (i) (_ : D.component i = D.component (([0, 1, 0] : List (Fin 2)).get (1 : Fin 3))) :
      D.χ i (D.g i) = ζ ^ (2 * D.d i) := by rw [hζ, hD]; rfl
  refine ⟨?_, ζ, hodd, hζ', (D.isOddCartanType.eq_posRootVector_iff (w := [0, 1, 0])
    (hD ▸ CartanDatum.isLongestWord_typeA_two) (1 : Fin 3) hodd hζ').1 ?_⟩
  · rw [hroot]
    exact Submodule.smul_mem _ _ (sub_mem (hmem 0 1)
      (Submodule.smul_mem _ _ (add_comm (Pi.single 0 1 : Fin 2 → ℤ) _ ▸ hmem 1 0)))
  · have hp : D.pairing 0 1 = -1 := by
      rw [CartanDatum.pairing, h01, hD]
      rfl
    have e := rootVectorE_typeA_two ζ (Uq.deConciniKacSpecialization.E k D.toCartanDatum ζ)
      (Uq.deConciniKacSpecialization.F k D.toCartanDatum ζ)
      (fun i => Uq.deConciniKacSpecialization.K k D.toCartanDatum ζ (Finsupp.single i 1))
      fun i => Uq.deConciniKacSpecialization.K k D.toCartanDatum ζ (Finsupp.single i (-1))
    rw [← hD] at e
    refine Eq.trans ?_ e.symm
    have h1 : D.cocycle ζ 0 1 = (D.χ 1 (D.g 0) * ζ : kˣ) := by simp [cocycle, hp]
    have h2 : D.cocycle ζ 1 0 = 1 := by simp [cocycle]
    simp only [map_smul, map_sub, twist_ι_mul, twist_ι, scaleHom_ι, h1, h2, mul_smul_comm, one_smul,
      map_mul, lift_ι_apply, smul_sub, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    congr 3
    group

/-- **The value of the root vector of `α_1 + α_2`** in type `A₂`. -/
theorem IsRootValue.eq_typeATwo [IsAlgClosed k] [CharZero k] [D.HasOddOrders]
    {h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
      orderOf (D.χ i (D.g i)) ≠ 3}
    (hw : D.IsLongestWord [0, 1, 0]) {μ : Fin 3 → k} {u : Fin 3 → MonoidAlgebra k Γ}
    (hu : IsRootValue h3 lam hw μ u) (hμ : ∀ r : Fin 3, μ r ≠ 0 →
      D.characterAt (D.wordRoot [0, 1, 0] r) ^ D.rootOrder [0, 1, 0] r = 1) :
    u 1 = μ 1 • (1 - MonoidAlgebra.of k Γ
        ((D.g 0) ^ orderOf (D.χ 0 (D.g 0)) * (D.g 1) ^ orderOf (D.χ 0 (D.g 0)))) +
      ((1 - (D.χ 0 (D.g 0) : k)⁻¹) ^ orderOf (D.χ 0 (D.g 0)) * μ 0 * μ 2) •
        (1 - MonoidAlgebra.of k Γ (D.g 1 ^ orderOf (D.χ 0 (D.g 0)))) := by
  set N := orderOf (D.χ 0 (D.g 0)) with hN
  have h11 := (χ_typeATwo hD).1
  have hr : ∀ r : Fin 3, D.wordRoot [0, 1, 0] r = ![Finsupp.single 0 1,
      Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 1] r := fun r => by
    rw [hD]
    fin_cases r
    exacts [CartanDatum.typeA2_wordRoot.1, CartanDatum.typeA2_wordRoot.2.1,
      CartanDatum.typeA2_wordRoot.2.2]
  have hr0 : D.wordRoot [0, 1, 0] (0 : Fin 3) = Finsupp.single 0 1 := hr 0
  have hr2 : D.wordRoot [0, 1, 0] (2 : Fin 3) = Finsupp.single 1 1 := hr 2
  have hord : ∀ r : Fin 3, D.rootOrder [0, 1, 0] r = N := fun r => by
    fin_cases r
    exacts [rfl, congrArg orderOf h11, rfl]
  obtain ⟨ζ, hζ, hj⟩ := D.isOddCartanType.exists_root 0
  replace hj (i : Fin 2) : D.χ i (D.g i) = ζ ^ 2 := by
    have h0 : D.χ 0 (D.g 0) = ζ ^ 2 := (hj 0 rfl).trans (by rw [hD]; rfl)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [h0, h11.trans h0]
  set X := x lam 0 * x lam 1 - (D.χ 1 (D.g 0) : k) • (x lam 1 * x lam 0) with hX
  set s : kˣ := (D.χ 1 (D.g 0) * ζ)⁻¹ with hs
  have hp0 : rootPower h3 lam hw (0 : Fin 3) = x lam 0 ^ N := by
    rw [rootPower, rootVector_of_simple h3 lam hw hr0, hord]
  have hp2 : rootPower h3 lam hw (2 : Fin 3) = x lam 1 ^ N := by
    rw [rootPower, rootVector_of_simple h3 lam hw hr2, hord]
  have hp1 : rootPower h3 lam hw (1 : Fin 3) = (s : k) ^ N • X ^ N := by
    have h := (isRootVector_typeATwo hD (hζ ▸ HasOddOrders.odd 0) hj).lift_eq_rootVector h3 lam hw
    rw [rootPower, ← h, hord, map_smul, smul_pow, map_sub, map_smul, map_mul, map_mul, lift_ι_apply,
      lift_ι_apply]
  have hg1 : D.powerGroup [0, 1, 0] (1 : Fin 3) = D.g 0 ^ N * D.g 1 ^ N := by
    rw [powerGroup, hord, hr, ← mul_pow]
    congr 1
    simp [groupAt, Fin.prod_univ_two]
  have hg2 : D.powerGroup [0, 1, 0] (2 : Fin 3) = D.g 1 ^ N := by
    rw [powerGroup_of_simple hr2, h11]
  have hc : (rootPowerFamily h3 lam hw).coeff (1 : Fin 3) =
      Finsupp.single (Pi.single (0 : Fin 3) 1, Pi.single (2 : Fin 3) 1)
        ((s : k) ^ N * ((1 - (D.χ 1 (D.g 0) * D.χ 0 (D.g 1) : k)) ^ N *
          (D.χ 0 (D.g 1) : k) ^ N.choose 2)) := by
    refine (coeff_rootPowerFamily_eq_iff h3 lam hw).2 ⟨fun p hp => ?_, ?_⟩
    · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hp)
      refine ⟨Pi.single_ne_zero_iff.2 one_ne_zero, Pi.single_ne_zero_iff.2 one_ne_zero, ?_⟩
      exact (sum_single_add_single _ _ _).trans
        ((congrArg₂ (· + ·) hr0 hr2).trans (hr 1).symm)
    · have e1 : powerMonomial h3 lam hw (Pi.single (0 : Fin 3) 1) = x lam 0 ^ N :=
        (Export.prod_ofFn_pow_single _ _).trans hp0
      have e2 : powerMonomial h3 lam hw (Pi.single (2 : Fin 3) 1) = x lam 1 ^ N :=
        (Export.prod_ofFn_pow_single _ _).trans hp2
      have e3 : ∏ i, D.powerGroup [0, 1, 0] i ^ (Pi.single (2 : Fin 3) 1 : Fin 3 → ℕ) i =
        D.g 1 ^ N := (prod_pow_single _ _).trans hg2
      rw [Finsupp.sum_single_index (by simp), hp1, hg1, map_smul,
        comul_commutator_pow_typeATwo hD lam]
      dsimp only
      rw [e1, e2, e3, map_mul, map_pow, map_pow, ← hN, ← hX, smul_add, smul_add, smul_smul,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      abel
  obtain ⟨t, ht, e, h⟩ := hu (1 : Fin 3)
  obtain rfl := ((coeff_rootPowerFamily_eq_iff h3 lam hw).2 ⟨ht, e⟩).symm.trans hc
  have e3 := hu.eq_of_simple h3 lam hw hr2
  rw [h11, ← hN] at e3
  rw [Finsupp.sum_single_index (by simp), hg1] at h
  dsimp only at h
  rw [h, prod_pow_single, prod_pow_single, e3, neg_neg, smul_smul]
  congr 2
  by_cases h0 : μ 0 = 0
  · rw [h0, mul_zero, mul_zero, zero_mul]
  by_cases h2 : μ 2 = 0
  · rw [h2, mul_zero, mul_zero]
  congr 2
  have hq0 := hμ 0 h0
  have hq2 := hμ 2 h2
  rw [hr0, hord, characterAt_single] at hq0
  rw [hr2, hord, characterAt_single] at hq2
  have ha : D.χ 1 (D.g 0) ^ N = 1 := DFunLike.congr_fun hq2 (D.g 0)
  have hb : D.χ 0 (D.g 1) ^ N = 1 := DFunLike.congr_fun hq0 (D.g 1)
  have hs1 : (s : k) ^ N = 1 := by
    rw [← Units.val_pow_eq_pow_val, hs, inv_pow, mul_pow, ha, hN, ← hζ, pow_orderOf_eq_one, mul_one,
      inv_one, Units.val_one]
  have hb1 : (D.χ 0 (D.g 1) : k) ^ N.choose 2 = 1 := by
    obtain ⟨m, hm⟩ := HasOddOrders.odd (D := D) 0
    have hc : N.choose 2 = N * m := by
      rw [Nat.choose_two_right, hN, hm, Nat.add_sub_cancel, mul_left_comm,
        Nat.mul_div_cancel_left _ two_pos]
    rw [hc, pow_mul, ← Units.val_pow_eq_pow_val, hb, Units.val_one, one_pow]
  rw [hs1, hb1, one_mul, mul_one, ← Units.val_mul, eq_inv_of_mul_eq_one_left (χ_typeATwo hD).2,
    Units.val_inv_eq_inv_val]

end TypeATwo

end FurtherTheorems.PointedHopf

end
