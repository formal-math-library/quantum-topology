/-
The Chevalley presentation of a quantum loop algebra.
-/
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Mathlib.Analysis.Complex.Basic

/-!
# The Chevalley presentation of a quantum loop algebra

For a Cartan datum `D` on a set `J`, labels `a : J → ℕ` and a parameter `q`, with `q_i = q ^ d_i`,
the complex algebra on the generators `e_i`, `f_i`, `k_i^{±1}` with the Drinfeld–Jimbo relations
and `∏ k_i ^ a_i = 1`.  For an affine datum and its Kac labels this is the quantum loop algebra in
its Chevalley generators.  If `q` is not a root of unity and `J` is finite, it is the quotient of
the quantum group over the root lattice by the last relation.

## Main definitions

* `FurtherNotions.ChevalleyLoop`: the algebra; `ChevalleyLoop.of` are the classes of its generators.
* `FurtherNotions.ChevalleyLoop.ofUq`: the map from the quantum group.

## Main statements

* `FurtherNotions.ChevalleyLoop.ofUq_surjective`, `FurtherNotions.ChevalleyLoop.exists_comp_ofUq`: this map
  is a quotient map.
-/

open QuantumGroup

noncomputable section

namespace FurtherNotions

/-- The generators `e_i`, `f_i` and `k_i^{±1}`. -/
inductive ChevalleyGen (J : Type*)
  | e (i : J)
  | f (i : J)
  | k (s : ℤˣ) (i : J)

section Serre

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

/-- The sum `∑_r (-1)^r x^(n-r) y x^(r)` with the divided powers `x^(r) = x ^ r / [r]_v!`. -/
def dividedSerre (v : ℂˣ) (n : ℕ) (x y : A) : A :=
  ∑ r ∈ Finset.range (n + 1),
    (-1 : ℂ) ^ r • (dividedPowerB v x (n - r) * y * dividedPowerB v x r)

/-- Algebra maps carry these sums to each other. -/
theorem map_dividedSerre (g : A →ₐ[ℂ] B) (v : ℂˣ) (n : ℕ) (x y : A) :
    g (dividedSerre v n x y) = dividedSerre v n (g x) (g y) := by
  simp [dividedSerre, map_dividedPower]

/-- The sum is the quantum Serre element over the factorial. -/
theorem dividedSerre_eq_zero_iff {v : ℂˣ} (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) (n : ℕ) (x y : A) :
    dividedSerre v n x y = 0 ↔ qSerre ℂ v n x y = 0 := by
  have h0 := qFactorial_ne_zero v hv
  have h : qFactorial v n • dividedSerre v n x y = qSerre ℂ v n x y := by
    rw [dividedSerre, qSerre, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [dividedPower_eq_inv_smul, dividedPower_eq_inv_smul,
      ← qBinomial_mul_qFactorial v (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)),
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp [h0 r, h0 (n - r)]
  rw [← h, smul_eq_zero_iff_right (h0 n)]

end Serre

variable {J : Type*} (D : CartanDatum J) (a : J → ℕ) (q : ℂˣ)

open ChevalleyGen FreeAlgebra in
/-- The defining relations in the Chevalley generators. -/
inductive ChevalleyRel : FreeAlgebra ℂ (ChevalleyGen J) → FreeAlgebra ℂ (ChevalleyGen J) → Prop
  /-- `k_i^{±1} k_i^{∓1} = 1`. -/
  | k_inv (s : ℤˣ) (i : J) : ChevalleyRel (ι ℂ (k s i) * ι ℂ (k (-s) i)) 1
  /-- `k_i k_j = k_j k_i`. -/
  | k_comm (i j : J) : ChevalleyRel (ι ℂ (k 1 i) * ι ℂ (k 1 j)) (ι ℂ (k 1 j) * ι ℂ (k 1 i))
  /-- `∏ k_i ^ a_i = 1`, along every enumeration of the nodes. -/
  | k_prod (l : List J) (hl : l.Nodup) (h : ∀ i, i ∈ l) :
    ChevalleyRel (l.map fun i => ι ℂ (k 1 i) ^ a i).prod 1
  /-- `k_i e_j k_i⁻¹ = q_i ^ a_ij e_j`. -/
  | k_e (i j : J) :
    ChevalleyRel (ι ℂ (k 1 i) * ι ℂ (e j) * ι ℂ (k (-1) i))
      ((((q ^ D.d i) ^ D.cartan i j : ℂˣ) : ℂ) • ι ℂ (e j))
  /-- `k_i f_j k_i⁻¹ = q_i ^ (-a_ij) f_j`. -/
  | k_f (i j : J) :
    ChevalleyRel (ι ℂ (k 1 i) * ι ℂ (f j) * ι ℂ (k (-1) i))
      ((((q ^ D.d i) ^ (-D.cartan i j) : ℂˣ) : ℂ) • ι ℂ (f j))
  /-- `[e_i, f_i] = (k_i - k_i⁻¹) / (q_i - q_i⁻¹)`. -/
  | e_f (i : J) :
    ChevalleyRel (ι ℂ (e i) * ι ℂ (f i) - ι ℂ (f i) * ι ℂ (e i))
      ((((q ^ D.d i : ℂˣ) : ℂ) - ((q ^ D.d i)⁻¹ : ℂˣ))⁻¹ • (ι ℂ (k 1 i) - ι ℂ (k (-1) i)))
  /-- `[e_i, f_j] = 0` for `i ≠ j`. -/
  | e_f_of_ne (i j : J) (h : i ≠ j) :
    ChevalleyRel (ι ℂ (e i) * ι ℂ (f j) - ι ℂ (f j) * ι ℂ (e i)) 0
  /-- `∑_r (-1)^r e_i^(1 - a_ij - r) e_j e_i^(r) = 0` for `i ≠ j`. -/
  | serre_e (i j : J) (h : i ≠ j) :
    ChevalleyRel (dividedSerre (q ^ D.d i) (D.serreExp i j) (ι ℂ (e i)) (ι ℂ (e j))) 0
  /-- `∑_r (-1)^r f_i^(1 - a_ij - r) f_j f_i^(r) = 0` for `i ≠ j`. -/
  | serre_f (i j : J) (h : i ≠ j) :
    ChevalleyRel (dividedSerre (q ^ D.d i) (D.serreExp i j) (ι ℂ (f i)) (ι ℂ (f j))) 0

/-- The complex algebra on the Chevalley generators `e_i`, `f_i`, `k_i^{±1}`, with the
Drinfeld–Jimbo relations of `D` and `∏ k_i ^ a_i = 1`. -/
def ChevalleyLoop : Type _ :=
  RingQuot (ChevalleyRel D a q)
deriving Ring, Algebra ℂ

variable {D q} in
/-- A product of generators of the torus along an enumeration. -/
theorem prod_K_single_pow [Fintype J] {l : List J} (hl : l.Nodup) (h : ∀ i, i ∈ l) :
    (l.map fun i => Uq.K ℂ q (RootDatum.rootLattice D) (Finsupp.single i 1) ^ a i).prod =
      Uq.K ℂ q _ (∑ i, a i • Finsupp.single i 1) := by
  classical
  have hsum : ∑ i, a i • Finsupp.single i (1 : ℤ) =
      (l.map fun i => a i • Finsupp.single i 1).sum := by
    rw [← List.sum_toFinset _ hl, Finset.eq_univ_iff_forall.2 fun i => List.mem_toFinset.2 (h i)]
  rw [hsum]
  clear h hl hsum
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, ← Uq.K_mul_K, Uq.K_nsmul]

namespace ChevalleyLoop

/-- The quotient map. -/
def mk : FreeAlgebra ℂ (ChevalleyGen J) →ₐ[ℂ] ChevalleyLoop D a q :=
  RingQuot.mkAlgHom ℂ (ChevalleyRel D a q)

/-- The class of a free generator. -/
def of (x : ChevalleyGen J) : ChevalleyLoop D a q :=
  mk D a q (FreeAlgebra.ι ℂ x)

variable {D a q}

/-- The quotient map at a free generator. -/
@[simp]
theorem mk_ι (x : ChevalleyGen J) : mk D a q (FreeAlgebra.ι ℂ x) = of D a q x := rfl

/-- The defining relations hold. -/
theorem mk_rel {x y : FreeAlgebra ℂ (ChevalleyGen J)} (h : ChevalleyRel D a q x y) :
    mk D a q x = mk D a q y :=
  RingQuot.mkAlgHom_rel ℂ h

/-- The unit `k_i`. -/
def kUnit (i : J) : (ChevalleyLoop D a q)ˣ where
  val := of D a q (.k 1 i)
  inv := of D a q (.k (-1) i)
  val_inv := by simpa using mk_rel (D := D) (a := a) (q := q) (.k_inv 1 i)
  inv_val := by simpa using mk_rel (D := D) (a := a) (q := q) (.k_inv (-1) i)

/-- The value of `k_i`. -/
@[simp]
theorem val_kUnit (i : J) :
    ((kUnit i : (ChevalleyLoop D a q)ˣ) : ChevalleyLoop D a q) = of D a q (.k 1 i) := rfl

/-- The value of `k_i⁻¹`. -/
@[simp]
theorem val_inv_kUnit (i : J) :
    ((kUnit i)⁻¹ : (ChevalleyLoop D a q)ˣ) = of D a q (.k (-1) i) := rfl

/-- The `k_i` commute. -/
theorem kUnit_comm (i j : J) : (kUnit i * kUnit j : (ChevalleyLoop D a q)ˣ) = kUnit j * kUnit i :=
  Units.ext (by simpa using mk_rel (.k_comm i j))

/-- **The map from the quantum group over the root lattice.** -/
def ofUq (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) :
    Uq ℂ q (RootDatum.rootLattice D) →ₐ[ℂ] ChevalleyLoop D a q :=
  have hv := fun i n => pow_zpow_eq_one q hq (D.d_pos i).ne' n
  Uq.liftRootLattice (fun i => of D a q (.e i)) (fun i => of D a q (.f i)) kUnit kUnit_comm
    (fun i j => by simpa using mk_rel (.k_e i j))
    (fun i j => by simpa using mk_rel (.k_f i j))
    (fun i => by simpa using mk_rel (.e_f i))
    (fun i j h => sub_eq_zero.1
      (by simpa using mk_rel (D := D) (a := a) (q := q) (.e_f_of_ne i j h)))
    (fun i j h => (dividedSerre_eq_zero_iff (hv i) _ _ _).1
      (by simpa [map_dividedSerre] using mk_rel (D := D) (a := a) (q := q) (.serre_e i j h)))
    (fun i j h => (dividedSerre_eq_zero_iff (hv i) _ _ _).1
      (by simpa [map_dividedSerre] using mk_rel (D := D) (a := a) (q := q) (.serre_f i j h)))

variable (hq : ∀ n : ℤ, q ^ n = 1 → n = 0)

/-- The raising generators. -/
@[simp]
theorem ofUq_E (i : J) : ofUq hq (Uq.E ℂ q _ i) = of D a q (.e i) := by
  rw [ofUq, Uq.liftRootLattice_E]

/-- The lowering generators. -/
@[simp]
theorem ofUq_F (i : J) : ofUq hq (Uq.F ℂ q _ i) = of D a q (.f i) := by
  rw [ofUq, Uq.liftRootLattice_F]

/-- The generators of the torus. -/
theorem ofUq_K (μ : J →₀ ℤ) : ofUq hq (Uq.K ℂ q _ μ) =
    ((Uq.torusHom kUnit kUnit_comm (.ofAdd μ) : (ChevalleyLoop D a q)ˣ) : ChevalleyLoop D a q) := by
  rw [ofUq, Uq.liftRootLattice_K]

/-- The generators `k_i^{±1}`. -/
theorem ofUq_K_single (s : ℤˣ) (i : J) :
    ofUq hq (Uq.K ℂ q _ (Finsupp.single i (s : ℤ))) = of D a q (.k s i) := by
  obtain rfl | rfl := Int.units_eq_one_or s <;> simp [ofUq_K]

/-- The map is surjective. -/
theorem ofUq_surjective : Function.Surjective (ofUq (D := D) (a := a) hq) := by
  intro z
  obtain ⟨w, rfl⟩ : ∃ w, mk D a q w = z := RingQuot.mkAlgHom_surjective ℂ _ z
  induction w using FreeAlgebra.induction with
  | grade0 c => exact ⟨algebraMap ℂ _ c, by simp⟩
  | grade1 x =>
    rcases x with i | i | ⟨s, i⟩
    · exact ⟨_, ofUq_E hq i⟩
    · exact ⟨_, ofUq_F hq i⟩
    · exact ⟨_, ofUq_K_single hq s i⟩
  | mul a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x * y, by rw [map_mul, map_mul, hx, hy]⟩
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩

/-- The multiples of the vector of labels go to one. -/
theorem ofUq_K_smul [Fintype J] (n : ℤ) :
    ofUq (D := D) (a := a) hq (Uq.K ℂ q _ (n • ∑ i, a i • Finsupp.single i 1)) = 1 := by
  have h1 : Uq.torusHom (kUnit (D := D) (a := a) (q := q)) kUnit_comm
      (.ofAdd (∑ i, a i • Finsupp.single i 1)) = 1 := by
    refine Units.ext ?_
    rw [← ofUq_K hq, ← prod_K_single_pow a (Finset.nodup_toList Finset.univ) (by simp)]
    have h := mk_rel (D := D) (a := a) (q := q)
      (.k_prod Finset.univ.toList (Finset.nodup_toList _) (by simp))
    simpa [map_list_prod, Function.comp_def, ofUq_K] using h
  rw [ofUq_K, ofAdd_zsmul, map_zpow, h1, one_zpow, Units.val_one]

/-- **The universal property.**  A map from the quantum group that sends the vector of labels to
one factors. -/
theorem exists_comp_ofUq [Fintype J] {B : Type*} [Ring B] [Algebra ℂ B]
    (Ψ : Uq ℂ q (RootDatum.rootLattice D) →ₐ[ℂ] B)
    (hΨ : Ψ (Uq.K ℂ q _ (∑ i, a i • Finsupp.single i 1)) = 1) :
    ∃ Φ : ChevalleyLoop D a q →ₐ[ℂ] B, Φ.comp (ofUq hq) = Ψ := by
  let v : ChevalleyGen J → Uq ℂ q (RootDatum.rootLattice D)
    | .e i => Uq.E ℂ q _ i
    | .f i => Uq.F ℂ q _ i
    | .k s i => Uq.K ℂ q _ (Finsupp.single i (s : ℤ))
  let L := FreeAlgebra.lift ℂ v
  have hL : ∀ x, L (FreeAlgebra.ι ℂ x) = v x := FreeAlgebra.lift_ι_apply v
  have hp : ∀ i j, (RootDatum.rootLattice D).pairing j (Finsupp.single i 1) =
      (D.d i : ℤ) * D.cartan i j := (RootDatum.rootLattice D).pairing_root
  have hv := fun i n => pow_zpow_eq_one q hq (D.d_pos i).ne' n
  have hcomp : ∀ {x y}, L x = L y → Ψ.comp L x = Ψ.comp L y := fun h => congrArg Ψ h
  have hrel : ∀ ⦃x y⦄, ChevalleyRel D a q x y → Ψ.comp L x = Ψ.comp L y := by
    intro x y h
    cases h with
    | k_prod l hl h =>
      refine Eq.trans (congrArg Ψ ?_) (hΨ.trans (map_one _).symm)
      rw [← prod_K_single_pow a hl h, map_list_prod, List.map_map]
      simp [Function.comp_def, hL, v]
    | k_inv s i => exact hcomp (by simp [hL, v])
    | k_comm i j => exact hcomp (by simp [hL, v, Uq.K_comm])
    | k_e i j =>
      refine hcomp ?_
      simp only [map_mul, map_smul, hL, v, Units.val_one, Units.val_neg, Finsupp.single_neg]
      rw [Uq.K_mul_E, smul_mul_assoc, mul_assoc, Uq.K_mul_K_neg, mul_one, hp, zpow_mul,
        zpow_natCast]
    | k_f i j =>
      refine hcomp ?_
      simp only [map_mul, map_smul, hL, v, Units.val_one, Units.val_neg, Finsupp.single_neg]
      rw [Uq.K_mul_F, smul_mul_assoc, mul_assoc, Uq.K_mul_K_neg, mul_one, hp, ← mul_neg, zpow_mul,
        zpow_natCast]
    | e_f i =>
      refine hcomp ?_
      simp only [map_sub, map_mul, map_smul, hL, v, Units.val_one, Units.val_neg,
        Finsupp.single_neg]
      exact Uq.E_mul_F_sub i
    | e_f_of_ne i j h => exact hcomp (by simp [hL, v, Uq.E_mul_F_comm h])
    | serre_e i j h =>
      refine hcomp ?_
      rw [map_dividedSerre, hL, hL, map_zero, dividedSerre_eq_zero_iff (hv i)]
      exact Uq.qSerre_E h
    | serre_f i j h =>
      refine hcomp ?_
      rw [map_dividedSerre, hL, hL, map_zero, dividedSerre_eq_zero_iff (hv i)]
      exact Uq.qSerre_F h
  have hΦ : ∀ x, RingQuot.liftAlgHom ℂ ⟨Ψ.comp L, hrel⟩ (of D a q x) = Ψ (v x) := fun x =>
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (congrArg Ψ (hL x))
  refine ⟨RingQuot.liftAlgHom ℂ ⟨Ψ.comp L, hrel⟩, Uq.hom_ext_rootLattice (fun i => ?_)
    (fun i => ?_) fun i => ?_⟩
  · exact (congrArg _ (ofUq_E hq i)).trans (hΦ _)
  · exact (congrArg _ (ofUq_F hq i)).trans (hΦ _)
  · exact (congrArg _ (ofUq_K_single hq 1 i)).trans (hΦ _)

end ChevalleyLoop

end FurtherNotions
