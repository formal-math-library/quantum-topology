/-
The equivariant Chern classes over a space of fixed points.
-/
import Canon.Lemmas.GromovWitten.ChernClass.EulerClass
import Canon.Lemmas.GromovWitten.VirtualClass.CoprimeProduct
import Canon.Lemmas.GromovWitten.VirtualClass.OrbifoldNilpotent
import Canon.Lemmas.GromovWitten.VirtualClass.WeightRelation

/-!
# The equivariant Chern classes over fixed points

Let the multiplicative group act on a complex vector bundle `p : W → M` over an orbifold, and let
`F` be a compact orbifold with a map to the fixed points of `M`.  If the bundle is there the sum of
bundles on which the group acts with different weights, then the last equivariant Chern class is
there the product of the equivariant Euler classes of the summands.  A weight may be a fraction
`k / m`: then `t ^ m` acts on the vectors as the number `t ^ k`.  The other Chern classes belong to
weights that are all moved by the same number.

## Main definitions

* `GromovWitten.chernPolynomial`: the polynomial of Chern classes.
* `GromovWitten.VirtualClass.IsWeightMap`: the vectors of one weight.

## Main results

* `GromovWitten.VirtualClass.sum_eval_fixedPullback_eq_prod`: the Chern classes over fixed points.
-/

open Set Topology AlgebraicTopology StableMappingClass StableMappingClass.Recon
  StableMappingClass.Moduli Polynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction VirtualClass.scalarAction

/-- The value of an even class at a number is even. -/
theorem isEvenClass_atNumber {B : Type} [TopologicalSpace B] (c : ℂ) {n : ℕ} (hn : Even n)
    (x : singularCohomologyB ℂ (HomotopyQuotient Unit (Still B)) ℂ n) :
    IsEvenClass (atNumber B c (ComplexCohomology.of n x)) := by
  have h (n : ℕ) (hn : Even n) (a : singularCohomologyB ℂ B ℂ n) : IsEvenClass (atNumber B c
      (ComplexCohomology.of n (singularCohomologyB.map ℂ ℂ n toBase a))) := by
    rw [← pullback_of, ← ofPolynomial_C, atNumber_ofPolynomial_C]
    exact isEvenClass_of_isPureDegree hn ⟨a, rfl⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases lt_or_ge n 2 with h2 | h2
  · obtain ⟨a, rfl⟩ := exists_eq_map_toBase h2 x
    exact h n hn a
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h2
    obtain ⟨a, y, rfl⟩ := exists_eq_add_cup m x
    rw [map_add, map_add, ← of_mul_of_eq, map_mul]
    refine (evenRing B).add_mem (h _ hn a) ((evenRing B).mul_mem
      (ih m (by omega) (by rwa [Nat.even_add, iff_true_right even_two] at hn) y) ?_)
    exact (atNumber_parameter (B := B) c) ▸ (evenRing B).smul_mem (one_mem _) c

namespace Orbibundle

variable {D m : ℕ} {B : Type} [TopologicalSpace B] [CompactSpace B] [Nonempty B] [T2Space B]
  {chart : B → OrbifoldChart D B} {w : Fin (m + 1) → ℕ} (E : Orbibundle chart w)

/-- The polynomials that vanish on the pairs of a vector and a number are the multiples of the Euler
class times the parameter. -/
theorem exists_eq_mul_of_cone {f : (ComplexCohomology B)[X]}
    (h : borelPullback (coneProj E.proj) E.coneProj_smul f = 0) :
    ∃ a, f = a * (E.eulerPolynomial * X) := by
  let i : C(B, B × Unit) := ⟨fun b => (b, ()), by fun_prop⟩
  have hi : ∀ g : (ComplexCohomology B)[X], (g.map (ComplexCohomology.pullback
      (ContinuousMap.fst : C(B × Unit, B))).toRingHom).map
        (ComplexCohomology.pullback i).toRingHom = g := fun g => by
    rw [Polynomial.map_map]
    refine Eq.trans (congrArg (Polynomial.map · g) (RingHom.ext fun a => ?_)) (Polynomial.map_id)
    exact (singularCohomologyRingMap_map _ _ _ _).trans
      (DFunLike.congr_fun (singularCohomologyRingMap_id ..) _)
  obtain ⟨a, ha⟩ := E.addLine.borelPullback_nonzero_eq_zero_iff
    (f := f.map (ComplexCohomology.pullback ContinuousMap.fst).toRingHom).1 (by
      rw [← pullback_borelPullback E.coneProj_smul _ ContinuousMap.fst
        (E.coneHomeomorph : C(↥E.addLine.nonzero, CompletionCone E.Total)) E.coneHomeomorph_smul
        fun _ => rfl, h, map_zero])
  refine ⟨a.map (ComplexCohomology.pullback i).toRingHom, ?_⟩
  rw [← hi f, ha, Polynomial.map_mul, eulerPolynomial_addLine, Polynomial.map_mul, hi, map_X]

end Orbibundle

section Polynomial

variable {A : Type*} [CommRing A] {c : ℕ → A} {r : ℕ}

variable (c r) in
/-- The polynomial of Chern classes. -/
def chernPolynomial : A[X] :=
  ∑ j ∈ Finset.range (r + 1), C (c j) * X ^ (r - j)

/-- The degree is at most the rank. -/
theorem natDegree_chernPolynomial_le : (chernPolynomial c r).natDegree ≤ r :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

/-- The leading coefficient is one. -/
theorem coeff_chernPolynomial (h : c 0 = 1) : (chernPolynomial c r).coeff r = 1 :=
  (coeff_sum_sub c (Nat.zero_le r)).trans h

/-- The polynomial is monic. -/
theorem monic_chernPolynomial (h : c 0 = 1) : (chernPolynomial c r).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one r natDegree_chernPolynomial_le (coeff_chernPolynomial h)

/-- The degree is the rank. -/
theorem natDegree_chernPolynomial [Nontrivial A] (h : c 0 = 1) :
    (chernPolynomial c r).natDegree = r :=
  natDegree_eq_of_le_of_coeff_ne_zero natDegree_chernPolynomial_le
    ((coeff_chernPolynomial h).trans_ne one_ne_zero)

/-- The polynomial of Chern classes times the variable, with another variable, in a larger ring. -/
theorem map_chernPolynomial_mul_X_comp {A' : Type*} [Ring A'] (i : A →+* A') (a : A) :
    ((chernPolynomial c r * X).comp (X - C a)).map i =
      ∑ j ∈ Finset.range (r + 1), C (i (c j)) * (X - C (i a)) ^ (r + 1 - j) := by
  rw [chernPolynomial, Finset.sum_mul, sum_comp, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_assoc, ← pow_succ, mul_comp, C_comp, X_pow_comp, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub, map_X, map_C, map_C, Nat.sub_add_comm hj]

/-- Up to nilpotent elements the polynomial is a power of the variable. -/
theorem isNilpotent_chernPolynomial_sub (h : c 0 = 1) (hn : ∀ j, 0 < j → IsNilpotent (c j)) :
    IsNilpotent (chernPolynomial c r - X ^ r) := by
  rw [chernPolynomial, Finset.sum_range_succ', h, C_1, one_mul, Nat.sub_zero, add_sub_cancel_right]
  exact isNilpotent_sum fun j _ => (Commute.all _ _).isNilpotent_mul_right
    ((hn _ j.succ_pos).map C)

end Polynomial

namespace VirtualClass

variable {W M F : Type} [TopologicalSpace W] [TopologicalSpace M] [TopologicalSpace F]
  [MulAction (Unit → ℂˣ) W] [MulAction (Unit → ℂˣ) M] [MulAction ℂ W]

/-- The vectors of a bundle over a space of fixed points of `M`, as vectors of `W` over these points
on which `t ^ m` acts as the number `t ^ k`. -/
structure IsWeightMap (m k : ℤ) (p : C(W, M)) (f : C(F, M)) {D r : ℕ}
    {chart : F → OrbifoldChart D F} {w : Fin r → ℕ} (E : Orbibundle chart w) (ψ : C(E.Total, W)) :
    Prop where
  map_smul : ∀ (a : ℂ) x, ψ (a • x) = a • ψ x
  eq_zero : ∀ x, (0 : ℂ) • ψ x = ψ x → (0 : ℂ) • x = x
  torus : ∀ (t : ℂˣ) x, (fun _ => t ^ m : Unit → ℂˣ) • ψ x = ((t ^ k : ℂˣ) : ℂ) • ψ x
  proj : ∀ x, p (ψ x) = f (E.proj x)

variable [CompactSpace F] [Nonempty F] [T2Space F] [T2Space M] [ContinuousSMul (Unit → ℂˣ) M]
  [SMulCommClass (Unit → ℂˣ) ℂ W] {p : C(W, M)} {hp : ∀ (t : Unit → ℂˣ) x, p (t • x) = t • p x}
  {f : C(F, M)} (hf : ∀ (t : Unit → ℂˣ) y, t • f y = f y) {R : ℕ}
  {c : ℕ → ComplexCohomology (HomotopyQuotient Unit M)}

/-- The relation on the vectors of one weight other than zero. -/
theorem exists_eq_mul_eulerPolynomial (hc : IsChernClasses (quotientProj p hp) R c) {m k : ℤ}
    {D r : ℕ} {chart : F → OrbifoldChart D F} {w : Fin (r + 1) → ℕ} {E : Orbibundle chart w}
    {ψ : C(E.Total, W)} (h : IsWeightMap m k p f E ψ) (a : ℂ) :
    ∃ b, ∑ j ∈ Finset.range (R + 1), C (atNumber F (m * a)
      (ComplexCohomology.pullback (borelInclusion f hf) (c j))) * (X - C ((k * a) • 1)) ^
        (R + 1 - j) = b * E.eulerPolynomial := by
  let φ : C(↥E.nonzero, CompletionCone W) :=
    ⟨fun x => ⟨(ψ x.1, 0), Or.inl fun h' => x.2 (E.zero_smul_eq_iff.1 (h.eq_zero _ h'))⟩,
      ((ψ.continuous.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _⟩
  refine E.borelPullback_nonzero_eq_zero_iff.1 (borelPullback_chern (φ := φ) (fun t x => ?_)
    (fun t x => h.torus t x.1) (fun _ _ => mul_zero _) _ hf (fun x => h.proj x.1) hc a)
  exact Subtype.ext (Prod.ext (h.map_smul (t ()) x.1) (mul_zero _).symm)

/-- The relation on the vectors of weight zero. -/
theorem exists_eq_mul_eulerPolynomial_mul_X (hc : IsChernClasses (quotientProj p hp) R c) {m : ℤ}
    {D r : ℕ} {chart : F → OrbifoldChart D F} {w : Fin (r + 1) → ℕ} {E : Orbibundle chart w}
    {ψ : C(E.Total, W)} (h : IsWeightMap m 0 p f E ψ) (a : ℂ) :
    ∃ b, ∑ j ∈ Finset.range (R + 1), C (atNumber F (m * a)
      (ComplexCohomology.pullback (borelInclusion f hf) (c j))) * X ^ (R + 1 - j) =
        b * (E.eulerPolynomial * X) := by
  let φ : C(CompletionCone E.Total, CompletionCone W) :=
    ⟨fun q => ⟨(ψ q.1.1, q.1.2), q.2.imp_left (mt (h.eq_zero _))⟩,
      ((ψ.continuous.comp (continuous_coneVal E.Total).fst).prodMk
        (continuous_coneVal E.Total).snd).subtype_mk _⟩
  refine E.exists_eq_mul_of_cone ?_
  have h1 := borelPullback_chern (φ := φ) (g := Orbibundle.coneProj E.proj) (k := 0) (fun t q => ?_)
    (fun t q => h.torus t q.1.1) (fun t q => ?_) E.coneProj_smul hf (fun q => h.proj q.1.1) hc a
  · simpa only [Int.cast_zero, zero_mul, zero_smul, C_0, sub_zero] using h1
  · exact Subtype.ext (Prod.ext (h.map_smul (t ()) q.1.1) rfl)
  · rw [zpow_zero, Units.val_one, one_mul]

omit [Nonempty F] [T2Space F] in
/-- The Chern classes of positive degree are nilpotent. -/
theorem isNilpotent_of_isChernClasses {D r : ℕ} {chart : F → OrbifoldChart D F} {w : Fin r → ℕ}
    {E : Orbibundle chart w} {cl : ℕ → evenRing F}
    (hcl : IsChernClasses E.proj r fun j => (cl j : ComplexCohomology F)) {j : ℕ} (hj : 0 < j) :
    IsNilpotent (cl j) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨a, ha⟩ := hcl.2.2.2.1 (i + 1)
  obtain ⟨n, hn⟩ := isNilpotent_of_orbifoldChart E.apply_zero (n := 2 * i) a
  exact ⟨n, Subtype.ext ((congrArg (· ^ n) ha).trans hn)⟩

/-- **Divisibility**: the polynomial of the Chern classes of the vectors of one weight divides that
of the equivariant Chern classes, moved by the weight. -/
theorem chernPolynomial_dvd_comp (hc : IsChernClasses (quotientProj p hp) R c) {u : ℂ} (hu : u ≠ 0)
    {κ : ℕ → evenRing F}
    (hκ : ∀ j, κ j = atNumber F u (ComplexCohomology.pullback (borelInclusion f hf) (c j)))
    {m k : ℤ} (hm : m ≠ 0) {D r : ℕ} {chart : F → OrbifoldChart D F} {w : Fin r → ℕ}
    {E : Orbibundle chart w} (hw : ∀ i, w i = 1) {ψ : C(E.Total, W)} (h : IsWeightMap m k p f E ψ)
    {cl : ℕ → evenRing F}
    (hcl : IsChernClasses E.proj r fun j => (cl j : ComplexCohomology F)) :
    chernPolynomial cl r ∣ (chernPolynomial κ R).comp (X - C (algebraMap ℂ _ (k / m * u))) := by
  have h0 : cl 0 = 1 := Subtype.ext hcl.2.1
  match r with
  | 0 => simp [chernPolynomial, h0]
  | r + 1 =>
    let i : evenRing F →+* ComplexCohomology F := (evenRing F).val.toRingHom
    have hi : Function.Injective i := Subtype.val_injective
    have he : (chernPolynomial cl (r + 1)).map i = E.eulerPolynomial := by
      rw [((E.isChernClasses_iff hw).1 hcl).2, chernPolynomial, Polynomial.map_sum]
      simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
      rfl
    have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.2 hm
    rcases eq_or_ne k 0 with rfl | hk
    · obtain ⟨b, hb⟩ := exists_eq_mul_eulerPolynomial_mul_X hf hc h ((m : ℂ)⁻¹ * u)
      rw [Int.cast_zero, zero_div, zero_mul, map_zero, C_0, sub_zero, comp_X]
      have h1 : chernPolynomial cl (r + 1) * X ∣ chernPolynomial κ R * X := by
        refine dvd_of_map_eq_mul hi ((monic_chernPolynomial h0).mul monic_X) (b := b) ?_
        rw [Polynomial.map_mul (p := chernPolynomial cl (r + 1)), he, map_X, ← hb,
          mul_inv_cancel_left₀ hm']
        have h2 := map_chernPolynomial_mul_X_comp (c := κ) (r := R) i 0
        rw [C_0, sub_zero, comp_X, map_zero, C_0, sub_zero] at h2
        refine h2.trans (Finset.sum_congr rfl fun j _ => ?_)
        rw [← hκ]
        rfl
      obtain ⟨z, hz⟩ := h1
      exact ⟨z, isRegular_X.right (hz.trans (mul_right_comm _ _ _))⟩
    · obtain ⟨b, hb⟩ := exists_eq_mul_eulerPolynomial hf hc h ((m : ℂ)⁻¹ * u)
      have h1 : chernPolynomial cl (r + 1) ∣
          (chernPolynomial κ R * X).comp (X - C (algebraMap ℂ _ (k / m * u))) := by
        refine dvd_of_map_eq_mul hi (monic_chernPolynomial h0) (b := b) ?_
        rw [he, ← hb, mul_inv_cancel_left₀ hm', map_chernPolynomial_mul_X_comp]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hκ, ← mul_assoc, ← div_eq_mul_inv, ← Algebra.algebraMap_eq_smul_one]
        rfl
      rw [mul_comp, X_comp] at h1
      refine IsCoprime.dvd_of_dvd_mul_right (isCoprime_of_isNilpotent_sub
        (.pow_left (m := r + 1) (isCoprime_X_sub_C_of_isUnit_sub (a := 0)
          (b := algebraMap ℂ _ (k / m * u)) ?_)) ?_ ?_) h1
      · rw [zero_sub]
        exact ((IsUnit.mk0 _ (mul_ne_zero (div_ne_zero (Int.cast_ne_zero.2 hk) hm') hu)).map
          (algebraMap ℂ _)).neg
      · rw [C_0, sub_zero]
        exact isNilpotent_chernPolynomial_sub h0 fun j hj => isNilpotent_of_isChernClasses hcl hj
      · rw [sub_self]
        exact IsNilpotent.zero

/-- **The equivariant Chern classes over a space of fixed points.**  If the bundle is there the sum
of bundles `E i` on which the group acts with different weights `k i / m`, then the values of the
Chern classes at a number `u` are the coefficients of the product of the polynomials
`∑ c_j (s + k i / m * u) ^ (r i - j)` in `s`, for the Chern classes `c_j` of `E i`. -/
theorem sum_eval_fixedPullback_eq_prod (hc : IsChernClasses (quotientProj p hp) R c) {u : ℂ}
    (hu : u ≠ 0) {ι : Type} [Fintype ι] {m : ℤ} (hm : m ≠ 0) {k : ι → ℤ} (hk : Function.Injective k)
    {D r : ι → ℕ} {chart : ∀ i, F → OrbifoldChart (D i) F} {w : ∀ i, Fin (r i) → ℕ}
    {E : ∀ i, Orbibundle (chart i) (w i)} (hw : ∀ i j, w i j = 1) {ψ : ∀ i, C((E i).Total, W)}
    (h : ∀ i, IsWeightMap m (k i) p f (E i) (ψ i)) (hr : ∑ i, r i = R) {cl : ι → ℕ → evenRing F}
    (hcl : ∀ i, IsChernClasses (E i).proj (r i) fun j => (cl i j : ComplexCohomology F)) (s : ℂ) :
    ∑ j ∈ Finset.range (R + 1),
        s ^ (R - j) • (fixedPullback f hf (c j)).eval (algebraMap ℂ _ u) =
      (∏ i, ∑ j ∈ Finset.range (r i + 1), (s + k i / m * u : ℂ) ^ (r i - j) • cl i j :
        evenRing F) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → evenRing F, ∀ j, κ j = atNumber F u
      (ComplexCohomology.pullback (borelInclusion f hf) (c j)) := by
    choose a ha using hc.2.2.2.1
    exact ⟨fun j => ⟨_, isEvenClass_atNumber u (even_two_mul j) _⟩, fun j => by
      rw [ha, pullback_of]⟩
  have he : ∀ {c : ℕ → evenRing F} {r : ℕ} (x : ℂ), (chernPolynomial c r).eval (algebraMap ℂ _ x) =
      ∑ j ∈ Finset.range (r + 1), x ^ (r - j) • c j := fun x => by
    rw [chernPolynomial, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, ← map_pow, mul_comm, ← Algebra.smul_def]
  have h3 : ∑ j ∈ Finset.range (R + 1), s ^ (R - j) •
      (fixedPullback f hf (c j)).eval (algebraMap ℂ _ u) = (evenRing F).val
        ((chernPolynomial κ R).eval (algebraMap ℂ _ s)) := by
    rw [he, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← atNumber_pullback, ← hκ]
    rfl
  refine h3.trans (congrArg Subtype.val ?_)
  nontriviality evenRing F
  have h0 : κ 0 = 1 := Subtype.ext ((hκ 0).trans (by
    rw [hc.2.1, map_one, map_one]
    rfl))
  have h1 : ∀ i, cl i 0 = 1 := fun i => Subtype.ext (hcl i).2.1
  have h2 := eq_prod_of_dvd (a := fun i => algebraMap ℂ (evenRing F) (k i / m * u)) (r := r)
    (e := fun i => chernPolynomial (cl i) (r i)) (fun i j hij => ?_)
    (fun i => monic_chernPolynomial (h1 i)) (fun i => natDegree_chernPolynomial (h1 i))
    (fun i => isNilpotent_chernPolynomial_sub (h1 i) fun j hj =>
      isNilpotent_of_isChernClasses (hcl i) hj) (monic_chernPolynomial h0)
    ((natDegree_chernPolynomial h0).trans hr.symm)
    fun i => chernPolynomial_dvd_comp hf hc hu hκ hm (hw i) (h i) (hcl i)
  · simp only [h2, eval_prod, eval_comp, eval_add, eval_X, eval_C, ← map_add, he]
  · beta_reduce
    rw [← map_sub, ← sub_mul, ← sub_div, ← Int.cast_sub]
    exact (IsUnit.mk0 _ (mul_ne_zero (div_ne_zero (Int.cast_ne_zero.2 (sub_ne_zero.2 (hk.ne hij)))
      (Int.cast_ne_zero.2 hm)) hu)).map _

end VirtualClass

end GromovWitten
