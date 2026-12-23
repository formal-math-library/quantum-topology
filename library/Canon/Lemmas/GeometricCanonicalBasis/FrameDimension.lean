/-
Morphisms between the members of a family of complexes that is indexed by the canonical basis.
-/
import Canon.Lemmas.GeometricCanonicalBasis.CellCount
import Canon.Lemmas.QuantumGroup.IntegerLaurent
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Existence
import Canon.Lemmas.QuantumGroup.Positivity.Basis.Norm
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Shift.Basic

/-!
# Morphisms between the members of a canonical family

Let `M b` be objects of a linear category with shifts, indexed by members `b` of Lusztig's canonical
basis of a fixed weight. Suppose that the objects `L w` of the words `w` of this weight are direct
sums of shifts of the `M b`, with the multiplicities of the `b` in the monomials `θ_w`, and that the
dimensions of the spaces of morphisms between the `L w` are the numbers of cells of pairs of flags.
These numbers are given by Lusztig's form, for which the canonical basis is almost orthonormal. So
the `M b` have no morphisms of negative degree, and only the scalars in degree zero.

## Main results

* `finrank_hom_eq_coeff_form`: the dimensions of the spaces of morphisms between the `M b` are the
  coefficients of the form.
* `hom_of_finrank_eq_natCard_flagCells`: the morphisms between the `M b` of degree at most zero.
-/

open CategoryTheory CategoryTheory.Limits QuantumGroup LusztigAlgebraB Module

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I : Type*} {C : CartanDatum I}

open Classical RatFunc in
/-- For an almost orthonormal set, the coefficients of degree at most zero of the values of the form
do not change if the form is multiplied by an element of `1 + q ℤ[[q]]`. -/
theorem coeff_form_mul_of_isAlmostOrthonormal {B : Set (LusztigAlgebraB C)}
    (hB : IsAlmostOrthonormal C B) {P : RatFunc ℚ} (hP : IsOnePlusExpansion P)
    {b b' : LusztigAlgebraB C} (hb : b ∈ B) (hb' : b' ∈ B) {n : ℤ} (hn : n ≤ 0) :
    (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (form C b b' * P)).coeff n =
      if n = 0 ∧ b = b' then 1 else 0 := by
  obtain ⟨p, hp⟩ := hB b hb b' hb'
  obtain ⟨u, hu, hP⟩ := (isOnePlusExpansion_iff P).1 hP
  have h : algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (form C b b' * P) = HahnSeries.ofPowerSeries ℤ ℚ
      (((if b = b' then 1 else 0) + PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p) *
        PowerSeries.map (Int.castRingHom ℚ) u) := by
    rw [map_mul, hp, hP]
    split_ifs <;> simp
  rw [h, PowerSeries.coeff_coe]
  rcases hn.lt_or_eq with hn | rfl
  · rw [if_pos hn, if_neg fun h => hn.ne h.1]
  · have hu' : PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom ℚ) u) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, map_one]
    rw [if_neg (lt_irrefl _), Int.natAbs_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, hu', mul_one]
    split_ifs <;> simp_all

open scoped RatFunc in
/-- The number of cells of degree `t` is the coefficient of degree `t` of the value of Lusztig's
form at the two words times the product of the `1 - q ^ (2 a)` for `1 ≤ a ≤ d i` and all `i`. -/
theorem natCard_flagCells_eq_coeff [Fintype I] [DecidableEq I] (hC : ∀ i, C.d i = 1) {d : I → ℕ}
    {n : ℕ} (w w' : Fin n → I) (hd : ∀ i, ({p | w' p = i} : Finset (Fin n)).card = d i) (t : ℤ) :
    (Nat.card (flagCells C.pairing d w w' t) : ℚ) =
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (form C (mk C (LusztigFree.word (List.ofFn w)))
        (mk C (LusztigFree.word (List.ofFn w'))) *
          ∏ i, ∏ a ∈ Finset.range (d i), (1 - RatFunc.X ^ (2 * (a + 1))))).coeff t := by
  have hfin : (Function.support fun t : ℤ =>
      (Nat.card (flagCells C.pairing d w w' t) : ℚ)).Finite := by
    refine (((Set.Finite.pi fun p : Fin n => Set.finite_Iio (d (w' p))).prod Set.finite_univ).image
      fun x : (Fin n → ℕ) × Equiv.Perm (Fin n) => 2 * ∑ p, (freeBelow w' x.1 p : ℤ) -
        KLRAlgebra.invPairing C.pairing w x.2).subset fun t ht => ?_
    obtain ⟨x, hx⟩ : (flagCells C.pairing d w w' t).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      exact ht (by simp [h])
    exact ⟨x, ⟨fun p _ => hx.1.1 p, trivial⟩, hx.2.2⟩
  rw [← finsum_natCard_flagCells_of_card_eq C hC w w' hd, finsum_eq_sum_of_support_subset _
    (s := (Finsupp.ofSupportFinite _ hfin).support) fun t ht => ?_]
  · refine (coeff_algebraMap_sum (Finsupp.ofSupportFinite _ hfin) t).symm.trans ?_
    simp [Finsupp.sum, Finsupp.ofSupportFinite_coe]
  · simp_all [Finsupp.ofSupportFinite_coe]

variable (K : Type*) [Field K] {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Linear K D]

/-- The morphisms between shifts of two objects are the morphisms from the first object to a shift
of the second one. -/
noncomputable def homShiftEquiv [∀ n : ℤ, (shiftFunctor D n).Linear K] (X Y : D) {a b n m : ℤ}
    (h : m + a = b + n) : (X ⟶ Y⟦m⟧) ≃ₗ[K] (X⟦a⟧ ⟶ Y⟦b⟧⟦n⟧) :=
  (LinearEquiv.ofBijective ((shiftFunctor D a).mapLinearMap K)
    ⟨(shiftFunctor D a).map_injective, (shiftFunctor D a).map_surjective⟩).trans
    (Linear.homCongr K (Iso.refl _) ((shiftFunctorAdd' D m a (b + n) h).symm.app Y ≪≫
      (shiftFunctorAdd D b n).app Y))

variable [HasFiniteBiproducts D]

/-- The morphisms between finite direct sums as matrices, for a shift of the second sum. -/
noncomputable def biproductHomShiftEquiv {m n : ℕ} (X : Fin m → D) (Y : Fin n → D) (t : ℤ) :
    ((⨁ X) ⟶ (⨁ Y)⟦t⟧) ≃ₗ[K] ∀ (i : Fin m) (j : Fin n), X i ⟶ (Y j)⟦t⟧ where
  toFun f i j := biproduct.ι X i ≫ f ≫ (biproduct.π Y j)⟦t⟧'
  invFun g := ∑ i, ∑ j, biproduct.π X i ≫ g i j ≫ (biproduct.ι Y j)⟦t⟧'
  map_add' f g := by simp [funext_iff]
  map_smul' c f := by simp [funext_iff]
  left_inv f := by
    have h : f = (∑ i, biproduct.π X i ≫ biproduct.ι X i) ≫ f ≫
        (∑ j, biproduct.π Y j ≫ biproduct.ι Y j)⟦t⟧' := by
      rw [biproduct.total, biproduct.total, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id]
    conv_rhs => rw [h]
    rw [Preadditive.sum_comp, Functor.map_sum]
    simp only [Preadditive.comp_sum, Functor.map_comp, Category.assoc]
  right_inv g := by
    ext i j
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, ← Functor.map_comp,
      biproduct.ι_π_assoc, biproduct.ι_π]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj
      simp [hj]
    · simp
    · intro i' _ hi
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [dif_neg (Ne.symm hi), zero_comp]
    · simp

variable [∀ n : ℤ, (shiftFunctor D n).Linear K] {ι W : Type*} (M : ι → D)

/-- The dimension of the space of morphisms between two direct sums of shifts of members of a family
is the sum of the dimensions for the members. -/
theorem finrank_hom_biproduct {m n : ℕ} {b : Fin m → ι} {s : Fin m → ℤ} {c : Fin n → ι}
    {t : Fin n → ℤ} {X Y : D} (eX : X ≅ ⨁ fun i => (M (b i))⟦s i⟧)
    (eY : Y ≅ ⨁ fun j => (M (c j))⟦t j⟧) (u : ℤ) [FiniteDimensional K (X ⟶ Y⟦u⟧)] :
    (∀ i j, FiniteDimensional K (M (b i) ⟶ (M (c j))⟦u + t j - s i⟧)) ∧
      finrank K (X ⟶ Y⟦u⟧) = ∑ i, ∑ j, finrank K (M (b i) ⟶ (M (c j))⟦u + t j - s i⟧) := by
  let e : (X ⟶ Y⟦u⟧) ≃ₗ[K] ∀ i j, M (b i) ⟶ (M (c j))⟦u + t j - s i⟧ :=
    (Linear.homCongr K eX ((shiftFunctor D u).mapIso eY)).trans
      ((biproductHomShiftEquiv K _ _ u).trans
        (LinearEquiv.piCongrRight fun i => LinearEquiv.piCongrRight fun j =>
          (homShiftEquiv K (M (b i)) (M (c j)) (by ring)).symm))
  have h1 : FiniteDimensional K (∀ i j, M (b i) ⟶ (M (c j))⟦u + t j - s i⟧) :=
    Module.Finite.equiv e
  have h2 : ∀ i j, FiniteDimensional K (M (b i) ⟶ (M (c j))⟦u + t j - s i⟧) := fun i j =>
    Module.Finite.of_surjective ((LinearMap.proj j).comp (LinearMap.proj i) :
      (∀ i j, M (b i) ⟶ (M (c j))⟦u + t j - s i⟧) →ₗ[K] _)
      ((Function.surjective_eval j).comp (Function.surjective_eval i))
  refine ⟨h2, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => Module.finrank_pi_fintype K

open scoped RatFunc in
/-- **Dimensions and a form.** Let `M i` be objects and let `x i` be linearly independent elements
of `f` that are fixed by the bar involution. Suppose that the objects `L w` are direct sums of
shifts of the `M i` with the multiplicities of the `x i` in elements `θ w`, which are fixed by the
bar involution and span the `x i`. If the dimensions of the spaces of morphisms between the `L w`
are the coefficients of the form at the `θ w`, up to a factor `P`, then the same is true for the
`M i` and the `x i`. -/
theorem finrank_hom_eq_coeff_form {x : ι → LusztigAlgebraB C}
    (hx : LinearIndependent (RatFunc ℚ) x) (hbar : ∀ i, bar C (x i) = x i) (L : W → D)
    (θ : W → LusztigAlgebraB C) (hθ : ∀ w, bar C (θ w) = θ w)
    (hspan : ∀ i, x i ∈ Submodule.span (RatFunc ℚ) (Set.range θ))
    (hL : ∀ w, ∃ (n : ℕ) (b : Fin n → ι) (s : Fin n → ℤ),
      Nonempty (L w ≅ ⨁ fun r => (M (b r))⟦s r⟧) ∧
      θ w = ∑ r, (RatFunc.X : RatFunc ℚ) ^ (-s r) • x (b r))
    (hfin : ∀ w w' (n : ℤ), FiniteDimensional K (L w ⟶ (L w')⟦n⟧)) (P : RatFunc ℚ)
    (hdim : ∀ w w' (n : ℤ), (finrank K (L w ⟶ (L w')⟦n⟧) : ℚ) =
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (form C (θ w) (θ w') * P)).coeff n)
    (i j : ι) (n : ℤ) : FiniteDimensional K (M i ⟶ (M j)⟦n⟧) ∧
      (finrank K (M i ⟶ (M j)⟦n⟧) : ℚ) =
        (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (form C (x i) (x j) * P)).coeff n := by
  choose m b s hiso hθ' using hL
  let T (w : W) : ι →₀ RatFunc ℚ :=
    ∑ r, Finsupp.single (b w r) ((RatFunc.X : RatFunc ℚ) ^ (-s w r))
  have hT (w : W) : Finsupp.linearCombination (RatFunc ℚ) x (T w) = θ w := by
    rw [hθ' w, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [Finsupp.linearCombination_single]
  have hT' (w : W) : T w = ∑ r, Finsupp.single (b w r) ((RatFunc.X : RatFunc ℚ) ^ s w r) := by
    refine hx ?_
    rw [hT, ← hθ, hθ', map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finsupp.linearCombination_single, bar_smul, hbar, ratFuncBar_X_zpow, neg_neg]
  have hT1 : Submodule.span (RatFunc ℚ) (Set.range T) = ⊤ := by
    rw [eq_top_iff, ← (Finsupp.basisSingleOne (R := RatFunc ℚ) (ι := ι)).span_eq,
      Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [Finsupp.coe_basisSingleOne, SetLike.mem_coe]
    have h : Finsupp.linearCombination (RatFunc ℚ) x (Finsupp.single i 1) ∈
        (Submodule.span (RatFunc ℚ) (Set.range T)).map
          (Finsupp.linearCombination (RatFunc ℚ) x) := by
      rw [Submodule.map_span, ← Set.range_comp]
      simpa [Function.comp_def, hT] using hspan i
    obtain ⟨y, hy, h⟩ := h
    have h' : y = Finsupp.single i 1 := hx h
    rwa [h'] at hy
  have hocc (i : ι) : ∃ w r, b w r = i := by
    by_contra! hi
    have h : Finsupp.lapply (R := RatFunc ℚ) i = (0 : (ι →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] RatFunc ℚ) :=
      LinearMap.ext_on hT1 fun _ ⟨w, hw⟩ => by
        subst hw
        simp [T, hi]
    simpa using LinearMap.congr_fun h (Finsupp.single i 1)
  have hM (i j : ι) : (∀ n : ℤ, FiniteDimensional K (M i ⟶ (M j)⟦n⟧)) ∧
      BddBelow (Function.support fun n : ℤ => (finrank K (M i ⟶ (M j)⟦n⟧) : ℚ)) := by
    obtain ⟨w, r, rfl⟩ := hocc i
    obtain ⟨w', r', rfl⟩ := hocc j
    have h (n : ℤ) := finrank_hom_biproduct K M (hiso w).some (hiso w').some
      (n - s w' r' + s w r)
    have e (n : ℤ) : n - s w' r' + s w r + s w' r' - s w r = n := by ring
    refine ⟨fun n => e n ▸ (h n).1 r r', (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
      (form C (θ w) (θ w') * P)).order + s w' r' - s w r, fun n hn => not_lt.1 fun hlt => hn ?_⟩
    have h0 : finrank K (L w ⟶ (L w')⟦n - s w' r' + s w r⟧) = 0 := by
      have := hdim w w' (n - s w' r' + s w r)
      rw [HahnSeries.coeff_eq_zero_of_lt_order (by linarith)] at this
      exact_mod_cast this
    rw [(h n).2, Finset.sum_eq_zero_iff] at h0
    have h1 := Finset.sum_eq_zero_iff.1 (h0 r (Finset.mem_univ r)) r' (Finset.mem_univ r')
    rw [e] at h1
    exact Nat.cast_eq_zero.2 h1
  let H (i j : ι) : LaurentSeries ℚ := HahnSeries.ofSuppBddBelow _ (hM i j).2
  have hH : PositivityRoute.bilinExtend H = PositivityRoute.bilinExtend fun i j =>
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (form C (x i) (x j) * P) := by
    refine LinearMap.ext_on hT1 ?_
    rintro _ ⟨w, rfl⟩
    refine LinearMap.ext_on hT1 ?_
    rintro _ ⟨w', rfl⟩
    have h1 : θ w = ∑ r, (RatFunc.X : RatFunc ℚ) ^ s w r • x (b w r) := by
      rw [← hT, hT', map_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [Finsupp.linearCombination_single]
    have h2 := finrank_hom_biproduct K M (hiso w).some (hiso w').some
    rw [hT' w]
    simp only [T, map_sum, LinearMap.sum_apply, PositivityRoute.bilinExtend_single]
    refine Finset.sum_comm.trans (Eq.trans (b := algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
      (form C (θ w) (θ w') * P)) ?_ ?_)
    · ext n
      rw [← hdim, (h2 n).2]
      push_cast
      rw [HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [← zpow_add₀ RatFunc.X_ne_zero, Algebra.smul_def, algebraMap_X_zpow,
        HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_ofSuppBddBelow,
        show n - (s w r + -s w' r') = n + s w' r' - s w r by ring]
    · rw [h1, hθ']
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [smul_eq_mul, Finset.mul_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [smul_eq_mul, Algebra.smul_def (A := LaurentSeries ℚ), ← map_mul]
      congr 1
      ring
  have h := LinearMap.congr_fun₂ hH (Finsupp.single i 1) (Finsupp.single j 1)
  rw [PositivityRoute.bilinExtend_single, PositivityRoute.bilinExtend_single, mul_one, one_smul,
    one_smul] at h
  refine ⟨(hM i j).1 n, ?_⟩
  rw [← h, HahnSeries.coeff_ofSuppBddBelow]

open Classical in
/-- **Morphisms between the members of a canonical family.** Let `B` be a set of members of
Lusztig's canonical basis of weight `d`, and let `M b` be objects for the members `b` of `B`.
Suppose that the objects `L w` of the words `w` of weight `d` are direct sums of shifts of the `M b`
with the multiplicities of the `b` in the monomial of `w`, and that the dimensions of the spaces of
morphisms between the `L w` are the numbers of cells of pairs of flags. Then the `M b` have no
morphisms of negative degree, no morphisms of degree zero between different members and only scalar
endomorphisms, and they are not zero. -/
theorem hom_of_finrank_eq_natCard_flagCells [Fintype I] [DecidableEq I] (hC : ∀ i, C.d i = 1)
    {d : I → ℕ} {B : Set (LusztigAlgebraB C)} (hB : B ⊆ canonicalBasis C)
    (hBd : B ⊆ weightSpace C (Finsupp.equivFunOnFinite.symm d)) (M : B → D)
    {n : ℕ} (hn : ∑ i, d i = n) (L : (Fin n → I) → D)
    (hL : ∀ w : Fin n → I, ∑ r, Pi.single (w r) 1 = d → ∃ (m : ℕ) (b : Fin m → B) (s : Fin m → ℤ),
      Nonempty (L w ≅ ⨁ fun r => (M (b r))⟦s r⟧) ∧ mk C (LusztigFree.word (List.ofFn w)) =
        ∑ r, (RatFunc.X : RatFunc ℚ) ^ (-s r) • ((b r).1 : LusztigAlgebraB C))
    (hdim : ∀ w w' : Fin n → I, ∑ r, Pi.single (w r) 1 = d → ∑ r, Pi.single (w' r) 1 = d →
      ∀ t : ℤ, FiniteDimensional K (L w ⟶ (L w')⟦t⟧) ∧
        finrank K (L w ⟶ (L w')⟦t⟧) = Nat.card (flagCells C.pairing d w w' t)) :
    (∀ b b' (t : ℤ) (f : M b ⟶ (M b')⟦t⟧), t < 0 ∨ t = 0 ∧ b ≠ b' → f = 0) ∧
      (∀ b (f : M b ⟶ M b), ∃ c : K, f = c • 𝟙 (M b)) ∧ ∀ b, ¬ IsZero (M b) := by
  have hcard (w : Fin n → I) (hw : ∑ r, Pi.single (w r) 1 = d) (i : I) :
      ({p | w p = i} : Finset (Fin n)).card = d i := by
    rw [← hw, Finset.card_filter, Finset.sum_apply]
    exact Finset.sum_congr rfl fun r _ => by simp [Pi.single_apply, eq_comm]
  have hP : IsOnePlusExpansion (∏ i, ∏ a ∈ Finset.range (d i),
      (1 - (RatFunc.X : RatFunc ℚ) ^ (2 * (a + 1)))) :=
    isOnePlusExpansion_prod _ _ fun i _ => isOnePlusExpansion_prod _ _ fun a _ =>
      isOnePlusExpansion_one_sub_X_pow (by lia)
  have hort := isCanonicalBasisUpToSign_canonicalBasis C
  have hspan (b : B) : b.1 ∈ Submodule.span (RatFunc ℚ) (Set.range
      fun w : {w : Fin n → I // ∑ r, Pi.single (w r) 1 = d} =>
        mk C (LusztigFree.word (List.ofFn w.1))) := by
    refine Submodule.span_mono ?_ (hBd b.2)
    rintro _ ⟨u, hu, rfl⟩
    have h1 : u.length = n := by
      have h := congrArg Finsupp.degree hu
      rw [LusztigFree.weight, map_list_sum, Finsupp.degree_eq_sum] at h
      simpa [Function.comp_def, hn] using h
    subst h1
    refine ⟨⟨u.get, ?_⟩, by beta_reduce; rw [List.ofFn_get]⟩
    have h := congrArg (Finsupp.coeFnAddHom : (I →₀ ℕ) →+ (I → ℕ)) hu
    rw [LusztigFree.weight, map_list_sum, List.map_map, ← Fin.sum_univ_fun_getElem] at h
    refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) h
    exact (Finsupp.single_eq_pi_single _ _).symm
  have key (b b' : B) {t : ℤ} (ht : t ≤ 0) : FiniteDimensional K (M b ⟶ (M b')⟦t⟧) ∧
      finrank K (M b ⟶ (M b')⟦t⟧) = if t = 0 ∧ b = b' then 1 else 0 := by
    have h := finrank_hom_eq_coeff_form K M (x := fun b : B => b.1)
      (hort.2.2.2.linearIndependent.comp (Set.inclusion hB) (Set.inclusion_injective hB))
      (fun b => hort.2.2.1 b.1 (hB b.2))
      (fun w : {w : Fin n → I // ∑ r, Pi.single (w r) 1 = d} => L w.1)
      _ (fun w => by rw [bar_mk, LusztigFree.bar_word]) hspan (fun w => hL w.1 w.2)
      (fun w w' t => (hdim w.1 w'.1 w.2 w'.2 t).1) _
      (fun w w' t => (congrArg _ (hdim w.1 w'.1 w.2 w'.2 t).2).trans
        (natCard_flagCells_eq_coeff hC w.1 w'.1 (hcard w'.1 w'.2) t)) b b' t
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    rw [coeff_form_mul_of_isAlmostOrthonormal hort.2.2.2 hP (hB b.2) (hB b'.2) ht] at h2
    simp only [← Subtype.ext_iff] at h2
    exact_mod_cast h2
  have h0 (b : B) : finrank K (M b ⟶ M b) = 1 :=
    (Linear.homCongr K (Iso.refl (M b)) ((shiftFunctorZero D ℤ).app (M b)).symm).finrank_eq.trans
      ((key b b le_rfl).2.trans (if_pos ⟨rfl, rfl⟩))
  have h1 (b : B) : ¬ IsZero (M b) := fun h => by
    have : Subsingleton (M b ⟶ M b) := ⟨h.eq_of_src⟩
    exact one_ne_zero ((h0 b).symm.trans finrank_zero_of_subsingleton)
  refine ⟨fun b b' t f h => ?_, fun b f => ?_, h1⟩
  · have ht : t ≤ 0 := h.elim le_of_lt fun h => h.1.le
    have := (key b b' ht).1
    refine finrank_zero_iff_forall_zero.1 ((key b b' ht).2.trans (if_neg ?_)) f
    rintro ⟨rfl, rfl⟩
    simp at h
  · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 (M b))
      fun h => h1 b ((IsZero.iff_id_eq_zero _).2 h)).1 (h0 b) f
    exact ⟨c, hc.symm⟩

end ComparisonTheorems.GeometricCanonicalBasis
