import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.Chase
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.Ladder
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.RowComplex

/-!
# The class of a power in the row complex is a power of the class of a member

In the row complex of degree `q * p` the cocycle `x(v, 1) ^ (q * p)`, taken down to degree zero by
the connecting classes and read at `x(l, 0) ^ (q * p)`, is the `q`th power of the class of the
member `(l, v)` of the central family.  For `q = 1` this is the height one computation; in general
multiplication by `p`th powers carries the case `q = 1` into every pair of steps.

## Main statements

* `RowComplex.spliced_eq_sum`: the case `q = 1`.
* `RowComplex.of_comp_eq_glMemberClass_pow`: the general case.
-/

noncomputable section

universe u

open MvPolynomial CategoryTheory Abelian Limits CentralRegular
open scoped ModuleCat

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GarsideBaxter.FiniteGeneration

variable {k : Type u} [Field k] {m : Type} [Fintype m] [DecidableEq m]
  {H : Type u} [Ring H] [HopfAlgebra k H] {p : ℕ} [Fact p.Prime] [CharP k p]

variable (p) in
/-- The variable of index `0` of a block. -/
abbrev zeroVar (a : m) : m × Fin p :=
  (a, ⟨0, (Fact.out : p.Prime).pos⟩)

variable (p) in
/-- The variable of index `1` of a block. -/
abbrev oneVar (a : m) : m × Fin p :=
  (a, ⟨1, (Fact.out : p.Prime).one_lt⟩)

omit [Fintype m] [DecidableEq m] [CharP k p] in
/-- The slices of the monomials in the first two indices. -/
theorem pow_mul_prod_mem_rowPiece (v : m) (j : ℕ) (a : List m) :
    ((X (oneVar p v) ^ j * (a.map fun l => X (zeroVar p l)).prod) ^ p :
      MvPolynomial (m × Fin p) k) ∈ rowPiece k m p (a.length + j) (2 * j) := by
  have key : ∀ w : m × Fin p → ℕ, IsWeightedHomogeneous w
      ((X (oneVar p v) ^ j * (a.map fun l => X (zeroVar p l)).prod) ^ p :
        MvPolynomial (m × Fin p) k)
      (p • (j • w (oneVar p v) + (a.map fun l => w (zeroVar p l)).sum)) := fun w => by
    refine IsWeightedHomogeneous.pow (((isWeightedHomogeneous_X k w _).pow j).mul ?_) p
    induction a with
    | nil => exact isWeightedHomogeneous_one k w
    | cons l a ih => exact (isWeightedHomogeneous_X k w _).mul ih
  refine ⟨?_, ?_⟩
  · have h := key 1
    simp only [Pi.one_apply, List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h
    rwa [show p * (j + a.length) = (a.length + j) * p by ring] at h
  · have h := key fun z => (z.2 : ℕ)
    simp only [smul_eq_mul, List.map_const', List.sum_replicate, mul_zero, mul_one, add_zero] at h
    rwa [show p * j = position p (2 * j) by
      rw [position, Nat.mul_div_cancel_left j two_pos, Nat.mul_mod_right, add_zero, mul_comm]] at h

namespace RowComplex

variable {π : UniversalEnvelopingAlgebra k (Matrix m m k) →ₐ[k] H}
  (hπ : IsQuotientBy (glCentralFamily k m p) π Finset.univ)
  (hι : ∀ A, Bialgebra.counitAlgHom k H (π (UniversalEnvelopingAlgebra.ι k A)) = 0)

include hπ in
/-- The reading of the cycles of degree zero at `x(l, 0) ^ p`. -/
theorem exists_coeffHom (R₁ : RowComplex p π 1) (l : m)
    (hι : ∀ A, Bialgebra.counitAlgHom k H (π (UniversalEnvelopingAlgebra.ι k A)) = 0) :
    ∃ θ : R₁.Z 0 ⟶ Bialgebra.trivialModule k H, ∀ c, Bialgebra.trivialModuleEquiv k H (θ c) =
      coeff (Finsupp.single (zeroVar p l) p) (R₁.inc 0 (R₁.i 0 c)) := by
  let f : R₁.Z 0 →ₗ[k] Bialgebra.trivialModule k H :=
    (Bialgebra.trivialModuleEquiv k H).symm.toLinearMap.comp
      ((lcoeff k (Finsupp.single (zeroVar p l) p)).comp
        ((R₁.inc 0).comp ((R₁.i 0).hom.restrictScalars k)))
  obtain ⟨θ, hθ⟩ := exists_hom_of_commute hπ.surjective f fun A c => by
    refine (Bialgebra.trivialModuleEquiv k H).injective ?_
    show coeff _ (R₁.inc 0 (R₁.i 0 (_ • c))) =
      Bialgebra.counitAlgHom k H (π (UniversalEnvelopingAlgebra.ι k A)) *
        Bialgebra.trivialModuleEquiv k H (f c)
    rw [hι, zero_mul, map_smul, R₁.inc_smul, R₁.inc_zero_eq_sum c, map_sum]
    simp only [Derivation.map_smul, derivation_pow_eq_zero p _ _ dvd_rfl, smul_zero,
      Finset.sum_const_zero, coeff_zero]
  exact ⟨θ, fun c => by
    rw [hθ]
    exact (Bialgebra.trivialModuleEquiv k H).apply_symm_apply _⟩

include hι in
/-- **The case `q = 1`:** the spliced class of `x(v, 1) ^ p` is the sum of the classes of the
members `(l, v)`, at `x(l, 0) ^ p`. -/
theorem spliced_eq_sum (R₁ : RowComplex p π 1) (v : m)
    (u : Bialgebra.trivialModule k H ⟶ R₁.Z 2)
    (hu : R₁.inc 2 (R₁.i 2 (u (counitHom (k := k) (1 : H)))) = X (oneVar p v) ^ p)
    (ι₀ : m → (Bialgebra.trivialModule k H ⟶ R₁.Z 0))
    (hι₀ : ∀ l, R₁.inc 0 (R₁.i 0 (ι₀ l (counitHom (k := k) (1 : H)))) = X (zeroVar p l) ^ p) :
    (Ext.mk₀ u).comp ((R₁.shortExact 1).extClass.comp (R₁.shortExact 0).extClass
        (rfl : 1 + 1 = 2)) (zero_add 2) =
      ∑ l, (glMemberClass hπ (l, v)).cls.comp (Ext.mk₀ (ι₀ l)) (add_zero 2) := by
  classical
  choose θ hθ using fun l => exists_coeffHom hπ R₁ l hι
  have hp := (Fact.out : p.Prime)
  have hone : Bialgebra.trivialModuleEquiv k H (counitHom (k := k) (1 : H)) = 1 :=
    map_one (Bialgebra.counitAlgHom k H)
  have hDp : (shiftDerivation k p m)^[p] (X (zeroVar p v)) = 0 := by
    have h := expOp_pow_char (k := k) p (shiftMatrix_pow_char (k := k) (ι := m) p) 0
    rw [pow_zero] at h
    rw [expDerivation_iterate, h, LinearMap.zero_apply]
  have hDb : shiftDerivation k p m (X (zeroVar p v)) = X (oneVar p v) := by
    rw [shiftDerivation_X, dif_pos (show 0 + 1 < p from hp.one_lt)]
  have hw : ∀ (w : m × Fin p → ℕ) (z : m × Fin p),
      IsWeightedHomogeneous w (X (zeroVar p v) ^ (p - 1) * X z : MvPolynomial (m × Fin p) k)
        ((p - 1) • w (zeroVar p v) + w z) := fun w z =>
    ((isWeightedHomogeneous_X k w _).pow (p - 1)).mul (isWeightedHomogeneous_X k w _)
  have hpiece : ∀ (z : m × Fin p) (n : ℕ), (z.2 : ℕ) = position p n →
      (X (zeroVar p v) ^ (p - 1) * X z : MvPolynomial (m × Fin p) k) ∈ rowPiece k m p 1 n :=
    fun z n hz => by
      refine ⟨?_, ?_⟩
      · have h := hw 1 z
        simp only [Pi.one_apply, smul_eq_mul, mul_one, Nat.sub_add_cancel hp.one_le] at h
        show IsWeightedHomogeneous 1 _ (1 * p)
        rw [one_mul]
        exact h
      · have h := hw (fun z => (z.2 : ℕ)) z
        simp only [smul_eq_mul, mul_zero, zero_add, hz] at h
        exact h
  have hmem : ∀ a, ∃ x, R₁.inc 0 x = X (zeroVar p v) ^ (p - 1) * X (zeroVar p a) := fun a => by
    rw [← LinearMap.mem_range, R₁.range_inc]
    exact hpiece _ 0 (by simp [position])
  obtain ⟨j, hj⟩ : ∃ j, R₁.inc 1 j =
      X (zeroVar p v) ^ (p - 1) * shiftDerivation k p m (X (zeroVar p v)) := by
    rw [← LinearMap.mem_range, R₁.range_inc, hDb]
    exact hpiece _ 1 (by simp [position])
  have hd1 : u (counitHom (k := k) (1 : H)) = -R₁.d 1 j := R₁.inc_i_injective 2 (by
    show R₁.inc 2 (R₁.i 2 (u _)) = R₁.inc 2 (R₁.i 2 (-R₁.d 1 j))
    rw [hu, map_neg, map_neg, R₁.inc_d, hj, rowStep, if_neg (by norm_num), iterate_pred_pow_mul,
      hDp, hDb, mul_zero, zero_sub, neg_neg])
  have hclass : ∀ l, (glMemberClass hπ (l, v)).cls =
      (Ext.mk₀ u).comp (((R₁.shortExact 1).extClass.comp (R₁.shortExact 0).extClass
        (rfl : 1 + 1 = 2)).comp (Ext.mk₀ (θ l)) (add_zero 2)) (zero_add 2) := fun l => by
    refine glMemberClass_eq_spliced hπ hι (R₁.shortExact 0) (R₁.shortExact 1)
      (shiftDerivation k p m) (Matrix.of fun w u => if (w : ℕ) = u + 1 then 1 else 0) ?_
      (R₁.inc 0) (R₁.inc_injective 0) (R₁.inc_smul 0) (R₁.inc 1) (R₁.inc_injective 1)
      (R₁.inc_smul 1) ?_ v ⟨0, hp.pos⟩ hmem j hj (fun a => ι₀ a (counitHom (k := k) (1 : H))) hι₀
      (θ l) l ?_ u hd1
    · intro z
      rw [shiftDerivation_X]
      split_ifs with h
      · rw [Finset.sum_eq_single (⟨z.2 + 1, h⟩ : Fin p)]
        · simp
        · intro w _ hne
          rw [Matrix.of_apply, if_neg fun e => hne (Fin.ext e), zero_smul]
        · simp
      · refine (Finset.sum_eq_zero fun w _ => ?_).symm
        rw [Matrix.of_apply, if_neg fun e => h (by have := w.2; omega), zero_smul]
    · intro x
      rw [R₁.inc_d, rowStep, if_pos (by norm_num), Function.iterate_one]
    · intro a
      refine (Bialgebra.trivialModuleEquiv k H).injective ?_
      rw [hθ, hι₀, X_pow_eq_monomial, coeff_monomial]
      by_cases h : a = l
      · rw [if_pos h, if_pos (by rw [h]), hone]
      · rw [if_neg h, map_zero, if_neg fun e => h
          (congrArg Prod.fst (Finsupp.single_left_injective hp.ne_zero e))]
  have hid : 𝟙 (R₁.Z 0) = ∑ l, θ l ≫ ι₀ l := by
    refine ModuleCat.hom_ext (LinearMap.ext fun c => R₁.inc_i_injective 0 ?_)
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_id, LinearMap.id_apply,
      map_sum]
    refine (R₁.inc_zero_eq_sum c).trans (Finset.sum_congr rfl fun l _ => ?_)
    have hl : θ l c = coeff (Finsupp.single (zeroVar p l) p) (R₁.inc 0 (R₁.i 0 c)) •
        counitHom (k := k) (1 : H) := (Bialgebra.trivialModuleEquiv k H).injective (by
      rw [hθ, map_smul, hone, smul_eq_mul, mul_one])
    show _ = R₁.inc 0 (R₁.i 0 (ι₀ l (θ l c)))
    rw [hl, ← hι₀ l]
    exact ((((R₁.inc 0).comp ((R₁.i 0).hom.restrictScalars k)).comp
      ((ι₀ l).hom.restrictScalars k)).map_smul _ _).symm
  conv_lhs => rw [← Ext.comp_mk₀_id ((Ext.mk₀ u).comp ((R₁.shortExact 1).extClass.comp
    (R₁.shortExact 0).extClass rfl) (zero_add 2)), hid, Ext.mk₀_sum, Ext.comp_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hclass l, ← Ext.mk₀_comp_mk₀]
  exact (Ext.comp_assoc _ _ _ (add_zero 2) (zero_add 0) (by omega)).symm.trans
    (congrArg (fun e => Ext.comp e (Ext.mk₀ (ι₀ l)) (add_zero 2))
      (Ext.comp_assoc_of_third_deg_zero _ _ _ _))

include hπ in
/-- Multiplication by a `p`th power on the cycles. -/
theorem exists_cycle_hom {q q' q'' : ℕ} (R : RowComplex p π q) (R' : RowComplex p π q')
    (hq : q'' + q' = q) (j : ℕ) (y : MvPolynomial (m × Fin p) k)
    (hy : y ^ p ∈ rowPiece k m p q'' (2 * j)) (n : ℕ) :
    ∃ φ : R'.Z n ⟶ R.Z (2 * j + n),
      ∀ c, R.inc _ (R.i _ (φ c)) = y ^ p * R'.inc n (R'.i n c) := by
  obtain ⟨ψ, hψ⟩ := R.exists_mul_hom hπ.surjective R' hq j y hy n
  have hcyc : ∀ c, ∃ e, R.i (2 * j + n) e = ψ (R'.i n c) := fun c => by
    refine R.exists_eq_i _ ?_
    have h0 := R'.inc_d n (R'.i n c)
    rw [show R'.d n (R'.i n c) = 0 from ConcreteCategory.congr_hom (R'.w n) c, map_zero,
      map_zero] at h0
    rw [hψ, rowStep, Nat.mul_add_mod, ← rowStep,
      iterate_derivation_mul _ (derivation_pow_eq_zero p _ y dvd_rfl), ← h0, mul_zero]
  choose φ hφ using hcyc
  have hinj := (ModuleCat.mono_iff_injective _).1 (R.shortExact (2 * j + n)).mono_f
  refine ⟨ModuleCat.ofHom
    { toFun := φ
      map_add' := fun a b => hinj (by
        show R.i _ _ = R.i _ _
        rw [map_add, hφ, hφ, hφ, map_add, map_add])
      map_smul' := fun r a => hinj (by
        show R.i _ _ = R.i _ _
        rw [RingHom.id_apply, map_smul, hφ, hφ, map_smul, map_smul]) }, fun c => ?_⟩
  show R.inc _ (R.i _ (φ c)) = _
  rw [hφ, hψ]

include hι in
/-- **The double connecting map on a product of `p`th powers.** -/
theorem comp_spliced_eq_sum {q : ℕ} (R : RowComplex p π q) (R₁ : RowComplex p π 1) (v : m) (j : ℕ)
    (a : List m) (ha : a.length + j + 1 = q)
    (z : Bialgebra.trivialModule k H ⟶ R.Z (2 * (j + 1)))
    (hz : R.inc _ (R.i _ (z (counitHom (k := k) (1 : H)))) =
      (X (oneVar p v) ^ (j + 1) * (a.map fun l => X (zeroVar p l)).prod) ^ p)
    (z' : m → (Bialgebra.trivialModule k H ⟶ R.Z (2 * j)))
    (hz' : ∀ l, R.inc _ (R.i _ (z' l (counitHom (k := k) (1 : H)))) =
      (X (oneVar p v) ^ j * ((l :: a).map fun l => X (zeroVar p l)).prod) ^ p) :
    (Ext.mk₀ z).comp ((R.shortExact (2 * j + 1)).extClass.comp (R.shortExact (2 * j)).extClass
        (rfl : 1 + 1 = 2)) (zero_add 2) =
      ∑ l, (glMemberClass hπ (l, v)).cls.comp (Ext.mk₀ (z' l)) (add_zero 2) := by
  classical
  let y : MvPolynomial (m × Fin p) k := X (oneVar p v) ^ j * (a.map fun l => X (zeroVar p l)).prod
  have hy : y ^ p ∈ rowPiece k m p (a.length + j) (2 * j) := pow_mul_prod_mem_rowPiece v j a
  obtain ⟨b₀, hb₀⟩ := R.exists_mul_hom hπ.surjective R₁ ha j y hy 0
  obtain ⟨b₁, hb₁⟩ := R.exists_mul_hom hπ.surjective R₁ ha j y hy 1
  obtain ⟨μ₀, hμ₀⟩ := exists_cycle_hom hπ R R₁ ha j y hy 0
  obtain ⟨μ₁, hμ₁⟩ := exists_cycle_hom hπ R R₁ ha j y hy 1
  obtain ⟨μ₂, hμ₂⟩ := exists_cycle_hom hπ R R₁ ha j y hy 2
  have hu : ∀ i, i = 0 ∨ i = 1 → ∀ w : m, ∃ u : Bialgebra.trivialModule k H ⟶ R₁.Z (2 * i),
      R₁.inc _ (R₁.i _ (u (counitHom (k := k) (1 : H)))) =
        (if i = 0 then X (zeroVar p w) else X (oneVar p w)) ^ p := fun i hi w => by
    refine R₁.exists_cocycle hπ.surjective hι i _ ?_
    rcases hi with rfl | rfl
    · simpa using pow_mul_prod_mem_rowPiece (k := k) (p := p) w 0 [w]
    · simpa using pow_mul_prod_mem_rowPiece (k := k) (p := p) w 1 []
  obtain ⟨u, hu₁⟩ := hu 1 (Or.inr rfl) v
  choose ι₀ hι₀ using hu 0 (Or.inl rfl)
  rw [if_neg one_ne_zero] at hu₁
  simp only [if_true] at hι₀
  have hsq : ∀ (n : ℕ) (b : R₁.T n ⟶ R.T (2 * j + n))
      (μ : R₁.Z (n + 1) ⟶ R.Z (2 * j + (n + 1))),
      (∀ x, R.inc _ (b x) = y ^ p * R₁.inc n x) →
      (∀ c, R.inc _ (R.i _ (μ c)) = y ^ p * R₁.inc _ (R₁.i _ c)) →
      b ≫ R.d (2 * j + n) = R₁.d n ≫ μ := fun n b μ hb hμ =>
    ModuleCat.hom_ext (LinearMap.ext fun x => R.inc_i_injective _ (by
      show R.inc _ (R.i _ (R.d _ (b x))) = R.inc _ (R.i _ (μ (R₁.d n x)))
      rw [R.inc_d, hb, iterate_derivation_mul _ (derivation_pow_eq_zero p _ y dvd_rfl), rowStep,
        Nat.mul_add_mod, ← rowStep, hμ, R₁.inc_d]))
  have hnat := comp_spliced_naturality (R₁.shortExact 0) (R₁.shortExact 1)
    (R.shortExact (2 * j)) (R.shortExact (2 * j + 1)) μ₀ b₀ μ₁ b₁ μ₂
    (ModuleCat.hom_ext (LinearMap.ext fun c => R.inc_injective _ (by
      show R.inc _ (R.i _ (μ₀ c)) = R.inc _ (b₀ (R₁.i 0 c))
      exact (hμ₀ c).trans (hb₀ _).symm)))
    (hsq 0 b₀ μ₁ hb₀ hμ₁)
    (ModuleCat.hom_ext (LinearMap.ext fun c => R.inc_injective _ (by
      show R.inc _ (R.i _ (μ₁ c)) = R.inc _ (b₁ (R₁.i 1 c))
      exact (hμ₁ c).trans (hb₁ _).symm)))
    (hsq 1 b₁ μ₂ hb₁ hμ₂)
  have hext : ∀ (n : ℕ) (f f' : Bialgebra.trivialModule k H ⟶ R.Z n),
      R.inc n (R.i n (f (counitHom (k := k) (1 : H)))) =
        R.inc n (R.i n (f' (counitHom (k := k) (1 : H)))) → f = f' := fun n f f' h => by
    refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (counitHom (k := k) (H := H))).1
      inferInstance t
    have hb : counitHom (k := k) b = b • counitHom (k := k) (1 : H) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    show f (counitHom (k := k) b) = f' (counitHom (k := k) b)
    rw [hb, map_smul, map_smul, R.inc_i_injective n h]
  have hz₂ : z = u ≫ μ₂ := hext _ _ _ (hz.trans (by
    show _ = R.inc _ (R.i _ (μ₂ (u _)))
    rw [hμ₂]
    show _ = y ^ p * R₁.inc (2 * 1) (R₁.i (2 * 1) (u _))
    rw [hu₁, ← mul_pow]
    congr 1
    simp only [y]
    ring))
  have hz₀ : ∀ l, z' l = ι₀ l ≫ μ₀ := fun l => hext _ _ _ ((hz' l).trans (by
    show _ = R.inc _ (R.i _ (μ₀ (ι₀ l _)))
    rw [hμ₀]
    show _ = y ^ p * R₁.inc (2 * 0) (R₁.i (2 * 0) (ι₀ l _))
    rw [hι₀, ← mul_pow]
    congr 1
    simp only [y, List.map_cons, List.prod_cons]
    ring))
  have hsum := spliced_eq_sum hπ hι R₁ v u hu₁ ι₀ hι₀
  rw [hz₂, ← Ext.mk₀_comp_mk₀]
  calc _ = (Ext.mk₀ u).comp ((Ext.mk₀ μ₂).comp ((R.shortExact (2 * j + 1)).extClass.comp
          (R.shortExact (2 * j)).extClass (rfl : 1 + 1 = 2)) (zero_add 2)) (zero_add 2) :=
        Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 2) (by omega)
    _ = (Ext.mk₀ u).comp (((R₁.shortExact 1).extClass.comp (R₁.shortExact 0).extClass
          (rfl : 1 + 1 = 2)).comp (Ext.mk₀ μ₀) (add_zero 2)) (zero_add 2) :=
        congrArg (fun e => (Ext.mk₀ u).comp e (zero_add 2)) hnat.symm
    _ = ((Ext.mk₀ u).comp ((R₁.shortExact 1).extClass.comp (R₁.shortExact 0).extClass
          (rfl : 1 + 1 = 2)) (zero_add 2)).comp (Ext.mk₀ μ₀) (add_zero 2) :=
        (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm
    _ = _ := by
        rw [hsum, Ext.sum_comp]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hz₀ l, ← Ext.mk₀_comp_mk₀]
        exact Ext.comp_assoc _ _ _ (add_zero 2) (zero_add 0) (by omega)

include hι in
/-- **The class of `x(v, 1) ^ (q * p)` read at `x(l, 0) ^ (q * p)` is the `q`th power of the class
of the member `(l, v)`.** -/
theorem of_comp_eq_glMemberClass_pow {q : ℕ} (R : RowComplex p π q) (R₁ : RowComplex p π 1)
    (C : ∀ n, Ext.{u} (R.Z n) (R.Z 0) n) (hC₀ : C 0 = Ext.mk₀ (𝟙 _))
    (hC : ∀ n, C (n + 1) = (R.shortExact n).extClass.comp (C n) (add_comm 1 n))
    (v l : m) (θ : R.Z 0 ⟶ Bialgebra.trivialModule k H)
    (hθ : ∀ c, Bialgebra.trivialModuleEquiv k H (θ c) =
      coeff (Finsupp.single (zeroVar p l) (q * p)) (R.inc 0 (R.i 0 c)))
    (z : Bialgebra.trivialModule k H ⟶ R.Z (2 * q))
    (hz : R.inc _ (R.i _ (z (counitHom (k := k) (1 : H)))) = X (oneVar p v) ^ (q * p)) :
    ExtAlgebra.of (2 * q)
        ((Ext.mk₀ z).comp ((C (2 * q)).comp (Ext.mk₀ θ) (add_zero _)) (zero_add _)) =
      ExtAlgebra.of 2 (glMemberClass hπ (l, v)).cls ^ q := by
  classical
  let P : ℕ → List m → MvPolynomial (m × Fin p) k := fun j a =>
    X (oneVar p v) ^ j * (a.map fun l => X (zeroVar p l)).prod
  have hex : ∀ j (a : List m), ∃ f : Bialgebra.trivialModule k H ⟶ R.Z (2 * j),
      a.length + j = q → R.inc _ (R.i _ (f (counitHom (k := k) (1 : H)))) = P j a ^ p := by
    intro j a
    by_cases h : a.length + j = q
    · obtain ⟨f, hf⟩ := R.exists_cocycle hπ.surjective hι j (P j a)
        (h ▸ pow_mul_prod_mem_rowPiece v j a)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose F hF using hex
  have hone : Bialgebra.trivialModuleEquiv k H (counitHom (k := k) (1 : H)) = 1 :=
    map_one (Bialgebra.counitAlgHom k H)
  have hread : ∀ a : List m, a.length = q →
      F 0 a ≫ θ = if ∀ x ∈ a, x = l then 𝟙 _ else 0 := by
    intro a ha
    have hval : Bialgebra.trivialModuleEquiv k H (θ (F 0 a (counitHom (k := k) (1 : H)))) =
        if ∀ x ∈ a, x = l then 1 else 0 := by
      rw [hθ]
      show coeff _ (R.inc (2 * 0) (R.i (2 * 0) (F 0 a _))) = _
      rw [hF 0 a (by omega)]
      have hmon : ∀ b : List m, ((b.map fun l => X (zeroVar p l)).prod ^ p :
          MvPolynomial (m × Fin p) k) =
            monomial (b.map fun l => Finsupp.single (zeroVar p l) p).sum 1 := fun b => by
        induction b with
        | nil => simp
        | cons x b ih =>
          rw [List.map_cons, List.prod_cons, mul_pow, ih, X_pow_eq_monomial, monomial_mul,
            mul_one, List.map_cons, List.sum_cons]
      simp only [P, pow_zero, one_mul, hmon, coeff_monomial]
      refine if_congr ⟨fun h x hx => ?_, fun h => ?_⟩ rfl rfl
      · by_contra hxl
        have h' := DFunLike.congr_fun h (zeroVar p x)
        rw [Finsupp.single_eq_of_ne (fun e => hxl (congrArg Prod.fst e))] at h'
        have hge : ∀ b : List m, x ∈ b →
            p ≤ (b.map fun l => Finsupp.single (zeroVar p l) p).sum (zeroVar p x) := fun b => by
          induction b with
          | nil => simp
          | cons y b ih =>
            intro hy
            rw [List.map_cons, List.sum_cons, Finsupp.add_apply]
            rcases List.mem_cons.1 hy with rfl | hy
            · rw [Finsupp.single_eq_same]; omega
            · have := ih hy; omega
        have := hge a hx
        have := (Fact.out : p.Prime).pos
        omega
      · rw [List.map_congr_left (g := fun _ => Finsupp.single (zeroVar p l) p)
          fun x hx => by rw [h x hx], List.map_const', List.sum_replicate, Finsupp.smul_single,
          smul_eq_mul, ha]
    refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (counitHom (k := k) (H := H))).1
      inferInstance t
    have hb : counitHom (k := k) b = b • counitHom (k := k) (1 : H) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    show θ (F 0 a (counitHom (k := k) b)) = _
    rw [hb, map_smul, map_smul, map_smul]
    refine congrArg (b • ·) ((Bialgebra.trivialModuleEquiv k H).injective ?_)
    rw [hval]
    split
    · exact hone.symm
    · exact (map_zero _).symm
  have hzF : z = F q [] := by
    refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (counitHom (k := k) (H := H))).1
      inferInstance t
    have hb : counitHom (k := k) b = b • counitHom (k := k) (1 : H) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    show z (counitHom (k := k) b) = F q [] (counitHom (k := k) b)
    rw [hb, map_smul, map_smul]
    refine congrArg (b • ·) (R.inc_i_injective _ (hz.trans ?_))
    show _ = R.inc _ (R.i _ _)
    rw [hF q [] (zero_add q), pow_mul]
    simp [P]
  have key := of_comp_eq_pow C (fun n => (R.shortExact n).extClass) hC₀ hC q F
    (fun l => (glMemberClass hπ (l, v)).cls)
    (fun j a ha => comp_spliced_eq_sum hπ hι R R₁ v j a ha (F (j + 1) a)
      (hF (j + 1) a (by omega)) (fun l => F j (l :: a))
      fun l => hF j (l :: a) (by rw [List.length_cons]; omega))
    θ l hread q [] (zero_add q)
  rw [hzF, key, if_pos (by simp)]

end RowComplex

end GarsideBaxter.FiniteGeneration
