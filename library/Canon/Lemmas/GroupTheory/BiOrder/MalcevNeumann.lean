/-
Malcev–Neumann series over a bi-ordered group.
-/
import Canon.Lemmas.GroupTheory.BiOrder.WellOrdered
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Ring.Basic

/-!
# The ring of Malcev–Neumann series

For a bi-ordered group `G` and a coefficient ring `K` without zero divisors, the functions
`G → K` with well-ordered support form a ring under convolution.

* `Group.BiOrder.Series G K`: these functions.
* `Series.single a k`: the series with the one coefficient `k`, at `a`.
* `Series.ofGroup`: the monoid homomorphism `g ↦ single g 1`.
-/

open Set Function
open scoped Pointwise

namespace Group.BiOrder

/-- The functions on an ordered type with well-ordered support. -/
@[ext]
structure Series (G K : Type*) [Preorder G] [Zero K] where
  /-- The coefficient at an element. -/
  coeff : G → K
  /-- The elements with non-zero coefficient are well ordered. -/
  isPWO_support : (support coeff).IsPWO

namespace Series

variable {G K : Type*}

section AddGroup

variable [Preorder G] [AddCommGroup K]

instance : Zero (Series G K) := ⟨⟨0, by simp⟩⟩

instance : Add (Series G K) :=
  ⟨fun x y => ⟨x.coeff + y.coeff,
    (x.isPWO_support.union y.isPWO_support).mono (support_add _ _)⟩⟩

instance : Neg (Series G K) := ⟨fun x => ⟨-x.coeff, by rw [support_neg]; exact x.isPWO_support⟩⟩

/-- The coefficients of zero. -/
@[simp] theorem coeff_zero : (0 : Series G K).coeff = 0 := rfl

/-- The coefficients of a sum. -/
@[simp] theorem coeff_add (x y : Series G K) : (x + y).coeff = x.coeff + y.coeff := rfl

/-- The coefficients of a negative. -/
@[simp] theorem coeff_neg (x : Series G K) : (-x).coeff = -x.coeff := rfl

instance : AddCommGroup (Series G K) where
  add_assoc x y z := Series.ext (add_assoc _ _ _)
  zero_add x := Series.ext (zero_add _)
  add_zero x := Series.ext (add_zero _)
  add_comm x y := Series.ext (add_comm _ _)
  neg_add_cancel x := Series.ext (neg_add_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Taking the coefficient at an element, as an additive map. -/
def coeffAddHom (a : G) : Series G K →+ K where
  toFun x := x.coeff a
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The coefficients of a difference. -/
@[simp] theorem coeff_sub (x y : Series G K) : (x - y).coeff = x.coeff - y.coeff :=
  funext fun a => map_sub (coeffAddHom a) x y

/-- The coefficients of a finite sum. -/
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Series G K) (a : G) :
    (∑ i ∈ s, f i).coeff a = ∑ i ∈ s, (f i).coeff a :=
  map_sum (coeffAddHom a) f s

/-- The series with one given coefficient. -/
noncomputable def single (a : G) (k : K) : Series G K where
  coeff := open Classical in Pi.single a k
  isPWO_support := by
    classical exact (Set.finite_singleton a).isPWO.mono Pi.support_single_subset

/-- The coefficient of a single term at its place. -/
@[simp] theorem coeff_single_same (a : G) (k : K) : (single a k).coeff a = k := by
  classical simp [single]

/-- The coefficients of a single term elsewhere. -/
@[simp] theorem coeff_single_of_ne {a b : G} (k : K) (h : b ≠ a) :
    (single a k).coeff b = 0 := by
  classical simp [single, h]

/-- A single term is additive in its coefficient. -/
theorem single_add (a : G) (k l : K) : single a (k + l) = single a k + single a l := by
  ext b
  rcases eq_or_ne b a with rfl | h <;> simp [*]

/-- A single term with zero coefficient is zero. -/
@[simp] theorem single_zero (a : G) : single a (0 : K) = 0 := by
  ext b
  rcases eq_or_ne b a with rfl | h <;> simp [*]

/-- A single term determines its coefficient. -/
theorem single_injective (a : G) : Injective (single a : K → Series G K) :=
  fun k l h => by simpa using congrArg (fun x => x.coeff a) h

end AddGroup

variable [Group G] [PartialOrder G] [MulLeftMono G] [MulRightMono G] [Ring K]

/-- The factorisations of an element that meet both supports are finite in number. -/
theorem finite_support_mul (x y : Series G K) (a : G) :
    (support fun g => x.coeff g * y.coeff (g⁻¹ * a)).Finite := by
  refine ((finite_mulAntidiagonal x.isPWO_support y.isPWO_support a).image Prod.fst).subset ?_
  exact fun g hg => ⟨(g, g⁻¹ * a),
    ⟨left_ne_zero_of_mul hg, right_ne_zero_of_mul hg, mul_inv_cancel_left g a⟩, rfl⟩

noncomputable instance : Mul (Series G K) :=
  ⟨fun x y => ⟨fun a => ∑ᶠ g, x.coeff g * y.coeff (g⁻¹ * a), by
    refine (isPWO_mul x.isPWO_support y.isPWO_support).mono fun a ha => ?_
    obtain ⟨g, hg⟩ : ∃ g, x.coeff g * y.coeff (g⁻¹ * a) ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact ha (finsum_eq_zero_of_forall_eq_zero hall)
    exact ⟨g, left_ne_zero_of_mul hg, g⁻¹ * a, right_ne_zero_of_mul hg,
      mul_inv_cancel_left g a⟩⟩⟩

/-- The coefficients of a product. -/
theorem coeff_mul (x y : Series G K) (a : G) :
    (x * y).coeff a = ∑ᶠ g, x.coeff g * y.coeff (g⁻¹ * a) := rfl

/-- A product has its support in the product of the supports. -/
theorem support_mul_subset (x y : Series G K) :
    support (x * y).coeff ⊆ support x.coeff * support y.coeff := by
  intro a ha
  obtain ⟨g, hg⟩ : ∃ g, x.coeff g * y.coeff (g⁻¹ * a) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact ha ((coeff_mul x y a).trans (finsum_eq_zero_of_forall_eq_zero hall))
  exact ⟨g, left_ne_zero_of_mul hg, g⁻¹ * a, right_ne_zero_of_mul hg, mul_inv_cancel_left g a⟩

/-- The coefficients of a product with a single term on the left. -/
@[simp] theorem coeff_single_mul (a : G) (k : K) (x : Series G K) (b : G) :
    (single a k * x).coeff b = k * x.coeff (a⁻¹ * b) := by
  rw [coeff_mul, finsum_eq_single _ a fun g hg => by simp [hg], coeff_single_same]

/-- The coefficients of a product with a single term on the right. -/
@[simp] theorem coeff_mul_single (a : G) (k : K) (x : Series G K) (b : G) :
    (x * single a k).coeff b = x.coeff (b * a⁻¹) * k := by
  rw [coeff_mul, finsum_eq_single _ (b * a⁻¹) fun g hg => ?_]
  · simp
  · rw [coeff_single_of_ne, mul_zero]
    rintro rfl
    simp at hg

noncomputable instance : One (Series G K) := ⟨single 1 1⟩

omit [MulLeftMono G] [MulRightMono G] in
/-- One is the single term at the neutral element. -/
theorem one_def : (1 : Series G K) = single 1 1 := rfl

variable [NoZeroDivisors K]

/-- Multiplication is associative. -/
protected theorem mul_assoc (x y z : Series G K) : x * y * z = x * (y * z) := by
  ext a
  let φ : G × G → K :=
    fun p => x.coeff p.1 * y.coeff p.2 * z.coeff (p.2⁻¹ * (p.1⁻¹ * a))
  have hφ : (support φ).Finite := by
    have hX := finite_mulAntidiagonal x.isPWO_support
      (isPWO_mul y.isPWO_support z.isPWO_support) a
    refine (hX.biUnion fun q _ => ((finite_mulAntidiagonal y.isPWO_support z.isPWO_support
      q.2).image fun p => (q.1, p.1))).subset ?_
    rintro ⟨g, h⟩ hne
    have hxy := left_ne_zero_of_mul (show φ (g, h) ≠ 0 from hne)
    have hz := right_ne_zero_of_mul (show φ (g, h) ≠ 0 from hne)
    refine mem_biUnion (x := (g, g⁻¹ * a))
      ⟨left_ne_zero_of_mul hxy, ⟨h, right_ne_zero_of_mul hxy, _, hz, mul_inv_cancel_left _ _⟩,
        mul_inv_cancel_left _ _⟩ ?_
    exact ⟨(h, h⁻¹ * (g⁻¹ * a)),
      ⟨right_ne_zero_of_mul hxy, hz, mul_inv_cancel_left _ _⟩, rfl⟩
  have hr : (x * (y * z)).coeff a = ∑ᶠ p, φ p := by
    rw [coeff_mul, finsum_curry φ hφ]
    simp [φ, coeff_mul, mul_finsum, mul_assoc]
  let e : G × G ≃ G × G :=
    { toFun := fun p => (p.2, p.2⁻¹ * p.1)
      invFun := fun p => (p.1 * p.2, p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hl : (x * y * z).coeff a = ∑ᶠ p, φ (e p) := by
    rw [coeff_mul, finsum_curry (fun p => φ (e p)) (hφ.preimage e.injective.injOn)]
    simp [φ, e, coeff_mul, finsum_mul, mul_assoc]
  rw [hl, hr, finsum_comp_equiv e]

noncomputable instance : Ring (Series G K) where
  mul_assoc := Series.mul_assoc
  one_mul x := by ext b; simp [one_def]
  mul_one x := by ext b; simp [one_def]
  zero_mul x := by ext b; simp [coeff_mul]
  mul_zero x := by ext b; simp [coeff_mul]
  left_distrib x y z := by
    ext a
    simp only [coeff_add, Pi.add_apply, coeff_mul, mul_add]
    exact finsum_add_distrib (finite_support_mul x y a) (finite_support_mul x z a)
  right_distrib x y z := by
    ext a
    simp only [coeff_add, Pi.add_apply, coeff_mul, add_mul]
    exact finsum_add_distrib (finite_support_mul x z a) (finite_support_mul y z a)
  __ := (inferInstance : AddCommGroup (Series G K))

omit [NoZeroDivisors K] in
/-- The product of two single terms. -/
theorem single_mul_single (a b : G) (k l : K) :
    (single a k * single b l : Series G K) = single (a * b) (k * l) := by
  ext c
  rcases eq_or_ne c (a * b) with rfl | h
  · simp
  · have h' : a⁻¹ * c ≠ b := fun e => h (by rw [← e, mul_inv_cancel_left])
    have h'' : c * b⁻¹ ≠ a := fun e => h (by rw [← e, inv_mul_cancel_right])
    simp [h, h'']

/-- The constants, as a ring homomorphism. -/
noncomputable def constHom : K →+* Series G K where
  toFun := single 1
  map_one' := rfl
  map_zero' := single_zero 1
  map_add' := single_add 1
  map_mul' k l := by rw [single_mul_single, one_mul]

/-- The group as the single terms with coefficient one. -/
noncomputable def ofGroup : G →* Series G K where
  toFun g := single g 1
  map_one' := rfl
  map_mul' a b := by rw [single_mul_single, one_mul]

/-- The value of `ofGroup`. -/
@[simp] theorem ofGroup_apply (g : G) : (ofGroup g : Series G K) = single g 1 := rfl

instance [CharZero K] : CharZero (Series G K) :=
  charZero_of_injective_ringHom (f := constHom) (single_injective 1)

/-- Different group elements give different series. -/
theorem ofGroup_injective [Nontrivial K] : Injective (ofGroup : G →* Series G K) := by
  intro a b h
  by_contra hne
  simpa [hne] using congrArg (fun x => x.coeff a) h

end Series

end Group.BiOrder
