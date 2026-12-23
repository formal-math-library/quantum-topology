import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ThomInjective
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.GeneralLines

/-!
# Products with classes of the Tate twists

The extensions of the Tate twists by each other act on the classes of a sheaf. A homogeneous
polynomial in the Chern classes of characters acts like this.

## Main definitions

* `WebsterWilliamson.QuotientStack.Classes.product`: the product with classes of one degree.
* `WebsterWilliamson.QuotientStack.Classes.unit`: the identity of a Tate twist.
* `WebsterWilliamson.QuotientStack.ChernClasses.value`: a polynomial in Chern classes.

## Main results

* `WebsterWilliamson.QuotientStack.ChernClasses.eval_eq_product`: the action of homogeneous
  polynomials.
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology
open MvPolynomial (X)

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {S T : QuotientStack k} {P Q : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}

variable (F ℓ S) in
/-- Classes of degree `2 d` between the Tate twists, for all twists. -/
@[reducible] def TwistClasses (d : ℕ) : Type w :=
  ∀ b b' : ℤ, b + d = b' → Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    (constantSheaf F ℓ ∅ b) (constantSheaf F ℓ ∅ b') (2 * d)

namespace Classes

variable {d : ℕ} (z : TwistClasses F ℓ S d)

/-- The product with classes of degree `2 d`. -/
def product : Module.End ℤ_[ℓ] (Classes P) :=
  .pi fun b ↦ .pi fun n ↦ if h : 2 * d ≤ n then
    (z _ b (sub_add_cancel b d)).postcompOfLinear ℤ_[ℓ] P (Nat.sub_add_cancel h) ∘ₗ component _ _
  else 0

variable {b b' : ℤ} {n n' : ℕ}

theorem product_apply_of_lt (hn : n < 2 * d) (x : Classes P) : product z x b n = 0 :=
  congrArg (fun f : Classes P →ₗ[ℤ_[ℓ]] Ext P (constantSheaf F ℓ ∅ b) n ↦ f x) (dif_neg hn.not_ge)

theorem product_apply (hb : b + d = b') (hn : n + 2 * d = n') (x : Classes P) :
    product z x b' n' = (x b n).comp (z b b' hb) hn := by
  obtain rfl := eq_sub_of_add_eq hb
  subst hn
  rw [product, LinearMap.pi_apply, LinearMap.pi_apply, dif_pos (Nat.le_add_left _ n)]
  have key (m : ℕ) (hm : m = n) (h : m + 2 * d = n + 2 * d) :
      (x (b' - d) m).comp (z _ b' (sub_add_cancel b' d)) h =
        (x (b' - d) n).comp (z _ b' hb) rfl := by
    subst hm
    rfl
  exact key _ (Nat.add_sub_cancel n (2 * d)) (by rw [Nat.add_sub_cancel])

theorem product_apply_eq_zero (hb : b + d = b') (hn : n + 2 * d = n') {x : Classes P}
    (hx : x b n = 0) : product z x b' n' = 0 := by
  rw [product_apply z hb hn, hx, Ext.zero_comp]

variable {z} in
/-- Classes that agree with a product in all degrees. -/
theorem eq_product {x y : Classes P} (h₀ : ∀ b n, n < 2 * d → y b n = 0)
    (h : ∀ (b b' : ℤ) (hb : b + d = b') (n : ℕ), y b' (n + 2 * d) = (x b n).comp (z b b' hb) rfl) :
    y = product z x := by
  funext b n
  obtain hn | hn := lt_or_ge n (2 * d)
  · rw [h₀ b n hn, product_apply_of_lt z hn]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [h _ _ (sub_add_cancel b d), product_apply z (sub_add_cancel b d) rfl]

theorem comap_product (f : P ⟶ Q) (x : Classes Q) :
    comap f (product z x) = product z (comap f x) := by
  refine eq_product (fun b n hn ↦ ?_) fun b b' hb n ↦ ?_
  · rw [comap_apply, product_apply_of_lt z hn, Ext.comp_zero]
  · rw [comap_apply, comap_apply, product_apply z hb rfl,
      Ext.comp_assoc _ _ _ (zero_add n) rfl (by rw [zero_add])]

variable {φ : Map S T} (hφ : φ.IsSmooth)

theorem exists_pull_pull {U : QuotientStack k} {θ : Map T U} (hθ : θ.IsSmooth) {ψ : Map S U}
    (hψ : ψ.IsSmooth) (h : θ.comp φ = ψ)
    (X : Sheaf (etaleTopology U F) (ModuleCat.{0} ℤ_[ℓ])) :
    ∃ α : (inverseImage hφ ℤ_[ℓ]).obj ((inverseImage hθ ℤ_[ℓ]).obj X) ≅
      (inverseImage hψ ℤ_[ℓ]).obj X, ∀ x, pull @hφ _ (pull @hθ X x) =
        comap α.hom (pull @hψ X x) :=
  ⟨(compIso F ℓ @hφ @hθ @hψ h).app X, pull_pull @hφ @hθ @hψ h X⟩

/-- The inverse images of classes between the Tate twists. -/
def _root_.WebsterWilliamson.QuotientStack.TwistClasses.pull (z : TwistClasses F ℓ T d) :
    TwistClasses F ℓ S d :=
  fun b b' h ↦ twistMap hφ b b' (2 * d) (z b b' h)

theorem pull_product (z : TwistClasses F ℓ T d)
    (X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (x : Classes X) :
    pull @hφ X (product z x) = product (z.pull @hφ) (pull @hφ X x) := by
  refine eq_product (fun b n hn ↦ ?_) fun b b' hb n ↦ ?_
  · rw [pull_apply, product_apply_of_lt z hn, map_zero]
  · rw [pull_apply, pull_apply, product_apply z hb rfl]
    exact extMap_comp ℤ_[ℓ] _ (constantIso F hφ ℓ b) _ _ _ _

/-- A class of one degree, as a family that is zero in the other degrees. -/
def single (y : Ext P (constantSheaf F ℓ ∅ b) n) : Classes P :=
  Pi.single b (Pi.single n y)

theorem single_apply (y : Ext P (constantSheaf F ℓ ∅ b) n) : single y b n = y := by
  rw [single, Pi.single_eq_same, Pi.single_eq_same]

theorem single_apply_of_ne (y : Ext P (constantSheaf F ℓ ∅ b) n) (h : b' ≠ b ∨ n' ≠ n) :
    single y b' n' = 0 := by
  rw [single]
  obtain rfl | hb := eq_or_ne b' b
  · rw [Pi.single_eq_same, Pi.single_eq_of_ne (h.resolve_left fun h ↦ h rfl)]
  · rw [Pi.single_eq_of_ne hb, Pi.zero_apply]

theorem pull_single {X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}
    (y : Ext X (constantSheaf F ℓ ∅ b) n) : pull @hφ X (single y) =
      single (extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (.refl _) (constantIso F hφ ℓ b) n y) := by
  funext b' n'
  rw [pull_apply]
  by_cases h : b' = b ∧ n' = n
  · obtain ⟨rfl, rfl⟩ := h
    rw [single_apply, single_apply]
  · have h' : b' ≠ b ∨ n' ≠ n := by tauto
    rw [single_apply_of_ne y h', single_apply_of_ne _ h', map_zero]

theorem comap_single (f : P ⟶ Q) (y : Ext Q (constantSheaf F ℓ ∅ b) n) :
    comap f (single y) = single ((Ext.mk₀ f).comp y (zero_add n)) := by
  funext b' n'
  rw [comap_apply]
  by_cases h : b' = b ∧ n' = n
  · obtain ⟨rfl, rfl⟩ := h
    rw [single_apply, single_apply]
  · have h' : b' ≠ b ∨ n' ≠ n := by tauto
    rw [single_apply_of_ne y h', single_apply_of_ne _ h', Ext.comp_zero]

variable (F ℓ S) in
/-- The identity of a Tate twist. -/
def unit (b : ℤ) : Classes (constantSheaf F ℓ (S := S) ∅ b) :=
  single (Ext.mk₀ (𝟙 _))

theorem product_unit (h : b + d = b') : product z (unit F ℓ S b) b' (2 * d) = z b b' h := by
  rw [product_apply z h (zero_add _), unit, single_apply, Ext.mk₀_id_comp]

theorem pull_unit (b : ℤ) : pull @hφ _ (unit F ℓ T b) =
    comap (constantIso F hφ ℓ b).hom (unit F ℓ S b) := by
  rw [unit, unit, pull_single, comap_single, Ext.mk₀_comp_mk₀]
  exact congrArg single (extMap_mk₀ ℤ_[ℓ] _ (by simp))

end Classes

namespace ChernClasses

variable [IsAlgClosed F] (c : ChernClasses.{w} k F ℓ) {ι : Type} (χ : ι → Character S) {d : ℕ}

theorem exists_eval_monomial_eq (e : ι →₀ ℕ) (he : e.degree = d) :
    ∃ z : TwistClasses F ℓ S d, ∀ (P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
      (x : Classes P), c.eval χ (MvPolynomial.monomial e 1) x = Classes.product z x := by
  classical
  induction d generalizing e with
  | zero =>
    obtain rfl : e = 0 := (Finsupp.degree_eq_zero_iff e).1 he
    refine ⟨fun b b' h ↦ c.pow 1 0 h, fun P x ↦ ?_⟩
    refine Classes.eq_product (fun b n hn ↦ (Nat.not_lt_zero n hn).elim) fun b b' hb n ↦ ?_
    obtain rfl : b = b' := (add_zero b).symm.trans hb
    rw [← MvPolynomial.C_apply, MvPolynomial.C_1, map_one]
    exact (c.comp_pow_zero 1 (x b n)).symm
  | succ d ih =>
    obtain ⟨t, ht⟩ : ∃ t, e t ≠ 0 := by
      by_contra! h
      obtain rfl : e = 0 := Finsupp.ext h
      simp at he
    obtain ⟨e, rfl⟩ : ∃ e', e = Finsupp.single t 1 + e' :=
      ⟨e - Finsupp.single t 1, (add_tsub_cancel_of_le (by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.2 ht)).symm⟩
    rw [map_add, Finsupp.degree_single, add_comm, Nat.add_right_cancel_iff] at he
    obtain ⟨z, hz⟩ := ih e he
    refine ⟨fun b b' h ↦ (z b (b' - 1) (by rw [← h]; push_cast; ring)).comp
      (c.chern (χ t) (sub_add_cancel b' 1)) (by ring), fun P x ↦ ?_⟩
    have h : (MvPolynomial.monomial (Finsupp.single t 1 + e) 1 : MvPolynomial ι ℤ_[ℓ]) =
        X t * MvPolynomial.monomial e 1 := by
      rw [X, MvPolynomial.monomial_mul, one_mul]
    rw [h, map_mul, Module.End.mul_apply, hz, eval_X]
    refine Classes.eq_product (fun b n hn ↦ ?_) fun b b' hb n ↦ ?_
    · obtain hn' | hn' := lt_or_ge n 2
      · exact c.mul_apply_of_lt _ hn' _
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn'
        rw [c.mul_apply (χ t) (sub_add_cancel b 1) rfl, Classes.product_apply_of_lt z (by omega),
          Ext.zero_comp]
    · rw [c.mul_apply (χ t) (sub_add_cancel b' 1) (n := n + 2 * d) (by omega),
        Classes.product_apply z (b := b) (by rw [← hb]; push_cast; ring) rfl]
      exact Ext.comp_assoc _ _ _ rfl _ (by omega)

variable (d) in
/-- The value of a homogeneous polynomial of degree `d` at the Chern classes of characters. -/
def value (f : MvPolynomial ι ℤ_[ℓ]) : TwistClasses F ℓ S d :=
  fun b b' _ ↦ c.eval χ f (Classes.unit F ℓ S b) b' (2 * d)

variable {f : MvPolynomial ι ℤ_[ℓ]} (hf : f.IsHomogeneous d)

include hf

/-- A homogeneous polynomial in Chern classes acts by the product with its value. -/
theorem eval_eq_product (x : Classes P) : c.eval χ f x = Classes.product (c.value χ d f) x := by
  have key : ∃ z : TwistClasses F ℓ S d, ∀ (P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
      (x : Classes P), c.eval χ f x = Classes.product z x := by
    have : Nonempty (TwistClasses F ℓ S d) := ⟨c.value χ d 0⟩
    choose! z hz using fun e ↦ c.exists_eval_monomial_eq χ (d := d) e
    refine ⟨fun b b' h ↦ ∑ e ∈ f.support, f.coeff e • z e b b' h, fun P x ↦ ?_⟩
    have h : c.eval χ f x = ∑ e ∈ f.support, f.coeff e • Classes.product (z e) x := by
      conv_lhs => rw [f.as_sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he' : e.degree = d := by
        by_contra h
        exact MvPolynomial.mem_support_iff.1 he (hf.coeff_eq_zero h)
      rw [← hz e he', ← LinearMap.smul_apply, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul,
        mul_one]
    rw [h]
    refine Classes.eq_product (fun b n hn ↦ ?_) fun b b' hb n ↦ ?_
    · simp only [Finset.sum_apply, Pi.smul_apply]
      exact Finset.sum_eq_zero fun e _ ↦ by rw [Classes.product_apply_of_lt _ hn, smul_zero]
    · simp only [Finset.sum_apply, Pi.smul_apply]
      refine .trans (Finset.sum_congr rfl fun e _ ↦ ?_)
        (map_sum ((x b n).precomp (constantSheaf F ℓ ∅ b') rfl) _ _).symm
      exact (congrArg _ (Classes.product_apply _ hb rfl x)).trans (Ext.comp_smul ..).symm
  obtain ⟨z, hz⟩ := key
  have h : c.value χ d f = z := funext fun b ↦ funext fun b' ↦ funext fun h ↦ by
    rw [value, hz, Classes.product_unit z h]
  rw [h, hz]

/-- The inverse image of the value of a homogeneous polynomial. -/
theorem pull_value {φ : Map S T} (hφ : φ.IsSmooth) {χ' : ι → Character T}
    (h : ∀ i, (χ' i).pullback φ = χ i) : (c.value χ' d f).pull @hφ = c.value χ d f := by
  have h' : ∀ i (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      (χ' i).value A (φ.onGroup A g) = (χ i).value A g := fun i A _ _ g ↦ by rw [← h]; rfl
  funext b b' hb
  have h₁ := c.pull_eval @hφ h' f (Classes.unit F ℓ T b)
  rw [c.eval_eq_product _ hf, c.eval_eq_product _ hf, Classes.pull_product, Classes.pull_unit,
    ← Classes.comap_product, ← Classes.comap_product] at h₁
  have h₂ := congrFun (congrFun ((Classes.bijective_comap (constantIso F hφ ℓ b).hom).1 h₁) b')
    (2 * d)
  rwa [Classes.product_unit _ hb, Classes.product_unit _ hb] at h₂

end ChernClasses

end WebsterWilliamson.QuotientStack
