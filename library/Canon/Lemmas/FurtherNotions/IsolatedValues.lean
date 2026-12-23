/-
A prefactorization algebra in which proper inclusions forget a module.
-/
import Canon.FieldTheory.Prefactorization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Module.Convex

/-!
# A prefactorization algebra in which proper inclusions forget a module

The value of an open subset is the algebra of real numbers. On the open subsets other than the empty
one and the whole space a module of square zero is added, in degrees zero and one with the identity
as differential; the inclusions in larger open subsets forget it. An open subset of `ℝⁿ` that stays
inside itself when it is moved a little in any direction is empty or the whole space, so the
smoothness of translations says nothing on this module.

## Main definitions

* `FurtherNotions.IsolatedValues.algebra`: the prefactorization algebra.
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace FurtherNotions.IsolatedValues

variable {X : Type} [TopologicalSpace X] {V : Type} [AddCommGroup V] [Module ℝ V]

open scoped Classical in
/-- One if two open subsets are equal, and zero otherwise. -/
def keep (U W : Opens X) : ℝ := if U = W then 1 else 0

/-- An open subset is equal to itself, so `keep` is one there. -/
@[simp] theorem keep_self (U : Opens X) : keep U U = 1 := if_pos rfl

/-- For nested open subsets the numbers `keep` of two inclusions multiply to that of the composite.
-/
theorem keep_mul_keep {U S W : Opens X} (h : U ≤ S) (h' : S ≤ W) :
    keep U S * keep S W = keep U W := by
  by_cases hU : U = S
  · rw [hU, keep_self, one_mul]
  · have : U ≠ W := fun e => hU (le_antisymm h (h'.trans e.ge))
    simp [keep, hU, this]

/-- The elements of degree `p` on an open subset. -/
def values (V : Type) [AddCommGroup V] [Module ℝ V] (U : Opens X) (p : ℤ) :
    Submodule ℝ (ℝ × V × V) where
  carrier := {a | (p ≠ 0 → a.1 = 0 ∧ a.2.1 = 0) ∧ (p ≠ 1 → a.2.2 = 0) ∧ (U = ⊥ ∨ U = ⊤ → a.2 = 0)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := ⟨fun h => by simp [ha.1 h, hb.1 h], fun h => by simp [ha.2.1 h, hb.2.1 h],
    fun h => by simp [ha.2.2 h, hb.2.2 h]⟩
  smul_mem' c a ha := ⟨fun h => by simp [ha.1 h], fun h => by simp [ha.2.1 h],
    fun h => by simp [ha.2.2 h]⟩

/-- The differential. -/
def differential (V : Type) [AddCommGroup V] [Module ℝ V] : ℝ × V × V →ₗ[ℝ] ℝ × V × V where
  toFun a := (0, 0, a.2.1)
  map_add' a b := by simp
  map_smul' c a := by simp

/-- The differential raises the degree by one. -/
theorem differential_mem {U : Opens X} {p : ℤ} {a : ℝ × V × V} (ha : a ∈ values V U p) :
    differential V a ∈ values V U (p + 1) :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun h => (ha.1 fun e => h (by omega)).2,
    fun h => by simp [differential, ha.2.2 h]⟩

/-- The complex of an open subset. -/
def complex (V : Type) [AddCommGroup V] [Module ℝ V] (U : Opens X) :
    CochainComplex (ModuleCat ℝ) ℤ :=
  CochainComplex.of (fun p => ModuleCat.of ℝ (values V U p))
    (fun _ => ModuleCat.ofHom ((differential V).restrict fun _ ha => differential_mem ha))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext rfl))

/-- The differential of the complex of an open subset is the restriction of `differential`. -/
theorem complex_d (U : Opens X) (p : ℤ) (a : values V U p) :
    Subtype.val (show values V U (p + 1) from (complex V U).d p (p + 1) a) =
      differential V a.1 := by
  simp [complex, CochainComplex.of_d]
  rfl

/-- The map of an inclusion: the module is kept only if the two open subsets are equal. -/
def extend {U W : Opens X} (_ : U ≤ W) : complex V U ⟶ complex V W where
  f p := ModuleCat.ofHom (LinearMap.codRestrict _
    ((LinearMap.fst ℝ ℝ (V × V)).prod (keep U W • LinearMap.snd ℝ ℝ (V × V)) ∘ₗ
      (values V U p).subtype) fun a => by
    refine ⟨fun hp => by simp [a.2.1 hp], fun hp => by simp [a.2.2.1 hp], fun hW => ?_⟩
    by_cases hU : U = W
    · simp [a.2.2.2 (hU ▸ hW)]
    · simp [keep, hU])
  comm' p q hpq := by
    obtain rfl : p + 1 = q := hpq
    have key : ∀ A : ℝ × V × V, differential V (A.1, keep U W • A.2) =
        ((differential V A).1, keep U W • (differential V A).2) := fun A => by simp [differential]
    exact ModuleCat.hom_ext (LinearMap.ext fun a => Subtype.ext ((complex_d W p _).trans
      ((key a.1).trans (congrArg (fun b : ℝ × V × V => (b.1, keep U W • b.2))
        (complex_d U p a).symm))))

/-- The product: the module is multiplied by real numbers, and kept as by inclusions. -/
def times (U U' W : Opens X) : ℝ × V × V →ₗ[ℝ] ℝ × V × V →ₗ[ℝ] ℝ × V × V :=
  LinearMap.mk₂ ℝ (fun a b => (a.1 * b.1, (keep U W * b.1) • a.2 + (keep U' W * a.1) • b.2))
    (fun _ _ _ => Prod.ext (add_mul _ _ _) (by simp only [Prod.fst_add, Prod.snd_add]; module))
    (fun _ _ _ => Prod.ext (mul_assoc _ _ _) (by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; module))
    (fun _ _ _ => Prod.ext (mul_add _ _ _) (by simp only [Prod.fst_add, Prod.snd_add]; module))
    (fun _ _ _ => Prod.ext (mul_left_comm _ _ _) (by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; module))

/-- The product in coordinates. -/
theorem times_apply (U U' W : Opens X) (a b : ℝ × V × V) :
    times U U' W a b = (a.1 * b.1, (keep U W * b.1) • a.2 + (keep U' W * a.1) • b.2) :=
  rfl

/-- The degrees of two elements add up under the product. -/
theorem times_mem {U U' W : Opens X} {p q r : ℤ} (hr : p + q = r) {a b : ℝ × V × V}
    (ha : a ∈ values V U p) (hb : b ∈ values V U' q) : times U U' W a b ∈ values V W r := by
  have key : ∀ {U : Opens X} {p : ℤ} {a : ℝ × V × V}, a ∈ values V U p → (W = ⊥ ∨ W = ⊤) →
      keep U W • a.2 = 0 := fun {U p a} ha hW => by
    by_cases hU : U = W
    · rw [ha.2.2 (hU ▸ hW), smul_zero]
    · simp [keep, hU]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases eq_or_ne p 0 with rfl | hp
    · simp [times_apply, hb.1 (by omega)]
    · simp [times_apply, ha.1 hp]
  · rcases eq_or_ne p 0 with rfl | hp
    · rcases eq_or_ne q 0 with rfl | hq
      · simp [times_apply, ha.2.1, hb.2.1]
      · simp [times_apply, hb.1 hq, hb.2.1 (by omega)]
    · rcases eq_or_ne q 0 with rfl | hq
      · simp [times_apply, ha.1 hp, ha.2.1 (by omega)]
      · simp [times_apply, ha.1 hp, hb.1 hq]
  · rw [times_apply, mul_comm (keep U W), mul_comm (keep U' W), mul_smul, mul_smul, key ha h,
      key hb h, smul_zero, smul_zero, add_zero]

/-- The product is commutative up to the sign of the degrees. -/
theorem times_comm {U U' W : Opens X} {p q : ℤ} {a b : ℝ × V × V} (ha : a ∈ values V U p)
    (hb : b ∈ values V U' q) : times U U' W a b = (p * q).negOnePow • times U' U W b a := by
  have key : times U U' W a b = times U' U W b a :=
    Prod.ext (mul_comm _ _) (add_comm _ _)
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_mul, Int.negOnePow_zero, one_smul, key]
  rcases eq_or_ne q 0 with rfl | hq
  · rw [mul_zero, Int.negOnePow_zero, one_smul, key]
  · simp [times_apply, ha.1 hp, hb.1 hq]

/-- The differential satisfies the graded Leibniz rule for the product. -/
theorem differential_times {U U' W : Opens X} {p : ℤ} {a b : ℝ × V × V} (ha : a ∈ values V U p) :
    differential V (times U U' W a b) = times U U' W (differential V a) b +
      p.negOnePow • times U U' W a (differential V b) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [times_apply, differential]
  · simp [times_apply, differential, ha.1 hp]

/-- The product of two open subsets inside a third. -/
def product {U U' W : Opens X} {p q r : ℤ} (hr : p + q = r) :
    values V U p →ₗ[ℝ] values V U' q →ₗ[ℝ] values V W r :=
  LinearMap.mk₂ ℝ (fun a b => ⟨times U U' W a.1 b.1, times_mem hr a.2 b.2⟩)
    (fun _ _ _ => by ext : 1; simp) (fun _ _ _ => by ext : 1; simp)
    (fun _ _ _ => by ext : 1; simp) (fun _ _ _ => by ext : 1; simp)

/-- The prefactorization algebra in which proper inclusions forget a module. -/
def algebra (X : Type) [TopologicalSpace X] (V : Type) [AddCommGroup V] [Module ℝ V] :
    PrefactorizationAlgebra ℝ X where
  obj := complex V
  extend := extend
  extend_refl U := HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext
    (LinearMap.ext fun a => Subtype.ext (Prod.ext rfl (by
      change keep U U • a.1.2 = a.1.2
      rw [keep_self, one_smul])))
  extend_trans {U S W} h h' := HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext
    (LinearMap.ext fun a => Subtype.ext (Prod.ext rfl (by
      change keep S W • keep U S • a.1.2 = keep U W • a.1.2
      rw [smul_smul, mul_comm, keep_mul_keep h h'])))
  mul _ _ _ _ _ _ hr := product hr
  one := ⟨(1, 0), fun h => absurd rfl h, fun _ => rfl, fun _ => rfl⟩
  d_mul {U U' W} _ _ _ p q r hr a b := by
    refine Subtype.ext ((complex_d W r _).trans ((differential_times a.2).trans ?_))
    rw [← complex_d U p a, ← complex_d U' q b]
    rfl
  extend_mul {U U' W W'} hU hU' _ hW p q r _ a b := Subtype.ext (Prod.ext rfl (by
    change keep W W' • ((keep U W * b.1.1) • a.1.2 + (keep U' W * a.1.1) • b.1.2) =
      (keep U W' * b.1.1) • a.1.2 + (keep U' W' * a.1.1) • b.1.2
    rw [← keep_mul_keep hU hW, ← keep_mul_keep hU' hW]
    module))
  mul_extend {U U' S S' W} hU hS hU' hS' _ p q r _ a b := Subtype.ext (Prod.ext rfl (by
    change (keep U' W * b.1.1) • keep U U' • a.1.2 + (keep S' W * a.1.1) • keep S S' • b.1.2 =
      (keep U W * b.1.1) • a.1.2 + (keep S W * a.1.1) • b.1.2
    rw [← keep_mul_keep hU hU', ← keep_mul_keep hS hS']
    module))
  mul_comm _ _ _ _ _ _ _ a b := Subtype.ext (times_comm a.2 b.2)
  mul_assoc {U U' W S S' T} hU hV _ hV' hW _ hS hWT _ hUT hS' _ p q r pq qr t _ _ _ a b c :=
    Subtype.ext (Prod.ext (mul_assoc _ _ _) (by
      change (keep S T * c.1.1) • ((keep U S * b.1.1) • a.1.2 + (keep U' S * a.1.1) • b.1.2) +
        (keep W T * (a.1.1 * b.1.1)) • c.1.2 = (keep U T * (b.1.1 * c.1.1)) • a.1.2 +
          (keep S' T * a.1.1) • ((keep U' S' * c.1.1) • b.1.2 + (keep W S' * b.1.1) • c.1.2)
      have e : (keep S T * c.1.1) • (keep U' S * a.1.1) • b.1.2 =
          (keep S' T * a.1.1) • (keep U' S' * c.1.1) • b.1.2 := by
        rw [smul_smul, smul_smul]
        congr 1
        linear_combination (a.1.1 * c.1.1) *
          (keep_mul_keep hV hS).trans (keep_mul_keep hV' hS').symm
      rw [← keep_mul_keep hU hS, ← keep_mul_keep hW hS', smul_add, smul_add, e]
      module))
  one_mul {U W} _ p a := Subtype.ext (Prod.ext (one_mul _) (by
    change (keep ⊥ W * a.1.1) • (0 : V × V) + (keep U W * 1) • a.1.2 = keep U W • a.1.2
    rw [smul_zero, zero_add, mul_one]))

/-- The real number of a product is the product of the real numbers. -/
theorem prod_fst {k : ℕ} (U : Fin k → Opens X) {W : Opens X} (hU : ∀ i, U i ≤ W)
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin k → ℤ} {r : ℤ} (hr : ∑ i, p i = r)
    (a : ∀ i, values V (U i) (p i)) :
    (show values V W r from (algebra X V).prod U hU hd hr a).1.1 = ∏ i, (a i).1.1 := by
  induction k generalizing W r with
  | zero =>
    obtain rfl : (0 : ℤ) = r := by simpa using hr
    simp only [PrefactorizationAlgebra.prod]
    rfl
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    simp only [PrefactorizationAlgebra.prod]
    exact congrArg ((a 0).1.1 * ·) (ih _ _ _ _ fun i => a i.succ)

/-- A product of elements on open subsets other than the larger one is a real number. -/
theorem prod_snd {k : ℕ} (U : Fin k → Opens X) {W : Opens X} (hU : ∀ i, U i ≤ W)
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin k → ℤ} {r : ℤ} (hr : ∑ i, p i = r)
    (a : ∀ i, values V (U i) (p i)) (h : ∀ i, U i = W → (a i).1.2 = 0) :
    (show values V W r from (algebra X V).prod U hU hd hr a).1.2 = 0 := by
  induction k generalizing W r with
  | zero =>
    obtain rfl : (0 : ℤ) = r := by simpa using hr
    simp only [PrefactorizationAlgebra.prod]
    exact smul_zero (keep ⊥ W)
  | succ k ih =>
    simp only [PrefactorizationAlgebra.prod]
    set S : Opens X := ⨆ i : Fin k, U i.succ
    set b : values V S (∑ i : Fin k, p i.succ) := (algebra X V).prod (fun i => U i.succ)
      (fun i => le_iSup (fun j => U j.succ) i)
      (fun _ _ hij => hd fun e => hij (Fin.succ_injective _ e)) rfl fun i => a i.succ with hb
    have h₀ : keep (U 0) W • (a 0).1.2 = 0 := by
      by_cases e : U 0 = W
      · rw [h 0 e, smul_zero]
      · simp [keep, e]
    have h₁ : keep S W • b.1.2 = 0 := by
      by_cases e : S = W
      · have := ih (fun i => U i.succ) (fun i => le_iSup (fun j => U j.succ) i)
          (fun _ _ hij => hd fun e => hij (Fin.succ_injective _ e)) rfl (fun i => a i.succ)
          fun i hi => h i.succ (hi.trans e)
        rw [show b.1.2 = 0 from this, smul_zero]
      · simp [keep, e]
    change (keep (U 0) W * b.1.1) • (a 0).1.2 + (keep S W * (a 0).1.1) • b.1.2 = 0
    rw [mul_comm, mul_smul, h₀, mul_comm (keep S W), mul_smul, h₁, smul_zero, smul_zero, add_zero]

/-- An open subset that stays inside itself when it is moved a little is empty or everything. -/
theorem eq_bot_or_eq_top {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Opens E}
    (h : ∀ᶠ y in nhds (0 : E), ∀ u ∈ U, u + y ∈ U) : U = ⊥ ∨ U = ⊤ := by
  have hc : IsClosed (U : Set E) := by
    refine isClosed_of_closure_subset fun z hz => ?_
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff_nhds.1 hz _
      ((continuous_const.sub continuous_id).continuousAt.eventually
        (by rwa [id, sub_self] : ∀ᶠ y in nhds (z - id z), ∀ u ∈ U, u + y ∈ U))
    simpa using hu u hu'
  exact (isClopen_iff.1 ⟨hc, U.isOpen⟩).imp Opens.coe_eq_empty.1 Opens.coe_eq_univ.1

end FurtherNotions.IsolatedValues
