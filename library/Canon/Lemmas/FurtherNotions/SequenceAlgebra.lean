/-
Prefactorization algebras of sequences with unbounded structure maps.
-/
import Canon.FieldTheory.ConvenientSpace
import Canon.FieldTheory.Prefactorization
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Unbounded maps of sequences

All sequences of real numbers form a convenient vector space under their coordinates. On it there
are linear maps of square zero that are not bounded; they give prefactorization algebras whose
differential or product is not bounded.
-/

open CategoryTheory TopologicalSpace Set Filter
open scoped Topology

noncomputable section

namespace FurtherNotions.SequenceAlgebra

/-- Sequences of real numbers. -/
abbrev Seq : Type := ℕ → ℝ

/-- There is a linear form with value `1` on every unit sequence. -/
theorem exists_total : ∃ s : Seq →ₗ[ℝ] ℝ, ∀ n, s (Pi.single n 1) = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] Seq) (LinearMap.ker_eq_bot.2 DFunLike.coe_injective)
  refine ⟨(Finsupp.linearCombination ℝ fun _ => (1 : ℝ)).comp g, fun n => ?_⟩
  have h : g (Finsupp.single n (1 : ℝ) : ℕ →₀ ℝ) = Finsupp.single n 1 :=
    LinearMap.congr_fun hg (Finsupp.single n 1)
  rw [Finsupp.single_eq_pi_single] at h
  rw [LinearMap.comp_apply, h]
  simp

/-- A linear form that is not bounded. -/
def total : Seq →ₗ[ℝ] ℝ := exists_total.choose

theorem total_single (n : ℕ) : total (Pi.single n 1) = 1 := exists_total.choose_spec n

/-- A sequence with vanishing total. -/
def step : Seq := Pi.single 0 1 - Pi.single 1 1

theorem total_step : total step = 0 := by rw [step, map_sub, total_single, total_single, sub_self]

/-- A linear map of square zero that is not bounded. -/
def wild : Seq →ₗ[ℝ] Seq := total.smulRight step

theorem wild_apply (v : Seq) : wild v = total v • step := rfl

theorem total_wild (v : Seq) : total (wild v) = 0 := by
  rw [wild_apply, map_smul, total_step, smul_zero]

/-- Scalars, and sequences in degrees zero and one. -/
abbrev Ambient : Type := ℝ × Seq × Seq

/-- The elements of a degree. -/
def values (p : ℤ) : Submodule ℝ Ambient where
  carrier := {a | (p ≠ 0 → a.1 = 0 ∧ a.2.1 = 0) ∧ (p ≠ 1 → a.2.2 = 0)}
  add_mem' := by
    rintro a b ⟨h, h'⟩ ⟨k, k'⟩
    exact ⟨fun hp => by simp [h hp, k hp], fun hp => by simp [h' hp, k' hp]⟩
  zero_mem' := ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨h, h'⟩
    exact ⟨fun hp => by simp [h hp], fun hp => by simp [h' hp]⟩

/-- The differential, a multiple of `wild`. -/
def differential (α : ℝ) : Ambient →ₗ[ℝ] Ambient where
  toFun a := (0, 0, α • wild a.2.1)
  map_add' a b := by simp
  map_smul' c a := by simp [smul_comm c α]

/-- The product of the square zero extension, with a multiple of an unbounded one added. -/
def product (β : ℝ) : Ambient →ₗ[ℝ] Ambient →ₗ[ℝ] Ambient :=
  LinearMap.mk₂ ℝ
    (fun a b => (a.1 * b.1, a.1 • b.2.1 + b.1 • a.2.1 + (β * total a.2.1 * total b.2.1) • step,
      a.1 • b.2.2 + b.1 • a.2.2))
    (fun a a' b => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add, map_add]
      · ring
      · module
      · module)
    (fun c a b => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
      · ring
      · module
      · module)
    (fun a b b' => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add, map_add]
      · ring
      · module
      · module)
    (fun c a b => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
      · ring
      · module
      · module)

theorem product_apply (β : ℝ) (a b : Ambient) : product β a b =
    (a.1 * b.1, a.1 • b.2.1 + b.1 • a.2.1 + (β * total a.2.1 * total b.2.1) • step,
      a.1 • b.2.2 + b.1 • a.2.2) := rfl

theorem differential_mem (α : ℝ) {p : ℤ} {a : Ambient} (ha : a ∈ values p) :
    differential α a ∈ values (p + 1) :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun hq => by
    change α • wild a.2.1 = 0
    rw [(ha.1 (by omega)).2, map_zero, smul_zero]⟩

theorem product_mem (β : ℝ) {p q r : ℤ} (hr : p + q = r) {a b : Ambient} (ha : a ∈ values p)
    (hb : b ∈ values q) : product β a b ∈ values r := by
  rw [product_apply]
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · by_cases hp : p = 0
    · simp [hb.1 (by omega : q ≠ 0)]
    · simp [ha.1 hp]
  · change a.1 • b.2.2 + b.1 • a.2.2 = 0
    by_cases hp : p = 0
    · rw [ha.2 (by omega), hb.2 (by omega), smul_zero, smul_zero, add_zero]
    · rw [(ha.1 hp).1, zero_smul, zero_add]
      by_cases hq : q = 0
      · rw [ha.2 (by omega), smul_zero]
      · rw [(hb.1 hq).1, zero_smul]

theorem differential_product (α β : ℝ) {p : ℤ} {a : Ambient} (ha : a ∈ values p) (b : Ambient) :
    differential α (product β a b) =
      product β (differential α a) b + p.negOnePow • product β a (differential α b) := by
  have hw : wild step = 0 := by rw [wild_apply, total_step, zero_smul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [product_apply, differential]
  · simp [product_apply, differential]
  · by_cases hp : p = 0
    · subst hp
      simp only [product_apply, differential, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
        hw, smul_zero, add_zero, Int.negOnePow_zero, one_smul, Prod.snd_add, zero_smul, zero_add]
      module
    · obtain ⟨h, h'⟩ := ha.1 hp
      simp [product_apply, differential, h, h']

theorem product_comm (β : ℝ) {p q : ℤ} {a b : Ambient} (ha : a ∈ values p) (hb : b ∈ values q) :
    product β a b = (p * q).negOnePow • product β b a := by
  have key : product β a b = product β b a := by
    refine Prod.ext (mul_comm _ _) (Prod.ext ?_ (add_comm _ _))
    simp only [product_apply]
    module
  by_cases hp : p = 0
  · rw [hp, zero_mul, Int.negOnePow_zero, one_smul, key]
  · by_cases hq : q = 0
    · rw [hq, mul_zero, Int.negOnePow_zero, one_smul, key]
    · have h0 : ∀ a b : Ambient, a.1 = 0 ∧ a.2.1 = 0 → b.1 = 0 ∧ b.2.1 = 0 →
          product β a b = 0 := fun a b h k => by simp [product_apply, h, k]
      rw [h0 a b (ha.1 hp) (hb.1 hq), h0 b a (hb.1 hq) (ha.1 hp), smul_zero]

theorem product_assoc (β : ℝ) (a b c : Ambient) :
    product β (product β a b) c = product β a (product β b c) := by
  refine Prod.ext (mul_assoc _ _ _) (Prod.ext ?_ ?_)
  · simp only [product_apply, map_add, map_smul, total_step, smul_eq_mul]
    module
  · simp only [product_apply]
    module

/-- The complex of the values. -/
def complex (α : ℝ) : CochainComplex (ModuleCat.{0} ℝ) ℤ :=
  CochainComplex.of (fun p => ModuleCat.of ℝ (values p))
    (fun _ => ModuleCat.ofHom ((differential α).restrict fun _ ha => differential_mem α ha))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext (by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change α • wild 0 = 0
      rw [map_zero, smul_zero])))

theorem complex_d (α : ℝ) (p : ℤ) (a : values p) :
    Subtype.val (show values (p + 1) from (complex α).d p (p + 1) a) = differential α a.1 := by
  simp [complex, CochainComplex.of_d]
  rfl

/-- The product of elements of given degrees. -/
def pairing (β : ℝ) {p q r : ℤ} (hr : p + q = r) : values p →ₗ[ℝ] values q →ₗ[ℝ] values r :=
  LinearMap.mk₂ ℝ (fun a b => ⟨product β a b, product_mem β hr a.2 b.2⟩)
    (fun _ _ _ => by ext : 1; simp) (fun _ _ _ => by ext : 1; simp)
    (fun _ _ _ => by ext : 1; simp) (fun _ _ _ => by ext : 1; simp)

/-- The prefactorization algebra with these values on every open subset. -/
def algebra (X : Type) [TopologicalSpace X] (α β : ℝ) : PrefactorizationAlgebra.{0} ℝ X where
  obj _ := complex α
  extend _ := 𝟙 _
  extend_refl _ := rfl
  extend_trans _ _ := Category.comp_id _
  mul _ _ _ := pairing β
  one := (⟨(1, 0, 0), fun h => absurd rfl h, fun _ => rfl⟩ : values 0)
  d_mul := by
    intro U V W hU hV h p q r hr a b
    refine Subtype.ext ((complex_d α r _).trans ?_)
    refine (differential_product α β (a : values p).2 _).trans ?_
    rw [← complex_d α p a, ← complex_d α q b]
    rfl
  extend_mul := by intros; rfl
  mul_extend := by intros; rfl
  mul_comm := by
    intro U V W hU hV h p q r hr a b
    exact Subtype.ext (product_comm β (a : values p).2 (b : values q).2)
  mul_assoc := by intros; exact Subtype.ext (product_assoc β _ _ _)
  one_mul := by
    intro U W hU p a
    exact Subtype.ext (show product β (1, 0, 0) (a : values p).1 = (a : values p).1 by
      simp [product_apply])

/-- The iterated product. -/
def iterated (β : ℝ) : ∀ {k : ℕ}, (Fin k → Ambient) → Ambient
  | 0, _ => (1, 0, 0)
  | _ + 1, a => product β (a 0) (iterated β fun i => a i.succ)

theorem prod_val {X : Type} [TopologicalSpace X] {α β : ℝ} {k : ℕ} (U : Fin k → Opens X)
    {W : Opens X} (hU : ∀ i, U i ≤ W) (h : Pairwise fun i j => Disjoint (U i) (U j))
    {p : Fin k → ℤ} {r : ℤ} (hr : ∑ i, p i = r) (a : ∀ i, values (p i)) :
    Subtype.val (show values r from (algebra X α β).prod U hU h hr a) =
      iterated β fun i => (a i).1 := by
  induction k generalizing W r with
  | zero =>
    obtain rfl : (0 : ℤ) = r := by simpa using hr
    simp only [PrefactorizationAlgebra.prod, iterated]
    rfl
  | succ k ih =>
    simp only [PrefactorizationAlgebra.prod, iterated]
    exact congrArg (product β (a 0).1) (ih _ _ _ _ fun i => a i.succ)

/-- The coordinates of the elements. -/
def coordinates (p : ℤ) : Set (values p → ℝ) :=
  insert (fun a => a.1.1) (range (fun (i : ℕ) (a : values p) => a.1.2.1 i) ∪
    range fun (i : ℕ) (a : values p) => a.1.2.2 i)

theorem isScalarlyBounded_iff {p : ℤ} {A : Set (values p)} :
    IsScalarlyBounded (fun φ : coordinates p => φ.1) A ↔ (∃ C, ∀ a ∈ A, |a.1.1| ≤ C) ∧
      ∀ i, ∃ C, ∀ a ∈ A, |a.1.2.1 i| ≤ C ∧ |a.1.2.2 i| ≤ C := by
  refine ⟨fun h => ⟨h ⟨_, mem_insert _ _⟩, fun i => ?_⟩, fun ⟨h, h'⟩ => ?_⟩
  · obtain ⟨C, hC⟩ := h ⟨_, mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩)⟩
    obtain ⟨C', hC'⟩ := h ⟨_, mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)⟩
    exact ⟨max C C', fun a ha => ⟨(hC a ha).trans (le_max_left _ _),
      (hC' a ha).trans (le_max_right _ _)⟩⟩
  · rintro ⟨φ, rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩⟩
    · exact h
    · exact (h' i).imp fun C hC a ha => (hC a ha).1
    · exact (h' i).imp fun C hC a ha => (hC a ha).2

/-- The values are convenient vector spaces. -/
theorem isConvenientOn_coordinates (p : ℤ) :
    IsConvenientOn (fun φ : coordinates p => φ.1) (univ : Set (values p)) where
  zero_mem := trivial
  add_mem _ _ _ _ := trivial
  smul_mem _ _ _ := trivial
  map_add φ a _ b _ := by
    obtain ⟨φ, rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ := φ <;> rfl
  map_smul φ c a _ := by
    obtain ⟨φ, rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ := φ <;> rfl
  eq_zero a _ h := Subtype.ext (Prod.ext (h ⟨_, mem_insert _ _⟩) (Prod.ext
    (funext fun i => h ⟨_, mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩)⟩)
    (funext fun i => h ⟨_, mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)⟩)))
  exists_tendsto x t B _ _ hB ht hx := by
    have hlim : ∀ φ : coordinates p, ∃ l, Tendsto (fun j => φ.1 (x j)) atTop (𝓝 l) := fun φ => by
      obtain ⟨C, hC⟩ := hB φ
      refine cauchySeq_tendsto_of_complete (cauchySeq_iff_tendsto_dist_atTop_0.2 ?_)
      refine squeeze_zero (g := fun p => |t p.1 p.2| * C) (fun _ => dist_nonneg) (fun q => ?_)
        (by simpa using ht.abs.mul_const C)
      obtain ⟨b, hb, e⟩ := hx q.1 q.2
      have e' : φ.1 (x q.1) - φ.1 (x q.2) = t q.1 q.2 * φ.1 b := by
        obtain ⟨φ, rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ := φ
        exacts [congrArg (fun a : values p => a.1.1) e, congrArg (fun a : values p => a.1.2.1 i) e,
          congrArg (fun a : values p => a.1.2.2 i) e]
      rw [Real.dist_eq, e', abs_mul]
      exact mul_le_mul_of_nonneg_left (hC b hb) (abs_nonneg _)
    choose l hl using hlim
    have hz : ∀ φ : coordinates p, (∀ a, φ.1 a = 0) → l φ = 0 := fun φ h =>
      tendsto_nhds_unique (hl φ) (tendsto_const_nhds.congr fun j => (h (x j)).symm)
    refine ⟨⟨(l ⟨_, mem_insert _ _⟩, fun i => l ⟨_, mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩)⟩,
      fun i => l ⟨_, mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)⟩), fun hp => ⟨?_, funext fun i => ?_⟩,
      fun hp => funext fun i => ?_⟩, trivial, ?_⟩
    · exact hz _ fun a => (a.2.1 hp).1
    · exact hz _ fun a => congrFun (a.2.1 hp).2 i
    · exact hz _ fun a => congrFun (a.2.2 hp) i
    · rintro ⟨φ, rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ <;> exact hl _

/-- The multiples `n eₙ` of the unit sequences, in degree zero. -/
def peak (n : ℕ) : values 0 :=
  ⟨(0, (n : ℝ) • Pi.single n 1, 0), fun h => absurd rfl h, fun _ => rfl⟩

theorem peak_fst (n : ℕ) : (peak n).1.1 = 0 := rfl

theorem peak_snd (n : ℕ) : (peak n).1.2.2 = 0 := rfl

theorem total_peak (n : ℕ) : total (peak n).1.2.1 = n := by
  change total ((n : ℝ) • Pi.single n 1) = n
  rw [map_smul, total_single, smul_eq_mul, mul_one]

/-- The multiples `n eₙ` form a bounded set. -/
theorem isScalarlyBounded_peak :
    IsScalarlyBounded (fun φ : coordinates 0 => φ.1) (range peak) := by
  refine isScalarlyBounded_iff.2 ⟨⟨0, ?_⟩, fun i => ⟨i, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact abs_zero.le
  · rintro _ ⟨n, rfl⟩
    refine ⟨?_, abs_zero.trans_le (Nat.cast_nonneg i)⟩
    change |(n : ℝ) * (Pi.single n 1 : Seq) i| ≤ i
    rcases eq_or_ne i n with rfl | h
    · rw [Pi.single_eq_same, mul_one, Nat.abs_cast]
    · rw [Pi.single_eq_of_ne h, mul_zero, abs_zero]
      exact Nat.cast_nonneg i

/-- Elements with the natural numbers among their first coordinates form no bounded set. -/
theorem not_isScalarlyBounded {p : ℤ} {B : Set (values p)}
    (h : ∀ n : ℕ, ∃ b ∈ B, b.1.2.1 0 + b.1.2.2 0 = n) :
    ¬IsScalarlyBounded (fun φ : coordinates p => φ.1) B := fun hB => by
  obtain ⟨C, hC⟩ := (isScalarlyBounded_iff.1 hB).2 0
  obtain ⟨n, hn⟩ := exists_nat_gt (C + C)
  obtain ⟨b, hb, e⟩ := h n
  have hb' := hC b hb
  linarith [le_abs_self (b.1.2.1 0), le_abs_self (b.1.2.2 0)]

/-- The values in degree zero have infinite dimension. -/
theorem infinite_of_basis {ι : Type*} (b : Module.Basis ι ℝ (values 0)) : Infinite ι := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  have := Module.Finite.of_basis b
  let f : (ℕ →₀ ℝ) →ₗ[ℝ] values 0 :=
    { toFun := fun v => ⟨(0, v, 0), fun h => absurd rfl h, fun _ => rfl⟩
      map_add' := fun v w => Subtype.ext (by simp)
      map_smul' := fun c v => Subtype.ext (by simp) }
  have hf : Function.Injective f := fun v w h =>
    DFunLike.coe_injective (congrArg (fun a : values 0 => a.1.2.1) h)
  have := Module.Finite.of_injective f hf
  exact not_finite_iff_infinite.2 inferInstance
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℝ) (ι := ℕ)))

theorem step_zero : step 0 = 1 := by simp [step]

/-- The first coordinate of the multiples `n eₙ` is zero. -/
theorem peak_zero (n : ℕ) : (peak n).1.2.1 0 = 0 := by
  change (n : ℝ) * (Pi.single n 1 : Seq) 0 = 0
  rcases eq_or_ne n 0 with rfl | h
  · simp
  · rw [Pi.single_eq_of_ne h.symm, mul_zero]

end FurtherNotions.SequenceAlgebra
