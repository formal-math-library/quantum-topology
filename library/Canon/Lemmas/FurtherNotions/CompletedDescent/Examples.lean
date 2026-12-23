/-
Small prefactorization algebras.
-/
import Canon.FieldTheory.Prefactorization
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Small prefactorization algebras

A prefactorization algebra can be cut out of one module with a differential and a product by
submodules that grow with the open set.  Three kinds of examples arise in this way: a commutative
ring as a constant prefactorization algebra, the numbers with a precosheaf of complexes added on
which products vanish, and power series with polynomial coefficients on the natural numbers.  Some
filtrations of them are given too.

## Main definitions

* `FurtherNotions.PrefactorizationAlgebra.ElementData.algebra`: the algebra of a family of submodules.
* `FurtherNotions.PrefactorizationAlgebra.ringData`: a constant commutative ring.
* `FurtherNotions.PrefactorizationAlgebra.squareZeroData`: numbers and a precosheaf of complexes.
* `FurtherNotions.PrefactorizationAlgebra.seriesData`: power series with polynomial coefficients.
* `FurtherNotions.PrefactorizationAlgebra.ringFiltration`: filtrations of a constant ring.
* `FurtherNotions.PrefactorizationAlgebra.plainFiltration`: the filtration with one step.
* `FurtherNotions.PrefactorizationAlgebra.twoStep`: filtrations with two steps.
-/

open CategoryTheory TopologicalSpace

noncomputable section

universe u w

namespace FurtherNotions.PrefactorizationAlgebra

/-- A module with a differential, a product and, for each open and each degree, a submodule, such
that the submodules form a prefactorization algebra with inclusions as extension maps. -/
structure ElementData (R : Type u) [CommRing R] (X : Type w) [TopologicalSpace X] where
  /-- The ambient module. -/
  E : Type u
  [addCommGroup : AddCommGroup E]
  [module : Module R E]
  /-- The elements of an open in a degree. -/
  S : Opens X → ℤ → Submodule R E
  /-- The differential. -/
  δ : E →ₗ[R] E
  /-- The product. -/
  m : E →ₗ[R] E →ₗ[R] E
  /-- The unit. -/
  one : E
  mono : ∀ {U V : Opens X}, U ≤ V → ∀ p, S U p ≤ S V p
  δ_mem : ∀ {U : Opens X} {p q : ℤ}, p + 1 = q → ∀ {x}, x ∈ S U p → δ x ∈ S U q
  δ_δ : ∀ {U : Opens X} {p : ℤ} {x}, x ∈ S U p → δ (δ x) = 0
  m_mem : ∀ {U V W : Opens X}, U ≤ W → V ≤ W → Disjoint U V → ∀ {p q r : ℤ}, p + q = r →
    ∀ {x y}, x ∈ S U p → y ∈ S V q → m x y ∈ S W r
  one_mem : one ∈ S ⊥ 0
  leibniz : ∀ {U V : Opens X}, Disjoint U V → ∀ {p q : ℤ} {x y}, x ∈ S U p → y ∈ S V q →
    δ (m x y) = m (δ x) y + p.negOnePow • m x (δ y)
  comm : ∀ {U V : Opens X}, Disjoint U V → ∀ {p q : ℤ} {x y}, x ∈ S U p → y ∈ S V q →
    m x y = (p * q).negOnePow • m y x
  assoc : ∀ {U V W : Opens X}, Disjoint U V → Disjoint V W → Disjoint U W →
    ∀ {p q r : ℤ} {x y z}, x ∈ S U p → y ∈ S V q → z ∈ S W r → m (m x y) z = m x (m y z)
  one_m : ∀ {U : Opens X} {p : ℤ} {x}, x ∈ S U p → m one x = x

namespace ElementData

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X] (D : ElementData R X)

instance : AddCommGroup D.E := D.addCommGroup

instance : Module R D.E := D.module

/-- The complex of an open. -/
def complex (U : Opens X) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun p => ModuleCat.of R (D.S U p))
    (fun _ => ModuleCat.ofHom (D.δ.restrict fun _ hx => D.δ_mem rfl hx))
    (fun p => by ext x; exact D.δ_δ x.2)

/-- The differential of `complex` is the restriction of that of the ambient module. -/
theorem complex_d (U : Opens X) (p : ℤ) (x : D.S U p) :
    Subtype.val (show D.S U (p + 1) from (D.complex U).d p (p + 1) x) = D.δ x.1 := by
  simp [complex, CochainComplex.of_d]
  rfl

/-- The inclusion of the complex of an open in that of a larger one. -/
def extendHom {U V : Opens X} (h : U ≤ V) : D.complex U ⟶ D.complex V where
  f p := ModuleCat.ofHom (Submodule.inclusion (D.mono h p))
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    ext x
    exact Subtype.ext
      ((D.complex_d V i (Submodule.inclusion (D.mono h i) x)).trans (D.complex_d U i x).symm)

/-- The product of two disjoint opens inside a third. -/
def product {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
    (hr : p + q = r) : D.S U p →ₗ[R] D.S V q →ₗ[R] D.S W r :=
  LinearMap.mk₂ R (fun x y => ⟨D.m x y, D.m_mem hU hV h hr x.2 y.2⟩)
    (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
    (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)

/-- The prefactorization algebra of the data. -/
def algebra : _root_.PrefactorizationAlgebra.{u} R X where
  obj := D.complex
  extend := D.extendHom
  extend_refl U := by ext p x; rfl
  extend_trans h h' := by ext p x; rfl
  mul := D.product
  one := ⟨D.one, D.one_mem⟩
  d_mul := by
    intro U V W hU hV h p q r hr a b
    refine Subtype.ext ((D.complex_d W r _).trans ?_)
    refine (D.leibniz h a.2 b.2).trans ?_
    rw [← D.complex_d U p a, ← D.complex_d V q b]
    rfl
  extend_mul := by intros; rfl
  mul_extend := by intros; rfl
  mul_comm := by
    intro U V W hU hV h p q r hr a b
    exact Subtype.ext (D.comm h a.2 b.2)
  mul_assoc := by
    intro U V W S S' T hU hV hUV hV' hW hVW hS hWT hSW hUT hS' hUS' p q r pq qr t hpq hqr ht a b c
    exact Subtype.ext (D.assoc hUV hVW (hSW.mono_left hU) a.2 b.2 c.2)
  one_mul := by
    intro U W hU p a
    exact Subtype.ext (D.one_m a.2)

end ElementData

variable (X : Type w) [TopologicalSpace X]

/-- The constant prefactorization algebra of a commutative ring, in degree zero. -/
def ringData (A : Type) [CommRing A] [Algebra ℝ A] : ElementData ℝ X where
  E := A
  S _ p := if p = 0 then ⊤ else ⊥
  δ := 0
  m := LinearMap.mul ℝ A
  one := 1
  mono _ _ := le_rfl
  δ_mem _ _ _ := zero_mem _
  δ_δ _ := rfl
  m_mem := by
    intro U V W _ _ _ p q r hr x y hx hy
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · rw [if_pos (by omega)]
        trivial
      · rw [if_neg hq] at hy
        rw [(Submodule.mem_bot ℝ).1 hy, map_zero]
        exact zero_mem _
    · rw [if_neg hp] at hx
      rw [(Submodule.mem_bot ℝ).1 hx, map_zero]
      exact zero_mem _
  one_mem := by simp
  leibniz := by
    intros
    simp
  comm := by
    intro U V _ p q x y hx hy
    by_cases hp : p = 0
    · simp [hp, mul_comm]
    · rw [if_neg hp] at hx
      simp [(Submodule.mem_bot ℝ).1 hx]
  assoc := by
    intros
    exact mul_assoc _ _ _
  one_m _ := one_mul _

/-- A precosheaf of complexes of elements of one vector space, with inclusions as its maps. -/
structure PrecosheafData (N : Type) [AddCommGroup N] [Module ℝ N] where
  /-- The elements of an open in a degree. -/
  S : Opens X → ℤ → Submodule ℝ N
  /-- The differential. -/
  δ : N →ₗ[ℝ] N
  mono : ∀ {U V : Opens X}, U ≤ V → ∀ p, S U p ≤ S V p
  δ_mem : ∀ {U : Opens X} {p : ℤ} {x}, x ∈ S U p → δ x ∈ S U (p + 1)
  δ_δ : ∀ x, δ (δ x) = 0

variable {X} {N : Type} [AddCommGroup N] [Module ℝ N]

/-- The numbers, in degree zero on every open, together with a precosheaf of complexes, on which
products vanish. -/
def squareZeroData (T : PrecosheafData X N) : ElementData ℝ X where
  E := ℝ × N
  S U p := (if p = 0 then ⊤ else ⊥ : Submodule ℝ ℝ).prod (T.S U p)
  δ := (0 : ℝ × N →ₗ[ℝ] ℝ).prod (T.δ.comp (LinearMap.snd ℝ ℝ N))
  m := LinearMap.mk₂ ℝ (fun x y => (x.1 * y.1, x.1 • y.2 + y.1 • x.2))
    (fun x x' y => by ext <;> simp [add_mul, add_smul]; abel)
    (fun c x y => by ext <;> simp [mul_assoc, mul_smul, smul_comm c])
    (fun x y y' => by ext <;> simp [mul_add, add_smul]; abel)
    (fun c x y => by ext <;> simp [mul_left_comm, mul_smul, smul_comm c])
  one := (1, 0)
  mono h p := Submodule.prod_mono le_rfl (T.mono h p)
  δ_mem := by
    rintro U p _ rfl x hx
    exact ⟨zero_mem _, T.δ_mem hx.2⟩
  δ_δ _ := Prod.ext rfl (T.δ_δ _)
  m_mem := by
    rintro U V W hU hV - p q _ rfl ⟨a, x⟩ ⟨b, y⟩ ⟨ha, hx⟩ ⟨hb, hy⟩
    dsimp only at ha hx hb hy
    by_cases hp : p = 0
    · subst hp
      rw [zero_add]
      refine ⟨?_, add_mem ((T.S W q).smul_mem a (T.mono hV q hy)) ?_⟩
      · split_ifs with hq
        · trivial
        · rw [if_neg hq] at hb
          simp [(Submodule.mem_bot ℝ).1 hb]
      · split_ifs at hb with hq
        · subst hq
          exact (T.S W 0).smul_mem b (T.mono hU 0 hx)
        · simp [(Submodule.mem_bot ℝ).1 hb]
    · rw [if_neg hp] at ha
      obtain rfl := (Submodule.mem_bot ℝ).1 ha
      refine ⟨by simp, ?_⟩
      split_ifs at hb with hq
      · subst hq
        simpa using (T.S W p).smul_mem b (T.mono hU p hx)
      · simp [(Submodule.mem_bot ℝ).1 hb]
  one_mem := ⟨by simp, zero_mem _⟩
  leibniz := by
    rintro U V - p q ⟨a, x⟩ ⟨b, y⟩ ⟨ha, -⟩ -
    dsimp only at ha
    split_ifs at ha with hp
    · subst hp
      ext <;> simp [add_comm]
    · simp [(Submodule.mem_bot ℝ).1 ha]
  comm := by
    rintro U V - p q ⟨a, x⟩ ⟨b, y⟩ ⟨ha, -⟩ ⟨hb, -⟩
    dsimp only at ha hb
    by_cases hp : p = 0
    · subst hp
      ext <;> simp [mul_comm, add_comm]
    · rw [if_neg hp] at ha
      obtain rfl := (Submodule.mem_bot ℝ).1 ha
      by_cases hq : q = 0
      · subst hq
        ext <;> simp
      · rw [if_neg hq] at hb
        simp [(Submodule.mem_bot ℝ).1 hb]
  assoc := by
    rintro U V W - - - p q r ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ - - -
    ext
    · simp [mul_assoc]
    · simp [smul_smul, mul_comm]
      abel
  one_m _ := by
    ext <;> simp

variable (X) in
/-- The constant complex `ℝ → ℝ` in degrees zero and one with the identity as its differential. -/
def twoTerm : PrecosheafData X (ℝ × ℝ) where
  S _ p := (if p = 0 then ⊤ else ⊥ : Submodule ℝ ℝ).prod (if p = 1 then ⊤ else ⊥)
  δ := (0 : ℝ × ℝ →ₗ[ℝ] ℝ).prod (LinearMap.fst ℝ ℝ ℝ)
  mono _ _ := le_rfl
  δ_mem {_ p x} hx := by
    refine ⟨zero_mem _, ?_⟩
    by_cases hp : p = 0
    · simp [hp]
    · have h := hx.1
      rw [if_neg hp] at h
      simp [(Submodule.mem_bot ℝ).1 h]
  δ_δ _ := rfl

/-- The numbers in degree zero on the open sets of an upward closed family. -/
def numbersOn (c : Opens X → Prop) (hc : ∀ {U V : Opens X}, U ≤ V → c U → c V) :
    PrecosheafData X ℝ where
  S U p := ⨆ _ : c U ∧ p = 0, ⊤
  δ := 0
  mono h _ := iSup_mono' fun hU => ⟨⟨hc h hU.1, hU.2⟩, le_rfl⟩
  δ_mem _ := zero_mem _
  δ_δ _ := rfl

variable (X) in
/-- The numbers in degree zero on every open. -/
abbrev constantNumbers : PrecosheafData X ℝ :=
  numbersOn (fun _ => True) fun _ h => h

variable (X) in
/-- The numbers in degree zero on the whole space alone. -/
abbrev wholeNumbers : PrecosheafData X ℝ :=
  numbersOn (fun U => U = ⊤) fun h hU => top_le_iff.1 (hU ▸ h)

/-- If the differential of the elements is zero, so is that of their prefactorization algebra. -/
theorem d_eq_zero {D : ElementData ℝ X} (h : D.δ = 0) {U : Opens X}
    (p q : ℤ) (a : (D.algebra.obj U).X p) : (D.algebra.obj U).d p q a = 0 := by
  by_cases hpq : p + 1 = q
  · subst hpq
    refine Subtype.ext ((D.complex_d U p a).trans ?_)
    rw [h]
    rfl
  · rw [(D.algebra.obj U).shape p q hpq]
    rfl

section Ring

variable {A : Type} [CommRing A] [Algebra ℝ A] {N : ℕ → Set A}

variable (X) in
/-- The filtration of the constant algebra of a ring by subsets of the ring. -/
def ringFiltration (N : ℕ → Set A) (k : ℕ) (U : Opens X) (p : ℤ) :
    Set (((ringData X A).algebra.obj U).X p) :=
  {a | (show (ringData X A).S U p from a).1 ∈ N k}

/-- An element of the ring, over an open set. -/
def ringElement (U : Opens X) (a : A) : ((ringData X A).algebra.obj U).X 0 :=
  show (ringData X A).S U 0 from ⟨a, by
    change a ∈ if (0 : ℤ) = 0 then (⊤ : Submodule ℝ A) else ⊥
    simp⟩

/-- In other degrees the constant algebra of a ring is zero. -/
theorem eq_zero_of_ne {U : Opens X} {p : ℤ} (hp : p ≠ 0)
    (a : ((ringData X A).algebra.obj U).X p) : a = 0 := by
  refine Subtype.ext ?_
  have h : (show (ringData X A).S U p from a).1 ∈ (ringData X A).S U p :=
    (show (ringData X A).S U p from a).2
  simp only [ringData, if_neg hp] at h
  exact (Submodule.mem_bot ℝ).1 h

/-- An ideal gives a submodule on every open and in every degree. -/
theorem exists_submodule_ringFiltration {k : ℕ} (h : ∃ I : Ideal A, (I : Set A) = N k)
    (U : Opens X) (p : ℤ) : ∃ M : Submodule ℝ (((ringData X A).algebra.obj U).X p),
      (M : Set _) = ringFiltration X N k U p := by
  obtain ⟨I, hI⟩ := h
  exact ⟨(I.restrictScalars ℝ).comap ((ringData X A).S U p).subtype,
    Set.ext fun a => Set.ext_iff.1 hI _⟩

/-- The differential is zero, so it respects a filtration by sets that contain zero. -/
theorem d_mem_ringFiltration {k : ℕ} (h : 0 ∈ N k) (U : Opens X) (p : ℤ)
    (a : ((ringData X A).algebra.obj U).X p) :
    ((ringData X A).algebra.obj U).d p (p + 1) a ∈ ringFiltration X N k U (p + 1) := by
  rw [d_eq_zero rfl]
  exact h

/-- Limits in the ring are limits on every open. -/
theorem exists_limit_ringFiltration (h0 : ∀ k, 0 ∈ N k)
    (h : ∀ a : ℕ → A, (∀ k, a (k + 1) - a k ∈ N k) → ∃ b, ∀ k, b - a k ∈ N k) (U : Opens X) (p : ℤ)
    (a : ℕ → ((ringData X A).algebra.obj U).X p)
    (ha : ∀ k, a (k + 1) - a k ∈ ringFiltration X N k U p) :
    ∃ b, ∀ k, b - a k ∈ ringFiltration X N k U p := by
  obtain rfl | hp := eq_or_ne p 0
  · obtain ⟨b, hb⟩ := h (fun k => (show (ringData X A).S U 0 from a k).1) ha
    exact ⟨ringElement U b, hb⟩
  · refine ⟨0, fun k => ?_⟩
    rw [eq_zero_of_ne hp (a k), sub_zero]
    exact h0 k

end Ring

section TwoStep

variable {R : Type*} [CommRing R] {F : PrefactorizationAlgebra R X}

variable (F) in
/-- The filtration that ends after one step. -/
def plainFiltration (k : ℕ) (U : Opens X) (p : ℤ) : Set ((F.obj U).X p) :=
  {a | k = 0 ∨ a = 0}

variable (K : ∀ (U : Opens X) (p : ℤ), Submodule R ((F.obj U).X p)) {k : ℕ} {U : Opens X} {p : ℤ}

/-- The filtration with the submodules `K U p` as its first step and zero as the second. -/
def twoStep (k : ℕ) (U : Opens X) (p : ℤ) : Set ((F.obj U).X p) :=
  {a | k = 0 ∨ a = 0 ∨ k = 1 ∧ a ∈ K U p}

variable {K}

/-- This filtration decreases. -/
theorem succ_subset_twoStep : twoStep K (k + 1) U p ⊆ twoStep K k U p := fun a ha => by
  obtain h | h | h := ha
  · exact (Nat.succ_ne_zero k h).elim
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Nat.succ_injective h.1)

/-- It consists of submodules. -/
theorem exists_submodule_twoStep :
    ∃ N : Submodule R ((F.obj U).X p), (N : Set _) = twoStep K k U p := by
  match k with
  | 0 => exact ⟨⊤, (Set.eq_univ_of_forall fun _ => Or.inl rfl).symm⟩
  | 1 => exact ⟨K U p, Set.ext fun a => ⟨fun h => Or.inr (Or.inr ⟨rfl, h⟩), fun h =>
      (h.resolve_left one_ne_zero).elim (fun h => h ▸ zero_mem _) fun h => h.2⟩⟩
  | k + 2 => exact ⟨⊥, Set.ext fun a => ⟨fun h => Or.inr (Or.inl h), fun h =>
      (h.resolve_left (by simp)).resolve_right (by simp)⟩⟩

/-- Its second step is zero. -/
theorem eq_zero_of_mem_twoStep {a : (F.obj U).X p} (h : a ∈ twoStep K (k + 2) U p) : a = 0 :=
  (h.resolve_left (by simp)).resolve_right (by simp)

/-- A compatible sequence is constant from its second member on, which is its limit. -/
theorem sub_mem_twoStep {a : ℕ → (F.obj U).X p} (h : ∀ k, a (k + 1) - a k ∈ twoStep K k U p)
    (k : ℕ) : a 2 - a k ∈ twoStep K k U p := by
  have h2 (k : ℕ) : a (k + 2) = a 2 := by
    induction k with
    | zero => rfl
    | succ k ih => exact (sub_eq_zero.1 (eq_zero_of_mem_twoStep (h (k + 2)))).trans ih
  match k with
  | 0 => exact Or.inl rfl
  | 1 => exact h 1
  | k + 2 => exact Or.inr (Or.inl (sub_eq_zero.2 (h2 k).symm))

/-- Limits exist. -/
theorem exists_limit_twoStep (a : ℕ → (F.obj U).X p)
    (h : ∀ k, a (k + 1) - a k ∈ twoStep K k U p) : ∃ b, ∀ k, b - a k ∈ twoStep K k U p :=
  ⟨a 2, sub_mem_twoStep h⟩

variable (F) in
/-- With the zero submodules as first step this is the filtration with one step. -/
theorem twoStep_bot : (twoStep fun _ _ => ⊥) = plainFiltration F := by
  funext k U p
  ext a
  exact ⟨fun h => h.imp_right fun h => h.elim id fun h => h.2, fun h => h.imp_right Or.inl⟩

/-- The products respect it when those of two elements of the submodules vanish and those with one
of them lie in them. -/
theorem mul_mem_twoStep
    (hleft : ∀ {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
      (hr : p + q = r), ∀ a ∈ K U p, ∀ b, F.mul hU hV h hr a b ∈ K W r ∧
        (b ∈ K V q → F.mul hU hV h hr a b = 0))
    (hright : ∀ {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
      (hr : p + q = r) (a), ∀ b ∈ K V q, F.mul hU hV h hr a b ∈ K W r)
    {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ} (hr : p + q = r)
    (j k : ℕ) : ∀ a ∈ twoStep K j U p, ∀ b ∈ twoStep K k V q,
      F.mul hU hV h hr a b ∈ twoStep K (j + k) W r := by
  rintro a (rfl | rfl | ⟨rfl, ha⟩) b (rfl | rfl | ⟨rfl, hb⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (map_zero _))
  · exact Or.inr (Or.inr ⟨rfl, hright hU hV h hr a b hb⟩)
  · exact Or.inr (Or.inl (by rw [map_zero, LinearMap.zero_apply]))
  · exact Or.inr (Or.inl (map_zero _))
  · exact Or.inr (Or.inl (by rw [map_zero, LinearMap.zero_apply]))
  · exact Or.inr (Or.inr ⟨rfl, (hleft hU hV h hr a ha b).1⟩)
  · exact Or.inr (Or.inl (map_zero _))
  · exact Or.inr (Or.inl ((hleft hU hV h hr a ha b).2 hb))

end TwoStep

section SquareZero

variable {N : Type} [AddCommGroup N] [Module ℝ N] {T : PrecosheafData X N}

variable (T) in
/-- The elements of the precosheaf, in the degrees and on the open sets of a family. -/
def squareZeroPart (c : Opens X → ℤ → Prop) (U : Opens X) (p : ℤ) :
    Submodule ℝ (((squareZeroData T).algebra.obj U).X p) :=
  ⨆ _ : c U p, LinearMap.ker ((LinearMap.fst ℝ ℝ N).comp ((squareZeroData T).S U p).subtype)

variable {c : Opens X → ℤ → Prop}

/-- These are the elements whose number is zero. -/
theorem mem_squareZeroPart_iff {U : Opens X} {p : ℤ}
    {a : ((squareZeroData T).algebra.obj U).X p} :
    a ∈ squareZeroPart T c U p ↔
      a = 0 ∨ c U p ∧ (show (squareZeroData T).S U p from a).1.1 = 0 := by
  by_cases h : c U p
  · rw [squareZeroPart, iSup_pos h]
    exact ⟨fun ha => Or.inr ⟨h, ha⟩, fun ha => ha.elim (fun ha => ha ▸ zero_mem _) fun ha => ha.2⟩
  · rw [squareZeroPart, iSup_neg h]
    exact ⟨Or.inl, fun ha => ha.resolve_right fun h' => h h'.1⟩

/-- The products respect the filtration with these elements as its first step. -/
theorem mul_mem_twoStep_squareZeroPart (hc : ∀ {U V : Opens X}, U ≤ V → ∀ p, c U p → c V p)
    {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ} (hr : p + q = r)
    (j k : ℕ) : ∀ a ∈ twoStep (squareZeroPart T c) j U p,
      ∀ b ∈ twoStep (squareZeroPart T c) k V q,
        (squareZeroData T).algebra.mul hU hV h hr a b ∈
          twoStep (squareZeroPart T c) (j + k) W r := by
  have hzero {U : Opens X} {q : ℤ} (hq : q ≠ 0) (b : (squareZeroData T).S U q) :
      b.1.1 = 0 := by
    have hb := b.2.1
    rw [if_neg hq] at hb
    exact (Submodule.mem_bot ℝ).1 hb
  refine mul_mem_twoStep (fun {U V W} hU hV h {p q r} hr a ha b => ?_)
    (fun {U V W} hU hV h {p q r} hr a b hb => ?_) hU hV h hr j k
  · obtain rfl | ⟨hca, ha⟩ := mem_squareZeroPart_iff.1 ha
    · rw [map_zero, LinearMap.zero_apply]
      exact ⟨zero_mem _, fun _ => rfl⟩
    have hm {b : (squareZeroData T).S V q} (hb : b.1.1 = 0) :
        (squareZeroData T).algebra.mul hU hV h hr a b = 0 :=
      Subtype.ext (Prod.ext (mul_eq_zero_of_left ha _) (by
        change a.1.1 • b.1.2 + b.1.1 • a.1.2 = 0
        rw [ha, hb, zero_smul, zero_smul, add_zero]))
    refine ⟨mem_squareZeroPart_iff.2 ?_, fun hb => ?_⟩
    · obtain rfl | hq := eq_or_ne q 0
      · obtain rfl : p = r := by omega
        exact Or.inr ⟨hc hU p hca, mul_eq_zero_of_left ha _⟩
      · exact Or.inl (hm (hzero hq b))
    · exact hm ((mem_squareZeroPart_iff.1 hb).elim (fun hb => hb ▸ rfl) fun hb => hb.2)
  · obtain rfl | ⟨hcb, hb⟩ := mem_squareZeroPart_iff.1 hb
    · rw [map_zero]
      exact zero_mem _
    refine mem_squareZeroPart_iff.2 ?_
    obtain rfl | hp := eq_or_ne p 0
    · obtain rfl : q = r := by omega
      exact Or.inr ⟨hc hV q hcb, mul_eq_zero_of_right _ hb⟩
    · refine Or.inl (Subtype.ext (Prod.ext (mul_eq_zero_of_right _ hb) ?_))
      change a.1.1 • b.1.2 + b.1.1 • a.1.2 = 0
      rw [hzero hp a, hb, zero_smul, zero_smul, add_zero]

end SquareZero

/-- Power series with polynomial coefficients: for each open set of natural numbers those whose
coefficients are polynomials in the variables with numbers in it. -/
def seriesData : ElementData ℝ ℕ where
  E := PowerSeries (MvPolynomial ℕ ℝ)
  S U p :=
    { carrier := {f | (p ≠ 0 → f = 0) ∧
        ∀ n, PowerSeries.coeff n f ∈ MvPolynomial.supported ℝ (U : Set ℕ)}
      add_mem' := fun hf hg => ⟨fun hp => by rw [hf.1 hp, hg.1 hp, add_zero], fun n => by
        rw [map_add]
        exact add_mem (hf.2 n) (hg.2 n)⟩
      zero_mem' := ⟨fun _ => rfl, fun n => by
        rw [map_zero]
        exact zero_mem _⟩
      smul_mem' := fun c f hf => ⟨fun hp => by rw [hf.1 hp, smul_zero], fun n => by
        rw [PowerSeries.coeff_smul]
        exact Subalgebra.smul_mem _ (hf.2 n) c⟩ }
  δ := 0
  m := LinearMap.mul ℝ _
  one := 1
  mono h p f hf := ⟨hf.1, fun n => MvPolynomial.supported_mono h (hf.2 n)⟩
  δ_mem _ _ _ := zero_mem _
  δ_δ _ := rfl
  m_mem := by
    intro U V W hU hV _ p q r hr f g hf hg
    refine ⟨fun hp => ?_, fun n => ?_⟩
    · by_cases hp : p = 0
      · rw [hg.1 (by omega), map_zero]
      · rw [hf.1 hp, map_zero]
        rfl
    · rw [LinearMap.mul_apply', PowerSeries.coeff_mul]
      exact sum_mem fun i _ => mul_mem (MvPolynomial.supported_mono hU (hf.2 _))
        (MvPolynomial.supported_mono hV (hg.2 _))
  one_mem := ⟨fun h => (h rfl).elim, fun n => by
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _⟩
  leibniz := by
    intros
    simp
  comm := by
    intro U V _ p q f g hf hg
    by_cases hp : p = 0
    · simp [hp, mul_comm]
    · simp [hf.1 hp]
  assoc := by
    intros
    exact mul_assoc _ _ _
  one_m _ := one_mul _

/-- The filtration of the power series by their order. -/
def seriesOrder (k : ℕ) (U : Opens ℕ) (p : ℤ) : Set ((seriesData.algebra.obj U).X p) :=
  {f | ∀ n < k, PowerSeries.coeff n (show seriesData.S U p from f).1 = 0}

end FurtherNotions.PrefactorizationAlgebra
