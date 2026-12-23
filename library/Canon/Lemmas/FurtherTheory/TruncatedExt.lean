import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Self-extensions of the residue field of a truncated polynomial algebra

For a character `ε` of an algebra over a field a free resolution of the residue field whose maps
vanish after `ε` gives the dimensions of the self-extensions of the residue field.  Such a
resolution passes from `R` to `R[x]/(x^N)`, `N ≥ 2`, so the truncated polynomial algebra in `m`
variables has `(m + n - 1).choose n` dimensions in degree `n`.
-/

noncomputable section

universe t w v u

open CategoryTheory Abelian Limits

namespace FurtherTheory.TruncatedExt

section Shift

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (k : Type t) [CommRing k] [Linear k C]

/-- Dimension shift along a short exact sequence with projective middle term, all of whose maps
to `Y` vanish on the subobject. -/
theorem bijective_precomp_extClass {S : ShortComplex C} (hS : S.ShortExact) [Projective S.X₂]
    (Y : C) (hv : ∀ f : S.X₂ ⟶ Y, S.f ≫ f = 0) (n : ℕ) :
    Function.Bijective (hS.extClass.precompOfLinear k Y (add_comm 1 n) :
      Ext S.X₁ Y n →ₗ[k] Ext S.X₃ Y (n + 1)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun f => ?_⟩
  · obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS Y a (add_comm 1 n) ha
    rw [← hy]
    rcases n with _ | n
    · obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      simp [Ext.mk₀_comp_mk₀, hv]
    · rw [show y = 0 from y.eq_zero_of_projective]
      exact Ext.comp_zero _ _ _ _ _
  · exact Ext.contravariant_sequence_exact₃ hS Y f
      (((Ext.mk₀ S.g).comp f (zero_add (n + 1))).eq_zero_of_projective) (add_comm 1 n)

/-- Iterated dimension shift along the syzygies. -/
theorem finrank_ext_eq_hom {Z P : ℕ → C} [∀ n, Projective (P n)]
    (i : ∀ n, Z (n + 1) ⟶ P n) (p : ∀ n, P n ⟶ Z n) (hw : ∀ n, i n ≫ p n = 0)
    (hS : ∀ n, (ShortComplex.mk (i n) (p n) (hw n)).ShortExact)
    (Y : C) (hv : ∀ n (f : P n ⟶ Y), i n ≫ f = 0) :
    ∀ n m, Module.finrank k (Ext (Z m) Y n) = Module.finrank k (P (m + n) ⟶ Y) := by
  intro n
  induction n with
  | zero =>
    intro m
    have : Projective (ShortComplex.mk (i m) (p m) (hw m)).X₂ := inferInstanceAs (Projective (P m))
    have := (hS m).epi_g
    refine (Ext.linearEquiv₀.trans (LinearEquiv.ofBijective (Linear.leftComp k Y (p m))
      ⟨fun a b h => (cancel_epi (p m)).1 h, fun f => ?_⟩)).finrank_eq
    exact ⟨(hS m).exact.desc f (hv m f), (hS m).exact.g_desc f (hv m f)⟩
  | succ n ih =>
    intro m
    have : Projective (ShortComplex.mk (i m) (p m) (hw m)).X₂ := inferInstanceAs (Projective (P m))
    rw [← (LinearEquiv.ofBijective _
      (bijective_precomp_extClass k (hS m) Y (hv m) n)).finrank_eq, ih,
      show m + 1 + n = m + (n + 1) by omega]

end Shift

variable (k : Type u) [Field k]

/-- A free resolution of the residue field of a character, with maps that vanish after the
character; `ι n` indexes the free generators of degree `n`. -/
structure MinimalResolution (R : Type u) [CommRing R] [Algebra k R] (ε : R →ₐ[k] k) where
  /-- The index types of the free generators. -/
  ι : ℕ → Type
  /-- There are finitely many generators in each degree. -/
  fintype : ∀ n, Fintype (ι n)
  /-- There is one generator in degree zero. -/
  unique : Unique (ι 0)
  /-- The maps. -/
  D : ∀ n, (ι (n + 1) → R) →ₗ[R] (ι n → R)
  /-- The maps vanish after the character. -/
  minimal : ∀ n x i, ε (D n x i) = 0
  /-- Two maps in a row compose to zero. -/
  comp : ∀ n x, D n (D (n + 1) x) = 0
  /-- Exactness at the start. -/
  exact_zero : ∀ x : ι 0 → R, (∀ i, ε (x i) = 0) → ∃ y, D 0 y = x
  /-- Exactness in higher degrees. -/
  exact_succ : ∀ n x, D n x = 0 → ∃ y, D (n + 1) y = x

variable {k} {R : Type u} [CommRing R] [Algebra k R] {ε : R →ₐ[k] k}

attribute [local instance] MinimalResolution.fintype MinimalResolution.unique

/-- The residue field of a character. -/
def residue (ε : R →ₐ[k] k) : ModuleCat.{u} R :=
  letI : Module R k := Module.compHom k ε.toRingHom
  ModuleCat.of R k

/-- An element of the residue field as a scalar. -/
def toField {ε : R →ₐ[k] k} (x : residue ε) : k := x

/-- An element of the residue field is given by its scalar. -/
theorem toField_injective : Function.Injective (toField (ε := ε)) := fun _ _ h => h

/-- The algebra acts on the residue field through the character. -/
theorem toField_smul (r : R) (x : residue ε) : toField (r • x) = ε r * toField x := rfl

/-- The scalar of a sum is the sum of the scalars. -/
theorem toField_sum {ι : Type*} (s : Finset ι) (f : ι → residue ε) :
    toField (∑ i ∈ s, f i) = ∑ i ∈ s, toField (f i) := rfl

namespace MinimalResolution

variable (M : MinimalResolution k R ε)

/-- The free module of degree `n`. -/
abbrev P (n : ℕ) : ModuleCat.{u} R := ModuleCat.of R (M.ι n → R)

/-- The syzygies. -/
def Z : ℕ → ModuleCat.{u} R
  | 0 => residue ε
  | n + 1 => ModuleCat.of R (LinearMap.range (M.D n))

/-- The inclusion of a syzygy. -/
def i (n : ℕ) : M.Z (n + 1) ⟶ M.P n :=
  ModuleCat.ofHom (LinearMap.range (M.D n)).subtype

/-- The map of the free module of degree zero onto the residue field. -/
def augment : (M.ι 0 → R) →ₗ[R] residue ε where
  toFun x := (ε (x default) : k)
  map_add' _ _ := map_add ε _ _
  map_smul' r _ := map_mul ε r _

/-- The cover of a syzygy by a free module. -/
def p : ∀ n, M.P n ⟶ M.Z n
  | 0 => ConcreteCategory.ofHom (C := ModuleCat.{u} R) M.augment
  | n + 1 => ModuleCat.ofHom (M.D n).rangeRestrict

/-- A syzygy maps to zero in the one before. -/
theorem i_p : ∀ n, M.i n ≫ M.p n = 0
  | 0 => by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    obtain ⟨y, hy⟩ := LinearMap.mem_range.1 v.2
    apply toField_injective
    show ε ((show M.ι 0 → R from v.1) default) = 0
    rw [← hy]
    exact M.minimal 0 y _
  | n + 1 => by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    obtain ⟨y, hy⟩ := LinearMap.mem_range.1 v.2
    refine Subtype.ext ?_
    show M.D n v.1 = 0
    rw [← hy]
    exact M.comp n y

/-- The syzygies give short exact sequences. -/
theorem shortExact : ∀ n, (ShortComplex.mk (M.i n) (M.p n) (M.i_p n)).ShortExact
  | 0 => by
    refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).2 ?_)
      ((ModuleCat.epi_iff_surjective _).2 ?_)
    · refine (ShortComplex.moduleCat_exact_iff _).2 fun x hx => ?_
      change M.ι 0 → R at x
      replace hx : ε (x default) = 0 := hx
      obtain ⟨y, hy⟩ := M.exact_zero x fun i => by rwa [Unique.eq_default i]
      exact ⟨⟨x, y, hy⟩, rfl⟩
    · exact Subtype.val_injective
    · intro (c : k)
      exact ⟨fun _ => algebraMap k R c, toField_injective (ε.commutes c)⟩
  | n + 1 => by
    refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).2 ?_)
      ((ModuleCat.epi_iff_surjective _).2 ?_)
    · refine (ShortComplex.moduleCat_exact_iff _).2
        fun (x : M.ι (n + 1) → R) (hx : (M.D n).rangeRestrict x = 0) => ?_
      obtain ⟨y, hy⟩ := M.exact_succ n x (congrArg Subtype.val hx)
      exact ⟨⟨x, y, hy⟩, rfl⟩
    · exact Subtype.val_injective
    · exact LinearMap.surjective_rangeRestrict _

/-- Maps from the free module to the residue field are families of scalars. -/
def homEquiv (n : ℕ) : (M.P n ⟶ residue ε) ≃ₗ[k] (M.ι n → k) := by
  classical
  exact
  { toFun := fun f i => toField (f.hom (Pi.single i 1))
    map_add' := fun f g => rfl
    map_smul' := fun r f => funext fun i => by
      show toField (algebraMap k R r • f.hom (Pi.single i 1)) = r • toField (f.hom (Pi.single i 1))
      rw [toField_smul, ε.commutes]
      rfl
    invFun := fun c => ConcreteCategory.ofHom (C := ModuleCat.{u} R)
      ({ toFun := fun x => (show residue ε from (∑ i, ε (x i) * c i : k))
         map_add' := fun x y => toField_injective <| by
           show ∑ i, ε ((x + y) i) * c i = ∑ i, ε (x i) * c i + ∑ i, ε (y i) * c i
           simp [add_mul, Finset.sum_add_distrib]
         map_smul' := fun r x => toField_injective <| by
           show ∑ i, ε ((r • x) i) * c i = ε r * ∑ i, ε (x i) * c i
           simp [Finset.mul_sum, mul_assoc] } : (M.ι n → R) →ₗ[R] residue ε)
    left_inv := fun f => ModuleCat.hom_ext (LinearMap.ext fun (x : M.ι n → R) =>
      toField_injective <| by
      show ∑ i, ε (x i) * toField (f.hom (Pi.single i 1)) = toField (f.hom x)
      conv_rhs => rw [pi_eq_sum_univ' x, map_sum, toField_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← toField_smul]
      exact congrArg _ (f.hom.map_smul (x i) (Pi.single i 1 : M.ι n → R)).symm)
    right_inv := fun c => funext fun j => by
      show ∑ i, ε ((Pi.single j 1 : M.ι n → R) i) * c i = c j
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb])
        (fun h => absurd (Finset.mem_univ j) h),
        Pi.single_eq_same, map_one, one_mul] }

/-- The dimension of `Ext^n(k, k)` is the number of generators of degree `n`. -/
theorem finrank_ext (n : ℕ) :
    Module.finrank k (Ext (residue ε) (residue ε) n) = Fintype.card (M.ι n) := by
  have : ∀ n, Projective (M.P n) := fun n =>
    (IsProjective.iff_projective (R := R) (M.ι n → R)).1 inferInstance
  have hv : ∀ n (f : M.P n ⟶ residue ε), M.i n ≫ f = 0 := fun m f => by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    obtain ⟨y, hy⟩ := LinearMap.mem_range.1 v.2
    show f.hom v.1 = 0
    apply toField_injective
    classical
    rw [← hy, pi_eq_sum_univ' (M.D m y), map_sum, toField_sum]
    refine (Finset.sum_eq_zero fun j _ => ?_).trans rfl
    refine (congrArg toField (f.hom.map_smul _ _)).trans ?_
    rw [toField_smul, M.minimal, zero_mul]
  refine (finrank_ext_eq_hom (C := ModuleCat.{u} R) k M.i M.p M.i_p M.shortExact (residue ε) hv
    n 0).trans ?_
  rw [zero_add, (M.homEquiv n).finrank_eq, Module.finrank_fintype_fun_eq_card]

end MinimalResolution

/-! ## One more variable -/

/-- The data by which `A` is `R[x]/(x^N)`: `y` alternates between `x` and `x^(N-1)`. -/
structure TruncatedStep (k : Type u) [Field k] (R A : Type u) [CommRing R] [CommRing A]
    [Algebra k R] [Algebra k A] where
  /-- The map that sets `x` to zero. -/
  π : A →ₐ[k] R
  /-- The inclusion of constants. -/
  σ : R →ₐ[k] A
  /-- The multipliers. -/
  y : ℕ → A
  /-- Constants are left alone. -/
  π_σ : ∀ r, π (σ r) = r
  /-- The kernel of setting `x` to zero. -/
  ker_π : ∀ a, π a = 0 → ∃ b, y 1 * b = a
  /-- The multipliers vanish at `x = 0`. -/
  π_y : ∀ c, π (y (c + 1)) = 0
  /-- Consecutive multipliers annihilate each other. -/
  y_y : ∀ c, y (c + 1) * y (c + 2) = 0
  /-- The annihilator of a multiplier is generated by the next. -/
  ann_y : ∀ c a, y (c + 1) * a = 0 → ∃ b, y (c + 2) * b = a

namespace TruncatedStep

variable {A : Type u} [CommRing A] [Algebra k A] (T : TruncatedStep k R A)
  (M : MinimalResolution k R ε)

section Parts

omit [Algebra k A]

/-- The index type of the new resolution. -/
abbrev idx (n : ℕ) : Type := Σ b : Fin (n + 1), M.ι b

/-- The component in position `b` of an element of the new free module. -/
def part (n : ℕ) (x : idx M n → A) (b : ℕ) : M.ι b → A :=
  if h : b < n + 1 then fun i => x ⟨⟨b, h⟩, i⟩ else 0

/-- An element is given by its components. -/
theorem ext_part {n : ℕ} {x z : idx M n → A} (h : ∀ b ≤ n, part M n x b = part M n z b) :
    x = z := by
  funext ⟨⟨b, hb⟩, i⟩
  simpa [part, hb] using congrFun (h b (by omega)) i

/-- An element with one component. -/
def put (n b : ℕ) (t : M.ι b → A) : idx M n → A :=
  fun p => (Pi.single b t : ∀ c, M.ι c → A) p.1 p.2

/-- The component of an element with one component. -/
theorem part_put_self {n b : ℕ} (hb : b ≤ n) (t : M.ι b → A) : part M n (put M n b t) b = t := by
  funext i
  simp [part, put, Nat.lt_succ_of_le hb]

/-- The other components of an element with one component vanish. -/
theorem part_put_ne {n b c : ℕ} (hc : c ≠ b) (t : M.ι b → A) : part M n (put M n b t) c = 0 := by
  funext i
  by_cases h : c < n + 1 <;> simp [part, put, h, hc]

/-- Taking a component is additive. -/
theorem part_add {n : ℕ} (x z : idx M n → A) (b : ℕ) :
    part M n (x + z) b = part M n x b + part M n z b := by
  funext i
  by_cases h : b < n + 1 <;> simp [part, h]

/-- Taking a component commutes with differences. -/
theorem part_sub {n : ℕ} (x z : idx M n → A) (b : ℕ) :
    part M n (x - z) b = part M n x b - part M n z b := by
  funext i
  by_cases h : b < n + 1 <;> simp [part, h]

/-- Taking a component is linear. -/
theorem part_smul {n : ℕ} (a : A) (x : idx M n → A) (b : ℕ) :
    part M n (a • x) b = a • part M n x b := by
  funext i
  by_cases h : b < n + 1 <;> simp [part, h]

/-- There are no components above the degree. -/
theorem part_of_lt {n b : ℕ} (h : n < b) (x : idx M n → A) : part M n x b = 0 :=
  dif_neg (by omega)

end Parts

/-- The old map with constant coefficients. -/
def lift (b : ℕ) : (M.ι (b + 1) → A) →ₗ[A] (M.ι b → A) := by
  classical
  exact Matrix.mulVecLin ((LinearMap.toMatrix' (M.D b)).map T.σ)

/-- At `x = 0` the lifted map is the old one. -/
theorem π_lift (b : ℕ) (v : M.ι (b + 1) → A) :
    T.π ∘ T.lift M b v = M.D b (T.π ∘ v) := by
  classical
  funext i
  rw [← LinearMap.toMatrix'_mulVec (M.D b)]
  simp [lift, Matrix.mulVec, dotProduct, T.π_σ]

/-- On constants the lifted map is the old one. -/
theorem lift_σ (b : ℕ) (s : M.ι (b + 1) → R) :
    T.lift M b (T.σ ∘ s) = T.σ ∘ M.D b s := by
  classical
  funext i
  rw [Function.comp_apply, ← LinearMap.toMatrix'_mulVec (M.D b)]
  simp [lift, Matrix.mulVec, dotProduct, map_sum]

/-- Two lifted maps in a row compose to zero. -/
theorem lift_lift (b : ℕ) (v : M.ι (b + 2) → A) : T.lift M b (T.lift M (b + 1) v) = 0 := by
  classical
  show Matrix.mulVec _ (Matrix.mulVec _ v) = 0
  have h : LinearMap.toMatrix' (M.D b) * LinearMap.toMatrix' (M.D (b + 1)) = 0 := by
    rw [← LinearMap.toMatrix'_comp, show (M.D b).comp (M.D (b + 1)) = 0 from
      LinearMap.ext fun x => M.comp b x, map_zero]
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, h, Matrix.map_zero _ (map_zero T.σ),
    Matrix.zero_mulVec]

/-- The new map: the old map of alternating sign plus the multiplier. -/
def D (n : ℕ) : (idx M (n + 1) → A) →ₗ[A] (idx M n → A) where
  toFun x := fun p => ((-1) ^ (n - (p.1 : ℕ)) * T.lift M p.1 (part M (n + 1) x (p.1 + 1)) p.2) +
    T.y (n + 1 - p.1) * part M (n + 1) x p.1 p.2
  map_add' x z := by
    funext p
    simp only [part_add, map_add, Pi.add_apply]
    ring
  map_smul' a x := by
    funext p
    simp only [part_smul, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The components of the new map. -/
theorem part_D {n b : ℕ} (hb : b ≤ n) (x : idx M (n + 1) → A) :
    part M n (T.D M n x) b = (-1 : A) ^ (n - b) • T.lift M b (part M (n + 1) x (b + 1)) +
      T.y (n + 1 - b) • part M (n + 1) x b := by
  funext i
  simp only [D, LinearMap.coe_mk, AddHom.coe_mk, part, dif_pos (Nat.lt_succ_of_le hb), Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]

/-- Two new maps in a row compose to zero. -/
theorem D_comp (n : ℕ) (x : idx M (n + 2) → A) : T.D M n (T.D M (n + 1) x) = 0 := by
  refine ext_part M fun b hb => ?_
  rw [part_D T M hb, part_D T M (by omega : b ≤ n + 1), part_D T M (by omega : b + 1 ≤ n + 1)]
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [show b + c + 1 - (b + 1) = c by omega, show b + c + 1 + 1 - (b + 1) = c + 1 by omega,
    show b + c - b = c by omega, show b + c + 1 - b = c + 1 by omega,
    show b + c + 1 + 1 - b = c + 2 by omega]
  rw [map_add, map_smul, map_smul, lift_lift, smul_zero, zero_add, smul_add, smul_smul, smul_smul,
    smul_smul, T.y_y, zero_smul, add_zero, ← add_smul]
  rw [show (-1 : A) ^ c * T.y (c + 1) + T.y (c + 1) * (-1) ^ (c + 1) = 0 by ring, zero_smul]
  funext i
  simp [part, Nat.lt_succ_of_le hb]

/-- Splitting off what lies over the old image. -/
theorem exists_split {b : ℕ} {v : M.ι b → A} (h : ∃ s, M.D b s = T.π ∘ v) :
    ∃ p q, v = T.lift M b p + T.y 1 • q := by
  obtain ⟨s, hs⟩ := h
  have hk : ∀ i, T.π (v i - T.lift M b (T.σ ∘ s) i) = 0 := fun i => by
    rw [lift_σ, map_sub, Function.comp_apply, T.π_σ, hs, Function.comp_apply, sub_self]
  choose q hq using fun i => T.ker_π _ (hk i)
  exact ⟨T.σ ∘ s, q, funext fun i => by simp [hq i]⟩

/-- An element is a boundary up to its top component. -/
theorem exists_top {n : ℕ} (x : idx M n → A) (h : ∃ s, M.D n s = T.π ∘ part M n x n) :
    ∃ z, ∀ b, n ≤ b → part M n (x - T.D M n z) b = 0 := by
  obtain ⟨p, q, hpq⟩ := exists_split T M h
  refine ⟨put M (n + 1) (n + 1) p + put M (n + 1) n q, fun b hb => ?_⟩
  rcases eq_or_lt_of_le hb with rfl | hlt
  · rw [part_sub, part_D T M le_rfl, part_add, part_add, part_put_self M le_rfl,
      part_put_self M (Nat.le_succ n), part_put_ne M (Nat.succ_ne_self n),
      part_put_ne M (Nat.succ_ne_self n).symm, Nat.sub_self, pow_zero, one_smul, add_zero,
      zero_add, show n + 1 - n = 1 by omega, hpq, sub_self]
  · exact part_of_lt M hlt _

/-- A cycle without components from some position on is a boundary. -/
theorem exists_low (n : ℕ) : ∀ m ≤ n + 1, ∀ x, T.D M n x = 0 →
    (∀ b, m ≤ b → part M (n + 1) x b = 0) → ∃ z, T.D M (n + 1) z = x := by
  intro m
  induction m with
  | zero =>
    exact fun _ x _ h => ⟨0, (map_zero _).trans
      (ext_part M fun b _ => (show part M (n + 1) 0 b = 0 by
        funext i
        by_cases h : b < n + 2 <;> simp [part, h]).trans
        (h b (Nat.zero_le b)).symm)⟩
  | succ m ih =>
    intro hm x hx h
    have hc := congrArg (fun z => part M n z m) hx
    rw [part_D T M (by omega : m ≤ n), h (m + 1) le_rfl, map_zero, smul_zero, zero_add] at hc
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ n)
    rw [show m + c + 1 - m = c + 1 by omega] at hc
    have hi : ∀ i, T.y (c + 1) * part M (m + c + 1) x m i = 0 := fun i => by
      have := congrFun hc i
      simpa [part] using this
    choose t ht using fun i => T.ann_y c _ (hi i)
    set z := put M (m + c + 1 + 1) m t with hz
    have key : ∀ b, m ≤ b → part M (m + c + 1) (x - T.D M (m + c + 1) z) b = 0 := by
      intro b hb
      rcases eq_or_lt_of_le hb with rfl | hlt
      · rw [part_sub, part_D T M (by omega), hz, part_put_self M (by omega),
          part_put_ne M (Nat.succ_ne_self m), map_zero, smul_zero, zero_add,
          show m + c + 1 + 1 - m = c + 2 by omega]
        funext i
        simp [ht i]
      · by_cases hbn : b ≤ m + c + 1
        · rw [part_sub, part_D T M hbn, hz, part_put_ne M (by omega), part_put_ne M (by omega),
            h b hlt, map_zero, smul_zero, smul_zero, add_zero, sub_zero]
        · exact part_of_lt M (by omega) _
    obtain ⟨z', hz'⟩ := ih (by omega) (x - T.D M (m + c + 1) z)
      (by rw [map_sub, hx, D_comp, sub_zero]) key
    exact ⟨z' + z, by rw [map_add, hz', sub_add_cancel]⟩

/-- The resolution over `A`. -/
def resolution : MinimalResolution k A (ε.comp T.π) where
  ι := idx M
  fintype n := inferInstance
  unique :=
    { default := ⟨0, M.unique.default⟩
      uniq := fun p => by
        obtain ⟨b, i⟩ := p
        obtain rfl : b = 0 := Fin.eq_zero b
        exact congrArg (Sigma.mk _) (M.unique.uniq i) }
  D := T.D M
  minimal n x := by
    rintro ⟨⟨b, hb⟩, i⟩
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hb)
    subst hc
    show ε (T.π (_ * T.lift M b (part M _ x (b + 1)) i + T.y (b + c + 1 - b) * _)) = 0
    rw [show b + c + 1 - b = c + 1 by omega, map_add, map_mul, map_mul, T.π_y, zero_mul, add_zero,
      map_mul, show T.π (T.lift M b _ i) = _ from congrFun (T.π_lift M b _) i, M.minimal, mul_zero]
  comp := T.D_comp M
  exact_zero x hx := by
    obtain ⟨z, hz⟩ := T.exists_top M x (M.exact_zero _ fun i => by
      simpa [part] using hx ⟨0, i⟩)
    exact ⟨z, ext_part M fun b hb => (sub_eq_zero.1 ((part_sub M _ _ b).symm.trans
      (hz b (Nat.zero_le b)))).symm⟩
  exact_succ n x hx := by
    have hc := congrArg (fun z => part M n z n) hx
    rw [part_D T M le_rfl, Nat.sub_self, pow_zero, one_smul, show n + 1 - n = 1 by omega] at hc
    obtain ⟨z, hz⟩ := T.exists_top M x (M.exact_succ n _ (funext fun i => by
      rw [← T.π_lift]
      have := congrArg T.π (congrFun hc i)
      simpa [part, T.π_y 0] using this))
    obtain ⟨z', hz'⟩ := T.exists_low M n (n + 1) le_rfl (x - T.D M (n + 1) z)
      (by rw [map_sub, hx, D_comp, sub_zero]) hz
    exact ⟨z' + z, by rw [map_add, hz', sub_add_cancel]⟩

/-- The number of new generators in degree `n` is that of the old ones up to degree `n`. -/
theorem card_resolution (n : ℕ) :
    @Fintype.card ((T.resolution M).ι n) ((T.resolution M).fintype n) =
      ∑ b ∈ Finset.range (n + 1), Fintype.card (M.ι b) := by
  show Fintype.card (idx M n) = _
  rw [Fintype.card_sigma, Fin.sum_univ_eq_sum_range (fun b => Fintype.card (M.ι b))]

end TruncatedStep

/-! ## The truncated polynomial algebra -/

section AdjoinRoot

variable {N : ℕ}

open Polynomial in
/-- Setting the root of `x ^ N` to zero. -/
def rootZero (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] (hN : N ≠ 0) :
    AdjoinRoot (X ^ N : R[X]) →ₐ[k] R :=
  AdjoinRoot.liftAlgHom _ (AlgHom.id k R) 0 (by simp [hN])

/-- The multipliers `x` and `x ^ (N - 1)` in turn. -/
def multiplier {A : Type u} [CommRing A] (x : A) (N c : ℕ) : A :=
  if Odd c then x else x ^ (N - 1)

open Polynomial in
/-- `R[x]/(x^N)` with its multipliers. -/
def adjoinRootStep (hN : 2 ≤ N) :
    TruncatedStep k R (AdjoinRoot (X ^ N : R[X])) where
  π := rootZero k R (by omega)
  σ := IsScalarTower.toAlgHom k R _
  y := multiplier (AdjoinRoot.root _) N
  π_σ r := by simp [rootZero]
  ker_π a ha := by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    simp only [rootZero, AdjoinRoot.liftAlgHom_mk] at ha
    obtain ⟨q, rfl⟩ : (X : R[X]) ∣ p :=
      X_dvd_iff.2 (by simpa [← coeff_zero_eq_eval_zero, eval₂_at_zero] using ha)
    exact ⟨AdjoinRoot.mk _ q, by simp [multiplier]⟩
  π_y c := by
    unfold multiplier
    split_ifs <;> simp [rootZero, show N - 1 ≠ 0 by omega]
  y_y c := by
    have h : (AdjoinRoot.root (X ^ N : R[X])) ^ N = 0 := by
      rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
    have hN' : N - 1 + 1 = N := by omega
    unfold multiplier
    rcases Nat.even_or_odd c with hc | hc
    · rw [if_pos hc.add_one, if_neg (by simp [Nat.odd_add, hc]), ← pow_succ', hN', h]
    · rw [if_neg (by simp [Nat.odd_add, hc]), if_pos (by simp [Nat.odd_add, hc]), ← pow_succ,
        hN', h]
  ann_y c a ha := by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    have cancel : ∀ s t : ℕ, s + t = N → AdjoinRoot.root (X ^ N : R[X]) ^ s * AdjoinRoot.mk _ p = 0
        → ∃ b, AdjoinRoot.root _ ^ t * b = AdjoinRoot.mk (X ^ N : R[X]) p := by
      intro s t hst h
      rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul, AdjoinRoot.mk_eq_zero, ← hst, pow_add] at h
      obtain ⟨q, hq⟩ := h
      rw [mul_assoc] at hq
      exact ⟨AdjoinRoot.mk _ q, by
        rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul, (isRegular_X_pow s).left hq]⟩
    unfold multiplier at ha ⊢
    rcases Nat.even_or_odd c with hc | hc
    · rw [if_pos hc.add_one] at ha
      rw [if_neg (by simp [Nat.odd_add, hc])]
      exact cancel 1 (N - 1) (by omega) (by rwa [pow_one])
    · rw [if_neg (by simp [Nat.odd_add, hc])] at ha
      rw [if_pos (by simp [Nat.odd_add, hc])]
      simpa using cancel (N - 1) 1 (by omega) ha

end AdjoinRoot

/-- Transport of the data along an isomorphism. -/
def TruncatedStep.map {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (T : TruncatedStep k R A) (e : B ≃ₐ[k] A) : TruncatedStep k R B where
  π := T.π.comp e.toAlgHom
  σ := e.symm.toAlgHom.comp T.σ
  y c := e.symm (T.y c)
  π_σ r := by simp [T.π_σ]
  ker_π a ha := by
    obtain ⟨b, hb⟩ := T.ker_π (e a) ha
    exact ⟨e.symm b, by rw [← map_mul, hb, e.symm_apply_apply]⟩
  π_y c := by simp [T.π_y]
  y_y c := by rw [← map_mul, T.y_y, map_zero]
  ann_y c a ha := by
    obtain ⟨b, hb⟩ := T.ann_y c (e a) (e.symm.injective
      (by rw [map_mul, e.symm_apply_apply, ha, map_zero]))
    exact ⟨e.symm b, by rw [← map_mul, hb, e.symm_apply_apply]⟩

section Presentation

open MvPolynomial

/-- The ideal generated by the powers `X i ^ N i`. -/
def powIdeal (k : Type u) [Field k] {m : ℕ} (N : Fin m → ℕ) : Ideal (MvPolynomial (Fin m) k) :=
  Ideal.span (Set.range fun i => X i ^ N i)

/-- The truncated polynomial algebra. -/
abbrev Trunc (k : Type u) [Field k] {m : ℕ} (N : Fin m → ℕ) : Type u :=
  MvPolynomial (Fin m) k ⧸ powIdeal k N

variable {m : ℕ} (N : Fin (m + 1) → ℕ)

/-- The `M i`-th power of the variable `i` vanishes. -/
theorem mk_X_pow {l : ℕ} (M : Fin l → ℕ) (i : Fin l) :
    Ideal.Quotient.mk (powIdeal k M) (X i) ^ M i = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨i, rfl⟩

/-- The value of a lifted map on a class. -/
theorem mk_liftₐ {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (I : Ideal A)
    (f : A →ₐ[k] B) (hI) (a : A) : Ideal.Quotient.liftₐ I f hI (Ideal.Quotient.mk I a) = f a :=
  rfl

/-- One variable more, as a map to the one-variable extension. -/
def toSucc : Trunc k N →ₐ[k]
    AdjoinRoot (Polynomial.X ^ N 0 : Polynomial (Trunc k (N ∘ Fin.succ))) :=
  Ideal.Quotient.liftₐ _ (aeval (Fin.cons (AdjoinRoot.root _)
    fun i => AdjoinRoot.of _ (Ideal.Quotient.mk _ (X i)))) (by
      intro a ha
      refine (Ideal.span_le.2 ?_ : powIdeal k N ≤ RingHom.ker _) ha
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_pow, aeval_X]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
      · rw [Fin.cons_succ, ← map_pow]
        exact (congrArg _ (mk_X_pow (N ∘ Fin.succ) j)).trans (map_zero _))

/-- The truncated algebra in one variable fewer inside the larger one. -/
def succIncl : Trunc k (N ∘ Fin.succ) →ₐ[k] Trunc k N :=
  Ideal.Quotient.liftₐ _ (aeval fun i => Ideal.Quotient.mk _ (X i.succ)) (by
    intro a ha
    refine (Ideal.span_le.2 ?_ : powIdeal k (N ∘ Fin.succ) ≤ RingHom.ker _) ha
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_pow, aeval_X]
    exact mk_X_pow N i.succ)

/-- The one-variable extension as a map back. -/
def ofSucc : AdjoinRoot (Polynomial.X ^ N 0 : Polynomial (Trunc k (N ∘ Fin.succ))) →ₐ[k]
    Trunc k N :=
  AdjoinRoot.liftAlgHom _ (succIncl N) (Ideal.Quotient.mk _ (X 0)) (by simp [mk_X_pow])

/-- The truncated polynomial algebra in `m + 1` variables is a one-variable extension of that in
`m` variables. -/
def succEquiv : Trunc k N ≃ₐ[k]
    AdjoinRoot (Polynomial.X ^ N 0 : Polynomial (Trunc k (N ∘ Fin.succ))) :=
  AlgEquiv.ofAlgHom (toSucc N) (ofSucc N)
    (by
      refine AdjoinRoot.algHom_ext' ?_ ?_
      · refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => ?_)
        show toSucc N (ofSucc N (AdjoinRoot.of _ (Ideal.Quotient.mk _ (X i)))) = _
        rw [ofSucc, AdjoinRoot.liftAlgHom_of]
        erw [mk_liftₐ, aeval_X, mk_liftₐ, aeval_X]
        rfl
      · rw [AlgHom.comp_apply, ofSucc, AdjoinRoot.liftAlgHom_root]
        erw [mk_liftₐ, aeval_X]
        rfl)
    (by
      refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => ?_)
      show ofSucc N (toSucc N (Ideal.Quotient.mk _ (X i))) = _
      erw [mk_liftₐ, aeval_X]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero, ofSucc, AdjoinRoot.liftAlgHom_root]
        rfl
      · rw [Fin.cons_succ, ofSucc, AdjoinRoot.liftAlgHom_of]
        erw [mk_liftₐ, aeval_X]
        rfl)

/-- Characters of a truncated polynomial algebra kill the variables, so there is only one. -/
theorem character_unique {l : ℕ} {M : Fin l → ℕ} (φ ψ : Trunc k M →ₐ[k] k) : φ = ψ := by
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => ?_)
  have h : ∀ χ : Trunc k M →ₐ[k] k, χ (Ideal.Quotient.mk _ (X i)) = 0 := fun χ =>
    IsReduced.eq_zero _ ⟨M i, by rw [← map_pow, mk_X_pow, map_zero]⟩
  exact (h φ).trans (h ψ).symm

/-- The truncated polynomial algebra has a character. -/
theorem exists_character {l : ℕ} (M : Fin l → ℕ) (hM : ∀ i, M i ≠ 0) :
    Nonempty (Trunc k M →ₐ[k] k) :=
  ⟨Ideal.Quotient.liftₐ _ (aeval 0) (by
    intro a ha
    refine (Ideal.span_le.2 ?_ : powIdeal k M ≤ RingHom.ker _) ha
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker, hM i])⟩

/-- A resolution of the residue field of a truncated polynomial algebra with
`Nat.multichoose l n` generators in degree `n`. -/
theorem exists_resolution : ∀ {l : ℕ} (M : Fin l → ℕ), (∀ i, 2 ≤ M i) →
    ∀ ε : Trunc k M →ₐ[k] k, ∃ P : MinimalResolution k (Trunc k M) ε,
      ∀ n, @Fintype.card (P.ι n) (P.fintype n) = l.multichoose n := by
  intro l
  induction l with
  | zero =>
    intro M _ ε
    have hinj : Function.Injective ε := by
      intro a b h
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [eq_C_of_isEmpty p, eq_C_of_isEmpty q] at h ⊢
      rw [show ∀ c : k, Ideal.Quotient.mk (powIdeal k M) (C c) = algebraMap k _ c from
        fun _ => rfl, AlgHom.commutes, show ∀ c : k, Ideal.Quotient.mk (powIdeal k M) (C c) =
        algebraMap k _ c from fun _ => rfl, AlgHom.commutes] at h
      exact congrArg _ (congrArg C h)
    refine ⟨{
      ι := fun n => Fin ((0 : ℕ).multichoose n)
      fintype := fun n => inferInstance
      unique :=
        { default := ⟨0, by simp⟩
          uniq := fun a => Fin.ext (by
            have := a.isLt
            simp only [Nat.multichoose_zero_right] at this
            show (a : ℕ) = 0
            omega) }
      D := fun n => 0
      minimal := fun n x i => map_zero ε
      comp := fun n x => rfl
      exact_zero := fun x hx => ⟨0, funext fun i =>
        (hinj (by rw [hx i]; exact (map_zero ε).symm)).symm⟩
      exact_succ := fun n x _ => ⟨0, funext fun i => Fin.elim0 (Fin.cast (by simp) i)⟩ },
      fun n => Fintype.card_fin _⟩
  | succ l ih =>
    intro M hM ε
    let T := (adjoinRootStep (k := k) (R := Trunc k (M ∘ Fin.succ)) (hM 0)).map (succEquiv M)
    obtain ⟨ε'⟩ := exists_character (k := k) (M ∘ Fin.succ) fun i => by
      have := hM i.succ
      simp only [Function.comp_apply]
      omega
    obtain ⟨P, hP⟩ := ih (M ∘ Fin.succ) (fun i => hM i.succ) ε'
    rw [character_unique ε (ε'.comp T.π)]
    refine ⟨T.resolution P, fun n => ?_⟩
    rw [T.card_resolution, Finset.sum_congr rfl fun b _ => hP b]
    induction n with
    | zero => simp
    | succ n ihn => rw [Finset.sum_range_succ, ihn, Nat.multichoose_succ_succ, add_comm]

/-- For `m + 1` variables `Ext^n` of the residue field has dimension `(n + m).choose m`. -/
theorem finrank_ext_trunc (hN : ∀ i, 2 ≤ N i) (ε : Trunc k N →ₐ[k] k) (n : ℕ) :
    Module.finrank k (Ext (residue ε) (residue ε) n) = (n + m).choose m := by
  obtain ⟨P, hP⟩ := exists_resolution N hN ε
  rw [P.finrank_ext, hP, Nat.multichoose_eq, show m + 1 + n - 1 = n + m by omega,
    Nat.choose_symm_add]

end Presentation

end FurtherTheory.TruncatedExt

end
