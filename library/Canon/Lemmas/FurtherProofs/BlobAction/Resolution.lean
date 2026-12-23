/-
The resolution of a functor on a preorder by its values on a subset.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.ENat.Basic
import Mathlib.Tactic.Abel

/-!
# Resolutions of functors on a preorder

Let `F` be a functor on a preorder `P` with values in nonnegatively graded complexes of modules, and
`S` a subset of `P`.  The resolution of `F` by `S` has at `p` the chains `qⱼ ≤ … ≤ q₁ ≤ p` of
elements of `S` with coefficients in `F qⱼ`.  In other words it consists of the coefficients `F p`
and, for each `q ≤ p` in `S`, of the resolution at `q` in one degree less.  It is the cone of the
map from the homotopy colimit of `F` over the elements of `S` below `p` to `F p`, and it is
contractible if `p` lies in `S`.

## Main definitions

* `FurtherProofs.BlobAction.Coefficients`: functors with values in complexes.
* `FurtherProofs.BlobAction.Coefficients.resolution`: the resolution.
* `FurtherProofs.BlobAction.ContractsBelow`: a contraction in the degrees below a given one.

## Main results

* `FurtherProofs.BlobAction.exists_naturalMap`: maps from `F` to functors that are contractible on
  `S` extend to the resolution.
* `FurtherProofs.BlobAction.exists_homotopy`: they do so uniquely up to homotopy.
-/

noncomputable section

universe u v w v' w'

namespace FurtherProofs.BlobAction

/-- A functor on a preorder with values in nonnegatively graded complexes of modules. -/
structure Coefficients (k : Type u) [CommRing k] (P : Type v) [Preorder P] where
  /-- The module of an element in each degree. -/
  X : ℕ → P → ModuleCat.{max v w} k
  /-- The map of a relation. -/
  res : ∀ (n : ℕ) {p q : P}, p ≤ q → (X n p →ₗ[k] X n q)
  /-- The differential. -/
  d : ∀ (n : ℕ) (p : P), X (n + 1) p →ₗ[k] X n p
  res_self : ∀ (n : ℕ) {p : P} (h : p ≤ p) (x : X n p), res n h x = x
  res_res : ∀ (n : ℕ) {p q r : P} (h : p ≤ q) (h' : q ≤ r) (x : X n p),
    res n h' (res n h x) = res n (h.trans h') x
  d_res : ∀ (n : ℕ) {p q : P} (h : p ≤ q) (x : X (n + 1) p),
    d n q (res (n + 1) h x) = res n h (d n p x)
  d_d : ∀ (n : ℕ) (p : P) (x : X (n + 2) p), d n p (d (n + 1) p x) = 0

variable {k : Type u} [CommRing k] {P : Type v} [Preorder P]

namespace Coefficients

variable (F : Coefficients.{u, v, w} k P) (S : Set P)

/-- The chains `qⱼ ≤ … ≤ q₁ ≤ p` of elements of `S` below `p`, with coefficients in the value of
the functor at the least element. -/
def chains : ℕ → P → ModuleCat.{max v w} k
  | 0, p => F.X 0 p
  | n + 1, p => ModuleCat.of k
      (F.X (n + 1) p × DirectSum {q : P // q ∈ S ∧ q ≤ p} fun q => chains n q.1)

/-- The chains without elements. -/
def coeff : ∀ (n : ℕ) (p : P), F.X n p →ₗ[k] F.chains S n p
  | 0, _ => LinearMap.id
  | _ + 1, _ => LinearMap.inl k _ _

section

variable {S}

open scoped Classical in
/-- Adding a largest element to a chain. -/
def cons (n : ℕ) {q p : P} (hS : q ∈ S) (h : q ≤ p) : F.chains S n q →ₗ[k] F.chains S (n + 1) p :=
  LinearMap.inr k _ _ ∘ₗ
    DirectSum.lof k {q : P // q ∈ S ∧ q ≤ p} (fun q => F.chains S n q.1) ⟨q, hS, h⟩

variable {M : Type*} [AddCommGroup M] [Module k M]

open scoped Classical in
/-- A linear map on chains from its values on the coefficients and on the chains with a given
largest element. -/
def desc {n : ℕ} {p : P} (f : F.X (n + 1) p →ₗ[k] M)
    (g : ∀ q, q ∈ S → q ≤ p → (F.chains S n q →ₗ[k] M)) : F.chains S (n + 1) p →ₗ[k] M :=
  LinearMap.coprod f (DirectSum.toModule k _ _ fun q => g q.1 q.2.1 q.2.2)

@[simp]
theorem desc_coeff {n : ℕ} {p : P} (f : F.X (n + 1) p →ₗ[k] M)
    (g : ∀ q, q ∈ S → q ≤ p → (F.chains S n q →ₗ[k] M)) (x : F.X (n + 1) p) :
    F.desc f g (F.coeff S (n + 1) p x) = f x := by
  classical
  exact (congrArg (f x + ·) (map_zero (DirectSum.toModule k {q : P // q ∈ S ∧ q ≤ p} M
    fun q => g q.1 q.2.1 q.2.2))).trans (add_zero _)

@[simp]
theorem desc_cons {n : ℕ} {p q : P} (f : F.X (n + 1) p →ₗ[k] M)
    (g : ∀ q, q ∈ S → q ≤ p → (F.chains S n q →ₗ[k] M)) (hS : q ∈ S) (h : q ≤ p)
    (y : F.chains S n q) : F.desc f g (F.cons n hS h y) = g q hS h y := by
  classical
  refine (congrArg (· + _) (map_zero f)).trans ((zero_add _).trans ?_)
  exact DirectSum.toModule_lof k (M := fun q : {q : P // q ∈ S ∧ q ≤ p} => F.chains S n q.1)
    (φ := fun q => g q.1 q.2.1 q.2.2) ⟨q, hS, h⟩ y

theorem hom_ext {n : ℕ} {p : P} {f g : F.chains S (n + 1) p →ₗ[k] M}
    (h : ∀ x, f (F.coeff S (n + 1) p x) = g (F.coeff S (n + 1) p x))
    (h' : ∀ q (hS : q ∈ S) (hq : q ≤ p) (y : F.chains S n q),
      f (F.cons n hS hq y) = g (F.cons n hS hq y)) : f = g := by
  classical
  refine LinearMap.prod_ext (LinearMap.ext h) (DirectSum.linearMap_ext k fun q => ?_)
  exact LinearMap.ext fun y => h' q.1 q.2.1 q.2.2 y

end

/-- Chains below `p` are chains below each larger element. -/
def resChains : ∀ (n : ℕ) {p q : P}, p ≤ q → (F.chains S n p →ₗ[k] F.chains S n q)
  | 0, _, _, h => F.res 0 h
  | n + 1, _, _, h => F.desc (F.coeff S (n + 1) _ ∘ₗ F.res (n + 1) h)
      fun _ hS hq => F.cons n hS (hq.trans h)

/-- The differential: forget the largest element, or differentiate the rest of the chain. -/
def dChains : ∀ (n : ℕ) (p : P), F.chains S (n + 1) p →ₗ[k] F.chains S n p
  | 0, p => F.desc (F.d 0 p) fun _ _ hq => F.resChains S 0 hq
  | n + 1, p => F.desc (F.coeff S (n + 1) p ∘ₗ F.d (n + 1) p)
      fun q hS hq => F.resChains S (n + 1) hq - F.cons n hS hq ∘ₗ dChains n q


variable {S}

theorem resChains_succ (n : ℕ) {p q : P} (h : p ≤ q) :
    F.resChains S (n + 1) h = F.desc (F.coeff S (n + 1) _ ∘ₗ F.res (n + 1) h)
      fun _ hS hq => F.cons n hS (hq.trans h) := rfl

@[simp]
theorem resChains_coeff (n : ℕ) {p q : P} (h : p ≤ q) (x : F.X n p) :
    F.resChains S n h (F.coeff S n p x) = F.coeff S n q (F.res n h x) := by
  cases n with
  | zero => rfl
  | succ n => rw [resChains_succ, desc_coeff]; rfl

@[simp]
theorem resChains_cons (n : ℕ) {p q r : P} (hS : q ∈ S) (hq : q ≤ p) (h : p ≤ r)
    (y : F.chains S n q) :
    F.resChains S (n + 1) h (F.cons n hS hq y) = F.cons n hS (hq.trans h) y := by
  rw [resChains_succ, desc_cons]

theorem resChains_self (n : ℕ) {p : P} (h : p ≤ p) (y : F.chains S n p) :
    F.resChains S n h y = y := by
  cases n with
  | zero => exact F.res_self 0 h y
  | succ n =>
    refine LinearMap.congr_fun (g := LinearMap.id) (F.hom_ext (fun x => ?_) fun q hS hq y => ?_) y
    · rw [resChains_coeff, F.res_self, LinearMap.id_apply]
    · rw [resChains_cons, LinearMap.id_apply]

theorem resChains_res (n : ℕ) {p q r : P} (h : p ≤ q) (h' : q ≤ r) (y : F.chains S n p) :
    F.resChains S n h' (F.resChains S n h y) = F.resChains S n (h.trans h') y := by
  cases n with
  | zero => exact F.res_res 0 h h' y
  | succ n =>
    refine LinearMap.congr_fun (f := F.resChains S (n + 1) h' ∘ₗ F.resChains S (n + 1) h)
      (F.hom_ext (fun x => ?_) fun q hS hq y => ?_) y
    · simp [F.res_res]
    · simp

@[simp]
theorem dChains_coeff (n : ℕ) {p : P} (x : F.X (n + 1) p) :
    F.dChains S n p (F.coeff S (n + 1) p x) = F.coeff S n p (F.d n p x) := by
  cases n with
  | zero => exact F.desc_coeff _ _ x
  | succ n => exact F.desc_coeff _ _ x

@[simp]
theorem dChains_cons_zero {p q : P} (hS : q ∈ S) (hq : q ≤ p) (y : F.chains S 0 q) :
    F.dChains S 0 p (F.cons 0 hS hq y) = F.resChains S 0 hq y :=
  F.desc_cons _ _ hS hq y

@[simp]
theorem dChains_cons_succ (n : ℕ) {p q : P} (hS : q ∈ S) (hq : q ≤ p)
    (y : F.chains S (n + 1) q) : F.dChains S (n + 1) p (F.cons (n + 1) hS hq y) =
      F.resChains S (n + 1) hq y - F.cons n hS hq (F.dChains S n q y) :=
  F.desc_cons _ _ hS hq y

theorem dChains_res (n : ℕ) {p q : P} (h : p ≤ q) (y : F.chains S (n + 1) p) :
    F.dChains S n q (F.resChains S (n + 1) h y) = F.resChains S n h (F.dChains S n p y) := by
  refine LinearMap.congr_fun (f := F.dChains S n q ∘ₗ F.resChains S (n + 1) h)
    (g := F.resChains S n h ∘ₗ F.dChains S n p) (F.hom_ext (fun x => ?_) fun r hS hr y => ?_) y
  · simp [F.d_res]
  · cases n with
    | zero => simp [resChains_res]
    | succ n => simp [resChains_res]

theorem dChains_d (n : ℕ) (p : P) (y : F.chains S (n + 2) p) :
    F.dChains S n p (F.dChains S (n + 1) p y) = 0 := by
  induction n generalizing p with
  | zero =>
    refine LinearMap.congr_fun (f := F.dChains S 0 p ∘ₗ F.dChains S 1 p) (g := 0)
      (F.hom_ext (fun x => ?_) fun r hS hr y => ?_) y
    · simp [F.d_d]
    · simp [dChains_res]
  | succ n ih =>
    refine LinearMap.congr_fun (f := F.dChains S (n + 1) p ∘ₗ F.dChains S (n + 2) p) (g := 0)
      (F.hom_ext (fun x => ?_) fun r hS hr y => ?_) y
    · simp [F.d_d]
    · simp [dChains_res, ih]

variable (S) in
/-- **The resolution** of a functor by its values on `S`. -/
def resolution : Coefficients.{u, v, w} k P where
  X := F.chains S
  res := F.resChains S
  d := F.dChains S
  res_self n _ h y := F.resChains_self n h y
  res_res n _ _ _ h h' y := F.resChains_res n h h' y
  d_res n _ _ h y := F.dChains_res n h y
  d_d n p y := F.dChains_d n p y


end Coefficients

section Compare

variable {Q : Type v'} [Preorder Q]

theorem lt_of_succ_lt {n : ℕ} {m : ℕ∞} (h : ((n + 1 : ℕ) : ℕ∞) < m) : (n : ℕ∞) < m :=
  (Nat.cast_le.2 n.le_succ).trans_lt h

theorem lt_of_succ_lt_add_one {n : ℕ} {m : ℕ∞} (h : ((n + 1 : ℕ) : ℕ∞) < m + 1) :
    (n : ℕ∞) < m := by
  rw [Nat.cast_add, Nat.cast_one] at h
  exact (ENat.add_lt_add_iff_right ENat.one_ne_top).1 h

theorem succ_lt_add_one {n : ℕ} {m : ℕ∞} (h : (n : ℕ∞) < m) : ((n + 1 : ℕ) : ℕ∞) < m + 1 := by
  rw [Nat.cast_add, Nat.cast_one]
  exact (ENat.add_lt_add_iff_right ENat.one_ne_top).2 h

/-- The complex of `q` has a contraction in the degrees below `m`. -/
def ContractsBelow (G : Coefficients.{u, v', w'} k Q) (q : Q) (m : ℕ∞) : Prop :=
  ∃ h : ∀ n, G.X n q →ₗ[k] G.X (n + 1) q, (0 < m → ∀ x, G.d 0 q (h 0 x) = x) ∧
    ∀ n : ℕ, ((n + 1 : ℕ) : ℕ∞) < m → ∀ x, G.d (n + 1) q (h (n + 1) x) + h n (G.d n q x) = x

/-- The resolution is contractible on `S`. -/
theorem contractsBelow_of_mem (F : Coefficients.{u, v, w} k P) {S : Set P} {V : P} (hV : V ∈ S)
    (m : ℕ∞) : ContractsBelow (F.resolution S) V m := by
  have h0 (x : F.chains S 0 V) : F.dChains S 0 V (F.cons 0 hV le_rfl x) = x := by
    rw [F.dChains_cons_zero, F.resChains_self]
  have h1 (n : ℕ) (x : F.chains S (n + 1) V) : F.dChains S (n + 1) V (F.cons (n + 1) hV le_rfl x) +
      F.cons n hV le_rfl (F.dChains S n V x) = x := by
    rw [F.dChains_cons_succ, F.resChains_self, sub_add_cancel]
  exact ⟨fun n => F.cons n hV le_rfl, fun _ => h0, fun n _ => h1 n⟩

variable (F : Coefficients.{u, v, w} k P) (S : Set P) {U : Set P} (f : U →o Q)
  (G : Coefficients.{u, v', w'} k Q) (m : ℕ∞)

/-- Natural maps from the resolution to another functor, for the elements of `U`; they commute with
the differentials up to degree `m`. -/
structure NaturalMap where
  /-- The map in each degree. -/
  toFun : ∀ (n : ℕ) (p : U), F.chains S n p →ₗ[k] G.X n (f p)
  res_apply : ∀ (n : ℕ) (p q : U) (h : p ≤ q) (y : F.chains S n p),
    G.res n (f.monotone h) (toFun n p y) = toFun n q (F.resChains S n h y)
  d_apply : ∀ n : ℕ, (n : ℕ∞) < m → ∀ (p : U) (y : F.chains S (n + 1) p),
    G.d n (f p) (toFun (n + 1) p y) = toFun n p (F.dChains S n p y)

variable {F S f G m}


section Extend

variable (hU : ∀ ⦃p q : P⦄, p ∈ U → q ∈ S → q ≤ p → q ∈ U)
  (φ : ∀ (n : ℕ) (p : U), F.X n p →ₗ[k] G.X n (f p))
  (h : ∀ (p : U) (n : ℕ), G.X n (f p) →ₗ[k] G.X (n + 1) (f p))

/-- The extension of a map of the coefficients by contractions. -/
def extend : ∀ (n : ℕ) (p : U), F.chains S n p →ₗ[k] G.X n (f p)
  | 0, p => φ 0 p
  | n + 1, p => F.desc (φ (n + 1) p) fun q hS hq =>
      G.res (n + 1) (f.monotone (show (⟨q, hU p.2 hS hq⟩ : U) ≤ p from hq)) ∘ₗ
        h ⟨q, hU p.2 hS hq⟩ n ∘ₗ extend n ⟨q, hU p.2 hS hq⟩

@[simp]
theorem extend_coeff (n : ℕ) (p : U) (x : F.X n p) :
    extend hU φ h n p (F.coeff S n p x) = φ n p x := by
  cases n with
  | zero => rfl
  | succ n => rw [extend, F.desc_coeff]

@[simp]
theorem extend_cons (n : ℕ) (p q : U) (hS : (q : P) ∈ S) (hq : (q : P) ≤ p)
    (y : F.chains S n q) : extend hU φ h (n + 1) p (F.cons n hS hq y) =
      G.res (n + 1) (f.monotone hq) (h q n (extend hU φ h n q y)) := by
  rw [extend, F.desc_cons]
  rfl

end Extend

/-- **Extension.** A natural map of the coefficients to a functor that is contractible on `S`
extends to the resolution. -/
theorem exists_naturalMap (hU : ∀ ⦃p q : P⦄, p ∈ U → q ∈ S → q ≤ p → q ∈ U)
    (φ : ∀ (n : ℕ) (p : U), F.X n p →ₗ[k] G.X n (f p))
    (φ_res : ∀ (n : ℕ) (p q : U) (h : p ≤ q) (x : F.X n p),
      G.res n (f.monotone h) (φ n p x) = φ n q (F.res n h x))
    (φ_d : ∀ (n : ℕ) (p : U) (x : F.X (n + 1) p),
      G.d n (f p) (φ (n + 1) p x) = φ n p (F.d n p x))
    (hG : ∀ q : U, (q : P) ∈ S → ContractsBelow G (f q) m) :
    ∃ r : NaturalMap F S f G m, ∀ n p x, r.toFun n p (F.coeff S n p x) = φ n p x := by
  choose! h h0 h1 using hG
  have hres : ∀ (n : ℕ) (p q : U) (hpq : p ≤ q) (y : F.chains S n p),
      G.res n (f.monotone hpq) (extend hU φ h n p y) =
        extend hU φ h n q (F.resChains S n hpq y) := fun n p q hpq y => by
    cases n with
    | zero => exact φ_res 0 p q hpq y
    | succ n =>
      refine LinearMap.congr_fun (f := G.res (n + 1) (f.monotone hpq) ∘ₗ extend hU φ h (n + 1) p)
        (g := extend hU φ h (n + 1) q ∘ₗ F.resChains S (n + 1) hpq)
        (F.hom_ext (fun x => ?_) fun r hS hr y => ?_) y
      · simpa using φ_res (n + 1) p q hpq x
      · have h1 := extend_cons hU φ h n p ⟨r, hU p.2 hS hr⟩ hS hr y
        have h2 := extend_cons hU φ h n q ⟨r, hU p.2 hS hr⟩ hS (hr.trans hpq) y
        rw [LinearMap.comp_apply, LinearMap.comp_apply, F.resChains_cons, h1, h2, G.res_res]
  refine ⟨⟨extend hU φ h, hres, fun n => ?_⟩, extend_coeff hU φ h⟩
  induction n with
  | zero =>
    intro hm p y
    refine LinearMap.congr_fun (f := G.d 0 (f p) ∘ₗ extend hU φ h 1 p)
      (g := extend hU φ h 0 p ∘ₗ F.dChains S 0 p) (F.hom_ext (fun x => ?_) fun r hS hr y => ?_) y
    · simp [φ_d]
    · have h2 := extend_cons hU φ h 0 p ⟨r, hU p.2 hS hr⟩ hS hr y
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h2, G.d_res, h0 _ hS hm, F.dChains_cons_zero]
      exact hres 0 ⟨r, hU p.2 hS hr⟩ p hr y
  | succ n ih =>
    intro hm p y
    refine LinearMap.congr_fun (f := G.d (n + 1) (f p) ∘ₗ extend hU φ h (n + 2) p)
      (g := extend hU φ h (n + 1) p ∘ₗ F.dChains S (n + 1) p)
      (F.hom_ext (fun x => ?_) fun r hS hr y => ?_) y
    · simp [φ_d]
    · have h2 := extend_cons hU φ h (n + 1) p ⟨r, hU p.2 hS hr⟩ hS hr y
      have h3 := extend_cons hU φ h n p ⟨r, hU p.2 hS hr⟩ hS hr (F.dChains S n r y)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h2, G.d_res,
        eq_sub_of_add_eq (h1 _ hS n hm _), ih (lt_of_succ_lt hm), F.dChains_cons_succ, map_sub,
        map_sub, h3, hres _ ⟨r, hU p.2 hS hr⟩ p hr]


section Homotopy

variable (hU : ∀ ⦃p q : P⦄, p ∈ U → q ∈ S → q ≤ p → q ∈ U)
  (r : ∀ (n : ℕ) (p : U), F.chains S n p →ₗ[k] G.X n (f p))
  (h : ∀ (p : U) (n : ℕ), G.X n (f p) →ₗ[k] G.X (n + 1) (f p))

/-- The homotopy from a map that vanishes on the coefficients to zero. -/
def homotopy : ∀ (n : ℕ) (p : U), F.chains S n p →ₗ[k] G.X (n + 1) (f p)
  | 0, _ => 0
  | 1, p => F.desc 0 fun q hS hq =>
      G.res 2 (f.monotone (show (⟨q, hU p.2 hS hq⟩ : U) ≤ p from hq)) ∘ₗ
        h ⟨q, hU p.2 hS hq⟩ 1 ∘ₗ r 1 ⟨q, hU p.2 hS hq⟩ ∘ₗ F.cons 0 hS le_rfl
  | n + 2, p => F.desc 0 fun q hS hq =>
      G.res (n + 3) (f.monotone (show (⟨q, hU p.2 hS hq⟩ : U) ≤ p from hq)) ∘ₗ
        h ⟨q, hU p.2 hS hq⟩ (n + 2) ∘ₗ (r (n + 2) ⟨q, hU p.2 hS hq⟩ ∘ₗ F.cons (n + 1) hS le_rfl -
          homotopy (n + 1) ⟨q, hU p.2 hS hq⟩ +
          homotopy (n + 1) ⟨q, hU p.2 hS hq⟩ ∘ₗ F.cons n hS le_rfl ∘ₗ F.dChains S n q)

@[simp]
theorem homotopy_coeff (n : ℕ) (p : U) (x : F.X n p) :
    homotopy hU r h n p (F.coeff S n p x) = 0 := by
  rcases n with _ | _ | n
  · rfl
  · rw [homotopy, F.desc_coeff]; rfl
  · rw [homotopy, F.desc_coeff]; rfl

theorem homotopy_cons_zero (p q : U) (hS : (q : P) ∈ S) (hq : (q : P) ≤ p)
    (y : F.chains S 0 q) : homotopy hU r h 1 p (F.cons 0 hS hq y) =
      G.res 2 (f.monotone hq) (h q 1 (r 1 q (F.cons 0 hS le_rfl y))) := by
  rw [homotopy, F.desc_cons]
  rfl

theorem homotopy_cons_succ (n : ℕ) (p q : U) (hS : (q : P) ∈ S) (hq : (q : P) ≤ p)
    (y : F.chains S (n + 1) q) : homotopy hU r h (n + 2) p (F.cons (n + 1) hS hq y) =
      G.res (n + 3) (f.monotone hq) (h q (n + 2) (r (n + 2) q (F.cons (n + 1) hS le_rfl y) -
        homotopy hU r h (n + 1) q y +
        homotopy hU r h (n + 1) q (F.cons n hS le_rfl (F.dChains S n q y)))) := by
  rw [homotopy, F.desc_cons]
  rfl

end Homotopy


/-- **Uniqueness.** Natural maps from the resolution to a functor that is contractible on `S` are
homotopic if they agree on the coefficients. -/
theorem exists_homotopy (hU : ∀ ⦃p q : P⦄, p ∈ U → q ∈ S → q ≤ p → q ∈ U)
    (r r' : NaturalMap F S f G m)
    (hr : ∀ n p x, r.toFun n p (F.coeff S n p x) = r'.toFun n p (F.coeff S n p x))
    (hG : ∀ q : U, (q : P) ∈ S → ContractsBelow G (f q) (m + 1)) :
    ∃ K : ∀ (n : ℕ) (p : U), F.chains S n p →ₗ[k] G.X (n + 1) (f p),
      (∀ n p x, K n p (F.coeff S n p x) = 0) ∧
      (∀ p y, G.d 0 (f p) (K 0 p y) = r.toFun 0 p y - r'.toFun 0 p y) ∧
      ∀ n : ℕ, (n : ℕ∞) < m → ∀ p y, G.d (n + 1) (f p) (K (n + 1) p y) + K n p (F.dChains S n p y) =
        r.toFun (n + 1) p y - r'.toFun (n + 1) p y := by
  choose! h h0 h1 using hG
  let t : ∀ (n : ℕ) (p : U), F.chains S n p →ₗ[k] G.X n (f p) := fun n p =>
    r.toFun n p - r'.toFun n p
  have ht : ∀ n p y, t n p y = r.toFun n p y - r'.toFun n p y := fun n p y => rfl
  have tcoeff : ∀ n p x, t n p (F.coeff S n p x) = 0 := fun n p x => sub_eq_zero.2 (hr n p x)
  have tres : ∀ (n : ℕ) (p q : U) (hpq : p ≤ q) (y : F.chains S n p),
      G.res n (f.monotone hpq) (t n p y) = t n q (F.resChains S n hpq y) := fun n p q hpq y => by
    rw [ht, ht, map_sub, r.res_apply, r'.res_apply]
  have td : ∀ n : ℕ, (n : ℕ∞) < m → ∀ (p : U) (y : F.chains S (n + 1) p),
      G.d n (f p) (t (n + 1) p y) = t n p (F.dChains S n p y) := fun n hn p y => by
    rw [ht, ht, map_sub, r.d_apply n hn, r'.d_apply n hn]
  have hres : ∀ (n : ℕ) (p q : U) (hpq : p ≤ q) (y : F.chains S n p),
      G.res (n + 1) (f.monotone hpq) (homotopy hU t h n p y) =
        homotopy hU t h n q (F.resChains S n hpq y) := fun n p q hpq y => by
    rcases n with _ | n
    · exact map_zero _
    refine LinearMap.congr_fun (f := G.res (n + 2) (f.monotone hpq) ∘ₗ homotopy hU t h (n + 1) p)
      (g := homotopy hU t h (n + 1) q ∘ₗ F.resChains S (n + 1) hpq)
      (F.hom_ext (fun x => ?_) fun r hS hr y => ?_) y
    · simp
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, F.resChains_cons]
      cases n with
      | zero =>
        have e1 := homotopy_cons_zero hU t h p ⟨r, hU p.2 hS hr⟩ hS hr y
        have e2 := homotopy_cons_zero hU t h q ⟨r, hU p.2 hS hr⟩ hS (hr.trans hpq) y
        rw [e1, e2, G.res_res]
      | succ n =>
        have e1 := homotopy_cons_succ hU t h n p ⟨r, hU p.2 hS hr⟩ hS hr y
        have e2 := homotopy_cons_succ hU t h n q ⟨r, hU p.2 hS hr⟩ hS (hr.trans hpq) y
        rw [e1, e2, G.res_res]
  refine ⟨homotopy hU t h, homotopy_coeff hU t h, fun p y => ?_, fun n => ?_⟩
  · exact (map_zero _).trans (tcoeff 0 p y).symm
  induction n with
  | zero =>
    intro hm p y
    refine LinearMap.congr_fun (f := G.d 1 (f p) ∘ₗ homotopy hU t h 1 p +
      homotopy hU t h 0 p ∘ₗ F.dChains S 0 p) (g := t 1 p) (F.hom_ext (fun x => ?_)
        fun r hS hr y => ?_) y
    · simp [tcoeff]
    · have e1 := homotopy_cons_zero hU t h p ⟨r, hU p.2 hS hr⟩ hS hr y
      have e2 : ∀ z, homotopy hU t h 0 p z = 0 := fun z => rfl
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, e1, e2, add_zero,
        G.d_res, eq_sub_of_add_eq (h1 _ hS 0 (succ_lt_add_one hm) _), td 0 hm, F.dChains_cons_zero,
        F.resChains_self, show t 0 ⟨r, hU p.2 hS hr⟩ y = 0 from tcoeff 0 ⟨r, hU p.2 hS hr⟩ y,
        map_zero, sub_zero, tres 1 ⟨r, hU p.2 hS hr⟩ p hr, F.resChains_cons]
  | succ n ih =>
    intro hm p y
    refine LinearMap.congr_fun (f := G.d (n + 2) (f p) ∘ₗ homotopy hU t h (n + 2) p +
      homotopy hU t h (n + 1) p ∘ₗ F.dChains S (n + 1) p) (g := t (n + 2) p)
        (F.hom_ext (fun x => ?_) fun r hS hr y => ?_) y
    · simp [tcoeff]
    · have e1 := homotopy_cons_succ hU t h n p ⟨r, hU p.2 hS hr⟩ hS hr y
      have ih := ih (lt_of_succ_lt hm)
      have hdd : F.dChains S n r (F.cons n hS le_rfl (F.dChains S n r y)) = F.dChains S n r y := by
        cases n with
        | zero => rw [F.dChains_cons_zero, F.resChains_self]
        | succ n => rw [F.dChains_cons_succ, F.resChains_self, F.dChains_d, map_zero, sub_zero]
      -- the chain to which the contraction is applied is a cycle
      have hcyc : G.d (n + 1) (f ⟨r, hU p.2 hS hr⟩) (t (n + 2) ⟨r, hU p.2 hS hr⟩
          (F.cons (n + 1) hS le_rfl y) - homotopy hU t h (n + 1) ⟨r, hU p.2 hS hr⟩ y +
          homotopy hU t h (n + 1) ⟨r, hU p.2 hS hr⟩
            (F.cons n hS le_rfl (F.dChains S n r y))) = 0 := by
        rw [map_add, map_sub, td _ hm, eq_sub_of_add_eq (ih ⟨r, hU p.2 hS hr⟩ y),
          eq_sub_of_add_eq (ih ⟨r, hU p.2 hS hr⟩ _), F.dChains_cons_succ, F.resChains_self, hdd,
          ← ht, ← ht, map_sub]
        abel
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, e1, G.d_res,
        eq_sub_of_add_eq (h1 _ hS (n + 1) (succ_lt_add_one hm) _), hcyc, map_zero, sub_zero,
        F.dChains_cons_succ, map_add, map_sub, map_sub, tres _ ⟨r, hU p.2 hS hr⟩ p hr,
        hres _ ⟨r, hU p.2 hS hr⟩ p hr, hres _ ⟨r, hU p.2 hS hr⟩ p hr, F.resChains_cons,
        F.resChains_cons]
      abel


/-- Maps to the values at larger elements. -/
def NaturalMap.push (r : NaturalMap F S f G m) {f' : U →o Q} (h : ∀ p, f p ≤ f' p) :
    NaturalMap F S f' G m where
  toFun n p := G.res n (h p) ∘ₗ r.toFun n p
  res_apply n p q hpq y := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← r.res_apply n p q hpq, G.res_res, G.res_res]
  d_apply n hn p y := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, G.d_res, r.d_apply n hn]

theorem ContractsBelow.mono {q : Q} {m' : ℕ∞} (h : ContractsBelow G q m') (hm : m ≤ m') :
    ContractsBelow G q m := by
  obtain ⟨h, h0, h1⟩ := h
  exact ⟨h, fun hm' => h0 (hm'.trans_le hm), fun n hn => h1 n (hn.trans_le hm)⟩

/-- Contractions in the degrees below each number give a contraction in all degrees. -/
theorem contractsBelow_top {q : Q} (h : ∀ m : ℕ, ContractsBelow G q m) : ContractsBelow G q ⊤ := by
  choose h h0 h1 using h
  -- correct the contraction degree by degree
  let H : ∀ n, G.X n q →ₗ[k] G.X (n + 1) q := fun n => Nat.rec (h 1 0)
    (fun n H => h (n + 2) (n + 1) ∘ₗ (LinearMap.id - H ∘ₗ G.d n q)) n
  have H0 (x : G.X 0 q) : G.d 0 q (H 0 x) = x := h0 1 (Nat.cast_pos.2 one_pos) x
  have H1 (n : ℕ) (x : G.X (n + 1) q) : H (n + 1) x = h (n + 2) (n + 1) (x - H n (G.d n q x)) := rfl
  have key (n : ℕ) : ∀ x, G.d (n + 1) q (H (n + 1) x) + H n (G.d n q x) = x := by
    have hcyc : ∀ x : G.X (n + 1) q, G.d n q (x - H n (G.d n q x)) = 0 := by
      induction n with
      | zero => exact fun x => by rw [map_sub, H0, sub_self]
      | succ n ih =>
        intro x
        have h2 := h1 (n + 2) n (Nat.cast_lt.2 (by omega))
          (G.d (n + 1) q x - H n (G.d n q (G.d (n + 1) q x)))
        rw [ih, map_zero, add_zero, ← H1] at h2
        rw [map_sub, h2, G.d_d, map_zero, sub_zero, sub_self]
    intro x
    have h2 := h1 (n + 2) n (Nat.cast_lt.2 (by omega)) (x - H n (G.d n q x))
    rw [hcyc, map_zero, add_zero, ← H1] at h2
    rw [h2, sub_add_cancel]
  exact ⟨H, fun _ => H0, fun n _ => key n⟩

end Compare

end FurtherProofs.BlobAction

end
