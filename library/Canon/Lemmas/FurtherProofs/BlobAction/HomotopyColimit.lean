/-
The homotopy colimit of a functor on a preorder.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.LinearComplexes
import Canon.Lemmas.FurtherProofs.BlobAction.Resolution

/-!
# Homotopy colimits over preorders

The homotopy colimit of a functor over the elements of a subset `S` below an element `V` consists of
the chains of the resolution at `V` that contain an element of `S`.

## Main definitions

* `FurtherProofs.BlobAction.Coefficients.hocolim`: the homotopy colimit.
* `FurtherProofs.BlobAction.Coefficients.augmentation`: its map to the value of the functor.
* `FurtherProofs.BlobAction.CoefficientsHom`: natural maps over monotone maps.
* `FurtherProofs.BlobAction.CoefficientsHom.hocolim`: the induced map of homotopy colimits.

## Main results

* `FurtherProofs.BlobAction.exists_homotopyEquiv_augmentation`: the homotopy colimit over a large
  part is the value.
* `FurtherProofs.BlobAction.exists_homotopyEquiv_subset`: the homotopy colimits over two large
  parts are equivalent.
-/

noncomputable section

universe u v w v' w'

open CategoryTheory

namespace FurtherProofs.BlobAction

variable {k : Type u} [CommRing k] {P : Type v} [Preorder P]

namespace Coefficients

variable (F : Coefficients.{u, v, w} k P) (S : Set P) (V : P)

/-- The complex of an element. -/
def complex : ChainComplex (ModuleCat.{max v w} k) ℕ :=
  complexMk (fun n => F.X n V) (fun n => F.d n V) fun n => F.d_d n V

/-- The chains below an element that contain at least one element of `S`. -/
def hocolimX (n : ℕ) : ModuleCat.{max v w} k :=
  ModuleCat.of k (DirectSum {q : P // q ∈ S ∧ q ≤ V} fun q => F.chains S n q)

/-- These chains are part of the resolution. -/
def hocolimι (n : ℕ) : F.hocolimX S V n →ₗ[k] F.chains S (n + 1) V :=
  LinearMap.inr k _ _

/-- The part of a chain in which elements of `S` occur. -/
def hocolimπ (n : ℕ) : F.chains S (n + 1) V →ₗ[k] F.hocolimX S V n :=
  LinearMap.snd k (F.X (n + 1) V) (F.hocolimX S V n)

/-- The part of a chain in which no element of `S` occurs. -/
def coeffPart : ∀ n : ℕ, F.chains S n V →ₗ[k] F.X n V
  | 0 => LinearMap.id
  | n + 1 => LinearMap.fst k (F.X (n + 1) V) (F.hocolimX S V n)

variable {S V}

@[simp]
theorem coeffPart_coeff (n : ℕ) (x : F.X n V) : F.coeffPart S V n (F.coeff S n V x) = x := by
  cases n with
  | zero => rfl
  | succ n => rfl

@[simp]
theorem coeffPart_ι (n : ℕ) (y : F.hocolimX S V n) :
    F.coeffPart S V (n + 1) (F.hocolimι S V n y) = 0 := rfl

@[simp]
theorem hocolimπ_coeff (n : ℕ) (x : F.X (n + 1) V) :
    F.hocolimπ S V n (F.coeff S (n + 1) V x) = 0 := rfl

@[simp]
theorem hocolimπ_ι (n : ℕ) (y : F.hocolimX S V n) : F.hocolimπ S V n (F.hocolimι S V n y) = y := rfl

theorem coeff_add_ι (n : ℕ) (z : F.chains S (n + 1) V) :
    F.coeff S (n + 1) V (F.coeffPart S V (n + 1) z) + F.hocolimι S V n (F.hocolimπ S V n z) =
      z := by
  obtain ⟨x, y⟩ := z
  exact Prod.ext (add_zero x) (zero_add y)

variable (S V)

/-- The differential of the homotopy colimit. -/
def hocolimD (n : ℕ) : F.hocolimX S V (n + 1) →ₗ[k] F.hocolimX S V n :=
  -(F.hocolimπ S V n ∘ₗ F.dChains S (n + 1) V ∘ₗ F.hocolimι S V (n + 1))

/-- The map from the homotopy colimit to the value of the functor. -/
def hocolimε (n : ℕ) : F.hocolimX S V n →ₗ[k] F.X n V :=
  F.coeffPart S V n ∘ₗ F.dChains S n V ∘ₗ F.hocolimι S V n

variable {S V}

theorem coeffPart_d (n : ℕ) (z : F.chains S (n + 1) V) :
    F.coeffPart S V n (F.dChains S n V z) =
      F.d n V (F.coeffPart S V (n + 1) z) + F.hocolimε S V n (F.hocolimπ S V n z) := by
  nth_rw 1 [← F.coeff_add_ι n z]
  rw [map_add, map_add, F.dChains_coeff, F.coeffPart_coeff]
  rfl

theorem dChains_ι_zero (y : F.hocolimX S V 0) :
    F.dChains S 0 V (F.hocolimι S V 0 y) = F.coeff S 0 V (F.hocolimε S V 0 y) := rfl

theorem dChains_ι (n : ℕ) (y : F.hocolimX S V (n + 1)) :
    F.dChains S (n + 1) V (F.hocolimι S V (n + 1) y) =
      F.coeff S (n + 1) V (F.hocolimε S V (n + 1) y) - F.hocolimι S V n (F.hocolimD S V n y) := by
  refine (F.coeff_add_ι n _).symm.trans ?_
  rw [hocolimD, LinearMap.neg_apply, map_neg, sub_neg_eq_add]
  rfl

theorem hocolimD_D (n : ℕ) (y : F.hocolimX S V (n + 2)) :
    F.hocolimD S V n (F.hocolimD S V (n + 1) y) = 0 := by
  have h := congrArg (F.hocolimπ S V n) (F.dChains_d (n + 1) V (F.hocolimι S V (n + 2) y))
  rw [F.dChains_ι, map_sub, F.dChains_ι] at h
  simpa using h

theorem hocolimε_D (n : ℕ) (y : F.hocolimX S V (n + 1)) :
    F.hocolimε S V n (F.hocolimD S V n y) = F.d n V (F.hocolimε S V (n + 1) y) := by
  have h := congrArg (F.coeffPart S V n) (F.dChains_d n V (F.hocolimι S V (n + 1) y))
  rw [F.dChains_ι, map_sub, F.dChains_coeff, map_sub, F.coeffPart_coeff, map_zero, sub_eq_zero] at h
  exact h.symm

variable (S V)

/-- **The homotopy colimit** of a functor over the elements of `S` below `V`. -/
def hocolim : ChainComplex (ModuleCat.{max v w} k) ℕ :=
  complexMk (F.hocolimX S V) (F.hocolimD S V) F.hocolimD_D

/-- The map from the homotopy colimit to the value of the functor. -/
def augmentation : F.hocolim S V ⟶ F.complex V :=
  homMk (F.hocolimε S V) fun n y => (F.hocolimε_D n y).symm

end Coefficients

section Induced

variable {P' : Type v'} [Preorder P'] {F : Coefficients.{u, v, w} k P}
  {F' : Coefficients.{u, v', w'} k P'} {S : Set P} {S' : Set P'} {V : P} {V' : P'}

/-- The map of the homotopy colimits induced by a map of the resolutions. -/
def hocolimMap (t : ∀ n, F.chains S n V →ₗ[k] F'.chains S' n V') (n : ℕ) :
    F.hocolimX S V n →ₗ[k] F'.hocolimX S' V' n :=
  F'.hocolimπ S' V' n ∘ₗ t (n + 1) ∘ₗ F.hocolimι S V n

/-- The homotopy of the homotopy colimits induced by a homotopy of the resolutions. -/
def hocolimHomotopy (K : ∀ n, F.chains S n V →ₗ[k] F'.chains S' (n + 1) V') (n : ℕ) :
    F.hocolimX S V n →ₗ[k] F'.hocolimX S' V' (n + 1) :=
  -(F'.hocolimπ S' V' (n + 1) ∘ₗ K (n + 1) ∘ₗ F.hocolimι S V n)

theorem hocolimMap_π {t : ∀ n, F.chains S n V →ₗ[k] F'.chains S' n V'}
    (ht : ∀ n x, F'.hocolimπ S' V' n (t (n + 1) (F.coeff S (n + 1) V x)) = 0) (n : ℕ)
    (z : F.chains S (n + 1) V) :
    hocolimMap t n (F.hocolimπ S V n z) = F'.hocolimπ S' V' n (t (n + 1) z) := by
  nth_rw 2 [← F.coeff_add_ι n z]
  rw [map_add, map_add, ht, zero_add]
  rfl

theorem hocolimD_π (n : ℕ) (z : F.chains S (n + 2) V) :
    F.hocolimD S V n (F.hocolimπ S V (n + 1) z) = -F.hocolimπ S V n (F.dChains S (n + 1) V z) := by
  nth_rw 2 [← F.coeff_add_ι (n + 1) z]
  rw [map_add, map_add, F.dChains_coeff, F.hocolimπ_coeff, zero_add]
  rfl

theorem hocolimMap_d {t : ∀ n, F.chains S n V →ₗ[k] F'.chains S' n V'}
    (ht : ∀ n x, F'.hocolimπ S' V' n (t (n + 1) (F.coeff S (n + 1) V x)) = 0)
    (hd : ∀ n y, F'.dChains S' n V' (t (n + 1) y) = t n (F.dChains S n V y)) (n : ℕ)
    (y : F.hocolimX S V (n + 1)) :
    F'.hocolimD S' V' n (hocolimMap t (n + 1) y) = hocolimMap t n (F.hocolimD S V n y) := by
  refine (hocolimD_π n _).trans ?_
  rw [LinearMap.comp_apply, hd, ← hocolimMap_π ht, ← map_neg]
  rfl

theorem hocolimHomotopy_zero {t t' : ∀ n, F.chains S n V →ₗ[k] F'.chains S' n V'}
    {K : ∀ n, F.chains S n V →ₗ[k] F'.chains S' (n + 1) V'}
    (hK : ∀ n x, F'.hocolimπ S' V' n (K n (F.coeff S n V x)) = 0)
    (hd : ∀ n y, F'.dChains S' (n + 1) V' (K (n + 1) y) + K n (F.dChains S n V y) =
      t (n + 1) y - t' (n + 1) y) (y : F.hocolimX S V 0) :
    F'.hocolimD S' V' 0 (hocolimHomotopy K 0 y) = hocolimMap t 0 y - hocolimMap t' 0 y := by
  have h := congrArg (F'.hocolimπ S' V' 0) (hd 0 (F.hocolimι S V 0 y))
  rw [F.dChains_ι_zero, map_add, hK, add_zero, map_sub] at h
  refine .trans ?_ h
  rw [hocolimHomotopy, LinearMap.neg_apply, map_neg]
  exact (congrArg _ (hocolimD_π 0 _)).trans (neg_neg _)

theorem hocolimHomotopy_succ {t t' : ∀ n, F.chains S n V →ₗ[k] F'.chains S' n V'}
    {K : ∀ n, F.chains S n V →ₗ[k] F'.chains S' (n + 1) V'}
    (hK : ∀ n x, F'.hocolimπ S' V' n (K n (F.coeff S n V x)) = 0)
    (hd : ∀ n y, F'.dChains S' (n + 1) V' (K (n + 1) y) + K n (F.dChains S n V y) =
      t (n + 1) y - t' (n + 1) y) (n : ℕ) (y : F.hocolimX S V (n + 1)) :
    F'.hocolimD S' V' (n + 1) (hocolimHomotopy K (n + 1) y) +
      hocolimHomotopy K n (F.hocolimD S V n y) =
        hocolimMap t (n + 1) y - hocolimMap t' (n + 1) y := by
  have h := congrArg (F'.hocolimπ S' V' (n + 1)) (hd (n + 1) (F.hocolimι S V (n + 1) y))
  rw [F.dChains_ι, map_add, map_sub, map_sub, hK, zero_sub, map_sub] at h
  refine .trans ?_ h
  rw [hocolimHomotopy, LinearMap.neg_apply, map_neg]
  refine congrArg₂ (· + ·) ((congrArg _ (hocolimD_π (n + 1) _)).trans (neg_neg _)) rfl

end Induced

section Functoriality

variable {P' : Type v'} [Preorder P']

/-- A natural map of functors over a monotone map. -/
structure CoefficientsHom (F : Coefficients.{u, v, w} k P) (F' : Coefficients.{u, v', w'} k P')
    (f : P →o P') where
  /-- The maps of the values. -/
  app : ∀ (n : ℕ) (p : P), F.X n p →ₗ[k] F'.X n (f p)
  res_app : ∀ (n : ℕ) {p q : P} (h : p ≤ q) (x : F.X n p),
    F'.res n (f.monotone h) (app n p x) = app n q (F.res n h x)
  d_app : ∀ (n : ℕ) (p : P) (x : F.X (n + 1) p),
    F'.d n (f p) (app (n + 1) p x) = app n p (F.d n p x)

namespace CoefficientsHom

variable {F : Coefficients.{u, v, w} k P} {F' : Coefficients.{u, v', w'} k P'} {f : P →o P'}
  (φ : CoefficientsHom F F' f) {S : Set P} {S' : Set P'} (hS : ∀ p ∈ S, f p ∈ S')

/-- The map of the chains. -/
def chains : ∀ (n : ℕ) (p : P), F.chains S n p →ₗ[k] F'.chains S' n (f p)
  | 0, p => φ.app 0 p
  | n + 1, p => F.desc (F'.coeff S' (n + 1) (f p) ∘ₗ φ.app (n + 1) p)
      fun q hq hqp => F'.cons n (hS q hq) (f.monotone hqp) ∘ₗ chains n q

@[simp]
theorem chains_coeff (n : ℕ) (p : P) (x : F.X n p) :
    φ.chains hS n p (F.coeff S n p x) = F'.coeff S' n (f p) (φ.app n p x) := by
  cases n with
  | zero => rfl
  | succ n => rw [chains, F.desc_coeff]; rfl

@[simp]
theorem chains_cons (n : ℕ) {p q : P} (hq : q ∈ S) (hqp : q ≤ p) (y : F.chains S n q) :
    φ.chains hS (n + 1) p (F.cons n hq hqp y) =
      F'.cons n (hS q hq) (f.monotone hqp) (φ.chains hS n q y) := by
  rw [chains, F.desc_cons]
  rfl

theorem res_chains (n : ℕ) {p q : P} (h : p ≤ q) (y : F.chains S n p) :
    F'.resChains S' n (f.monotone h) (φ.chains hS n p y) =
      φ.chains hS n q (F.resChains S n h y) := by
  cases n with
  | zero => exact φ.res_app 0 h y
  | succ n =>
    refine LinearMap.congr_fun (f := F'.resChains S' (n + 1) (f.monotone h) ∘ₗ
      φ.chains hS (n + 1) p) (g := φ.chains hS (n + 1) q ∘ₗ F.resChains S (n + 1) h)
      (F.hom_ext (fun x => ?_) fun r hr hrp y => ?_) y
    · simpa using congrArg _ (φ.res_app (n + 1) h x)
    · simp

theorem d_chains (n : ℕ) (p : P) (y : F.chains S (n + 1) p) :
    F'.dChains S' n (f p) (φ.chains hS (n + 1) p y) = φ.chains hS n p (F.dChains S n p y) := by
  induction n generalizing p with
  | zero =>
    refine LinearMap.congr_fun (f := F'.dChains S' 0 (f p) ∘ₗ φ.chains hS 1 p)
      (g := φ.chains hS 0 p ∘ₗ F.dChains S 0 p)
      (F.hom_ext (fun x => ?_) fun r hr hrp y => ?_) y
    · simp [φ.d_app]
    · simpa using φ.res_chains hS 0 hrp y
  | succ n ih =>
    refine LinearMap.congr_fun (f := F'.dChains S' (n + 1) (f p) ∘ₗ φ.chains hS (n + 2) p)
      (g := φ.chains hS (n + 1) p ∘ₗ F.dChains S (n + 1) p)
      (F.hom_ext (fun x => ?_) fun r hr hrp y => ?_) y
    · simp [φ.d_app]
    · simpa [ih] using φ.res_chains hS (n + 1) hrp y

end CoefficientsHom

end Functoriality

section Equivalence

variable {P' : Type v} [Preorder P'] {F : Coefficients.{u, v, w} k P}
  {F' : Coefficients.{u, v, w} k P'} {S : Set P} {S' : Set P'} {V : P} {V' : P'}

/-- The map of the homotopy colimits induced by a map of the resolutions that preserves the
coefficients. -/
def hocolimHom (t : ∀ n, F.chains S n V →ₗ[k] F'.chains S' n V')
    (ht : ∀ n x, F'.hocolimπ S' V' n (t (n + 1) (F.coeff S (n + 1) V x)) = 0)
    (hd : ∀ n y, F'.dChains S' n V' (t (n + 1) y) = t n (F.dChains S n V y)) :
    F.hocolim S V ⟶ F'.hocolim S' V' :=
  homMk (hocolimMap t) (hocolimMap_d ht hd)

/-- Homotopic maps of the resolutions induce homotopic maps of the homotopy colimits. -/
theorem homotopy_hocolimHom {t t' : ∀ n, F.chains S n V →ₗ[k] F'.chains S' n V'}
    (ht : ∀ n x, F'.hocolimπ S' V' n (t (n + 1) (F.coeff S (n + 1) V x)) = 0)
    (hd : ∀ n y, F'.dChains S' n V' (t (n + 1) y) = t n (F.dChains S n V y))
    (ht' : ∀ n x, F'.hocolimπ S' V' n (t' (n + 1) (F.coeff S (n + 1) V x)) = 0)
    (hd' : ∀ n y, F'.dChains S' n V' (t' (n + 1) y) = t' n (F.dChains S n V y))
    {K : ∀ n, F.chains S n V →ₗ[k] F'.chains S' (n + 1) V'}
    (hK : ∀ n x, F'.hocolimπ S' V' n (K n (F.coeff S n V x)) = 0)
    (h : ∀ n y, F'.dChains S' (n + 1) V' (K (n + 1) y) + K n (F.dChains S n V y) =
      t (n + 1) y - t' (n + 1) y) :
    Nonempty (Homotopy (hocolimHom t ht hd) (hocolimHom t' ht' hd')) :=
  ⟨homotopyMk _ _ (hocolimHomotopy K) (hocolimHomotopy_zero hK h) (hocolimHomotopy_succ hK h)⟩

/-- Maps of the resolutions that are inverse up to homotopy induce homotopy equivalences of the
homotopy colimits. -/
theorem exists_homotopyEquiv_hocolimHom {t : ∀ n, F.chains S n V →ₗ[k] F'.chains S' n V'}
    (ht : ∀ n x, F'.hocolimπ S' V' n (t (n + 1) (F.coeff S (n + 1) V x)) = 0)
    (hd : ∀ n y, F'.dChains S' n V' (t (n + 1) y) = t n (F.dChains S n V y))
    {t' : ∀ n, F'.chains S' n V' →ₗ[k] F.chains S n V}
    (ht' : ∀ n x, F.hocolimπ S V n (t' (n + 1) (F'.coeff S' (n + 1) V' x)) = 0)
    (hd' : ∀ n y, F.dChains S n V (t' (n + 1) y) = t' n (F'.dChains S' n V' y))
    {K : ∀ n, F.chains S n V →ₗ[k] F.chains S (n + 1) V}
    (hK : ∀ n x, F.hocolimπ S V n (K n (F.coeff S n V x)) = 0)
    (h : ∀ n y, F.dChains S (n + 1) V (K (n + 1) y) + K n (F.dChains S n V y) =
      t' (n + 1) (t (n + 1) y) - y)
    {K' : ∀ n, F'.chains S' n V' →ₗ[k] F'.chains S' (n + 1) V'}
    (hK' : ∀ n x, F'.hocolimπ S' V' n (K' n (F'.coeff S' n V' x)) = 0)
    (h' : ∀ n y, F'.dChains S' (n + 1) V' (K' (n + 1) y) + K' n (F'.dChains S' n V' y) =
      t (n + 1) (t' (n + 1) y) - y) :
    ∃ e : HomotopyEquiv (F.hocolim S V) (F'.hocolim S' V'), e.hom = hocolimHom t ht hd :=
  ⟨⟨hocolimHom t ht hd, hocolimHom t' ht' hd', homotopyMk _ _ (hocolimHomotopy K)
      (fun y => (hocolimHomotopy_zero (t := fun n => t' n ∘ₗ t n) (t' := fun _ => LinearMap.id)
        hK h y).trans (congrArg (· - y) (hocolimMap_π ht' 0 _).symm))
      fun n y => (hocolimHomotopy_succ (t := fun n => t' n ∘ₗ t n) (t' := fun _ => LinearMap.id)
        hK h n y).trans (congrArg (· - y) (hocolimMap_π ht' (n + 1) _).symm),
    homotopyMk _ _ (hocolimHomotopy K')
      (fun y => (hocolimHomotopy_zero (t := fun n => t n ∘ₗ t' n) (t' := fun _ => LinearMap.id)
        hK' h' y).trans (congrArg (· - y) (hocolimMap_π ht 0 _).symm))
      fun n y => (hocolimHomotopy_succ (t := fun n => t n ∘ₗ t' n) (t' := fun _ => LinearMap.id)
        hK' h' n y).trans (congrArg (· - y) (hocolimMap_π ht (n + 1) _).symm)⟩, rfl⟩

end Equivalence

section Laws

variable {P' : Type v} [Preorder P'] {P'' : Type v} [Preorder P'']
  {F : Coefficients.{u, v, w} k P} {F' : Coefficients.{u, v, w} k P'}
  {F'' : Coefficients.{u, v, w} k P''} {f : P →o P'} {f' : P' →o P''}

namespace CoefficientsHom

/-- The map of the resolutions at given elements. -/
def chainsAt (φ : CoefficientsHom F F' f) {S : Set P} {S' : Set P'} (hS : ∀ p ∈ S, f p ∈ S')
    {V : P} {V' : P'} (hV : f V ≤ V') (n : ℕ) : F.chains S n V →ₗ[k] F'.chains S' n V' :=
  F'.resChains S' n hV ∘ₗ φ.chains hS n V

theorem hocolimπ_chainsAt_coeff (φ : CoefficientsHom F F' f) {S : Set P} {S' : Set P'}
    (hS : ∀ p ∈ S, f p ∈ S') {V : P} {V' : P'} (hV : f V ≤ V') (n : ℕ) (x : F.X (n + 1) V) :
    F'.hocolimπ S' V' n (φ.chainsAt hS hV (n + 1) (F.coeff S (n + 1) V x)) = 0 := by
  rw [chainsAt, LinearMap.comp_apply, chains_coeff, F'.resChains_coeff, F'.hocolimπ_coeff]

/-- **Functoriality** of the homotopy colimit. -/
def hocolim (φ : CoefficientsHom F F' f) {S : Set P} {S' : Set P'} (hS : ∀ p ∈ S, f p ∈ S')
    {V : P} {V' : P'} (hV : f V ≤ V') : F.hocolim S V ⟶ F'.hocolim S' V' :=
  hocolimHom (φ.chainsAt hS hV) (φ.hocolimπ_chainsAt_coeff hS hV) fun n y => by
    rw [chainsAt, LinearMap.comp_apply, F'.dChains_res, φ.d_chains]
    rfl

variable (F) in
/-- The identity. -/
def id : CoefficientsHom F F OrderHom.id where
  app _ _ := LinearMap.id
  res_app _ _ _ _ _ := rfl
  d_app _ _ _ := rfl

/-- The composite of natural maps. -/
def comp (φ : CoefficientsHom F F' f) (ψ : CoefficientsHom F' F'' f') :
    CoefficientsHom F F'' (f'.comp f) where
  app n p := ψ.app n (f p) ∘ₗ φ.app n p
  res_app n _ _ h x := (ψ.res_app n (f.monotone h) _).trans (congrArg _ (φ.res_app n h x))
  d_app n p x := (ψ.d_app n (f p) _).trans (congrArg _ (φ.d_app n p x))

variable {S : Set P} {S' : Set P'} {S'' : Set P''} {V : P} {V' : P'} {V'' : P''}

theorem chains_congr {g : P →o P'} (φ : CoefficientsHom F F' f) (ψ : CoefficientsHom F F' g)
    (hS : ∀ p ∈ S, f p ∈ S') (hS' : ∀ p ∈ S, g p ∈ S') (h : ∀ p, f p = g p)
    (hφ : ∀ n p x, F'.res n (h p).le (φ.app n p x) = ψ.app n p x) (n : ℕ) (p : P)
    (y : F.chains S n p) : F'.resChains S' n (h p).le (φ.chains hS n p y) = ψ.chains hS' n p y := by
  obtain rfl : f = g := OrderHom.ext _ _ (funext h)
  obtain rfl : φ = ψ := by
    have h' : φ.app = ψ.app := by
      funext n p
      exact LinearMap.ext fun x => (F'.res_self n _ _).symm.trans (hφ n p x)
    cases φ; cases ψ; cases h'; rfl
  exact F'.resChains_self _ _ _

theorem chains_id (hS : ∀ p ∈ S, (OrderHom.id p : P) ∈ S) (n : ℕ) (p : P) (y : F.chains S n p) :
    (id F).chains hS n p y = y := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    refine LinearMap.congr_fun (f := (id F).chains hS (n + 1) p) (g := LinearMap.id)
      (F.hom_ext (fun x => ?_) fun r hr hrp y => ?_) y
    · exact (id F).chains_coeff hS (n + 1) p x
    · exact ((id F).chains_cons hS n hr hrp y).trans (congrArg _ (ih r y))

theorem chains_comp (φ : CoefficientsHom F F' f) (ψ : CoefficientsHom F' F'' f')
    (hS : ∀ p ∈ S, f p ∈ S') (hS' : ∀ p ∈ S', f' p ∈ S'')
    (hS'' : ∀ p ∈ S, f'.comp f p ∈ S'') (n : ℕ) (p : P) (y : F.chains S n p) :
    (φ.comp ψ).chains hS'' n p y = ψ.chains hS' n (f p) (φ.chains hS n p y) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    refine LinearMap.congr_fun (f := (φ.comp ψ).chains hS'' (n + 1) p)
      (g := ψ.chains hS' (n + 1) (f p) ∘ₗ φ.chains hS (n + 1) p)
      (F.hom_ext (fun x => ?_) fun r hr hrp y => ?_) y
    · exact ((φ.comp ψ).chains_coeff hS'' (n + 1) p x).trans
        ((congrArg _ (φ.chains_coeff hS (n + 1) p x)).trans
          (ψ.chains_coeff hS' (n + 1) (f p) _)).symm
    · exact ((φ.comp ψ).chains_cons hS'' n hr hrp y).trans ((congrArg _ (ih r y)).trans
        ((congrArg _ (φ.chains_cons hS n hr hrp y)).trans
          (ψ.chains_cons hS' n (hS r hr) (f.monotone hrp) _)).symm)

theorem chainsAt_comp (φ : CoefficientsHom F F' f) (ψ : CoefficientsHom F' F'' f')
    (hS : ∀ p ∈ S, f p ∈ S') (hS' : ∀ p ∈ S', f' p ∈ S'') (hS'' : ∀ p ∈ S, f'.comp f p ∈ S'')
    (hV : f V ≤ V') (hV' : f' V' ≤ V'') (hV'' : f'.comp f V ≤ V'') (n : ℕ) (y : F.chains S n V) :
    (φ.comp ψ).chainsAt hS'' hV'' n y = ψ.chainsAt hS' hV' n (φ.chainsAt hS hV n y) :=
  calc F''.resChains S'' n hV'' ((φ.comp ψ).chains hS'' n V y)
    _ = F''.resChains S'' n hV'' (ψ.chains hS' n (f V) (φ.chains hS n V y)) :=
      congrArg _ (chains_comp φ ψ hS hS' hS'' n V y)
    _ = F''.resChains S'' n hV' (F''.resChains S'' n (f'.monotone hV) _) :=
      (F''.resChains_res n _ _ _).symm
    _ = _ := congrArg _ (ψ.res_chains hS' n hV _)

theorem hocolim_id (hS : ∀ p ∈ S, (OrderHom.id p : P) ∈ S) (hV : OrderHom.id V ≤ V) :
    (id F).hocolim hS hV = 𝟙 (F.hocolim S V) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  exact congrArg (F.hocolimπ S V n) ((F.resChains_self _ _ _).trans (chains_id hS (n + 1) V _))

theorem hocolim_comp (φ : CoefficientsHom F F' f) (ψ : CoefficientsHom F' F'' f')
    (hS : ∀ p ∈ S, f p ∈ S') (hS' : ∀ p ∈ S', f' p ∈ S'') (hS'' : ∀ p ∈ S, f'.comp f p ∈ S'')
    (hV : f V ≤ V') (hV' : f' V' ≤ V'') (hV'' : f'.comp f V ≤ V'') :
    (φ.comp ψ).hocolim hS'' hV'' = φ.hocolim hS hV ≫ ψ.hocolim hS' hV' := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  refine .trans ?_ (hocolimMap_π (ψ.hocolimπ_chainsAt_coeff hS' hV') n _).symm
  exact congrArg (F''.hocolimπ S'' V'' n) (chainsAt_comp φ ψ hS hS' hS'' hV hV' hV'' (n + 1)
    (F.hocolimι S V n y))

theorem hocolim_congr {g : P →o P'} (φ : CoefficientsHom F F' f) (ψ : CoefficientsHom F F' g)
    (hS : ∀ p ∈ S, f p ∈ S') (hS' : ∀ p ∈ S, g p ∈ S') (h : ∀ p, f p = g p)
    (hφ : ∀ n p x, F'.res n (h p).le (φ.app n p x) = ψ.app n p x) (hV : f V ≤ V')
    (hV' : g V ≤ V') : φ.hocolim hS hV = ψ.hocolim hS' hV' := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  refine congrArg (F'.hocolimπ S' V' n) ?_
  exact (F'.resChains_res (n + 1) (h V).le hV' _).symm.trans
    (congrArg (F'.resChains S' (n + 1) hV') (chains_congr φ ψ hS hS' h hφ (n + 1) V _))

end CoefficientsHom

end Laws

section Equivalences

variable (F : Coefficients.{u, v, w} k P) {S T : Set P} {V : P}

/-- **The homotopy colimit of a functor over a large part** is its value. -/
theorem exists_homotopyEquiv_augmentation (h : ContractsBelow (F.resolution S) V ⊤) :
    ∃ e : HomotopyEquiv (F.hocolim S V) (F.complex V), e.hom = F.augmentation S V := by
  obtain ⟨h, h0, h1⟩ := h
  let hV : ∀ n, F.chains S n V →ₗ[k] F.chains S (n + 1) V := h
  have h0 (x : F.chains S 0 V) : F.dChains S 0 V (hV 0 x) = x := h0 (by simp) x
  have h1 (n : ℕ) (x : F.chains S (n + 1) V) :
    F.dChains S (n + 1) V (hV (n + 1) x) + hV n (F.dChains S n V x) = x := h1 n (by simp) x
  let K (n : ℕ) : F.X n V →ₗ[k] F.X (n + 1) V := F.coeffPart S V (n + 1) ∘ₗ hV n ∘ₗ F.coeff S n V
  let σ (n : ℕ) : F.X n V →ₗ[k] F.hocolimX S V n := F.hocolimπ S V n ∘ₗ hV n ∘ₗ F.coeff S n V
  let H (n : ℕ) : F.hocolimX S V n →ₗ[k] F.hocolimX S V (n + 1) :=
    F.hocolimπ S V (n + 1) ∘ₗ hV (n + 1) ∘ₗ F.hocolimι S V n
  have hσ (n : ℕ) (x : F.X (n + 1) V) : F.hocolimD S V n (σ (n + 1) x) = σ n (F.d n V x) := by
    have h := congrArg (F.hocolimπ S V n) (h1 n (F.coeff S (n + 1) V x))
    rw [map_add, F.hocolimπ_coeff, F.dChains_coeff, add_eq_zero_iff_neg_eq, ← hocolimD_π] at h
    exact h
  have hK0 (x : F.X 0 V) : F.hocolimε S V 0 (σ 0 x) = x - F.d 0 V (K 0 x) := by
    have h := congrArg (F.coeffPart S V 0) (h0 (F.coeff S 0 V x))
    rw [F.coeffPart_d, F.coeffPart_coeff] at h
    exact eq_sub_of_add_eq' h
  have hK1 (n : ℕ) (x : F.X (n + 1) V) : F.hocolimε S V (n + 1) (σ (n + 1) x) =
      x - (F.d (n + 1) V (K (n + 1) x) + K n (F.d n V x)) := by
    have h := congrArg (F.coeffPart S V (n + 1)) (h1 n (F.coeff S (n + 1) V x))
    rw [map_add, F.coeffPart_d, F.coeffPart_coeff, F.dChains_coeff, add_right_comm] at h
    exact eq_sub_of_add_eq' h
  have hH0 (y : F.hocolimX S V 0) : F.hocolimD S V 0 (H 0 y) = σ 0 (F.hocolimε S V 0 y) - y := by
    have h := congrArg (F.hocolimπ S V 0) (h1 0 (F.hocolimι S V 0 y))
    rw [map_add, F.dChains_ι_zero, F.hocolimπ_ι] at h
    exact eq_sub_of_add_eq ((congrArg (· + y) (hocolimD_π 0 _)).trans (neg_add_eq_of_eq_add h.symm))
  have hH1 (n : ℕ) (y : F.hocolimX S V (n + 1)) : F.hocolimD S V (n + 1) (H (n + 1) y) +
      H n (F.hocolimD S V n y) = σ (n + 1) (F.hocolimε S V (n + 1) y) - y := by
    have h := congrArg (F.hocolimπ S V (n + 1)) (h1 (n + 1) (F.hocolimι S V (n + 1) y))
    rw [map_add, F.dChains_ι, F.hocolimπ_ι, map_sub, map_sub, add_sub_assoc',
      sub_eq_iff_eq_add] at h
    refine eq_sub_of_add_eq ((congrArg (· + _ + y) (hocolimD_π (n + 1) _)).trans ?_)
    rw [add_assoc, add_comm _ y]
    exact neg_add_eq_of_eq_add h.symm
  have hK0' (x : F.X 0 V) : F.d 0 V (-K 0 x) = F.hocolimε S V 0 (σ 0 x) - x := by
    rw [hK0, sub_sub_cancel_left, map_neg]
  have hK1' (n : ℕ) (x : F.X (n + 1) V) : F.d (n + 1) V (-K (n + 1) x) + -K n (F.d n V x) =
      F.hocolimε S V (n + 1) (σ (n + 1) x) - x := by
    rw [hK1, sub_sub_cancel_left, neg_add, map_neg]
  exact ⟨⟨F.augmentation S V, homMk σ hσ, homotopyMk _ _ H hH0 hH1,
    homotopyMk _ _ (fun n => -K n) hK0' hK1'⟩, rfl⟩

/-- **The homotopy colimits over two parts.** If the functor is the homotopy colimit of its values
on `S` at each element of `T`, then its homotopy colimits over `S` and `T` are equivalent. -/
theorem exists_homotopyEquiv_subset (hST : S ⊆ T)
    (h : ∀ q ∈ T, q ≤ V → ContractsBelow (F.resolution S) q ⊤) :
    ∃ e : HomotopyEquiv (F.hocolim S V) (F.hocolim T V),
      e.hom = (CoefficientsHom.id F).hocolim hST le_rfl := by
  let i : Set.Iic V →o P := OrderHom.Subtype.val (Set.Iic V)
  have hU : ∀ T : Set P, ∀ ⦃p q : P⦄, p ∈ Set.Iic V → q ∈ T → q ≤ p → q ∈ Set.Iic V :=
    fun _ _ _ hp _ hq => hq.trans hp
  obtain ⟨r, hr⟩ := exists_naturalMap (F := F) (f := i) (G := F.resolution S) (m := ⊤) (hU T)
    (fun n p => F.coeff S n p) (fun n p q h x => F.resChains_coeff n h x)
    (fun n p x => F.dChains_coeff n x) fun q hq => h q hq q.2
  let j : NaturalMap F S i (F.resolution T) ⊤ :=
    ⟨fun n p => (CoefficientsHom.id F).chains hST n p,
      fun n _ _ h => (CoefficientsHom.id F).res_chains hST n h,
      fun n _ p => (CoefficientsHom.id F).d_chains hST n p⟩
  have hj (n p x) : j.toFun n p (F.coeff S n p x) = F.coeff T n p x :=
    (CoefficientsHom.id F).chains_coeff hST n p x
  obtain ⟨K, K0, -, K1⟩ := exists_homotopy (F := F) (f := i) (G := F.resolution S) (m := ⊤) (hU S)
    ⟨fun n p => r.toFun n p ∘ₗ j.toFun n p, fun n p q h y => (r.res_apply n p q h _).trans
      (congrArg _ (j.res_apply n p q h y)), fun n hn p y =>
      (r.d_apply n hn p _).trans (congrArg _ (j.d_apply n hn p y))⟩
    ⟨fun n p => LinearMap.id, fun n p q h y => rfl, fun n _ p y => rfl⟩
    (fun n p x => (congrArg _ (hj n p x)).trans (hr n p x))
    fun q hq => contractsBelow_of_mem F hq _
  obtain ⟨K', K0', -, K1'⟩ := exists_homotopy (F := F) (f := i) (G := F.resolution T) (m := ⊤)
    (hU T)
    ⟨fun n p => j.toFun n p ∘ₗ r.toFun n p, fun n p q h y => (j.res_apply n p q h _).trans
      (congrArg _ (r.res_apply n p q h y)), fun n hn p y =>
      (j.d_apply n hn p _).trans (congrArg _ (r.d_apply n hn p y))⟩
    ⟨fun n p => LinearMap.id, fun n p q h y => rfl, fun n _ p y => rfl⟩
    (fun n p x => (congrArg _ (hr n p x)).trans (hj n p x))
    fun q hq => contractsBelow_of_mem F hq _
  let rV (n : ℕ) : F.chains T n V →ₗ[k] F.chains S n V := r.toFun n ⊤
  have ht (n : ℕ) (y : F.chains S n V) :
      (CoefficientsHom.id F).chainsAt hST le_rfl n y = j.toFun n ⊤ y := F.resChains_self n _ _
  exact exists_homotopyEquiv_hocolimHom (t := (CoefficientsHom.id F).chainsAt hST le_rfl)
    (t' := rV) _ _
    (fun n x => (congrArg _ (hr (n + 1) ⊤ x)).trans (F.hocolimπ_coeff n x))
    (fun n y => r.d_apply n (ENat.natCast_lt_top n) ⊤ y)
    (K := fun n => K n ⊤) (fun n x => (congrArg _ (K0 n ⊤ x)).trans (map_zero _))
    (fun n y => (K1 n (ENat.natCast_lt_top n) ⊤ y).trans
      (congrArg (rV (n + 1) · - y) (ht (n + 1) y).symm))
    (K' := fun n => K' n ⊤) (fun n x => (congrArg _ (K0' n ⊤ x)).trans (map_zero _))
    fun n y => (K1' n (ENat.natCast_lt_top n) ⊤ y).trans (congrArg (· - y) (ht (n + 1) _).symm)

end Equivalences

end FurtherProofs.BlobAction

end
