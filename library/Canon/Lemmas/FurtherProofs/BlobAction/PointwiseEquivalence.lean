/-
Pointwise homotopy equivalences induce homotopy equivalences of homotopy colimits.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.HomotopyColimit

/-!
# Pointwise equivalences of functors on preorders

Let `α : F ⟶ F'` be a natural map of functors on a preorder such that for each element of `S`, the
value of `F'` is a deformation retract of the value of `F`, not necessarily in a natural way.  Then
the homotopy colimits of `F` and `F'` over `S` are homotopy equivalent.

The proof compares both with the cone of the map from the homotopy colimit of `F` over the elements
of `S` below `p` to `F' p`.  As a functor of `p`, it is contractible on `S`, so that the resolutions
of `F` and `F'` have natural maps to it, which are unique up to homotopy.

## Main definitions

* `FurtherProofs.BlobAction.CoefficientsHom.cone`: this cone.
* `FurtherProofs.BlobAction.CoefficientsHom.IsRetractionAt`: the value of `F'` is a deformation
  retract of the value of `F`.

## Main results

* `FurtherProofs.BlobAction.CoefficientsHom.exists_homotopyEquiv_of_isRetractionAt`.
-/

open CategoryTheory

noncomputable section

universe u v w

namespace FurtherProofs.BlobAction

variable {k : Type u} [CommRing k] {P : Type v} [Preorder P]

namespace Coefficients

variable (F : Coefficients.{u, v, w} k P) {S : Set P}

theorem coeffPart_res (n : ℕ) {p q : P} (h : p ≤ q) (z : F.chains S n p) :
    F.coeffPart S q n (F.resChains S n h z) = F.res n h (F.coeffPart S p n z) := by
  cases n with
  | zero => rfl
  | succ n =>
    refine LinearMap.congr_fun (f := F.coeffPart S q (n + 1) ∘ₗ F.resChains S (n + 1) h)
      (g := F.res (n + 1) h ∘ₗ F.coeffPart S p (n + 1))
      (F.hom_ext (fun x => ?_) fun r hr hrp y => ?_) z
    · simp
    · rw [LinearMap.comp_apply, F.resChains_cons]
      exact (map_zero (F.res (n + 1) h)).symm

/-- Homotopy colimits below an element and below a larger one. -/
def hocolimRes (S : Set P) (n : ℕ) {p q : P} (h : p ≤ q) :
    F.hocolimX S p n →ₗ[k] F.hocolimX S q n :=
  hocolimMap (fun n => F.resChains S n h) n

theorem hocolimπ_res_coeff {p q : P} (h : p ≤ q) (n : ℕ) (x : F.X (n + 1) p) :
    F.hocolimπ S q n (F.resChains S (n + 1) h (F.coeff S (n + 1) p x)) = 0 := by
  rw [F.resChains_coeff, F.hocolimπ_coeff]

theorem hocolimRes_π (n : ℕ) {p q : P} (h : p ≤ q) (z : F.chains S (n + 1) p) :
    F.hocolimRes S n h (F.hocolimπ S p n z) = F.hocolimπ S q n (F.resChains S (n + 1) h z) :=
  hocolimMap_π (F.hocolimπ_res_coeff h) n z

theorem hocolimRes_self (n : ℕ) {p : P} (h : p ≤ p) (y : F.hocolimX S p n) :
    F.hocolimRes S n h y = y :=
  congrArg (F.hocolimπ S p n) (F.resChains_self (n + 1) h _)

theorem hocolimRes_res (n : ℕ) {p q r : P} (h : p ≤ q) (h' : q ≤ r) (y : F.hocolimX S p n) :
    F.hocolimRes S n h' (F.hocolimRes S n h y) = F.hocolimRes S n (h.trans h') y :=
  (F.hocolimRes_π n h' _).trans (congrArg (F.hocolimπ S r n) (F.resChains_res (n + 1) h h' _))

theorem hocolimD_res (n : ℕ) {p q : P} (h : p ≤ q) (y : F.hocolimX S p (n + 1)) :
    F.hocolimD S q n (F.hocolimRes S (n + 1) h y) = F.hocolimRes S n h (F.hocolimD S p n y) :=
  hocolimMap_d (F.hocolimπ_res_coeff h) (fun n => F.dChains_res n h) n y

theorem resChains_ι (n : ℕ) {p q : P} (h : p ≤ q) (y : F.hocolimX S p n) :
    F.resChains S (n + 1) h (F.hocolimι S p n y) = F.hocolimι S q n (F.hocolimRes S n h y) := by
  refine (F.coeff_add_ι n _).symm.trans ?_
  rw [F.coeffPart_res, F.coeffPart_ι, map_zero, map_zero, zero_add]
  rfl

theorem chains_ext {M : Type*} [AddCommGroup M] [Module k M] {n : ℕ} {p : P}
    {f g : F.chains S (n + 1) p →ₗ[k] M}
    (h : ∀ x, f (F.coeff S (n + 1) p x) = g (F.coeff S (n + 1) p x))
    (h' : ∀ y, f (F.hocolimι S p n y) = g (F.hocolimι S p n y)) : f = g :=
  LinearMap.ext fun z => by rw [← F.coeff_add_ι n z, map_add, map_add, h, h']

theorem hocolimε_res (n : ℕ) {p q : P} (h : p ≤ q) (y : F.hocolimX S p n) :
    F.hocolimε S q n (F.hocolimRes S n h y) = F.res n h (F.hocolimε S p n y) := by
  have h₁ := F.coeffPart_d n (F.resChains S (n + 1) h (F.hocolimι S p n y))
  rw [F.coeffPart_res, F.coeffPart_ι, map_zero, map_zero, zero_add, F.dChains_res,
    F.coeffPart_res] at h₁
  exact h₁.symm

end Coefficients

namespace CoefficientsHom

section Cone

variable (F F' : Coefficients.{u, v, w} k P) (S : Set P)

/-- The values of `F'`, together with the chains of `S` with coefficients in `F`. -/
def coneX : ℕ → P → ModuleCat.{max v w} k
  | 0, p => F'.X 0 p
  | n + 1, p => ModuleCat.of k (F'.X (n + 1) p × F.hocolimX S p n)

/-- The values of `F'`. -/
def coneCoeff : ∀ (n : ℕ) (p : P), F'.X n p →ₗ[k] coneX F F' S n p
  | 0, _ => LinearMap.id
  | _ + 1, _ => LinearMap.inl k _ _

/-- The chains of `S`. -/
def coneTail (n : ℕ) (p : P) : F.hocolimX S p n →ₗ[k] coneX F F' S (n + 1) p :=
  LinearMap.inr k (F'.X (n + 1) p) (F.hocolimX S p n)

section

variable {F F' S} {M : Type*} [AddCommGroup M] [Module k M] {n : ℕ} {p : P}

/-- Linear maps on the cone. -/
def coneDesc (f : F'.X (n + 1) p →ₗ[k] M) (g : F.hocolimX S p n →ₗ[k] M) :
    coneX F F' S (n + 1) p →ₗ[k] M :=
  LinearMap.coprod f g

@[simp]
theorem coneDesc_coeff (f : F'.X (n + 1) p →ₗ[k] M) (g : F.hocolimX S p n →ₗ[k] M)
    (x : F'.X (n + 1) p) : coneDesc f g (coneCoeff F F' S (n + 1) p x) = f x :=
  LinearMap.congr_fun (LinearMap.coprod_inl f g) x

@[simp]
theorem coneDesc_tail (f : F'.X (n + 1) p →ₗ[k] M) (g : F.hocolimX S p n →ₗ[k] M)
    (y : F.hocolimX S p n) : coneDesc f g (coneTail F F' S n p y) = g y :=
  LinearMap.congr_fun (LinearMap.coprod_inr f g) y

theorem cone_ext {f g : coneX F F' S (n + 1) p →ₗ[k] M}
    (h : ∀ x, f (coneCoeff F F' S (n + 1) p x) = g (coneCoeff F F' S (n + 1) p x))
    (h' : ∀ y, f (coneTail F F' S n p y) = g (coneTail F F' S n p y)) : f = g :=
  LinearMap.prod_ext (LinearMap.ext h) (LinearMap.ext h')

end

/-- The values of the cone at larger elements. -/
def coneRes : ∀ (n : ℕ) {p q : P}, p ≤ q → (coneX F F' S n p →ₗ[k] coneX F F' S n q)
  | 0, _, _, h => F'.res 0 h
  | n + 1, _, q, h => coneDesc (coneCoeff F F' S (n + 1) q ∘ₗ F'.res (n + 1) h)
      (coneTail F F' S n q ∘ₗ F.hocolimRes S n h)

variable {F F'} (α : CoefficientsHom F F' OrderHom.id)

/-- The map of the values at an element. -/
def valueMap (n : ℕ) (p : P) : F.X n p →ₗ[k] F'.X n p := α.app n p

theorem res_valueMap (n : ℕ) {p q : P} (h : p ≤ q) (x : F.X n p) :
    F'.res n h (α.valueMap n p x) = α.valueMap n q (F.res n h x) := α.res_app n h x

theorem d_valueMap (n : ℕ) (p : P) (x : F.X (n + 1) p) :
    F'.d n p (α.valueMap (n + 1) p x) = α.valueMap n p (F.d n p x) := α.d_app n p x

/-- The differential of the cone. -/
def coneD : ∀ (n : ℕ) (p : P), coneX F F' S (n + 1) p →ₗ[k] coneX F F' S n p
  | 0, p => coneDesc (F'.d 0 p) (α.valueMap 0 p ∘ₗ F.hocolimε S p 0)
  | n + 1, p => coneDesc (coneCoeff F F' S (n + 1) p ∘ₗ F'.d (n + 1) p)
      (coneCoeff F F' S (n + 1) p ∘ₗ α.valueMap (n + 1) p ∘ₗ F.hocolimε S p (n + 1) -
        coneTail F F' S n p ∘ₗ F.hocolimD S p n)

variable {S}

@[simp]
theorem coneRes_coeff (n : ℕ) {p q : P} (h : p ≤ q) (x : F'.X n p) :
    coneRes F F' S n h (coneCoeff F F' S n p x) = coneCoeff F F' S n q (F'.res n h x) := by
  cases n with
  | zero => rfl
  | succ n => exact coneDesc_coeff _ _ x

@[simp]
theorem coneRes_tail (n : ℕ) {p q : P} (h : p ≤ q) (y : F.hocolimX S p n) :
    coneRes F F' S (n + 1) h (coneTail F F' S n p y) =
      coneTail F F' S n q (F.hocolimRes S n h y) :=
  coneDesc_tail _ _ y

@[simp]
theorem coneD_coeff (n : ℕ) (p : P) (x : F'.X (n + 1) p) :
    α.coneD S n p (coneCoeff F F' S (n + 1) p x) = coneCoeff F F' S n p (F'.d n p x) := by
  cases n with
  | zero => exact coneDesc_coeff _ _ x
  | succ n => exact coneDesc_coeff _ _ x

@[simp]
theorem coneD_tail_zero (p : P) (y : F.hocolimX S p 0) : α.coneD S 0 p (coneTail F F' S 0 p y) =
    coneCoeff F F' S 0 p (α.valueMap 0 p (F.hocolimε S p 0 y)) :=
  coneDesc_tail _ _ y

@[simp]
theorem coneD_tail_succ (n : ℕ) (p : P) (y : F.hocolimX S p (n + 1)) :
    α.coneD S (n + 1) p (coneTail F F' S (n + 1) p y) =
      coneCoeff F F' S (n + 1) p (α.valueMap (n + 1) p (F.hocolimε S p (n + 1) y)) -
        coneTail F F' S n p (F.hocolimD S p n y) :=
  coneDesc_tail _ _ y

variable (S)

/-- The **cone** of the map from the homotopy colimit of `F` below an element to the value of
`F'`. -/
def cone : Coefficients.{u, v, w} k P where
  X := coneX F F' S
  res := coneRes F F' S
  d := α.coneD S
  res_self n p h x := by
    cases n with
    | zero => exact F'.res_self 0 h x
    | succ n =>
      refine LinearMap.congr_fun (f := coneRes F F' S (n + 1) h) (g := LinearMap.id)
        (cone_ext (fun x => ?_) fun y => ?_) x
      · rw [coneRes_coeff, F'.res_self, LinearMap.id_apply]
      · rw [coneRes_tail, F.hocolimRes_self, LinearMap.id_apply]
  res_res n p q r h h' x := by
    cases n with
    | zero => exact F'.res_res 0 h h' x
    | succ n =>
      refine LinearMap.congr_fun (f := coneRes F F' S (n + 1) h' ∘ₗ coneRes F F' S (n + 1) h)
        (cone_ext (fun x => ?_) fun y => ?_) x
      · simp [F'.res_res]
      · simp [F.hocolimRes_res]
  d_res n p q h x := by
    refine LinearMap.congr_fun (f := α.coneD S n q ∘ₗ coneRes F F' S (n + 1) h)
      (g := coneRes F F' S n h ∘ₗ α.coneD S n p) (cone_ext (fun x => ?_) fun y => ?_) x
    · simp [F'.d_res]
    · cases n with
      | zero => simp [F.hocolimε_res, α.res_valueMap]
      | succ n => simp [F.hocolimε_res, α.res_valueMap, F.hocolimD_res]
  d_d n p x := by
    refine LinearMap.congr_fun (f := α.coneD S n p ∘ₗ α.coneD S (n + 1) p) (g := 0)
      (cone_ext (fun x => ?_) fun y => ?_) x
    · simp [F'.d_d]
    · cases n with
      | zero => simp [α.d_valueMap, F.hocolimε_D]
      | succ n => simp [α.d_valueMap, F.hocolimε_D, F.hocolimD_D]

/-- The map of the chains. -/
def chainsMap (n : ℕ) (p : P) : F.chains S n p →ₗ[k] F'.chains S n p :=
  α.chainsAt (S' := S) (fun _ h => h) (le_refl p) n

/-- The map of the resolution of `F` to the cone. -/
def toCone : ∀ (n : ℕ) (p : P), F.chains S n p →ₗ[k] coneX F F' S n p
  | 0, p => α.valueMap 0 p
  | n + 1, p => coneCoeff F F' S (n + 1) p ∘ₗ α.valueMap (n + 1) p ∘ₗ F.coeffPart S p (n + 1) +
      coneTail F F' S n p ∘ₗ F.hocolimπ S p n

/-- The map of the cone to the resolution of `F'`. -/
def fromCone : ∀ (n : ℕ) (p : P), coneX F F' S n p →ₗ[k] F'.chains S n p
  | 0, _ => LinearMap.id
  | n + 1, p => coneDesc (F'.coeff S (n + 1) p) (α.chainsMap S (n + 1) p ∘ₗ F.hocolimι S p n)

variable {S}

theorem chainsMap_apply (n : ℕ) (p : P) (y : F.chains S n p) :
    α.chainsMap S n p y = α.chains (fun _ h => h) n p y := F'.resChains_self n _ _

@[simp]
theorem chainsMap_coeff (n : ℕ) (p : P) (x : F.X n p) :
    α.chainsMap S n p (F.coeff S n p x) = F'.coeff S n p (α.valueMap n p x) :=
  (α.chainsMap_apply n p _).trans (α.chains_coeff _ n p x)

theorem res_chainsMap (n : ℕ) {p q : P} (h : p ≤ q) (y : F.chains S n p) :
    F'.resChains S n h (α.chainsMap S n p y) = α.chainsMap S n q (F.resChains S n h y) := by
  rw [chainsMap_apply, chainsMap_apply]
  exact α.res_chains _ n h y

theorem d_chainsMap (n : ℕ) (p : P) (y : F.chains S (n + 1) p) :
    F'.dChains S n p (α.chainsMap S (n + 1) p y) = α.chainsMap S n p (F.dChains S n p y) := by
  rw [chainsMap_apply, chainsMap_apply]
  exact α.d_chains _ n p y

@[simp]
theorem toCone_coeff (n : ℕ) (p : P) (x : F.X n p) :
    α.toCone S n p (F.coeff S n p x) = coneCoeff F F' S n p (α.valueMap n p x) := by
  cases n with
  | zero => rfl
  | succ n => simp [toCone]

@[simp]
theorem toCone_ι (n : ℕ) (p : P) (y : F.hocolimX S p n) :
    α.toCone S (n + 1) p (F.hocolimι S p n y) = coneTail F F' S n p y := by
  simp [toCone]

theorem res_toCone (n : ℕ) {p q : P} (h : p ≤ q) (z : F.chains S n p) :
    coneRes F F' S n h (α.toCone S n p z) = α.toCone S n q (F.resChains S n h z) := by
  cases n with
  | zero => exact α.res_valueMap 0 h z
  | succ n =>
    refine LinearMap.congr_fun (f := coneRes F F' S (n + 1) h ∘ₗ α.toCone S (n + 1) p)
      (g := α.toCone S (n + 1) q ∘ₗ F.resChains S (n + 1) h)
      (F.chains_ext (fun x => ?_) fun y => ?_) z
    · simp [α.res_valueMap]
    · simp [F.resChains_ι]

theorem d_toCone (n : ℕ) (p : P) (z : F.chains S (n + 1) p) :
    α.coneD S n p (α.toCone S (n + 1) p z) = α.toCone S n p (F.dChains S n p z) := by
  refine LinearMap.congr_fun (f := α.coneD S n p ∘ₗ α.toCone S (n + 1) p)
    (g := α.toCone S n p ∘ₗ F.dChains S n p) (F.chains_ext (fun x => ?_) fun y => ?_) z
  · simp [α.d_valueMap]
  · cases n with
    | zero => simp [F.dChains_ι_zero]
    | succ n => simp [F.dChains_ι]

@[simp]
theorem fromCone_coeff (n : ℕ) (p : P) (x : F'.X n p) :
    α.fromCone S n p (coneCoeff F F' S n p x) = F'.coeff S n p x := by
  cases n with
  | zero => rfl
  | succ n => exact coneDesc_coeff _ _ x

@[simp]
theorem fromCone_tail (n : ℕ) (p : P) (y : F.hocolimX S p n) :
    α.fromCone S (n + 1) p (coneTail F F' S n p y) =
      α.chainsMap S (n + 1) p (F.hocolimι S p n y) :=
  coneDesc_tail _ _ y

theorem res_fromCone (n : ℕ) {p q : P} (h : p ≤ q) (z : coneX F F' S n p) :
    F'.resChains S n h (α.fromCone S n p z) = α.fromCone S n q (coneRes F F' S n h z) := by
  cases n with
  | zero => rfl
  | succ n =>
    refine LinearMap.congr_fun (f := F'.resChains S (n + 1) h ∘ₗ α.fromCone S (n + 1) p)
      (g := α.fromCone S (n + 1) q ∘ₗ coneRes F F' S (n + 1) h)
      (cone_ext (fun x => ?_) fun y => ?_) z
    · simp
    · simp [α.res_chainsMap, F.resChains_ι]

theorem d_fromCone (n : ℕ) (p : P) (z : coneX F F' S (n + 1) p) :
    F'.dChains S n p (α.fromCone S (n + 1) p z) = α.fromCone S n p (α.coneD S n p z) := by
  refine LinearMap.congr_fun (f := F'.dChains S n p ∘ₗ α.fromCone S (n + 1) p)
    (g := α.fromCone S n p ∘ₗ α.coneD S n p) (cone_ext (fun x => ?_) fun y => ?_) z
  · simp
  · cases n with
    | zero => simp [α.d_chainsMap, F.dChains_ι_zero]
    | succ n => simp [α.d_chainsMap, F.dChains_ι]

/-- At `q`, the value of `F'` is a deformation retract of the value of `F`. -/
def IsRetractionAt (q : P) : Prop :=
  ∃ (i : ∀ n, F'.X n q →ₗ[k] F.X n q) (h : ∀ n, F.X n q →ₗ[k] F.X (n + 1) q),
    (∀ n x, α.valueMap n q (i n x) = x) ∧ (∀ n x, F.d n q (i (n + 1) x) = i n (F'.d n q x)) ∧
    (∀ x, F.d 0 q (h 0 x) = x - i 0 (α.valueMap 0 q x)) ∧
    ∀ n x, F.d (n + 1) q (h (n + 1) x) + h n (F.d n q x) = x - i (n + 1) (α.valueMap (n + 1) q x)

section Contraction

variable {q : P} (i : ∀ n, F'.X n q →ₗ[k] F.X n q) (h : ∀ n, F.X n q →ₗ[k] F.X (n + 1) q)

/-- The map of the cone to the resolution of `F` given by an inverse of `F q ⟶ F' q` up to
homotopy. -/
def coneLift : ∀ n : ℕ, coneX F F' S n q →ₗ[k] F.chains S n q
  | 0 => i 0
  | n + 1 => coneDesc (F.coeff S (n + 1) q ∘ₗ i (n + 1))
      (F.hocolimι S q n - F.coeff S (n + 1) q ∘ₗ h n ∘ₗ F.hocolimε S q n)

@[simp]
theorem coneLift_coeff (n : ℕ) (x : F'.X n q) :
    coneLift i h n (coneCoeff F F' S n q x) = F.coeff S n q (i n x) := by
  cases n with
  | zero => rfl
  | succ n => exact coneDesc_coeff _ _ x

@[simp]
theorem coneLift_tail (n : ℕ) (y : F.hocolimX S q n) :
    coneLift i h (n + 1) (coneTail F F' S n q y) =
      F.hocolimι S q n y - F.coeff S (n + 1) q (h n (F.hocolimε S q n y)) :=
  coneDesc_tail _ _ y

variable {i h} (hi : ∀ n x, α.valueMap n q (i n x) = x) (hd : ∀ n x, F.d n q (i (n + 1) x) =
  i n (F'.d n q x)) (hh : ∀ n x, α.valueMap (n + 1) q (h n x) = 0)
  (h₀ : ∀ x, F.d 0 q (h 0 x) = x - i 0 (α.valueMap 0 q x))
  (h₁ : ∀ n x, F.d (n + 1) q (h (n + 1) x) + h n (F.d n q x) =
    x - i (n + 1) (α.valueMap (n + 1) q x))

include hi hh in
theorem toCone_lift (n : ℕ) (z : coneX F F' S n q) : α.toCone S n q (coneLift i h n z) = z := by
  cases n with
  | zero => exact hi 0 z
  | succ n =>
    refine LinearMap.congr_fun (f := α.toCone S (n + 1) q ∘ₗ coneLift i h (n + 1))
      (g := LinearMap.id) (cone_ext (fun x => ?_) fun y => ?_) z
    · simp [hi]
    · simp [hh]

include hd h₀ h₁ in
theorem d_coneLift (n : ℕ) (z : coneX F F' S (n + 1) q) :
    F.dChains S n q (coneLift i h (n + 1) z) = coneLift i h n (α.coneD S n q z) := by
  refine LinearMap.congr_fun (f := F.dChains S n q ∘ₗ coneLift i h (n + 1))
    (g := coneLift i h n ∘ₗ α.coneD S n q) (cone_ext (fun x => ?_) fun y => ?_) z
  · simp [hd]
  · cases n with
    | zero => simp [F.dChains_ι_zero, h₀]
    | succ n =>
      simp [F.dChains_ι, F.hocolimε_D, eq_sub_of_add_eq (h₁ n _)]
      abel

include hi hd hh h₀ h₁ in
/-- The cone is contractible on `S`. -/
theorem contractsBelow_cone (hq : q ∈ S) : ContractsBelow (α.cone S) q ⊤ := by
  let K (n : ℕ) : coneX F F' S n q →ₗ[k] coneX F F' S (n + 1) q :=
    α.toCone S (n + 1) q ∘ₗ F.cons n hq le_rfl ∘ₗ coneLift i h n
  have hK (n : ℕ) (x : coneX F F' S n q) : α.coneD S n q (K n x) =
      α.toCone S n q (F.dChains S n q (F.cons n hq le_rfl (coneLift i h n x))) := α.d_toCone n q _
  have h0 (x : coneX F F' S 0 q) : α.coneD S 0 q (K 0 x) = x := by
    rw [hK, F.dChains_cons_zero, F.resChains_self, α.toCone_lift hi hh]
  have h1 (n : ℕ) (x : coneX F F' S (n + 1) q) :
      α.coneD S (n + 1) q (K (n + 1) x) + K n (α.coneD S n q x) = x := by
    rw [hK, F.dChains_cons_succ, F.resChains_self, map_sub, α.toCone_lift hi hh,
      α.d_coneLift hd h₀ h₁]
    exact sub_add_cancel _ _
  exact ⟨K, fun _ => h0, fun n _ => h1 n⟩

variable {α} in
theorem IsRetractionAt.contractsBelow_cone (hα : α.IsRetractionAt q) (hq : q ∈ S) :
    ContractsBelow (α.cone S) q ⊤ := by
  obtain ⟨i, h, hi, hd, h0, h1⟩ := hα
  -- the homotopy is restricted by the projection along `F' q`
  let π (n : ℕ) : F.X n q →ₗ[k] F.X n q := LinearMap.id - i n ∘ₗ α.valueMap n q
  have hπ (n x) : π n x = x - i n (α.valueMap n q x) := rfl
  have hπd (n x) : F.d n q (π (n + 1) x) = π n (F.d n q x) := by
    rw [hπ, hπ, map_sub, hd, α.d_valueMap]
  have hαπ (n x) : α.valueMap n q (π n x) = 0 := by rw [hπ, map_sub, hi, sub_self]
  have hππ (n x) : π n (π n x) = π n x := by rw [hπ n (π n x), hαπ, map_zero, sub_zero]
  refine α.contractsBelow_cone (i := i) (h := fun n => π (n + 1) ∘ₗ h n ∘ₗ π n) hi hd
    (fun n x => hαπ (n + 1) _) (fun x => ?_) (fun n x => ?_) hq
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hπd, h0, ← hπ, hππ, hππ, hπ]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      hπd (n + 1), ← hπd n x, ← map_add, h1, ← hπ, hππ, hππ, hπ]

end Contraction

/-- The chains of `S` in the cone. -/
def coneπ (n : ℕ) (p : P) : coneX F F' S (n + 1) p →ₗ[k] F.hocolimX S p n :=
  coneDesc 0 LinearMap.id

@[simp]
theorem coneπ_coeff (n : ℕ) (p : P) (x : F'.X (n + 1) p) :
    coneπ n p (coneCoeff F F' S (n + 1) p x) = 0 := coneDesc_coeff _ _ x

@[simp]
theorem coneπ_tail (n : ℕ) (p : P) (y : F.hocolimX S p n) :
    coneπ n p (coneTail F F' S n p y) = y := coneDesc_tail _ _ y

theorem coneπ_d (n : ℕ) (p : P) (z : coneX F F' S (n + 2) p) :
    coneπ n p (α.coneD S (n + 1) p z) = -F.hocolimD S p n (coneπ (n + 1) p z) := by
  refine LinearMap.congr_fun (f := coneπ n p ∘ₗ α.coneD S (n + 1) p)
    (g := -(F.hocolimD S p n ∘ₗ coneπ (n + 1) p)) (cone_ext (fun x => ?_) fun y => ?_) z <;> simp

theorem hocolimπ_fromCone (n : ℕ) (p : P) (z : coneX F F' S (n + 1) p) :
    F'.hocolimπ S p n (α.fromCone S (n + 1) p z) = hocolimMap (fun n => α.chainsMap S n p) n
      (coneπ n p z) := by
  refine LinearMap.congr_fun (f := F'.hocolimπ S p n ∘ₗ α.fromCone S (n + 1) p)
    (g := hocolimMap (fun n => α.chainsMap S n p) n ∘ₗ coneπ n p)
    (cone_ext (fun x => ?_) fun y => ?_) z
  · simp
  · simp [hocolimMap]

end Cone

/-- **Pointwise deformation retractions** induce homotopy equivalences of homotopy colimits. -/
theorem exists_homotopyEquiv_of_isRetractionAt {F F' : Coefficients.{u, v, w} k P}
    (α : CoefficientsHom F F' OrderHom.id) {S : Set P} {V : P}
    (hα : ∀ q ∈ S, q ≤ V → α.IsRetractionAt q) :
    ∃ e : HomotopyEquiv (F.hocolim S V) (F'.hocolim S V),
      e.hom = α.hocolim (fun _ h => h) le_rfl := by
  let i : Set.Iic V →o P := OrderHom.Subtype.val (Set.Iic V)
  have hU : ∀ ⦃p q : P⦄, p ∈ Set.Iic V → q ∈ S → q ≤ p → q ∈ Set.Iic V :=
    fun _ _ hp _ hq => hq.trans hp
  have hS : ∀ q : Set.Iic V, (q : P) ∈ S → ContractsBelow (α.cone S) (i q) ⊤ :=
    fun q hq => (hα q hq q.2).contractsBelow_cone hq
  obtain ⟨r, hr⟩ := exists_naturalMap (F := F') (f := i) (G := α.cone S) (m := ⊤) hU
    (fun n p => coneCoeff F F' S n p) (fun n p q h x => coneRes_coeff (F := F) (S := S) n h x)
    (fun n p x => α.coneD_coeff n p x) hS
  let rV (n : ℕ) : F'.chains S n V →ₗ[k] coneX F F' S n V := r.toFun n ⊤
  have hrc (n : ℕ) (x : F'.X n V) : rV n (F'.coeff S n V x) = coneCoeff F F' S n V x := hr n ⊤ x
  have hrd (n : ℕ) (z : F'.chains S (n + 1) V) :
    α.coneD S n V (rV (n + 1) z) = rV n (F'.dChains S n V z) :=
    r.d_apply n (ENat.natCast_lt_top n) ⊤ z
  let β (n : ℕ) : F'.hocolimX S V n →ₗ[k] F.hocolimX S V n :=
    coneπ n V ∘ₗ rV (n + 1) ∘ₗ F'.hocolimι S V n
  have hβ (n : ℕ) (y : F'.hocolimX S V (n + 1)) :
      F.hocolimD S V n (β (n + 1) y) = β n (F'.hocolimD S V n y) := by
    have h := α.coneπ_d n V (rV (n + 2) (F'.hocolimι S V (n + 1) y))
    rw [hrd, F'.dChains_ι, map_sub, map_sub, hrc, coneπ_coeff, zero_sub, neg_inj] at h
    exact h.symm
  have hβπ (n : ℕ) (z : F'.chains S (n + 1) V) :
      β n (F'.hocolimπ S V n z) = coneπ n V (rV (n + 1) z) := by
    nth_rw 2 [← F'.coeff_add_ι n z]
    rw [map_add, map_add, hrc, coneπ_coeff, zero_add]
    rfl
  obtain ⟨K, K0, -, K1⟩ := exists_homotopy (F := F) (f := i) (G := α.cone S) (m := ⊤) hU
    ⟨fun n p => r.toFun n p ∘ₗ α.chainsMap S n p, fun n p q h y => (r.res_apply n p q h _).trans
      (congrArg (r.toFun n q) (α.res_chainsMap n h y)), fun n hn p y =>
      (r.d_apply n hn p _).trans (congrArg (r.toFun n p) (α.d_chainsMap n p y))⟩
    ⟨fun n p => α.toCone S n p, fun n p q h y => α.res_toCone n h y, fun n _ p y =>
      α.d_toCone n p y⟩
    (fun n p x => (congrArg (r.toFun n p) (α.chainsMap_coeff n p x)).trans
      ((hr n p _).trans (α.toCone_coeff n p x).symm)) hS
  obtain ⟨K', K0', -, K1'⟩ := exists_homotopy (F := F') (f := i) (G := F'.resolution S) (m := ⊤) hU
    ⟨fun n p => α.fromCone S n p ∘ₗ r.toFun n p, fun n p q h y => (α.res_fromCone n h _).trans
      (congrArg (α.fromCone S n q) (r.res_apply n p q h y)), fun n hn p y =>
      (α.d_fromCone n p _).trans (congrArg (α.fromCone S n p) (r.d_apply n hn p y))⟩
    ⟨fun n p => LinearMap.id, fun n p q h y => rfl, fun n _ p y => rfl⟩
    (fun n p x => (congrArg (α.fromCone S n p) (hr n p x)).trans (α.fromCone_coeff n p x))
    fun q hq => contractsBelow_of_mem F' hq _
  let αV (n : ℕ) : F.chains S n V →ₗ[k] F'.chains S n V := α.chainsMap S n V
  let KV (n : ℕ) : F.chains S n V →ₗ[k] coneX F F' S (n + 1) V := K n ⊤
  have hK0 (n : ℕ) (x : F.X n V) : KV n (F.coeff S n V x) = 0 := K0 n ⊤ x
  have hK1 (n : ℕ) (z : F.chains S (n + 1) V) : α.coneD S (n + 1) V (KV (n + 1) z) +
      KV n (F.dChains S n V z) = rV (n + 1) (αV (n + 1) z) - α.toCone S (n + 1) V z :=
    K1 n (ENat.natCast_lt_top n) ⊤ z
  let H (n : ℕ) : F.hocolimX S V n →ₗ[k] F.hocolimX S V (n + 1) :=
    -(coneπ (n + 1) V ∘ₗ KV (n + 1) ∘ₗ F.hocolimι S V n)
  have hH (n : ℕ) (y : F.hocolimX S V n) : F.hocolimD S V n (H n y) =
      β n (hocolimMap αV n y) - y - coneπ n V (KV n (F.dChains S n V (F.hocolimι S V n y))) := by
    have h := congrArg (coneπ n V) (hK1 n (F.hocolimι S V n y))
    rw [map_add, map_sub, α.coneπ_d, α.toCone_ι, coneπ_tail, ← hβπ] at h
    rw [LinearMap.neg_apply, map_neg]
    exact eq_sub_of_add_eq h
  have hH0 (y : F.hocolimX S V 0) :
      F.hocolimD S V 0 (H 0 y) = β 0 (hocolimMap αV 0 y) - y := by
    rw [hH, F.dChains_ι_zero, hK0, map_zero, sub_zero]
  have hH1 (n : ℕ) (y : F.hocolimX S V (n + 1)) : F.hocolimD S V (n + 1) (H (n + 1) y) +
      H n (F.hocolimD S V n y) = β (n + 1) (hocolimMap αV (n + 1) y) - y := by
    rw [hH, F.dChains_ι, map_sub, map_sub, hK0, map_zero, zero_sub, sub_neg_eq_add]
    exact add_neg_cancel_right _ _
  let KV' (n : ℕ) : F'.chains S n V →ₗ[k] F'.chains S (n + 1) V := K' n ⊤
  have hK' (n : ℕ) (x : F'.X n V) : F'.hocolimπ S V n (KV' n (F'.coeff S n V x)) = 0 :=
    (congrArg _ (K0' n ⊤ x)).trans (map_zero _)
  have hH' (n : ℕ) (y : F'.hocolimX S V n) : hocolimMap (fun n => α.fromCone S n V ∘ₗ rV n) n y =
    hocolimMap αV n (β n y) := α.hocolimπ_fromCone n V _
  have hK1' (n : ℕ) := K1' n (ENat.natCast_lt_top n) ⊤
  exact ⟨⟨α.hocolim (fun _ h => h) le_rfl, homMk β hβ, homotopyMk _ _ H hH0 hH1,
    homotopyMk _ _ (hocolimHomotopy KV')
      (fun y => (hocolimHomotopy_zero (t := fun n => α.fromCone S n V ∘ₗ rV n)
        (t' := fun _ => LinearMap.id) hK' hK1' y).trans (congrArg (· - y) (hH' 0 y)))
      fun n y => (hocolimHomotopy_succ (t := fun n => α.fromCone S n V ∘ₗ rV n)
        (t' := fun _ => LinearMap.id) hK' hK1' n y).trans (congrArg (· - y) (hH' (n + 1) y))⟩, rfl⟩

end CoefficientsHom

end FurtherProofs.BlobAction

end
