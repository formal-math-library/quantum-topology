/-
Resolutions of functors on a preorder that are sums of representable ones in each degree.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.Resolution

/-!
# Projective functors on a preorder

Let `F` be a functor on a preorder `P` with values in complexes, and `S` a subset of `P`.  Assume
that in each degree every element of `F p` is, naturally in `p`, a sum of elements that come from
elements `q ≤ p` of `S`, as when `F` is a sum of functors represented by elements of `S`.  Then the
resolution of `F` by `S` is contractible: `F p` is the homotopy colimit of the values at the
elements of `S` below `p`.

## Main definitions

* `FurtherProofs.BlobAction.Coefficients.Section`: natural decompositions.

## Main results

* `FurtherProofs.BlobAction.Coefficients.Section.contractsBelow`: the resolution is contractible.
-/

noncomputable section

universe u v w

namespace FurtherProofs.BlobAction.Coefficients

open DirectSum

variable {k : Type u} [CommRing k] {P : Type v} [Preorder P] (F : Coefficients.{u, v, w} k P)
  (S : Set P)

open scoped Classical in
/-- The linear map on families of elements given by maps on the members below `p`. -/
def gather {M : Type*} [AddCommGroup M] [Module k M] (n : ℕ) (p : P)
    (f : ∀ q : S, (q : P) ≤ p → (F.X n q →ₗ[k] M)) : (⨁ q : S, F.X n q) →ₗ[k] M :=
  DirectSum.toModule k S M fun q => if h : (q : P) ≤ p then f q h else 0

variable {F S}

open scoped Classical in
theorem gather_lof {M : Type*} [AddCommGroup M] [Module k M] {n : ℕ} {p : P}
    (f : ∀ q : S, (q : P) ≤ p → (F.X n q →ₗ[k] M)) (q : S) (hq : (q : P) ≤ p) (x : F.X n q) :
    F.gather S n p f (DirectSum.lof k S (fun q => F.X n q) q x) = f q hq x := by
  rw [gather, DirectSum.toModule_lof, dif_pos hq]

/-- Maps of families that agree on the members below `p` agree on families of such members. -/
theorem gather_apply_eq {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {n : ℕ} {p p' : P} {f : ∀ q : S, (q : P) ≤ p → (F.X n q →ₗ[k] M)}
    {f' : ∀ q : S, (q : P) ≤ p' → (F.X n q →ₗ[k] N)} (g : M →ₗ[k] N) (hp : p ≤ p')
    (h : ∀ q hq x, g (f q hq x) = f' q (hq.trans hp) x) {y : ⨁ q : S, F.X n q}
    (hy : ∀ q, y q ≠ 0 → (q : P) ≤ p) : g (F.gather S n p f y) = F.gather S n p' f' y := by
  classical
  rw [← DirectSum.sum_support_of y]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqp := hy q (DFinsupp.mem_support_iff.1 hq)
  exact (congrArg g (gather_lof f q hqp (y q))).trans
    ((h q hqp (y q)).trans (gather_lof f' q (hqp.trans hp) (y q)).symm)

/-- Linear maps commute with gathering. -/
theorem map_gather_eq {M N Q : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup Q] [Module k Q] {n : ℕ} {p : P} {f : ∀ q : S, (q : P) ≤ p → (F.X n q →ₗ[k] M)}
    {f' : ∀ q : S, (q : P) ≤ p → (F.X n q →ₗ[k] N)} (g : M →ₗ[k] Q) (g' : N →ₗ[k] Q)
    (h : ∀ q hq x, g (f q hq x) = g' (f' q hq x)) (y : ⨁ q : S, F.X n q) :
    g (F.gather S n p f y) = g' (F.gather S n p f' y) := by
  classical
  refine LinearMap.congr_fun (f := g ∘ₗ F.gather S n p f) (g := g' ∘ₗ F.gather S n p f')
    (DirectSum.linearMap_ext k fun q => LinearMap.ext fun x => ?_) y
  simp only [LinearMap.comp_apply, gather, DirectSum.toModule_lof]
  split_ifs with hq
  · exact h q hq x
  · simp

variable (F S) in
/-- **Natural decompositions** of the elements of a functor into elements that come from `S`. -/
structure Section where
  /-- The components of an element. -/
  toFun : ∀ (n : ℕ) (p : P), F.X n p →ₗ[k] ⨁ q : S, F.X n q
  res_apply : ∀ (n : ℕ) {p q : P} (h : p ≤ q) (x : F.X n p), toFun n q (F.res n h x) = toFun n p x
  le_of_ne_zero : ∀ (n : ℕ) (p : P) (x : F.X n p) (q : S), toFun n p x q ≠ 0 → (q : P) ≤ p
  sum_apply : ∀ (n : ℕ) (p : P) (x : F.X n p),
    F.gather S n p (fun _ h => F.res n h) (toFun n p x) = x

namespace Section

variable (σ : Section F S)

/-- The natural null homotopy of the inclusion of the coefficients into the resolution. -/
def hom : ∀ (n : ℕ) (p : P), F.X n p →ₗ[k] F.chains S (n + 1) p
  | 0, p => F.gather S 0 p (fun q hq => F.cons 0 q.2 hq ∘ₗ F.coeff S 0 q) ∘ₗ σ.toFun 0 p
  | n + 1, p => F.gather S (n + 1) p (fun q hq => F.cons (n + 1) q.2 hq ∘ₗ
      (F.coeff S (n + 1) q - hom n q ∘ₗ F.d n q)) ∘ₗ σ.toFun (n + 1) p

theorem resChains_hom (n : ℕ) {p q : P} (h : p ≤ q) (x : F.X n p) :
    F.resChains S (n + 1) h (σ.hom n p x) = σ.hom n q (F.res n h x) := by
  cases n with
  | zero =>
    rw [hom, hom, LinearMap.comp_apply, LinearMap.comp_apply, σ.res_apply]
    exact gather_apply_eq _ h (fun r hr y => F.resChains_cons 0 r.2 hr h _)
      (σ.le_of_ne_zero 0 p x)
  | succ n =>
    rw [hom, hom, LinearMap.comp_apply, LinearMap.comp_apply, σ.res_apply]
    exact gather_apply_eq _ h (fun r hr y => F.resChains_cons (n + 1) r.2 hr h _)
      (σ.le_of_ne_zero (n + 1) p x)

theorem dChains_hom_zero (p : P) (x : F.X 0 p) :
    F.dChains S 0 p (σ.hom 0 p x) = F.coeff S 0 p x := by
  conv_rhs => rw [← σ.sum_apply 0 p x]
  exact map_gather_eq _ _ (fun q hq y => (F.dChains_cons_zero q.2 hq _).trans
    (F.resChains_coeff 0 hq y)) _

theorem dChains_hom_succ_of (n : ℕ) (hcyc : ∀ q (y : F.X (n + 1) q),
    F.dChains S n q (σ.hom n q (F.d n q y)) = F.coeff S n q (F.d n q y)) (p : P)
    (x : F.X (n + 1) p) :
    F.dChains S (n + 1) p (σ.hom (n + 1) p x) = F.coeff S (n + 1) p x - σ.hom n p (F.d n p x) := by
  let g : F.X (n + 1) p →ₗ[k] F.chains S (n + 1) p := F.coeff S (n + 1) p - σ.hom n p ∘ₗ F.d n p
  refine Eq.trans ?_ (congrArg g (σ.sum_apply (n + 1) p x))
  refine map_gather_eq _ g (fun q hq y => ?_) _
  rw [LinearMap.comp_apply, F.dChains_cons_succ, LinearMap.sub_apply, LinearMap.comp_apply,
    map_sub, map_sub, F.dChains_coeff, hcyc, sub_self, map_zero, sub_zero, F.resChains_coeff,
    σ.resChains_hom, ← F.d_res]
  rfl

theorem dChains_hom_d (n : ℕ) (q : P) (y : F.X (n + 1) q) :
    F.dChains S n q (σ.hom n q (F.d n q y)) = F.coeff S n q (F.d n q y) := by
  induction n generalizing q with
  | zero => exact σ.dChains_hom_zero q _
  | succ n ih => rw [σ.dChains_hom_succ_of n ih, F.d_d, map_zero, sub_zero]

theorem dChains_hom_succ (n : ℕ) (p : P) (x : F.X (n + 1) p) :
    F.dChains S (n + 1) p (σ.hom (n + 1) p x) = F.coeff S (n + 1) p x - σ.hom n p (F.d n p x) :=
  σ.dChains_hom_succ_of n (σ.dChains_hom_d n) p x

/-- The contraction of the resolution. -/
def contraction : ∀ (n : ℕ) (p : P), F.chains S n p →ₗ[k] F.chains S (n + 1) p
  | 0, p => σ.hom 0 p
  | n + 1, p => F.desc (σ.hom (n + 1) p) fun q hS hq => -(F.cons (n + 1) hS hq ∘ₗ contraction n q)

theorem contraction_coeff (n : ℕ) (p : P) (x : F.X n p) :
    σ.contraction n p (F.coeff S n p x) = σ.hom n p x := by
  cases n with
  | zero => rfl
  | succ n => rw [contraction, F.desc_coeff]

theorem contraction_cons (n : ℕ) {p q : P} (hS : q ∈ S) (hq : q ≤ p) (y : F.chains S n q) :
    σ.contraction (n + 1) p (F.cons n hS hq y) = -F.cons (n + 1) hS hq (σ.contraction n q y) := by
  rw [contraction, F.desc_cons]
  rfl

theorem resChains_contraction (n : ℕ) {p q : P} (h : p ≤ q) (y : F.chains S n p) :
    F.resChains S (n + 1) h (σ.contraction n p y) = σ.contraction n q (F.resChains S n h y) := by
  cases n with
  | zero => exact σ.resChains_hom 0 h y
  | succ n =>
    refine LinearMap.congr_fun (f := F.resChains S (n + 2) h ∘ₗ σ.contraction (n + 1) p)
      (g := σ.contraction (n + 1) q ∘ₗ F.resChains S (n + 1) h)
      (F.hom_ext (fun x => ?_) fun r hS hr y => ?_) y
    · simp [contraction_coeff, resChains_hom]
    · simp [contraction_cons]

include σ in
/-- If the elements of a functor decompose naturally into elements that come from `S`, then the
resolution by `S` is contractible. -/
theorem contractsBelow (p : P) : ContractsBelow (F.resolution S) p ⊤ := by
  have h0 (p : P) (x : F.chains S 0 p) : F.dChains S 0 p (σ.contraction 0 p x) = x :=
    σ.dChains_hom_zero p x
  have h1 (n : ℕ) : ∀ (p : P) (x : F.chains S (n + 1) p),
      F.dChains S (n + 1) p (σ.contraction (n + 1) p x) +
        σ.contraction n p (F.dChains S n p x) = x := by
    induction n with
    | zero =>
      intro p x
      refine LinearMap.congr_fun (f := F.dChains S 1 p ∘ₗ σ.contraction 1 p +
        σ.contraction 0 p ∘ₗ F.dChains S 0 p) (g := LinearMap.id) (F.hom_ext (fun x => ?_)
          fun r hS hr y => ?_) x
      · simp [contraction_coeff, dChains_hom_succ]
      · simp [contraction_cons, resChains_contraction, h0]
    | succ n ih =>
      intro p x
      refine LinearMap.congr_fun (f := F.dChains S (n + 2) p ∘ₗ σ.contraction (n + 2) p +
        σ.contraction (n + 1) p ∘ₗ F.dChains S (n + 1) p) (g := LinearMap.id)
          (F.hom_ext (fun x => ?_) fun r hS hr y => ?_) x
      · simp [contraction_coeff, dChains_hom_succ]
      · simp only [LinearMap.add_apply, LinearMap.comp_apply, contraction_cons, map_neg,
          dChains_cons_succ, map_sub, resChains_contraction, LinearMap.id_apply]
        conv_rhs => rw [← ih r y, map_add]
        abel
  exact ⟨fun n => σ.contraction n p, fun _ => h0 p, fun n _ => h1 n p⟩

end Section

end FurtherProofs.BlobAction.Coefficients

end
