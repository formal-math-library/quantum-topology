import Canon.Lemmas.InvariantTheory.MatrixInvariants
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Complex.BigOperators

/-!
# Invariant tensors of a bilinear form and complete contractions

Let `ω` be a matrix over `ℂ`. The pairing tensor of a pairing of the factors is the product of
entries of `ω`, one for each pair. A criterion is proved under which every tensor fixed by the
tensor powers of the matrices of a set `G` preserving `ω` is a combination of pairing tensors
(`InvariantTheory.mem_pairSpan`): by induction on the number of factors, the contractions of an
invariant tensor are such combinations, so for an invariant tensor `T` orthogonal to the pairing
tensors the sum of the squared lengths of the infinitesimal translates `E_ab T` is `ε · m` times
the squared length of `T` (`InvariantTheory.sum_derivMatrix_dot`), where `m` is the number of
factors and `ω² = ε`. This identity is all that is used about the group.
-/

namespace InvariantTheory

open Matrix Function

section Tensors

variable {R : Type*} [CommRing R] {d : Type} {ι : Type}

/-- The complete contraction tensor of a pairing of the factors. -/
def pairTensor (ω : Matrix d d R) {h : ℕ} (e : Fin h ⊕ Fin h ≃ ι) : (ι → d) → R :=
  fun i => ∏ a, ω (i (e (.inl a))) (i (e (.inr a)))

/-- The space spanned by the pairing tensors. -/
def pairSpan (ω : Matrix d d R) (ι : Type) : Submodule R ((ι → d) → R) :=
  Submodule.span R {T | ∃ (h : ℕ) (e : Fin h ⊕ Fin h ≃ ι), T = pairTensor ω e}

/-- A pairing tensor lies in the span of the pairing tensors. -/
theorem pairTensor_mem (ω : Matrix d d R) {h : ℕ} (e : Fin h ⊕ Fin h ≃ ι) :
    pairTensor ω e ∈ pairSpan ω ι :=
  Submodule.subset_span ⟨h, e, rfl⟩

variable [Fintype d] [Fintype ι] [DecidableEq ι]

/-- A matrix that preserves the form fixes the pairing tensors. -/
theorem piPower_mulVec_pairTensor {g ω : Matrix d d R} (hg : g * ω * gᵀ = ω) {h : ℕ}
    (e : Fin h ⊕ Fin h ≃ ι) : piPower ι g *ᵥ pairTensor ω e = pairTensor ω e := by
  ext i
  let P : (ι → d) ≃ (Fin h → d × d) :=
    ((Equiv.arrowCongr e (Equiv.refl d)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)).trans
      (Equiv.arrowProdEquivProdArrow _ _ _).symm
  have hω : ∀ a b, ω a b = ∑ p : d × d, g a p.1 * g b p.2 * ω p.1 p.2 := fun a b => by
    conv_lhs => rw [← hg]
    simp only [mul_apply, transpose_apply, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [mulVec, dotProduct, piPower, piProd, of_apply, pairTensor]
  simp only [fun a : Fin h => hω (i (e (.inl a))) (i (e (.inr a))), Fintype.prod_sum]
  refine Fintype.sum_equiv P _ _ fun j => ?_
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  rfl

/-- A matrix that preserves the form fixes the span of the pairing tensors. -/
theorem piPower_mulVec_of_mem_pairSpan {g ω : Matrix d d R} (hg : g * ω * gᵀ = ω)
    {T : (ι → d) → R} (hT : T ∈ pairSpan ω ι) : piPower ι g *ᵥ T = T := by
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, e, rfl⟩ := hx
    exact piPower_mulVec_pairTensor hg e
  | zero => exact mulVec_zero _
  | add x y _ _ hx hy => rw [mulVec_add, hx, hy]
  | smul c x _ hx => rw [mulVec_smul, hx]

/-- The factors other than two given ones. -/
abbrev RestTwo (k l : ι) : Type := {x : ι // x ≠ k ∧ x ≠ l}

/-- An index function from its values at two places and elsewhere. -/
def insertTwo (k l : ι) (j : RestTwo k l → d) (b c : d) : ι → d := fun x =>
  if h : x ≠ k ∧ x ≠ l then j ⟨x, h⟩ else if x = k then b else c

/-- An index function is its values at two places and elsewhere. -/
def splitTwo {k l : ι} (hkl : k ≠ l) : (ι → d) ≃ (RestTwo k l → d) × d × d where
  toFun i := (fun x => i x, i k, i l)
  invFun p := insertTwo k l p.1 p.2.1 p.2.2
  left_inv i := funext fun x => by
    simp only [insertTwo]
    by_cases hx : x = k
    · simp [hx]
    · by_cases hx' : x = l <;> simp [hx', hx, Ne.symm hkl]
  right_inv p := by
    refine Prod.ext (funext fun x => ?_) (Prod.ext ?_ ?_)
    · simp [insertTwo, x.2.1, x.2.2]
    · simp [insertTwo]
    · simp [insertTwo, Ne.symm hkl]

/-- Contraction of two factors by the form. -/
def contractPair (ω : Matrix d d R) (k l : ι) (T : (ι → d) → R) : (RestTwo k l → d) → R :=
  fun j => ∑ b, ∑ c, ω b c * T (insertTwo k l j b c)

/-- The product of the form on two factors with a tensor on the others. -/
def liftPair (ω : Matrix d d R) (k l : ι) : ((RestTwo k l → d) → R) →ₗ[R] ((ι → d) → R) where
  toFun T i := ω (i k) (i l) * T fun x => i x
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- A product over the factors splits off two of them. -/
theorem prod_eq_mul_mul_restTwo {M : Type*} [CommMonoid M] {k l : ι} (hkl : k ≠ l) (f : ι → M) :
    ∏ x, f x = f k * f l * ∏ x : RestTwo k l, f x := by
  rw [← Finset.prod_pair (f := f) hkl, ← Finset.prod_mul_prod_compl ({k, l} : Finset ι) f]
  congr 1
  exact Finset.prod_subtype _ (by simp) f

/-- Contractions of invariant tensors are invariant. -/
theorem piPower_mulVec_contractPair {g ω : Matrix d d R} (hg : gᵀ * ω * g = ω) {k l : ι}
    (hkl : k ≠ l) {T : (ι → d) → R} (hT : piPower ι g *ᵥ T = T) :
    piPower (RestTwo k l) g *ᵥ contractPair ω k l T = contractPair ω k l T := by
  ext j
  have hω : ∀ p q, ω p q = ∑ b, ∑ c, ω b c * (g b p * g c q) := fun p q => by
    conv_lhs => rw [← hg]
    simp only [mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  conv_rhs => rw [contractPair, ← hT]
  simp only [mulVec, dotProduct, piPower, piProd, of_apply, contractPair, Finset.mul_sum]
  calc _ = ∑ p : (RestTwo k l → d) × d × d,
        (∏ x, g (j x) (p.1 x)) * (ω p.2.1 p.2.2 * T (insertTwo k l p.1 p.2.1 p.2.2)) := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ i : ι → d, (∏ x : RestTwo k l, g (j x) (i x)) *
          (ω (i k) (i l) * T i) := by
        refine (Fintype.sum_equiv (splitTwo hkl) _ _ fun i => ?_).symm
        rw [show insertTwo k l (splitTwo hkl i).1 (splitTwo hkl i).2.1 (splitTwo hkl i).2.2 = i
          from (splitTwo hkl).symm_apply_apply i]
        rfl
    _ = _ := by
        conv_rhs => rw [Finset.sum_comm]; arg 2; ext c; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hω (i k) (i l), Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
        rw [prod_eq_mul_mul_restTwo hkl (fun x => g (insertTwo k l j b c x) (i x))]
        simp [insertTwo, Ne.symm hkl, fun x : RestTwo k l => x.2.1, fun x : RestTwo k l => x.2.2]
        ring

/-- The pairing that adds the pair `(k, l)` to a pairing of the other factors. -/
noncomputable def consPair {k l : ι} (hkl : k ≠ l) {h : ℕ}
    (e : Fin h ⊕ Fin h ≃ RestTwo k l) : Fin (h + 1) ⊕ Fin (h + 1) ≃ ι :=
  Equiv.ofBijective
    (Sum.elim (Fin.cons k fun a => (e (.inl a)).1) (Fin.cons l fun a => (e (.inr a)).1)) (by
    constructor
    · rintro (a | a) (b | b) <;> cases a using Fin.cases <;> cases b using Fin.cases <;>
        intro hab <;>
        simp [Fin.cons_succ, hkl, Ne.symm hkl, (e _).2.1, (e _).2.2,
          fun y => Ne.symm (e y).2.1, fun y => Ne.symm (e y).2.2] at hab ⊢ <;>
        simpa using (e.injective (Subtype.ext hab))
    · intro x
      by_cases hk : x = k
      · exact ⟨.inl 0, by simp [hk]⟩
      by_cases hl : x = l
      · exact ⟨.inr 0, by simp [hl]⟩
      rcases h' : e.symm ⟨x, hk, hl⟩ with a | a
      · exact ⟨.inl a.succ, by simp [← h']⟩
      · exact ⟨.inr a.succ, by simp [← h']⟩)

omit [Fintype d] [Fintype ι] in
/-- Adding a pair to a combination of pairing tensors gives one. -/
theorem liftPair_mem_pairSpan (ω : Matrix d d R) {k l : ι} (hkl : k ≠ l)
    {T : (RestTwo k l → d) → R} (hT : T ∈ pairSpan ω (RestTwo k l)) :
    liftPair ω k l T ∈ pairSpan ω ι := by
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, e, rfl⟩ := hx
    convert pairTensor_mem ω (consPair hkl e) using 1
    ext i
    simp only [liftPair, pairTensor, LinearMap.coe_mk, AddHom.coe_mk, Fin.prod_univ_succ]
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

end Tensors

section Derivation

variable {d : Type} [Fintype d] [DecidableEq d] {ι : Type} [Fintype ι] [DecidableEq ι]
  {R : Type*} [CommRing R]

/-- The action of a matrix on the tensor power as a derivation. -/
def derivMatrix (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix d d R) :
    Matrix (ι → d) (ι → d) R :=
  of fun i j => ∑ x, (∏ y ∈ Finset.univ.erase x, (1 : Matrix d d R) (i y) (j y)) * A (i x) (j x)

/-- The derivation in coordinates. -/
theorem derivMatrix_mulVec (A : Matrix d d R) (T : (ι → d) → R) (i : ι → d) :
    (derivMatrix ι A *ᵥ T) i = ∑ x, ∑ b, A (i x) b * T (update i x b) := by
  simp only [mulVec, dotProduct, derivMatrix, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (update i x)))]
  · rw [Finset.sum_image fun b _ c _ h => by simpa using congrFun h x]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 : ∏ y ∈ Finset.univ.erase x, (1 : Matrix d d R) (i y) (update i x b y) = 1 :=
      Finset.prod_eq_one fun y hy => by
        rw [update_of_ne (Finset.ne_of_mem_erase hy)]; exact one_apply_eq (i y)
    rw [h1, one_mul, update_self]
  · intro j _ hj
    obtain ⟨y, hy, hne⟩ : ∃ y, y ≠ x ∧ i y ≠ j y := by
      by_contra hall
      push Not at hall
      exact hj (Finset.mem_image.2 ⟨j x, Finset.mem_univ _, funext fun y => by
        by_cases hy : y = x
        · simp [hy]
        · simp [update_of_ne hy, hall y hy]⟩)
    have h0 : ∏ z ∈ Finset.univ.erase x, (1 : Matrix d d R) (i z) (j z) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩) (one_apply_ne hne)
    rw [h0, zero_mul, zero_mul]

omit [Fintype d] in
/-- The derivation is additive. -/
theorem derivMatrix_add (A B : Matrix d d R) :
    derivMatrix ι (A + B) = derivMatrix ι A + derivMatrix ι B := by
  ext i j
  simp [derivMatrix, mul_add, Finset.sum_add_distrib]

omit [Fintype d] in
/-- The derivation respects differences. -/
theorem derivMatrix_sub (A B : Matrix d d R) :
    derivMatrix ι (A - B) = derivMatrix ι A - derivMatrix ι B := by
  ext i j
  simp [derivMatrix, mul_sub, Finset.sum_sub_distrib]

/-- The derivative at `0` of a polynomial family of tensor powers applied to a tensor. -/
theorem derivMatrix_mulVec_eq_derivative (M : Matrix d d (Polynomial R)) {A : Matrix d d R}
    (h0 : ∀ a b, (M a b).eval 0 = (1 : Matrix d d R) a b)
    (h1 : ∀ a b, (Polynomial.derivative (M a b)).eval 0 = A a b) (T : (ι → d) → R)
    (i : ι → d) : (derivMatrix ι A *ᵥ T) i =
      (Polynomial.derivative ((piPower ι M *ᵥ fun j => Polynomial.C (T j)) i)).eval 0 := by
  simp only [mulVec, dotProduct, derivMatrix, piPower, piProd, of_apply, Polynomial.derivative_sum,
    Polynomial.eval_finsetSum, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero,
    add_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.derivative_prod_finset,
    Polynomial.eval_prod, h0, h1, Finset.sum_mul]

/-- The two-factor part of the sum of the squares: the diagonal gives `ε` times the number of
factors, the other terms are contractions. -/
theorem sum_derivMatrix_mulVec_derivMatrix {ω : Matrix d d R} {ε : R}
    (hω : ω * ω = ε • 1) (T : (ι → d) → R) (i : ι → d) :
    (∑ a, ∑ c, derivMatrix ι (single a c (1 : R)) *ᵥ
        (derivMatrix ι (of fun b f => ω a b * ω c f) *ᵥ T)) i =
      ε * Fintype.card ι * T i +
        ∑ x, ∑ y ∈ Finset.univ.erase x, liftPair ω x y (contractPair ω x y T) i := by
  have hrhs : ε * Fintype.card ι * T i = ∑ _x : ι, ε * T i := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hrhs, ← Finset.sum_add_distrib]
  simp only [Finset.sum_apply, derivMatrix_mulVec, of_apply]
  calc _ = ∑ x, ∑ a, ∑ c, ∑ b, single a c (1 : R) (i x) b *
        ∑ y, ∑ f, ω a (update i x b y) * ω c f * T (update (update i x b) y f) := by
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl fun x _ => ?_
  have hL : ∑ a, ∑ c, ∑ b, single a c (1 : R) (i x) b *
        ∑ y, ∑ f, ω a (update i x b y) * ω c f * T (update (update i x b) y f) =
      ∑ c, ∑ y, ∑ f, ω (i x) (update i x c y) * ω c f * T (update (update i x c) y f) := by
    simp [single, ite_and]
  rw [hL, Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  congr 1
  · simp only [update_self, update_idem]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← mul_apply, hω]
    simp [one_apply]
  · refine Finset.sum_congr rfl fun y hy => ?_
    have hyx := Finset.ne_of_mem_erase hy
    simp only [liftPair, LinearMap.coe_mk, AddHom.coe_mk, contractPair, update_of_ne hyx,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun f _ => ?_
    have he : update (update i x c) y f = insertTwo x y (fun z => i z) c f := funext fun z => by
      by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp_all [insertTwo, update]
    rw [he, mul_assoc]

end Derivation

section Hermitian

variable {d : Type} [Fintype d] [DecidableEq d]

omit [Fintype d] in
/-- The derivation of the conjugate transpose is the conjugate transpose of the derivation. -/
theorem conjTranspose_derivMatrix {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix d d ℂ) :
    (derivMatrix ι A)ᴴ = derivMatrix ι Aᴴ := by
  ext i j
  simp [derivMatrix, conjTranspose_apply, one_apply, eq_comm, apply_ite]

/-- For an invariant tensor orthogonal to the lifted contractions, the squared lengths of the
infinitesimal translates add up to `ε` times the number of factors. -/
theorem sum_derivMatrix_dot {ι : Type} [Fintype ι] [DecidableEq ι] {ω : Matrix d d ℂ} {ε : ℂ}
    (hω : ω * ω = ε • 1) {T : (ι → d) → ℂ}
    (hder : ∀ a c, derivMatrix ι (single c a (1 : ℂ)) *ᵥ T =
      derivMatrix ι (of fun b f => ω a b * ω c f) *ᵥ T)
    (horth : ∀ x y, x ≠ y → star T ⬝ᵥ liftPair ω x y (contractPair ω x y T) = 0) :
    ∑ a, ∑ c, star (derivMatrix ι (single c a (1 : ℂ)) *ᵥ T) ⬝ᵥ
        (derivMatrix ι (single c a (1 : ℂ)) *ᵥ T) =
      ε * Fintype.card ι * (star T ⬝ᵥ T) := by
  have hstep : ∀ a c, star (derivMatrix ι (single c a (1 : ℂ)) *ᵥ T) ⬝ᵥ
      (derivMatrix ι (single c a (1 : ℂ)) *ᵥ T) =
      star T ⬝ᵥ (derivMatrix ι (single a c (1 : ℂ)) *ᵥ
        (derivMatrix ι (of fun b f => ω a b * ω c f) *ᵥ T)) := fun a c => by
    rw [star_mulVec, conjTranspose_derivMatrix, conjTranspose_single, star_one,
      ← dotProduct_mulVec, ← hder]
  simp only [hstep, ← dotProduct_sum]
  have hsum : (∑ a, ∑ c, derivMatrix ι (single a c (1 : ℂ)) *ᵥ
      (derivMatrix ι (of fun b f => ω a b * ω c f) *ᵥ T)) = (ε * Fintype.card ι) • T +
        ∑ x, ∑ y ∈ Finset.univ.erase x, liftPair ω x y (contractPair ω x y T) := funext fun i => by
    rw [sum_derivMatrix_mulVec_derivMatrix hω T i]
    simp
  rw [hsum, dotProduct_add, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct_sum]
  rw [Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y hy =>
    horth x y (Finset.ne_of_mem_erase hy).symm, add_zero]

/-- A tensor is the sum of one in a subspace and one orthogonal to it. -/
theorem exists_mem_sub_orthogonal {α : Type*} [Fintype α] (P : Submodule ℂ (α → ℂ)) (T : α → ℂ) :
    ∃ p ∈ P, ∀ q ∈ P, star (T - p) ⬝ᵥ q = 0 := by
  let e := (WithLp.linearEquiv 2 ℂ (α → ℂ)).symm
  obtain ⟨y, hy, z, hz, hyz⟩ :=
    (P.map (e : (α → ℂ) →ₗ[ℂ] EuclideanSpace ℂ α)).exists_add_mem_mem_orthogonal (e T)
  obtain ⟨p, hp, rfl⟩ := hy
  refine ⟨p, hp, fun q hq => ?_⟩
  have hz' : z = e (T - p) := by rw [map_sub, hyz]; simp
  have h := hz (e q) ⟨q, hq, rfl⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, hz'] at h
  calc star (T - p) ⬝ᵥ q = star ((T - p) ⬝ᵥ star q) := by
        rw [star_dotProduct, dotProduct_comm]
    _ = 0 := by rw [show (T - p) ⬝ᵥ star q = 0 from h, star_zero]

omit [DecidableEq d] in
/-- The induction for the first fundamental theorem: if the only invariant tensor in positive
degree orthogonal to its lifted contractions is zero, every invariant tensor is a combination of
pairing tensors. -/
theorem mem_pairSpan {ω : Matrix d d ℂ} {G : Set (Matrix d d ℂ)}
    (hl : ∀ g ∈ G, g * ω * gᵀ = ω) (hr : ∀ g ∈ G, gᵀ * ω * g = ω)
    (hzero : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (T : (ι → d) → ℂ),
      (∀ g ∈ G, piPower ι g *ᵥ T = T) →
      (∀ x y, x ≠ y → star T ⬝ᵥ liftPair ω x y (contractPair ω x y T) = 0) → T = 0)
    {ι : Type} [Fintype ι] [DecidableEq ι] {T : (ι → d) → ℂ}
    (hT : ∀ g ∈ G, piPower ι g *ᵥ T = T) : T ∈ pairSpan ω ι := by
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      rw [show T = T isEmptyElim • pairTensor ω (Equiv.equivOfIsEmpty (Fin 0 ⊕ Fin 0) ι) from
        funext fun i => by simp [pairTensor, Subsingleton.elim i isEmptyElim]]
      exact Submodule.smul_mem _ _ (pairTensor_mem ω _)
    | inr _ =>
      obtain ⟨p, hp, horth⟩ := exists_mem_sub_orthogonal (pairSpan ω ι) T
      have hinv : ∀ g ∈ G, piPower ι g *ᵥ (T - p) = T - p := fun g hg => by
        rw [mulVec_sub, hT g hg, piPower_mulVec_of_mem_pairSpan (hl g hg) hp]
      have h : T - p = 0 := hzero ι _ hinv fun x y hxy => horth _ (liftPair_mem_pairSpan ω hxy
        (ih _ (hn ▸ Fintype.card_subtype_lt (p := fun z => z ≠ x ∧ z ≠ y) (x := x) (by simp))
          (fun g hg => piPower_mulVec_contractPair (hr g hg) hxy (hinv g hg)) rfl))
      rwa [sub_eq_zero.1 h]

end Hermitian

end InvariantTheory
