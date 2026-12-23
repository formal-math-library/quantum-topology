/-
Reductions of graded algebras with a Cartan part to algebras with weight idempotents.
-/
import Canon.Lemmas.HenningsSmall.Merge
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.LinearCombination

/-!
# Reduction to weight idempotents

Let `A` be an algebra with a Cartan grading for `q` and let `q ^ ℓ = 1`, with `ℓ` odd. A reduction
of `A` is a map to an algebra `H` with a complete family of idempotents `π h`, `h` in `ZMod ℓ`,
on which the image of `K ^ n` is `q ^ (n h)`. In a tensor power of `H` the formal Cartan factor of
a symmetric matrix `X` becomes the element `∑ q ^ (- h X h / 4) π h`.

## Main definitions

* `HenningsSmall.CartanReduction`: the data.
* `HenningsSmall.CartanReduction.diag`: the element with a given eigenvalue on every weight.
* `HenningsSmall.CartanReduction.gauss`: the factor of a matrix.

## Main results

* `HenningsSmall.CartanReduction.gauss_mul_redPi`: the factor conjugates by `conj`.
* `HenningsSmall.CartanReduction.mergeMul_redPi_mul_gauss`: the products along components of
  beads followed by the factor are the merged beads followed by the factor of the matrix added up.
-/

noncomputable section

open scoped TensorProduct
open Matrix Function

namespace HenningsSmall

/-- The scalar `q ^ h` for `h` in `ZMod ℓ`. -/
def qz {k : Type*} [CommMonoid k] (q : kˣ) {ℓ : ℕ} (h : ZMod ℓ) : k := qp q h.val

/-- A map to an algebra with weight idempotents under which `K ^ n` has eigenvalue `q ^ (n h)` on
weight `h`. -/
structure CartanReduction {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A] {q : kˣ}
    {𝒜 : ℤ → Submodule k A} (D : CartanGrading q 𝒜) (H : Type*) [Semiring H] [Algebra k H]
    (ℓ : ℕ) [NeZero ℓ] where
  /-- The map. -/
  red : A →ₐ[k] H
  /-- The idempotent of a weight. -/
  π : ZMod ℓ → H
  odd : Odd ℓ
  q_pow : q ^ (ℓ : ℤ) = 1
  π_mul : ∀ g h, π g * π h = if g = h then π g else 0
  π_sum : ∑ h, π h = 1
  red_Kz : ∀ n : ℤ, red (D.Kz n) = ∑ h, qz q ((n : ZMod ℓ) * h) • π h
  π_mul_red : ∀ (h : ZMod ℓ) (d : ℤ) (a : A), a ∈ 𝒜 d →
    π h * red a = red a * π (h - 2 * (d : ZMod ℓ))

namespace CartanReduction

variable {k A H : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Semiring H] [Algebra k H]
  {q : kˣ} {𝒜 : ℤ → Submodule k A} {D : CartanGrading q 𝒜} {ℓ : ℕ} [NeZero ℓ]
  (r : CartanReduction D H ℓ) {ι C : Type*} [Fintype ι] [DecidableEq ι]

include r in
/-- Powers of `q` only see the residue of the exponent. -/
theorem qz_intCast (n : ℤ) : qz q (n : ZMod ℓ) = qp q n := by
  rw [qz, qp, qp, ZMod.val_intCast]
  conv_rhs => rw [← Int.emod_add_mul_ediv n ℓ, zpow_add, zpow_mul, r.q_pow,
    _root_.one_zpow, mul_one]

include r in
/-- Exponents add. -/
theorem qz_add (g h : ZMod ℓ) : qz q (g + h) = qz q g * qz q h := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective g
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective h
  rw [← Int.cast_add, r.qz_intCast, r.qz_intCast, r.qz_intCast, qp_add]

include r in
/-- Four is invertible, as the order is odd. -/
theorem four_mul_inv : (4 : ZMod ℓ) * (4 : ZMod ℓ)⁻¹ = 1 := by
  have h : Nat.Coprime 4 ℓ := (Nat.coprime_two_left.mpr r.odd).pow_left 2
  exact_mod_cast ZMod.coe_mul_inv_eq_one 4 h

variable (ι) in
/-- The reduction of a tensor power, factor by factor. -/
def redPi : (⨂[k] _ : ι, A) →ₐ[k] ⨂[k] _ : ι, H :=
  AlgHom.ofLinearMap (PiTensorProduct.map fun _ => r.red.toLinearMap)
    (by simp [PiTensorProduct.one_def]; rfl)
    fun x y => by
      refine LinearMap.map_mul_iff _ |>.mpr ?_ x y
      ext f g
      simp [PiTensorProduct.tprod_mul_tprod, Pi.mul_def]

omit [Fintype ι] [DecidableEq ι] in
/-- The reduction of an elementary tensor. -/
@[simp] theorem redPi_tprod (a : ι → A) :
    r.redPi ι (PiTensorProduct.tprod k a) = PiTensorProduct.tprod k fun p => r.red (a p) := by
  simp [redPi]

/-- The element with the eigenvalue `F h` on the weight `h`. -/
def diag (F : (ι → ZMod ℓ) → k) : ⨂[k] _ : ι, H :=
  ∑ h, F h • PiTensorProduct.tprod k fun p => r.π (h p)

omit [DecidableEq ι] in
/-- Weight idempotents of a tensor power are orthogonal. -/
theorem tprod_π_mul (g h : ι → ZMod ℓ) :
    (PiTensorProduct.tprod k fun p => r.π (g p)) * PiTensorProduct.tprod k (fun p => r.π (h p)) =
      if g = h then PiTensorProduct.tprod k fun p => r.π (g p) else 0 := by
  rw [PiTensorProduct.tprod_mul_tprod]
  split_ifs with e
  · subst e
    exact congrArg _ (funext fun p => by simp [r.π_mul])
  · obtain ⟨p, hp⟩ := Function.ne_iff.1 e
    exact MultilinearMap.map_coord_zero _ p (by simp [r.π_mul, hp])

/-- Diagonal elements multiply pointwise. -/
theorem diag_mul (F G : (ι → ZMod ℓ) → k) : r.diag F * r.diag G = r.diag (F * G) := by
  simp [diag, Finset.sum_mul, Finset.mul_sum, smul_smul, r.tprod_π_mul, mul_comm]

/-- The eigenvalue one gives the identity. -/
theorem diag_one : r.diag (fun _ : ι → ZMod ℓ => (1 : k)) = 1 := by
  simp only [diag, one_smul]
  rw [← MultilinearMap.map_sum]
  simp [r.π_sum, PiTensorProduct.one_def, Pi.one_def]

/-- The reduction of Cartan factors is diagonal. -/
theorem redPi_KzVec (x : ι → ℤ) :
    r.redPi ι (D.KzVec x) = r.diag fun h => qz q (∑ p, (x p : ZMod ℓ) * h p) := by
  rw [CartanGrading.KzVec, redPi_tprod,
    show (fun p => r.red (D.Kz (x p))) =
      fun p => ∑ g, qz q ((x p : ZMod ℓ) * g) • r.π g from funext fun p => r.red_Kz _,
    MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [MultilinearMap.map_smul_univ]
  congr 1
  show _ = qz q _
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp [qz]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, r.qz_add, ih]

/-- A diagonal element is moved past a homogeneous tensor. -/
theorem diag_mul_redPi_tprod (F : (ι → ZMod ℓ) → k) {d : ι → ℤ} {a : ι → A}
    (ha : ∀ p, a p ∈ 𝒜 (d p)) :
    r.diag F * r.redPi ι (PiTensorProduct.tprod k a) =
      r.redPi ι (PiTensorProduct.tprod k a) *
        r.diag fun h => F fun p => h p + 2 * (d p : ZMod ℓ) := by
  simp only [diag, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, redPi_tprod,
    PiTensorProduct.tprod_mul_tprod]
  refine Fintype.sum_equiv (Equiv.subRight fun p => 2 * (d p : ZMod ℓ)) _ _ fun h => ?_
  simp only [Equiv.subRight_apply, Pi.sub_apply, sub_add_cancel]
  congr 2
  funext p
  exact r.π_mul_red _ _ _ (ha p)

/-- An integer matrix read in `ZMod ℓ`. -/
def modMatrix (_r : CartanReduction D H ℓ) (X : Matrix ι ι ℤ) : Matrix ι ι (ZMod ℓ) :=
  X.map (Int.cast : ℤ → ZMod ℓ)

/-- The factor `∑ q ^ (- h X h / 4) π h` of a matrix. -/
def gauss (X : Matrix ι ι ℤ) : ⨂[k] _ : ι, H :=
  r.diag fun h => qz q (-(4 : ZMod ℓ)⁻¹ * (h ⬝ᵥ r.modMatrix X *ᵥ h))

/-- The factors of two matrices multiply to that of the sum. -/
theorem gauss_add (X Y : Matrix ι ι ℤ) : r.gauss (X + Y) = r.gauss X * r.gauss Y := by
  rw [gauss, gauss, gauss, r.diag_mul]
  congr 1
  funext h
  rw [Pi.mul_apply, ← r.qz_add, ← mul_add, ← dotProduct_add, ← add_mulVec]
  simp [modMatrix, Matrix.map_add]

/-- The factor of the zero matrix is one. -/
theorem gauss_zero : r.gauss (0 : Matrix ι ι ℤ) = 1 := by
  rw [gauss, ← r.diag_one]
  simp [modMatrix, qz]

variable [GradedAlgebra 𝒜]

/-- The factor of a symmetric matrix conjugates by `conj`. -/
theorem gauss_mul_redPi {X : Matrix ι ι ℤ} (hX : X.IsSymm) (y : ⨂[k] _ : ι, A) :
    r.gauss X * r.redPi ι y = r.redPi ι (D.conjLinear X y) * r.gauss X := by
  revert y
  refine induction_homogeneous 𝒜 (fun d a ha => ?_) (by simp)
    (fun u v hu hv => by simp only [map_add, mul_add, add_mul, hu, hv])
    (fun c u hu => by simp only [map_smul, mul_smul_comm, smul_mul_assoc, hu])
  rw [D.conjLinear_tprod X ha, map_smul, map_mul, smul_mul_assoc, gauss,
    r.diag_mul_redPi_tprod _ ha, mul_assoc, r.redPi_KzVec, r.diag_mul, ← mul_smul_comm]
  congr 1
  simp only [diag, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun h _ => ?_
  congr 1
  set d' : ι → ZMod ℓ := fun p => (d p : ZMod ℓ)
  set M := r.modMatrix X with hM
  have hs : d' ⬝ᵥ M *ᵥ h = h ⬝ᵥ M *ᵥ d' := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Mᵀ = M from (hX.map _).eq, dotProduct_comm]
  have hd : ((d ⬝ᵥ X *ᵥ d : ℤ) : ZMod ℓ) = d' ⬝ᵥ M *ᵥ d' := by
    simp [dotProduct, mulVec, M, modMatrix, d']
  have hx : ∑ p, ((-(X *ᵥ d)) p : ZMod ℓ) * h p = -(h ⬝ᵥ M *ᵥ d') := by
    simp [dotProduct, mulVec, M, modMatrix, d', mul_comm]
  rw [Pi.mul_apply, hx, show (fun p => h p + 2 * (d p : ZMod ℓ)) = h + (2 : ZMod ℓ) • d' from rfl,
    ← r.qz_add, ← r.qz_intCast, ← r.qz_add]
  congr 1
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, Int.cast_neg, hd, hs]
  linear_combination (-(h ⬝ᵥ M *ᵥ d') - d' ⬝ᵥ M *ᵥ d') * r.four_mul_inv

/-- Weight idempotents among the beads of a product fix the weights by the weight at the end. -/
theorem prod_π (h : ι → ZMod ℓ) {d : ι → ℤ} {b : ι → A} (hb : ∀ p, b p ∈ 𝒜 (d p))
    {l : List ι} (hn : l.Nodup) : (l.map fun p => r.red (b p) * r.π (h p)).prod =
      r.red (l.map b).prod *
        ∑ g, (if ∀ p ∈ l, h p = g + 2 * (tailSum l d p : ZMod ℓ) then (1 : k) else 0) • r.π g
 := by
  induction l with
  | nil => simp [r.π_sum]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hn
    have hm : (l.map b).prod ∈ 𝒜 (l.map d).sum := CartanGrading.prod_mem hb l
    rw [List.map_cons, List.prod_cons, ih hl, List.map_cons, List.prod_cons, map_mul,
      mul_assoc, mul_assoc, ← mul_assoc (r.π (h a)), r.π_mul_red _ _ _ hm, mul_assoc]
    congr 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mul_smul_comm, r.π_mul]
    have htail : ∀ p ∈ l, tailSum (a :: l) d p = tailSum l d p := fun p hp => by
      simp [tailSum, ne_of_mem_of_not_mem hp ha]
    have hiff : (∀ p ∈ a :: l, h p = g + 2 * (tailSum (a :: l) d p : ZMod ℓ)) ↔
        h a - 2 * ((l.map d).sum : ZMod ℓ) = g ∧
          ∀ p ∈ l, h p = g + 2 * (tailSum l d p : ZMod ℓ) := by
      simp only [List.forall_mem_cons, sub_eq_iff_eq_add]
      refine and_congr (by simp [tailSum]) (forall₂_congr fun p hp => by rw [htail p hp])
    simp only [hiff, ite_smul, one_smul, zero_smul]
    by_cases hg : h a - 2 * ((l.map d).sum : ZMod ℓ) = g
    · simp only [hg, if_true, true_and]
    · simp only [hg, if_false, false_and, ite_self]

variable [Fintype C] [DecidableEq C] (P : Paths ι C)

/-- The products along the components of beads followed by diagonal elements. -/
theorem mergeMul_redPi_mul_diag {d : ι → ℤ} {b : ι → A} (hb : ∀ p, b p ∈ 𝒜 (d p))
    (F : (ι → ZMod ℓ) → k) :
    PiTensorProduct.lift (P.mergeMul k H) (r.redPi ι (PiTensorProduct.tprod k b) * r.diag F) =
      r.redPi C (PiTensorProduct.tprod k fun c => ((P.path c).map b).prod) *
        r.diag fun g => F fun p => g (P.cmp p) + 2 * (P.later d p : ZMod ℓ) := by
  set T : (C → ZMod ℓ) → ι → ZMod ℓ := fun g p => g (P.cmp p) + 2 * (P.later d p : ZMod ℓ)
  have key : ∀ h : ι → ZMod ℓ, PiTensorProduct.lift (P.mergeMul k H)
      (r.redPi ι (PiTensorProduct.tprod k b) * PiTensorProduct.tprod k fun p => r.π (h p)) =
      r.redPi C (PiTensorProduct.tprod k fun c => ((P.path c).map b).prod) *
        r.diag fun g => if h = T g then 1 else 0 := by
    intro h
    rw [redPi_tprod, PiTensorProduct.tprod_mul_tprod, PiTensorProduct.lift.tprod,
      Paths.mergeMul_apply,
      show (fun c => ((P.path c).map ((fun p => r.red (b p)) * fun p => r.π (h p))).prod) =
        fun c => r.red ((P.path c).map b).prod * ∑ g, (if ∀ p ∈ P.path c,
          h p = g + 2 * (tailSum (P.path c) d p : ZMod ℓ) then (1 : k) else 0) • r.π g from
        funext fun c => r.prod_π h hb (P.nodup c)]
    rw [redPi_tprod, ← Pi.mul_def, ← PiTensorProduct.tprod_mul_tprod, MultilinearMap.map_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MultilinearMap.map_smul_univ]
    congr 1
    show _ = if h = T g then (1 : k) else 0
    by_cases e : h = T g
    · rw [if_pos e, Finset.prod_eq_one fun c _ => if_pos fun p hp => ?_]
      rw [e]
      simp [T, Paths.later, (P.mem_path p c).1 hp]
    · obtain ⟨p, hp⟩ := Function.ne_iff.1 e
      rw [if_neg e, Finset.prod_eq_zero (Finset.mem_univ (P.cmp p))]
      rw [if_neg fun H' => hp (by simpa [T, Paths.later] using H' p ((P.mem_path p _).2 rfl))]
  simp only [diag, Finset.mul_sum, mul_smul_comm, map_sum, map_smul] at key ⊢
  simp only [key, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_smul]
  simp [T]

/-- The products along the components of beads followed by the factor of `X` are the merged beads
followed by the factor of the matrix added up over the components. -/
theorem mergeMul_redPi_mul_gauss {X : Matrix ι ι ℤ} (hX : X.IsSymm) (y : ⨂[k] _ : ι, A) :
    PiTensorProduct.lift (P.mergeMul k H) (r.redPi ι y * r.gauss X) =
      r.redPi C (D.merge P X y) * r.gauss (P.pushMatrix X) := by
  revert y
  refine induction_homogeneous 𝒜 (fun d b hb => ?_) (by simp)
    (fun u v hu hv => by simp only [map_add, add_mul, hu, hv])
    (fun c u hu => by simp only [map_smul, smul_mul_assoc, hu])
  rw [gauss, gauss, r.mergeMul_redPi_mul_diag P hb, D.merge_tprod P X hb, CartanGrading.mergeVal,
    map_smul, map_mul, smul_mul_assoc, mul_assoc, r.redPi_KzVec, r.diag_mul, ← mul_smul_comm]
  congr 1
  simp only [diag, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  set T : ι → ZMod ℓ := fun p => (P.later d p : ZMod ℓ)
  set M := r.modMatrix X
  set G : ι → ZMod ℓ := fun p => g (P.cmp p)
  have hs : T ⬝ᵥ M *ᵥ G = G ⬝ᵥ M *ᵥ T := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Mᵀ = M from (hX.map _).eq, dotProduct_comm]
  have hd : ((P.later d ⬝ᵥ X *ᵥ P.later d : ℤ) : ZMod ℓ) = T ⬝ᵥ M *ᵥ T := by
    simp [dotProduct, mulVec, M, modMatrix, T]
  have hind : ∀ v : ι → ℤ, ∀ c, ((P.ind c ⬝ᵥ v : ℤ) : ZMod ℓ) =
      ∑ p, if P.cmp p = c then (v p : ZMod ℓ) else 0 := fun v c => by
    simp [dotProduct, Paths.ind, ite_mul]
  have hx : ∑ c, ((-P.push (X *ᵥ P.later d)) c : ZMod ℓ) * g c = -(G ⬝ᵥ M *ᵥ T) := by
    simp only [Pi.neg_apply, Paths.push, Int.cast_neg, hind, neg_mul, Finset.sum_neg_distrib]
    congr 1
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp [dotProduct, mulVec, M, modMatrix, T, G, mul_comm]
  have hB : g ⬝ᵥ r.modMatrix (P.pushMatrix X) *ᵥ g = G ⬝ᵥ M *ᵥ G := by
    simp only [dotProduct, mulVec, modMatrix, map_apply, Paths.pushMatrix, of_apply]
    calc ∑ c, g c * ∑ c', ((P.ind c ⬝ᵥ X *ᵥ P.ind c' : ℤ) : ZMod ℓ) * g c'
        = ∑ c, g c * ∑ c', (∑ p, ∑ p', if P.cmp p = c then
            (if P.cmp p' = c' then (X p p' : ZMod ℓ) else 0) else 0) * g c' := by
          refine Finset.sum_congr rfl fun c _ => congrArg _ (Finset.sum_congr rfl fun c' _ => ?_)
          rw [hind]
          congr 1
          refine Finset.sum_congr rfl fun p _ => ?_
          simp [mulVec, dotProduct, Paths.ind, Finset.sum_ite_irrel]
      _ = _ := by
          simp only [Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]
          rw [Finset.sum_comm]
          simp only [Finset.sum_comm (s := (Finset.univ : Finset C))
            (t := (Finset.univ : Finset ι))]
          simp [M, modMatrix, G]
  rw [Pi.mul_apply, hx, show (fun p => g (P.cmp p) + 2 * (P.later d p : ZMod ℓ)) =
      G + (2 : ZMod ℓ) • T from rfl, ← r.qz_add, ← r.qz_intCast, ← r.qz_add]
  congr 1
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, Int.cast_neg, hd, hs, hB]
  linear_combination (-(G ⬝ᵥ M *ᵥ T) - T ⬝ᵥ M *ᵥ T) * r.four_mul_inv

end CartanReduction

end HenningsSmall
