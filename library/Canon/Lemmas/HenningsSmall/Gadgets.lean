/-
Crossings and kinks as intertwiners.
-/
import Canon.Lemmas.HenningsSmall.Intertwiner
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Crossings and kinks

A crossing reduction is a reduction of a graded Hopf algebra to a Hopf algebra together with lifts
of the elements at crossings and kinks: up to formal Cartan factors the lifts intertwine the
coproducts exactly. It gives intertwiners for crossings and kinks anywhere in a list of positions.

## Main definitions

* `HenningsSmall.pairMap`: two factors put on two indices.
* `HenningsSmall.CrossingReduction`: the data.
* `HenningsSmall.CrossingReduction.letter`, `HenningsSmall.CrossingReduction.kink`: the
  intertwiners.

## Main results

* `HenningsSmall.CrossingReduction.ev_letterPad`, `HenningsSmall.CrossingReduction.ev_kinkPad`.
-/

noncomputable section

open scoped TensorProduct
open Matrix Function Coalgebra

namespace HenningsSmall

/-- The sign of a crossing. -/
def sgn (o : Bool) : ℤ := if o then 1 else -1

section pairMap

variable {k B : Type*} [CommSemiring k] [Semiring B] [Bialgebra k B] {ι : Type*} [DecidableEq ι]

variable (k) in
/-- Two factors put on two indices. -/
def pairMap (p r : ι) : B ⊗[k] B →ₗ[k] ⨂[k] _ : ι, B :=
  LinearMap.mul' k _ ∘ₗ TensorProduct.map (bead k p).toLinearMap (bead k r).toLinearMap

/-- The value on an elementary tensor. -/
@[simp] theorem pairMap_tmul (p r : ι) (a b : B) :
    pairMap k p r (a ⊗ₜ[k] b) = bead k p a * bead k r b := by
  simp [pairMap]

/-- On different indices the map is multiplicative. -/
theorem pairMap_mul {p r : ι} (h : p ≠ r) (x y : B ⊗[k] B) :
    pairMap k p r (x * y) = pairMap k p r x * pairMap k p r y := by
  have e : ∀ z : B ⊗[k] B, pairMap k p r z =
      Algebra.TensorProduct.lift (bead k p) (bead k r) (fun a b => commute_bead h a b) z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add u w hu hw => simp only [map_add, hu, hw]
  rw [e, e, e, map_mul]

/-- Beads on other indices commute with the image. -/
theorem commute_pairMap {p r t : ι} (hp : t ≠ p) (hr : t ≠ r) (x : B ⊗[k] B) (b : B) :
    Commute (pairMap k p r x) (bead k t b) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    rw [pairMap_tmul]
    exact (commute_bead hp.symm a b).mul_left (commute_bead hr.symm c b)
  | add u w hu hw => rw [map_add]; exact hu.add_left hw

end pairMap

section crossMatrix

variable {ι : Type*} [DecidableEq ι]

/-- The matrix of a crossing of the indices `p` and `r`. -/
def crossMatrix (p r : ι) (s : ℤ) : Matrix ι ι ℤ := Matrix.single p r s + Matrix.single r p s

/-- The matrix of a crossing is symmetric. -/
theorem isSymm_crossMatrix (p r : ι) (s : ℤ) : (crossMatrix p r s).IsSymm := by
  simp [crossMatrix, Matrix.IsSymm, Matrix.transpose_add, add_comm]

/-- The matrix of a crossing vanishes away from its indices. -/
theorem crossMatrix_apply_of_ne {p r t : ι} (hp : t ≠ p) (hr : t ≠ r) (s : ℤ) (x : ι) :
    crossMatrix p r s x t = 0 := by
  simp [crossMatrix, hp.symm, hr.symm]

end crossMatrix

/-- A reduction of a graded Hopf algebra to a Hopf algebra, with lifts of the elements at crossings
and kinks. -/
structure CrossingReduction {k A : Type*} [CommSemiring k] [Semiring A] [HopfAlgebra k A] {q : kˣ}
    {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] (D : CartanGrading q 𝒜) (H : Type*) [Semiring H]
    [HopfAlgebra k H] (ℓ : ℕ) [NeZero ℓ] extends CartanReduction D H ℓ where
  comul_red : ∀ a, comul (R := k) (red a) =
    TensorProduct.map red.toLinearMap red.toLinearMap (comul (R := k) a)
  counit_red : ∀ a, counit (R := k) (red a) = counit (R := k) a
  comul_mem : ∀ (d : ℤ) (a : A), a ∈ 𝒜 d → comul (R := k) a ∈
    Submodule.span k {z : A ⊗[k] A | ∃ (e : ℤ) (x y : A), x ∈ 𝒜 e ∧ y ∈ 𝒜 (d - e) ∧ z = x ⊗ₜ[k] y}
  comul_Kz : ∀ n, comul (R := k) (D.Kz n) = D.Kz n ⊗ₜ[k] D.Kz n
  counit_Kz : ∀ n, counit (R := k) (D.Kz n) = 1
  comul_π : ∀ g, comul (R := k) (π g) = ∑ h, π h ⊗ₜ[k] π (g - h)
  antipode_conj : ∀ a : A, ∑ i ∈ (ℛ k a).index,
    (ℛ k a).right i * (D.Kz (-1) * HopfAlgebra.antipode k ((ℛ k a).left i) * D.Kz 1) =
      algebraMap k A (counit (R := k) a)
  /-- The lifts at crossings, the left factor on the strand in the left position. -/
  θ : Bool → A ⊗[k] A
  /-- The elements at crossings, the left factor on the strand in the left position. -/
  crossing : Bool → H ⊗[k] H
  θ_intertwines : ∀ (o : Bool) {ι : Type} [Fintype ι] [DecidableEq ι] (p r : ι), p ≠ r → ∀ a : A,
    pairMap k p r (θ o) * D.conjLinear (crossMatrix p r (sgn o)) (coprodList k A [p, r] a) =
      coprodList k A [r, p] a * pairMap k p r (θ o)
  crossing_eq : ∀ o : Bool, Algebra.TensorProduct.map red red (θ o) *
    (∑ g, ∑ h, qz q (-((sgn o : ℤ) : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ * g * h) • (π g ⊗ₜ[k] π h)) =
      crossing o
  /-- The lifts at kinks. -/
  κ : Bool → A
  /-- The elements at kinks. -/
  curl : Bool → H
  κ_intertwines : ∀ (o : Bool) (d : ℤ) (a : A), a ∈ 𝒜 d →
    qp q (-(2 * sgn o * d * d)) • (κ o * (a * D.Kz (-(2 * sgn o * d)))) = a * κ o
  curl_eq : ∀ o : Bool, red (κ o) *
    (∑ g, qz q (-((sgn o : ℤ) : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ * g * g) • π g) = curl o

namespace CartanReduction

variable {k A H : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Semiring H] [Bialgebra k H]
  {q : kˣ} {𝒜 : ℤ → Submodule k A} {D : CartanGrading q 𝒜} {ℓ : ℕ} [NeZero ℓ]
  (r : CartanReduction D H ℓ) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An idempotent on one index is diagonal. -/
theorem bead_π (p : ι) (g : ZMod ℓ) :
    bead k p (r.π g) = r.diag fun h : ι → ZMod ℓ => if h p = g then 1 else 0 := by
  rw [bead, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply, diag,
    show (Pi.mulSingle p (r.π g) : ι → H) =
      fun t => ∑ x, (if t = p → x = g then (1 : k) else 0) • r.π x from funext fun t => by
        rcases eq_or_ne t p with rfl | ht
        · simp
        · simp [ht, r.π_sum],
    MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [MultilinearMap.map_smul_univ]
  congr 1
  rcases eq_or_ne (h p) g with e | e
  · rw [if_pos e, Finset.prod_eq_one fun t _ => if_pos fun ht => by rw [ht, e]]
  · rw [if_neg e, Finset.prod_eq_zero (Finset.mem_univ p) (if_neg fun H => e (H rfl))]

end CartanReduction

namespace CrossingReduction

variable {k A H : Type*} [CommSemiring k] [Semiring A] [HopfAlgebra k A] [Semiring H]
  [HopfAlgebra k H] {q : kˣ} {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {D : CartanGrading q 𝒜}
  {ℓ : ℕ} [NeZero ℓ] (r : CrossingReduction D H ℓ) {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The reduction of a bead. -/
theorem redPi_bead (p : ι) (a : A) : r.redPi ι (bead k p a) = bead k p (r.red a) := by
  simp only [bead, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
    CartanReduction.redPi_tprod]
  exact congrArg _ (funext fun t => Pi.apply_mulSingle (fun _ => ⇑r.red) (fun _ => map_one _) p a t)

omit [Fintype ι] in
/-- The reduction carries coproducts along lists. -/
theorem redPi_coprodList (l : List ι) (a : A) :
    r.redPi ι (coprodList k A l a) = coprodList k H l (r.red a) := by
  have h := comp_coprodList (r.redPi ι) r.red.toLinearMap r.comul_red r.counit_red (fun p => [p])
    (l := l) (fun p _ b => by
      rw [coprodList_singleton, r.redPi_bead]
      rfl) a
  simpa [List.flatMap_singleton'] using h

/-- The crossing intertwiner on the positions of `p` and `t`. -/
def letter (o : Bool) {p t : ι} (h : p ≠ t) : Intertwiner D [p, t] [t, p] where
  Θ := pairMap k p t (r.θ o)
  X := crossMatrix p t (sgn o)
  isSymm := isSymm_crossMatrix p t _
  intertwines := r.θ_intertwines o p t h

/-- The crossing intertwiner inside a longer list. -/
def letterPad (o : Bool) (u w : List ι) {p t : ι} (h : (u ++ [p, t] ++ w).Nodup) :
    Intertwiner D (u ++ [p, t] ++ w) (u ++ [t, p] ++ w) :=
  have hu : ∀ x ∈ u, x ≠ p ∧ x ≠ t := fun x hx =>
    ⟨fun e => (List.nodup_append.1 (List.nodup_append.1 h).1).2.2 x hx p (by simp) e,
      fun e => (List.nodup_append.1 (List.nodup_append.1 h).1).2.2 x hx t (by simp) e⟩
  have hw : ∀ x ∈ w, x ≠ p ∧ x ≠ t := fun x hx =>
    ⟨fun e => (List.nodup_append.1 h).2.2 p (by simp) x hx e.symm,
      fun e => (List.nodup_append.1 h).2.2 t (by simp) x hx e.symm⟩
  (r.letter o (p := p) (t := t) (by
    intro e
    subst e
    simpa using (List.nodup_append.1 (List.nodup_append.1 h).1).2.1)).pad u w
    (fun x hx => commute_pairMap (hu x hx).1 (hu x hx).2 _)
    (fun x hx => crossMatrix_apply_of_ne (hu x hx).1 (hu x hx).2 _)
    (fun x hx => crossMatrix_apply_of_ne (hw x hx).1 (hw x hx).2 _)
    (fun x hx => commute_pairMap (hw x hx).1 (hw x hx).2 _)

/-- The image of the lift of a crossing is the element of the crossing. -/
theorem redPi_pairMap_mul_gauss (o : Bool) {p t : ι} (h : p ≠ t) :
    r.redPi ι (pairMap k p t (r.θ o)) * r.gauss (crossMatrix p t (sgn o)) =
      pairMap k p t (r.crossing o) := by
  have hred : ∀ z : A ⊗[k] A, r.redPi ι (pairMap k p t z) =
      pairMap k p t (Algebra.TensorProduct.map r.red r.red z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [pairMap_tmul, map_mul, r.redPi_bead, r.redPi_bead, Algebra.TensorProduct.map_tmul,
        pairMap_tmul]
    | add u w hu hw => simp only [map_add, hu, hw]
  rw [hred, ← r.crossing_eq o, pairMap_mul h]
  congr 1
  simp only [map_sum, map_smul, pairMap_tmul, r.bead_π, r.diag_mul]
  simp only [CartanReduction.gauss, CartanReduction.diag, Finset.smul_sum, smul_smul]
  conv_rhs => arg 2; ext g; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.mul_apply, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  congr 1
  congr 1
  have h2 : (2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ = 1 := by
    exact_mod_cast ZMod.coe_mul_inv_eq_one 2 (Nat.coprime_two_left.mpr r.odd)
  simp only [CartanReduction.modMatrix, crossMatrix, dotProduct, mulVec, map_apply,
    Matrix.add_apply,
    Matrix.single_apply, Int.cast_add, apply_ite (Int.cast : ℤ → ZMod ℓ), Int.cast_zero, add_mul,
    ite_mul, zero_mul, Finset.sum_add_distrib, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_const_zero, mul_add, mul_ite, mul_zero]
  linear_combination -((sgn o : ZMod ℓ) * x p * x t) *
    ((2 : ZMod ℓ)⁻¹ * r.four_mul_inv - 2 * (4 : ZMod ℓ)⁻¹ * h2)

/-- The image of a crossing intertwiner. -/
theorem ev_letterPad (o : Bool) (u w : List ι) {p t : ι} (h : (u ++ [p, t] ++ w).Nodup) :
    (r.letterPad o u w h).ev r.toCartanReduction = pairMap k p t (r.crossing o) :=
  r.redPi_pairMap_mul_gauss o fun e => by
    subst e
    simpa using (List.nodup_append.1 (List.nodup_append.1 h).1).2.1

/-- The kink intertwiner at `p`. -/
def kink (o : Bool) (p : ι) : Intertwiner D [p] [p] where
  Θ := bead k p (r.κ o)
  X := Matrix.single p p (2 * sgn o)
  isSymm := by simp [Matrix.IsSymm]
  intertwines a := by
    rw [coprodList_singleton, AlgHom.toLinearMap_apply]
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => rw [map_zero (bead k p), map_zero, mul_zero, zero_mul]
    | homogeneous a =>
      rename_i d
      have hK : D.KzVec (fun x => -(d * Matrix.single p p (2 * sgn o) x p)) =
          bead k p (D.Kz (-(2 * sgn o * d))) := by
        rw [bead, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
          CartanGrading.KzVec]
        refine congrArg _ (funext fun x => ?_)
        rcases eq_or_ne x p with rfl | hx
        · simp [mul_comm]
        · simp [hx, Ne.symm hx, D.Kz_zero]
      rw [D.conjLinear_bead _ a.2, hK, mul_smul_comm, ← map_mul, ← map_mul, ← map_smul, ← map_mul,
        ← r.κ_intertwines o d a a.2]
      congr 3
      simp only [Matrix.single_apply_same]
      ring
    | add a b ha hb => rw [map_add (bead k p), map_add, mul_add, add_mul, ha, hb]

/-- The kink intertwiner inside a longer list. -/
def kinkPad (o : Bool) (u w : List ι) {p : ι} (h : (u ++ [p] ++ w).Nodup) :
    Intertwiner D (u ++ [p] ++ w) (u ++ [p] ++ w) :=
  have hu : ∀ x ∈ u, x ≠ p := fun x hx e =>
    (List.nodup_append.1 (List.nodup_append.1 h).1).2.2 x hx p (by simp) e
  have hw : ∀ x ∈ w, x ≠ p := fun x hx e =>
    (List.nodup_append.1 h).2.2 p (by simp) x hx e.symm
  (r.kink o p).pad u w
    (fun x hx _ => commute_bead (hu x hx).symm _ _)
    (fun x hx _ => Matrix.single_apply_of_col_ne p _ (hu x hx).symm _)
    (fun x hx _ => Matrix.single_apply_of_col_ne p _ (hw x hx).symm _)
    (fun x hx _ => commute_bead (hw x hx).symm _ _)

/-- The image of a kink intertwiner. -/
theorem ev_kinkPad (o : Bool) (u w : List ι) {p : ι} (h : (u ++ [p] ++ w).Nodup) :
    (r.kinkPad o u w h).ev r.toCartanReduction = bead k p (r.curl o) := by
  show r.redPi ι (bead k p (r.κ o)) * r.gauss (Matrix.single p p (2 * sgn o)) = _
  rw [redPi_bead, ← r.curl_eq o, map_mul, map_sum]
  congr 1
  simp only [map_smul, r.bead_π, CartanReduction.gauss, CartanReduction.diag, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  congr 2
  have h2 : (2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ = 1 := by
    exact_mod_cast ZMod.coe_mul_inv_eq_one 2 (Nat.coprime_two_left.mpr r.odd)
  simp only [CartanReduction.modMatrix, dotProduct, mulVec, map_apply, Matrix.single_apply,
    apply_ite (Int.cast : ℤ → ZMod ℓ), Int.cast_zero, Int.cast_mul, Int.cast_ofNat, ite_mul,
    zero_mul, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const_zero, mul_ite, mul_zero]
  linear_combination -((sgn o : ZMod ℓ) * x p * x p) *
    ((2 : ZMod ℓ)⁻¹ * r.four_mul_inv - 2 * (4 : ZMod ℓ)⁻¹ * h2)

end CrossingReduction

end HenningsSmall
