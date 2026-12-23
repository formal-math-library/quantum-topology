/-
Merging beads along components with formal Cartan factors.
-/
import Canon.Lemmas.HenningsSmall.CartanGrading
import Canon.Lemmas.HenningsSmall.Paths

/-!
# Merging beads with formal Cartan factors

Let `A` be an algebra with a Cartan grading. A symmetric integer matrix `X` on positions stands
for the formal product of the factors `q ^ (- H X H / 4)`; conjugation by it is the map
`CartanGrading.conj X`. The beads of a closed braid followed by this formal factor are merged
along the components; the formal factor that remains belongs to the matrix added up over the
components.

## Main definitions

* `HenningsSmall.CartanGrading.conj`: conjugation by the formal factor.
* `HenningsSmall.CartanGrading.merge`: the merged beads.

## Main results

* `HenningsSmall.CartanGrading.merge_single_mul_first`,
  `HenningsSmall.CartanGrading.merge_single_mul_next`,
  `HenningsSmall.CartanGrading.merge_mul_conj_single_last`: moving a bead round a component.
-/

noncomputable section

open scoped TensorProduct
open Matrix Function

namespace HenningsSmall

namespace CartanGrading

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A] {q : kˣ}
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] (D : CartanGrading q 𝒜)
  {ι C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]

omit [DecidableEq ι] in
/-- Products in a commutative monoid of scalars distribute over elementary tensors. -/
theorem tprod_smul_mul (c : ι → k) (a : ι → A) :
    (PiTensorProduct.tprod k fun p => c p • a p) =
      (∏ p, c p) • PiTensorProduct.tprod k a :=
  MultilinearMap.map_smul_univ _ c a

omit [DecidableEq ι] [GradedAlgebra 𝒜] [Algebra k A] in
/-- A product of powers of `q` is the power of the sum. -/
theorem prod_qp (x : ι → ℤ) : ∏ p, qp q (x p) = qp q (∑ p, x p) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, qp_add, ih]

/-- The Cartan factors of a tensor. -/
def KzVec (x : ι → ℤ) : ⨂[k] _ : ι, A := PiTensorProduct.tprod k fun p => D.Kz (x p)

omit [GradedAlgebra 𝒜] [DecidableEq ι] in
/-- The Cartan factors move past a homogeneous tensor. -/
theorem KzVec_mul {d : ι → ℤ} {a : ι → A} (ha : ∀ p, a p ∈ 𝒜 (d p)) (x : ι → ℤ) :
    D.KzVec x * PiTensorProduct.tprod k a =
      qp q (2 * (x ⬝ᵥ d)) • (PiTensorProduct.tprod k a * D.KzVec x) := by
  rw [KzVec, PiTensorProduct.tprod_mul_tprod, PiTensorProduct.tprod_mul_tprod,
    show ((fun p => D.Kz (x p)) * a) = fun p => qp q (2 * x p * d p) • (a * fun r => D.Kz (x r)) p
      from funext fun p => D.Kz_mul _ _ _ (ha p), tprod_smul_mul, prod_qp]
  congr 2
  rw [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

omit [GradedAlgebra 𝒜] [Fintype ι] [DecidableEq ι] in
/-- Cartan factors multiply by adding exponents. -/
theorem KzVec_add (x y : ι → ℤ) : D.KzVec (x + y) = D.KzVec x * D.KzVec y := by
  rw [KzVec, KzVec, KzVec, PiTensorProduct.tprod_mul_tprod]
  exact congrArg _ (funext fun p => D.Kz_add _ _)

/-- Conjugation by the formal Cartan factor of `X`, on the tensor power. -/
def conjLinear (X : Matrix ι ι ℤ) : (⨂[k] _ : ι, A) →ₗ[k] ⨂[k] _ : ι, A :=
  liftHom 𝒜 fun d => qp q (-(d ⬝ᵥ X *ᵥ d)) •
    (LinearMap.mulRight k (D.KzVec (-(X *ᵥ d)))).compMultilinearMap (PiTensorProduct.tprod k)

/-- The value of the conjugation on a homogeneous tensor. -/
theorem conjLinear_tprod (X : Matrix ι ι ℤ) {d : ι → ℤ} {a : ι → A} (ha : ∀ p, a p ∈ 𝒜 (d p)) :
    D.conjLinear X (PiTensorProduct.tprod k a) =
      qp q (-(d ⬝ᵥ X *ᵥ d)) • (PiTensorProduct.tprod k a * D.KzVec (-(X *ᵥ d))) := by
  rw [conjLinear, liftHom_tprod 𝒜 _ ha]
  rfl

/-- For a symmetric matrix the conjugation is multiplicative. -/
theorem conjLinear_mul {X : Matrix ι ι ℤ} (hX : X.IsSymm) (x y : ⨂[k] _ : ι, A) :
    D.conjLinear X (x * y) = D.conjLinear X x * D.conjLinear X y := by
  revert x
  refine induction_homogeneous 𝒜 (fun d a ha => ?_) (by simp)
    (fun u v hu hv => by simp [add_mul, hu, hv]) (fun r u hu => by simp [hu])
  revert y
  refine induction_homogeneous 𝒜 (fun e b hb => ?_) (by simp)
    (fun u v hu hv => by simp [mul_add, hu, hv]) (fun r u hu => by simp [hu])
  have hab : ∀ p, (a * b) p ∈ 𝒜 ((d + e) p) := fun p => SetLike.mul_mem_graded (ha p) (hb p)
  rw [PiTensorProduct.tprod_mul_tprod, D.conjLinear_tprod X hab, D.conjLinear_tprod X ha,
    D.conjLinear_tprod X hb, smul_mul_smul_comm, ← qp_add, mul_assoc,
    ← mul_assoc (D.KzVec _), D.KzVec_mul hb, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← qp_add, mul_assoc _ (D.KzVec _), ← D.KzVec_add, ← mul_assoc,
    PiTensorProduct.tprod_mul_tprod]
  have hs : e ⬝ᵥ X *ᵥ d = d ⬝ᵥ X *ᵥ e := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hX.eq, dotProduct_comm]
  congr 2
  · simp only [mulVec_add, dotProduct_add, add_dotProduct, neg_dotProduct]
    rw [dotProduct_comm (X *ᵥ d) e, hs]
    ring
  · rw [mulVec_add, neg_add]

/-- Conjugation by the formal Cartan factor of a symmetric matrix, as an algebra map. -/
def conj (X : Matrix ι ι ℤ) (hX : X.IsSymm) : (⨂[k] _ : ι, A) →ₐ[k] ⨂[k] _ : ι, A :=
  AlgHom.ofLinearMap (D.conjLinear X) (by
    rw [PiTensorProduct.one_def,
      D.conjLinear_tprod X (d := 0) (a := 1) fun _ => SetLike.one_mem_graded 𝒜, mulVec_zero,
      dotProduct_zero, neg_zero, qp_zero, one_smul, neg_zero, KzVec]
    simp only [Pi.zero_apply, D.Kz_zero]
    exact one_mul _) (D.conjLinear_mul hX)

/-- The conjugation as a linear map. -/
@[simp] theorem conj_apply (X : Matrix ι ι ℤ) (hX : X.IsSymm) (x : ⨂[k] _ : ι, A) :
    D.conj X hX x = D.conjLinear X x := rfl

variable (P : Paths ι C) (X : Matrix ι ι ℤ)

/-- The merged value with degrees `U` crossed and the products `M` on the components. -/
def mergeVal (U : ι → ℤ) (M : C → A) : ⨂[k] _ : C, A :=
  qp q (-(U ⬝ᵥ X *ᵥ U)) • (PiTensorProduct.tprod k M * D.KzVec (-P.push (X *ᵥ U)))

/-- The beads merged along the components. -/
def merge : (⨂[k] _ : ι, A) →ₗ[k] ⨂[k] _ : C, A :=
  liftHom 𝒜 fun d => qp q (-(P.later d ⬝ᵥ X *ᵥ P.later d)) •
    (LinearMap.mulRight k (D.KzVec (-P.push (X *ᵥ P.later d)))).compMultilinearMap
      (P.mergeMul k A)

omit [Fintype C] in
/-- The merged value of a homogeneous tensor. -/
theorem merge_tprod {d : ι → ℤ} {b : ι → A} (hb : ∀ p, b p ∈ 𝒜 (d p)) :
    D.merge P X (PiTensorProduct.tprod k b) =
      D.mergeVal P X (P.later d) fun c => ((P.path c).map b).prod := by
  rw [merge, liftHom_tprod 𝒜 _ hb]
  rfl

/-- Cartan factors among the beads of a product along the components move to its end. -/
theorem mergeMul_mul_K {d : ι → ℤ} {b : ι → A} (hb : ∀ p, b p ∈ 𝒜 (d p)) (x : ι → ℤ) :
    (PiTensorProduct.tprod k fun c => ((P.path c).map fun p => b p * D.Kz (x p)).prod) =
      qp q (2 * (x ⬝ᵥ P.later d)) •
        (PiTensorProduct.tprod k (fun c => ((P.path c).map b).prod) * D.KzVec (P.push x)) := by
  simp only [D.prod_mul_K hb x, tprod_smul_mul, prod_qp, ← Finset.mul_sum, P.sum_tailPair,
    P.sum_map_path, KzVec, PiTensorProduct.tprod_mul_tprod]
  rfl

omit [Fintype C] in
/-- A bead put before the first place of a component stays in front of it. -/
theorem merge_single_mul_first {c : C} {s : ι} {l : List ι} (h : P.path c = s :: l) {e : ℤ}
    {a : A} (ha : a ∈ 𝒜 e) (Y : ⨂[k] _ : ι, A) :
    D.merge P X (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) s a * Y) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) c a * D.merge P X Y := by
  revert Y
  refine induction_homogeneous 𝒜 (fun d b hb => ?_) (by simp)
    (fun u v hu hv => by simp only [mul_add, map_add, hu, hv])
    (fun r u hu => by simp only [mul_smul_comm, map_smul, hu])
  have hs : P.cmp s = c := (P.mem_path s c).1 (by simp [h])
  have hn := P.nodup c
  rw [h, List.nodup_cons] at hn
  have hb' : ∀ p, ((Pi.mulSingle s a * b : ι → A) p) ∈ 𝒜 ((Pi.single s e + d : ι → ℤ) p) :=
    fun p => by
    refine SetLike.mul_mem_graded ?_ (hb p)
    rcases eq_or_ne p s with rfl | hp
    · simpa using ha
    · simpa [hp] using SetLike.one_mem_graded 𝒜
  simp only [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
    PiTensorProduct.tprod_mul_tprod]
  rw [D.merge_tprod P X hb', D.merge_tprod P X hb, P.later_add, P.later_single_first h e,
    zero_add, mergeVal, mergeVal, mul_smul_comm, ← mul_assoc, PiTensorProduct.tprod_mul_tprod]
  congr 3
  funext c'
  rw [Pi.mul_apply]
  rcases eq_or_ne c' c with rfl | hc
  · rw [Pi.mulSingle_eq_same, h, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      Pi.mul_apply, Pi.mulSingle_eq_same, mul_assoc]
    congr 2
    refine congrArg _ (List.map_congr_left fun r hr => ?_)
    simp [ne_of_mem_of_not_mem hr hn.1]
  · rw [Pi.mulSingle_eq_of_ne hc, one_mul]
    refine congrArg _ (List.map_congr_left fun r hr => ?_)
    have : r ≠ s := fun e' => hc (((P.mem_path r c').1 hr).symm.trans (e' ▸ hs))
    simp [this]

/-- The merged value when a bead is put after one place through the conjugation. -/
theorem merge_mul_conj_single {p : ι} {d : ι → ℤ} {b : ι → A} (hb : ∀ r, b r ∈ 𝒜 (d r))
    (hX : X.IsSymm) {e : ℤ} {a : A} (ha : a ∈ 𝒜 e) :
    D.merge P X (PiTensorProduct.tprod k b *
        D.conjLinear X (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) p a)) =
      D.mergeVal P X (P.later (d + Pi.single p e) + Pi.single p e) fun c =>
        ((P.path c).map (b * Pi.mulSingle p a)).prod := by
  have ha' : ∀ r, (Pi.mulSingle p a : ι → A) r ∈ 𝒜 ((Pi.single p e : ι → ℤ) r) := fun r => by
    rcases eq_or_ne r p with rfl | hr
    · simpa using ha
    · simpa [hr] using SetLike.one_mem_graded 𝒜
  set δ : ι → ℤ := Pi.single p e with hδ
  set x : ι → ℤ := -(X *ᵥ δ)
  set b' : ι → A := b * Pi.mulSingle p a
  have hb' : ∀ r, b' r ∈ 𝒜 ((d + δ) r) := fun r => SetLike.mul_mem_graded (hb r) (ha' r)
  have hbK : ∀ r, (fun r => b' r * D.Kz (x r)) r ∈ 𝒜 ((d + δ) r) := fun r => by
    simpa using SetLike.mul_mem_graded (hb' r) (D.Kz_mem (x r))
  simp only [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply]
  rw [D.conjLinear_tprod X ha', mul_smul_comm, map_smul, ← mul_assoc,
    PiTensorProduct.tprod_mul_tprod, show PiTensorProduct.tprod k b' * D.KzVec x =
      PiTensorProduct.tprod k (fun r => b' r * D.Kz (x r)) from
      PiTensorProduct.tprod_mul_tprod _ _, D.merge_tprod P X hbK]
  set T := P.later (d + δ)
  rw [mergeVal, mergeVal, D.mergeMul_mul_K P hb', smul_mul_assoc, smul_smul, smul_smul,
    mul_assoc _ (D.KzVec _), ← D.KzVec_add, ← qp_add, ← qp_add]
  have hs : δ ⬝ᵥ X *ᵥ T = T ⬝ᵥ X *ᵥ δ := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hX.eq, dotProduct_comm]
  congr 2
  · simp only [x, mulVec_add, dotProduct_add, add_dotProduct, neg_dotProduct]
    rw [dotProduct_comm (X *ᵥ δ) T, hs]
    ring
  · refine congrArg D.KzVec (funext fun c => ?_)
    simp [Paths.push, x, mulVec_add, dotProduct_add, add_comm]

/-- A bead put before the second of two adjacent places is the bead put after the first one. -/
theorem merge_single_mul_next (hX : X.IsSymm) {c : C} {l₁ l₂ : List ι} {p s : ι}
    (h : P.path c = l₁ ++ p :: s :: l₂) {e : ℤ} {a : A} (ha : a ∈ 𝒜 e) (Y : ⨂[k] _ : ι, A) :
    D.merge P X (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) s a * Y) =
      D.merge P X (Y * D.conjLinear X
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) p a)) := by
  revert Y
  refine induction_homogeneous 𝒜 (fun d b hb => ?_) (by simp)
    (fun u v hu hv => by simp only [mul_add, add_mul, map_add, hu, hv])
    (fun r u hu => by simp only [mul_smul_comm, smul_mul_assoc, map_smul, hu])
  have hn := P.nodup c
  rw [h] at hn
  have hb' : ∀ r, ((Pi.mulSingle s a * b : ι → A) r) ∈ 𝒜 ((Pi.single s e + d : ι → ℤ) r) :=
    fun r => by
    refine SetLike.mul_mem_graded ?_ (hb r)
    rcases eq_or_ne r s with rfl | hr
    · simpa using ha
    · simpa [hr] using SetLike.one_mem_graded 𝒜
  rw [D.merge_mul_conj_single P X hb hX ha]
  simp only [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
    PiTensorProduct.tprod_mul_tprod]
  rw [D.merge_tprod P X hb', P.later_add, P.later_add, P.later_single_adjacent h e,
    show P.later (Pi.single p e) + Pi.single p e + P.later d =
      P.later d + P.later (Pi.single p e) + Pi.single p e by abel]
  congr 1
  funext c'
  have hn1 := List.nodup_append.1 hn
  have hn2 := List.nodup_cons.1 hn1.2.1
  have hn3 := List.nodup_cons.1 hn2.2
  have hpc : P.cmp p = c := (P.mem_path p c).1 (by simp [h])
  have hsc : P.cmp s = c := (P.mem_path s c).1 (by simp [h])
  rcases eq_or_ne c' c with rfl | hc
  · have e₁ : l₁.map (Pi.mulSingle s a * b) = l₁.map b := List.map_congr_left fun r hr => by
      simp [show r ≠ s from fun e' => hn1.2.2 r hr s (by simp) e']
    have e₂ : l₁.map (b * Pi.mulSingle p a) = l₁.map b := List.map_congr_left fun r hr => by
      simp [show r ≠ p from fun e' => hn1.2.2 r hr p (by simp) e']
    have e₃ : l₂.map (Pi.mulSingle s a * b) = l₂.map b := List.map_congr_left fun r hr => by
      simp [ne_of_mem_of_not_mem hr hn3.1]
    have e₄ : l₂.map (b * Pi.mulSingle p a) = l₂.map b := List.map_congr_left fun r hr => by
      simp [show r ≠ p from fun e' => hn2.1 (e' ▸ List.mem_cons_of_mem _ hr)]
    have hps : p ≠ s := fun e' => hn2.1 (by simp [e'])
    simp only [h, List.map_append, List.map_cons, e₁, e₂, e₃, e₄, List.prod_append,
      List.prod_cons, Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hps,
      Pi.mulSingle_eq_of_ne hps.symm, one_mul, mul_one, mul_assoc]
  · refine congrArg _ (List.map_congr_left fun r hr => ?_)
    have hrc := (P.mem_path r c').1 hr
    simp [show r ≠ s from fun e' => hc (hrc.symm.trans (e' ▸ hsc)),
      show r ≠ p from fun e' => hc (hrc.symm.trans (e' ▸ hpc))]

omit [DecidableEq ι] [Fintype C] in
/-- The matrix added up over the components is symmetric. -/
theorem isSymm_pushMatrix (hX : X.IsSymm) : (P.pushMatrix X).IsSymm :=
  Matrix.IsSymm.ext fun c c' => by
    simp only [Paths.pushMatrix, of_apply]
    rw [dotProduct_mulVec, ← mulVec_transpose, hX.eq, dotProduct_comm]

/-- A bead put after the last place of a component passes the remaining factor of the matrix
added up over the components. -/
theorem merge_mul_conj_single_last (hX : X.IsSymm) {c : C} {l : List ι} {p : ι}
    (h : P.path c = l ++ [p]) {e : ℤ} {a : A} (ha : a ∈ 𝒜 e) (Y : ⨂[k] _ : ι, A) :
    D.merge P X (Y * D.conjLinear X
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) p a)) =
      D.merge P X Y * D.conjLinear (P.pushMatrix X)
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) c a) := by
  revert Y
  refine induction_homogeneous 𝒜 (fun d b hb => ?_) (by simp)
    (fun u v hu hv => by simp only [add_mul, map_add, hu, hv])
    (fun r u hu => by simp only [smul_mul_assoc, map_smul, hu])
  have hpc : P.cmp p = c := (P.mem_path p c).1 (by simp [h])
  have hn := P.nodup c
  rw [h, List.nodup_append] at hn
  set ε : C → ℤ := Pi.single c e
  have ha' : ∀ c', (Pi.mulSingle c a : C → A) c' ∈ 𝒜 (ε c') := fun c' => by
    rcases eq_or_ne c' c with rfl | hc
    · simpa [ε] using ha
    · simpa [ε, hc] using SetLike.one_mem_graded 𝒜
  rw [D.merge_mul_conj_single P X hb hX ha, D.merge_tprod P X hb, P.later_add, add_assoc,
    P.later_single_last h e]
  simp only [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply]
  rw [D.conjLinear_tprod _ ha']
  set T := P.later d
  set M : C → A := fun c' => ((P.path c').map b).prod
  have hprod : (fun c' => ((P.path c').map (b * Pi.mulSingle p a)).prod) =
      M * Pi.mulSingle c a := by
    funext c'
    rcases eq_or_ne c' c with rfl | hc
    · have e₁ : l.map (b * Pi.mulSingle p a) = l.map b := List.map_congr_left fun r hr => by
        simp [show r ≠ p from fun e' => hn.2.2 r hr p (by simp) e']
      simp [M, h, e₁, mul_assoc]
    · rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne hc, mul_one]
      refine congrArg _ (List.map_congr_left fun r hr => ?_)
      simp [show r ≠ p from fun e' => hc (((P.mem_path r c').1 hr).symm.trans (e' ▸ hpc))]
  rw [hprod, mergeVal, mergeVal, smul_mul_smul_comm, mul_assoc,
    ← mul_assoc (D.KzVec _), D.KzVec_mul ha', smul_mul_assoc, mul_smul_comm, smul_smul,
    ← qp_add, ← qp_add, mul_assoc _ (D.KzVec _), ← D.KzVec_add, ← mul_assoc,
    PiTensorProduct.tprod_mul_tprod]
  have hs : P.ind c ⬝ᵥ X *ᵥ T = T ⬝ᵥ X *ᵥ P.ind c := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hX.eq, dotProduct_comm]
  congr 2
  · simp only [ε, Paths.push, Paths.pushMatrix, mulVec_add, mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_single, mulVec_single, col_apply, of_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, Pi.neg_apply, single_dotProduct]
    rw [hs]
    ring
  · refine congrArg D.KzVec (funext fun c' => ?_)
    simp only [ε, Paths.push, Paths.pushMatrix, mulVec_add, mulVec_smul, dotProduct_add,
      dotProduct_smul, Pi.add_apply, Pi.neg_apply, mulVec_single, col_apply, of_apply,
      Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
    ring

end CartanGrading

end HenningsSmall
