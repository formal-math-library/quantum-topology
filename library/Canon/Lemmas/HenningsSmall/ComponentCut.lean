/-
Cutting a component that is not linked with the others.
-/
import Canon.Lemmas.HenningsSmall.Cut
import Canon.Lemmas.HenningsSmall.Gadgets
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Cutting an unlinked component

Let the components of a closed intertwiner be evaluated by cyclic functionals. When the row of a
component `j` in the matrix of the components vanishes off the diagonal, the value is that of `j`
alone on the image of a twisted central element of the graded algebra: the element obtained by
cutting `j` and evaluating the other components.

## Main definitions

* `HenningsSmall.splitFactor`: a tensor power split at one factor.
* `HenningsSmall.CartanReduction.cartanFactor`: the factor of a single component.

## Main results

* `HenningsSmall.CrossingReduction.exists_cut`: the value through a twisted central element.
-/

noncomputable section

open scoped TensorProduct
open Matrix Function Coalgebra

namespace HenningsSmall

section Value

variable {k B : Type*} [CommSemiring k] [Semiring B] [Algebra k B] {C : Type*} [Fintype C]

/-- The product of functionals, one on each factor. -/
def prodForm (μ : C → B →ₗ[k] k) : (⨂[k] _ : C, B) →ₗ[k] k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k C k).compLinearMap μ)

/-- The value on an elementary tensor. -/
@[simp] theorem prodForm_tprod (μ : C → B →ₗ[k] k) (b : C → B) :
    prodForm μ (PiTensorProduct.tprod k b) = ∏ c, μ c (b c) := by
  simp [prodForm]

/-- A product of cyclic functionals is cyclic. -/
theorem prodForm_mul_comm {μ : C → B →ₗ[k] k} (hμ : ∀ c x y, μ c (x * y) = μ c (y * x))
    (u w : ⨂[k] _ : C, B) : prodForm μ (u * w) = prodForm μ (w * u) := by
  induction u using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [add_mul, mul_add, map_add, hx, hy]
  | smul_tprod c a =>
    induction w using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [add_mul, mul_add, map_add, hx, hy]
    | smul_tprod e b =>
      simp only [smul_mul_assoc, mul_smul_comm, PiTensorProduct.tprod_mul_tprod, map_smul,
        prodForm_tprod, Pi.mul_apply, hμ _ (a _) (b _)]
      rw [smul_comm]

variable [hC : DecidableEq C]

variable (k B) in
/-- A tensor power split at the factor `j`. -/
def splitFactor (j : C) : (⨂[k] _ : C, B) →ₐ[k] B ⊗[k] (⨂[k] _ : C, B) :=
  PiTensorProduct.liftAlgHom
    { toFun := fun b => b j ⊗ₜ[k] PiTensorProduct.tprod k (update b j 1)
      map_update_add' := fun {dec} b c x y => by
        obtain rfl := Subsingleton.elim dec hC
        rcases eq_or_ne c j with rfl | h
        · simp [TensorProduct.add_tmul, update_idem]
        · rw [update_of_ne h.symm, update_of_ne h.symm, update_of_ne h.symm, update_comm h,
            update_comm h, update_comm h, MultilinearMap.map_update_add, TensorProduct.tmul_add]
      map_update_smul' := fun {dec} b c e x => by
        obtain rfl := Subsingleton.elim dec hC
        rcases eq_or_ne c j with rfl | h
        · simp [TensorProduct.smul_tmul', update_idem]
        · rw [update_of_ne h.symm, update_of_ne h.symm, update_comm h, update_comm h,
            MultilinearMap.map_update_smul, TensorProduct.tmul_smul] }
    (by simp [Algebra.TensorProduct.one_def, PiTensorProduct.one_def, Pi.one_def])
    fun x y => by
      simp only [MultilinearMap.coe_mk, Pi.mul_apply, Algebra.TensorProduct.tmul_mul_tmul,
        PiTensorProduct.tprod_mul_tprod]
      congr 2
      funext c
      rcases eq_or_ne c j with rfl | h
      · simp
      · simp [h]

omit [Fintype C] in
/-- The value on an elementary tensor. -/
theorem splitFactor_tprod (j : C) (b : C → B) :
    splitFactor k B j (PiTensorProduct.tprod k b) =
      b j ⊗ₜ[k] PiTensorProduct.tprod k (update b j 1) := by
  simp [splitFactor]

omit [Fintype C] in
/-- A tensor with the unit at `j` splits off the unit. -/
theorem splitFactor_tprod_of_eq_one {j : C} {b : C → B} (h : b j = 1) :
    splitFactor k B j (PiTensorProduct.tprod k b) = 1 ⊗ₜ[k] PiTensorProduct.tprod k b := by
  rw [splitFactor_tprod, h, update_eq_self_iff.2 h.symm]

end Value

namespace CartanReduction

variable {k A H : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Semiring H] [Algebra k H]
  {q : kˣ} {𝒜 : ℤ → Submodule k A} {D : CartanGrading q 𝒜} {ℓ : ℕ} [NeZero ℓ]
  (r : CartanReduction D H ℓ) {C : Type*} [Fintype C] [DecidableEq C]

/-- The factor `∑ q ^ (- f g g / 4) π g` of a single component. -/
def cartanFactor (f : ℤ) : H :=
  ∑ g, qz q (-(4 : ZMod ℓ)⁻¹ * ((f : ZMod ℓ) * g * g)) • r.π g

/-- Single factors multiply to that of the sum. -/
theorem cartanFactor_mul (a b : ℤ) :
    r.cartanFactor a * r.cartanFactor b = r.cartanFactor (a + b) := by
  simp only [cartanFactor, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, r.π_mul, smul_ite,
    smul_zero]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← r.qz_add, Int.cast_add]
  congr 2
  ring

/-- The single factor of zero is one. -/
theorem cartanFactor_zero : r.cartanFactor 0 = 1 := by
  simp [cartanFactor, r.π_sum, qz]

/-- The single factor read from a reduced kink. -/
theorem cartanFactor_two_mul (s : ℤ) :
    r.cartanFactor (2 * s) =
      ∑ g, qz q (-((s : ℤ) : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ * g * g) • r.π g := by
  have h2 : (2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ = 1 := by
    exact_mod_cast ZMod.coe_mul_inv_eq_one 2 (Nat.coprime_two_left.mpr r.odd)
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 2
  push_cast
  linear_combination -((s : ZMod ℓ) * g * g) *
    ((2 : ZMod ℓ)⁻¹ * r.four_mul_inv - 2 * (4 : ZMod ℓ)⁻¹ * h2)

/-- Evaluation at a factor that the weights do not couple to the others. -/
theorem prodForm_mul_diag_mul_bead {μ : C → H →ₗ[k] k} {ε : H →ₗ[k] k} (hε : ε 1 = 1) (j : C)
    {F : (C → ZMod ℓ) → k} (hF : ∀ h x, F (update h j x) = F h) (b : C → H) (w : H) :
    prodForm μ (PiTensorProduct.tprod k b * r.diag F * PiTensorProduct.tprod k (Pi.mulSingle j w)) =
      μ j (b j * w) *
        prodForm (update μ j ε) (PiTensorProduct.tprod k (update b j 1) * r.diag F) := by
  simp only [diag, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    PiTensorProduct.tprod_mul_tprod, map_sum, map_smul, prodForm_tprod, smul_eq_mul]
  rw [← (Equiv.funSplitAt j (ZMod ℓ)).symm.sum_comp,
    ← (Equiv.funSplitAt j (ZMod ℓ)).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_comm (γ := ZMod ℓ)]
  refine Finset.sum_congr rfl fun rest _ => ?_
  set h : ZMod ℓ → C → ZMod ℓ := fun x => (Equiv.funSplitAt j (ZMod ℓ)).symm (x, rest) with hh
  have hj : ∀ x, h x j = x := fun x => by simp [hh, Equiv.funSplitAt, Equiv.piSplitAt]
  have hne : ∀ x c, c ≠ j → h x c = h 0 c := fun x c hc => by
    simp [hh, Equiv.funSplitAt, Equiv.piSplitAt, hc]
  have hF' : ∀ x, F (h x) = F (h 0) := fun x => by
    rw [show h x = update (h 0) j x from funext fun c => by
      rcases eq_or_ne c j with rfl | hc
      · simp [hj]
      · simp [hc, hne x c hc], hF]
  simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Pi.mul_apply, Pi.mulSingle_eq_same,
    update_self, one_mul]
  have e : ∀ x, ∏ c ∈ Finset.univ.erase j, μ c (b c * r.π (h x c) *
      (Pi.mulSingle j w : C → H) c) = ∏ c ∈ Finset.univ.erase j, μ c (b c * r.π (h 0 c)) :=
    fun x => Finset.prod_congr rfl fun c hc => by
      have hc := (Finset.mem_erase.1 hc).1
      simp [hc, hne x c hc]
  have e' : ∀ x, ∏ c ∈ Finset.univ.erase j,
      update μ j ε c (update b j 1 c * r.π (h x c)) =
        ∏ c ∈ Finset.univ.erase j, μ c (b c * r.π (h 0 c)) :=
    fun x => Finset.prod_congr rfl fun c hc => by
      have hc := (Finset.mem_erase.1 hc).1
      simp [hc, hne x c hc]
  have hx : ∀ x, (Equiv.funSplitAt j (ZMod ℓ)).symm (x, rest) = h x := fun _ => rfl
  have s₁ : ∑ x, μ j (b j * r.π x * w) = μ j (b j * w) := by
    rw [← map_sum, ← Finset.sum_mul, ← Finset.mul_sum, r.π_sum, mul_one]
  have s₂ : ∑ x, ε (r.π x) = 1 := by rw [← map_sum, r.π_sum, hε]
  simp only [hx, e, e', hj, hF', ← Finset.mul_sum, ← Finset.sum_mul, s₁, s₂]
  ring

end CartanReduction

namespace CrossingReduction

variable {k A H : Type*} [CommSemiring k] [Semiring A] [HopfAlgebra k A] [Semiring H]
  [HopfAlgebra k H] {q : kˣ} {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {D : CartanGrading q 𝒜}
  {ℓ : ℕ} [NeZero ℓ] (r : CrossingReduction D H ℓ) {ι : Type} [Fintype ι] [DecidableEq ι]
  {C : Type} [Fintype C] [DecidableEq C] (P : Paths ι C)

/-- The value of a closed intertwiner: `K⁻¹` on every position, the products along the components
and a functional on each. -/
def closedValue (μ : H →ₗ[k] k) (y : ⨂[k] _ : ι, H) : k :=
  prodForm (fun _ : C => μ)
    (PiTensorProduct.lift (P.mergeMul k H) (r.redPi ι (D.KzVec fun _ => -1) * y))

variable {l l' : List ι}

/-- A closed intertwiner with a component `j` unlinked with the others, cut at the last position
of its top, has the value of `j` on a twisted central element. -/
theorem exists_cut {μ : H →ₗ[k] k} (hμ : ∀ x y, μ (x * y) = μ (y * x))
    {tl bl : List ι} {p s : ι}
    (W : Intertwiner D (tl ++ [p]) (bl ++ [s])) (ht : (tl ++ [p]).Nodup) (hb : (bl ++ [s]).Nodup)
    (hlen : tl.length = bl.length) {j : C} (hs : ∃ m, P.path j = s :: m)
    (hp : ∃ m, P.path j = m ++ [p])
    (hcyc : ∀ sp ∈ bl.zip tl, (∃ c l₁ l₂, P.path c = l₁ ++ sp.2 :: sp.1 :: l₂) ∨
      ∃ c, c ≠ j ∧ (∃ m, P.path c = sp.1 :: m) ∧ ∃ m, P.path c = m ++ [sp.2])
    (hrow : ∀ c, c ≠ j → P.pushMatrix W.X j c = 0) :
    ∃ ζ : A,
      (∀ (d : ℤ) (a : A), a ∈ 𝒜 d → a * ζ = ζ * (qp q (-(P.pushMatrix W.X j j * d * d)) •
        (a * D.Kz (-(P.pushMatrix W.X j j * d))))) ∧
      ∀ w : H, (∀ x, Commute w x) → r.closedValue P μ (bead k p w * W.ev r.toCartanReduction) =
        μ (r.red (D.Kz (-1)) * (r.red ζ * r.cartanFactor (P.pushMatrix W.X j j)) * w) := by
  classical
  obtain ⟨ms, hs⟩ := hs
  obtain ⟨mp, hp⟩ := hp
  set B := P.pushMatrix W.X with hB
  have hBs : B.IsSymm := CartanGrading.isSymm_pushMatrix P W.X W.isSymm
  set f := B j j
  set B₀ : Matrix C C ℤ := B - Matrix.single j j f with hB₀
  have hB₀row : ∀ c, B₀ j c = 0 := fun c => by
    rcases eq_or_ne c j with rfl | hc
    · simp [hB₀, f]
    · simp [hB₀, hrow c hc, Ne.symm hc]
  have hB₀col : ∀ c, B₀ c j = 0 := fun c => by
    rcases eq_or_ne c j with rfl | hc
    · simp [hB₀, f]
    · simp [hB₀, hBs.apply j c, hrow c hc, Ne.symm hc]
  have hB₀s : B₀.IsSymm := hBs.sub (by simp [Matrix.IsSymm])
  have hBc : ∀ c, c ≠ j → ∀ t, B t c = B₀ t c := fun c hc t => by
    simp [hB₀, hc.symm]
  set μ' : C → H →ₗ[k] k := update (fun _ => μ) j counit with hμ'
  have hμ'c : ∀ c x y, μ' c (x * y) = μ' c (y * x) := fun c x y => by
    rcases eq_or_ne c j with rfl | hc
    · simp [hμ', mul_comm]
    · simpa [hμ', hc] using hμ x y
  let ρ : (⨂[k] _ : C, A) →ₗ[k] k :=
    prodForm μ' ∘ₗ LinearMap.mulRight k (r.gauss B₀) ∘ₗ (r.redPi C).toLinearMap
  let Ξ : (⨂[k] _ : C, A) →ₗ[k] A :=
    (TensorProduct.rid k A).toLinearMap ∘ₗ ρ.lTensor A ∘ₗ (splitFactor k A j).toLinearMap
  have hΞ : ∀ b, Ξ (PiTensorProduct.tprod k b) = ρ (PiTensorProduct.tprod k (update b j 1)) • b j :=
    fun b => by simp [Ξ, splitFactor_tprod]
  -- a factor at `j`
  have hleft : ∀ a z, Ξ (bead k j a * z) = a * Ξ z := by
    intro a z
    induction z using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | smul_tprod e b =>
      rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, bead,
        PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
        PiTensorProduct.tprod_mul_tprod, hΞ, hΞ, mul_smul_comm]
      congr 1
      rw [show update ((Pi.mulSingle j a : C → A) * b) j 1 = update b j 1 from funext fun c => by
        rcases eq_or_ne c j with rfl | hc
        · simp
        · simp [hc]]
      simp
  have hright : ∀ a z, Ξ (z * bead k j a) = Ξ z * a := by
    intro a z
    induction z using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
    | smul_tprod e b =>
      rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, bead,
        PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
        PiTensorProduct.tprod_mul_tprod, hΞ, hΞ, smul_mul_assoc]
      congr 1
      rw [show update (b * (Pi.mulSingle j a : C → A)) j 1 = update b j 1 from funext fun c => by
        rcases eq_or_ne c j with rfl | hc
        · simp
        · simp [hc]]
      simp
  -- a factor elsewhere
  have hother : ∀ c, c ≠ j → ∀ a z,
      Ξ (bead k c a * z) = Ξ (z * D.conjLinear B (bead k c a)) := by
    intro c hc a z
    have e : D.conjLinear B (bead k c a) = D.conjLinear B₀ (bead k c a) := by
      induction a using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => rw [map_zero (bead k c), map_zero, map_zero]
      | homogeneous a =>
        rw [D.conjLinear_bead _ a.2, D.conjLinear_bead _ a.2]
        simp only [hBc c hc]
      | add a b ha hb => simp only [map_add, ha, hb]
    have hsplit : ∀ a, splitFactor k A j (bead k c a) = 1 ⊗ₜ[k] bead k c a := fun a => by
      rw [bead, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
        splitFactor_tprod_of_eq_one (by simp [hc.symm])]
    have hsplit' : splitFactor k A j (D.conjLinear B₀ (bead k c a)) =
        1 ⊗ₜ[k] D.conjLinear B₀ (bead k c a) := by
      clear e
      induction a using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => rw [map_zero (bead k c), map_zero, map_zero, TensorProduct.tmul_zero]
      | homogeneous a =>
        rw [D.conjLinear_bead _ a.2, map_smul, map_mul, hsplit, TensorProduct.tmul_smul,
          CartanGrading.KzVec, splitFactor_tprod_of_eq_one (by simp [hB₀row, D.Kz_zero]),
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      | add a b ha hb =>
        rw [map_add (bead k c), map_add, map_add, ha, hb, TensorProduct.tmul_add]
    simp only [e, Ξ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, hsplit, hsplit']
    generalize splitFactor k A j z = u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, add_mul, map_add, hx, hy]
    | tmul x y =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, LinearMap.lTensor_tmul,
        LinearEquiv.coe_coe, TensorProduct.rid_tmul]
      congr 1
      simp only [ρ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
        map_mul]
      rw [mul_assoc, prodForm_mul_comm hμ'c, mul_assoc, mul_assoc, r.gauss_mul_redPi hB₀s]
  -- cut
  let L : (⨂[k] _ : ι, A) →ₗ[k] A :=
    Ξ ∘ₗ D.merge P W.X ∘ₗ LinearMap.mulLeft k (D.KzVec fun _ => -1)
  have hKK : ∀ n m : ℤ, D.Kz n * D.Kz m = D.Kz (n + m) := fun n m => (D.Kz_add n m).symm
  have hcommK : ∀ (s' : ι) (a : A), D.KzVec (fun _ => -1) * bead k s' a =
      bead k s' (D.Kz (-1) * a * D.Kz 1) * D.KzVec (fun _ => -1) := fun s' a => by
    rw [bead, PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
      MonoidHom.mulSingle_apply, MonoidHom.mulSingle_apply, CartanGrading.KzVec,
      PiTensorProduct.tprod_mul_tprod, PiTensorProduct.tprod_mul_tprod]
    refine congrArg _ (funext fun t => ?_)
    rcases eq_or_ne t s' with rfl | ht
    · simp [mul_assoc, hKK, D.Kz_zero]
    · simp [ht]
  have hbead : ∀ a : A, ∃ b : A, D.conjLinear B (bead k j a) = bead k j b := by
    intro a
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => exact ⟨0, by rw [map_zero (bead k j), map_zero]⟩
    | homogeneous a =>
      rename_i d
      refine ⟨qp q (-(d * d * f)) • ((a : A) * D.Kz (-(d * f))), ?_⟩
      rw [D.conjLinear_bead B a.2, map_smul, map_mul]
      congr 2
      rw [bead, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
        CartanGrading.KzVec]
      refine congrArg _ (funext fun c => ?_)
      rcases eq_or_ne c j with rfl | hc
      · simp [f]
      · simp [hc, hBs.apply j c, hrow c hc, D.Kz_zero]
    | add a b ha hb =>
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      exact ⟨x + y, by rw [map_add (bead k j), map_add, hx, hy, ← map_add (bead k j)]⟩
  choose φ hφ using hbead
  have hζ := cut_intertwines (k := k) (ψ := D.conj W.X W.isSymm) (L := L) (g := D.Kz 1)
    (g' := D.Kz (-1)) (r.comul_Kz 1) (r.comul_Kz (-1)) (by simp [hKK, D.Kz_zero])
    (by simp [hKK, D.Kz_zero]) (r.counit_Kz 1) (r.counit_Kz (-1)) r.antipode_conj hlen ht hb
    (f := φ) (c := fun a => D.Kz (-1) * a * D.Kz 1)
    (fun a Y => ?_) (fun sp hsp a Y => ?_) (fun a Y => ?_) (Θ := W.Θ) (W.intertwines)
  rotate_left
  · simp only [L, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← mul_assoc, hcommK, mul_assoc]
    induction (D.Kz (-1) * a * D.Kz 1) using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => rw [map_zero (bead k s)]; simp
    | homogeneous b => rw [D.merge_single_mul_first P W.X hs b.2, hleft]
    | add b b' ih ih' => simp only [map_add, add_mul, ih, ih']
  · simp only [L, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← mul_assoc, hcommK, mul_assoc, ← mul_assoc _ Y, CartanGrading.conj_apply]
    induction (D.Kz (-1) * a * D.Kz 1) using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => rw [map_zero (bead k sp.1), map_zero (bead k sp.2)]; simp
    | homogeneous b =>
      rcases hcyc sp hsp with ⟨c, l₁, l₂, h⟩ | ⟨c, hc, ⟨m, hm⟩, m', hm'⟩
      · rw [D.merge_single_mul_next P W.X W.isSymm h b.2]
      · rw [D.merge_single_mul_first P W.X hm b.2, hother c hc,
          D.merge_mul_conj_single_last P W.X W.isSymm hm' b.2]
    | add b b' ih ih' => simp only [map_add, add_mul, mul_add, ih, ih']
  · simp only [L, LinearMap.comp_apply, LinearMap.mulLeft_apply, CartanGrading.conj_apply]
    rw [← hright, ← hφ, ← mul_assoc]
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => rw [map_zero (bead k p), map_zero (bead k j)]; simp
    | homogeneous b => rw [D.merge_mul_conj_single_last P W.X W.isSymm hp b.2]
    | add b b' ih ih' => simp only [map_add, mul_add, ih, ih']
  set ζ₀ := L W.Θ with hζ₀
  refine ⟨D.Kz 1 * ζ₀, fun d a ha => ?_, fun w hw => ?_⟩
  · have e : ζ₀ * φ a = ζ₀ * (qp q (-(f * d * d)) • (a * D.Kz (-(f * d)))) := by
      simp only [hζ₀, L, LinearMap.comp_apply]
      rw [← hright, ← hright, ← hφ, D.conjLinear_bead B ha, map_smul (bead k j),
        map_mul (bead k j), show d * d * B j j = f * d * d by ring]
      congr 4
      rw [bead, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
        CartanGrading.KzVec]
      refine congrArg _ (funext fun c => ?_)
      rcases eq_or_ne c j with rfl | hc
      · simp [f, mul_comm]
      · simp [hc, hBs.apply j c, hrow c hc, D.Kz_zero]
    rw [mul_assoc, ← e, hζ a]
    simp only [← mul_assoc, hKK, add_neg_cancel, D.Kz_zero, one_mul]
  have hwc : ∀ y : ⨂[k] _ : ι, H, bead k p w * y = y * bead k p w := by
    intro y
    induction y using PiTensorProduct.induction_on with
    | add x y hx hy => rw [mul_add, add_mul, hx, hy]
    | smul_tprod e b =>
      rw [mul_smul_comm, smul_mul_assoc, bead, PiTensorProduct.singleAlgHom_apply,
        MonoidHom.mulSingle_apply, PiTensorProduct.tprod_mul_tprod,
        PiTensorProduct.tprod_mul_tprod]
      congr 2
      funext t
      rcases eq_or_ne t p with rfl | ht
      · simp [(hw _).eq]
      · simp [ht]
  have hmerge : ∀ y : ⨂[k] _ : ι, H, PiTensorProduct.lift (P.mergeMul k H) (y * bead k p w) =
      PiTensorProduct.lift (P.mergeMul k H) y * bead k j w := by
    have hpj : P.cmp p = j := (P.mem_path p j).1 (by simp [hp])
    have hn := P.nodup j
    rw [hp, List.nodup_append] at hn
    intro y
    induction y using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
    | smul_tprod e b =>
      rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, bead,
        PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
        MonoidHom.mulSingle_apply, MonoidHom.mulSingle_apply, PiTensorProduct.tprod_mul_tprod,
        PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod, Paths.mergeMul_apply,
        Paths.mergeMul_apply, PiTensorProduct.tprod_mul_tprod]
      congr 2
      funext c
      rcases eq_or_ne c j with rfl | hc
      · simp only [hp, List.map_append, List.prod_append, Pi.mul_apply, Pi.mulSingle_eq_same,
          List.map_cons, List.map_nil, List.prod_singleton]
        rw [mul_assoc]
        congr 2
        exact List.map_congr_left fun t ht => by
          simp [show t ≠ p from fun e => hn.2.2 t ht p (by simp) e]
      · rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne hc, mul_one]
        exact congrArg List.prod (List.map_congr_left fun t ht => by
          simp [show t ≠ p from fun e => hc (((P.mem_path t c).1 ht).symm.trans (e ▸ hpj))])
  have hsingle : r.gauss (Matrix.single j j f) = bead k j (r.cartanFactor f) := by
    rw [CartanReduction.cartanFactor, map_sum]
    simp only [map_smul, r.bead_π, CartanReduction.gauss, CartanReduction.diag, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    congr 3
    simp only [CartanReduction.modMatrix, dotProduct, mulVec, map_apply, Matrix.single_apply,
      apply_ite (Int.cast : ℤ → ZMod ℓ), Int.cast_zero, ite_mul, zero_mul, ite_and,
      Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero,
      mul_ite, mul_zero]
    ring
  have hF : ∀ h x, qz q (-(4 : ZMod ℓ)⁻¹ *
      (update h j x ⬝ᵥ r.modMatrix B₀ *ᵥ update h j x)) =
      qz q (-(4 : ZMod ℓ)⁻¹ * (h ⬝ᵥ r.modMatrix B₀ *ᵥ h)) := by
    intro h x
    congr 2
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases eq_or_ne c j with rfl | hc
    · simp [mulVec, dotProduct, CartanReduction.modMatrix, hB₀row]
    · rw [update_of_ne hc]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rcases eq_or_ne t j with rfl | ht
      · simp [CartanReduction.modMatrix, hB₀col]
      · rw [update_of_ne ht]
  have key : ∀ z : ⨂[k] _ : C, A,
      prodForm (fun _ : C => μ) (r.redPi C z * r.gauss B * bead k j w) =
        μ (r.red (Ξ z) * (r.cartanFactor f * w)) := by
    intro z
    rw [show B = B₀ + Matrix.single j j f from (sub_add_cancel B _).symm, r.gauss_add, hsingle,
      mul_assoc (r.redPi C z), mul_assoc (r.gauss B₀), ← map_mul (bead k j)]
    induction z using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | smul_tprod e b =>
      rw [map_smul, map_smul, smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, map_smul, hΞ,
        map_smul, smul_mul_assoc, map_smul, ← mul_assoc, r.redPi_tprod, bead,
        PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply, CartanReduction.gauss,
        r.prodForm_mul_diag_mul_bead (μ := fun _ : C => μ) (ε := counit) Bialgebra.counit_one j hF]
      simp only [ρ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
        r.redPi_tprod, CartanReduction.gauss, hμ', smul_eq_mul]
      rw [show (fun c => r.red (update b j 1 c)) = update (fun c => r.red (b c)) j 1 from
        funext fun c => by rcases eq_or_ne c j with rfl | hc <;> simp [*]]
      ring
  rw [hwc, closedValue, Intertwiner.ev, ← mul_assoc, ← mul_assoc, hmerge, ← map_mul,
    r.mergeMul_redPi_mul_gauss P W.isSymm, key]
  simp only [hζ₀, L, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc, ← map_mul,
    hKK, neg_add_cancel, D.Kz_zero, one_mul]

end CrossingReduction

end HenningsSmall
