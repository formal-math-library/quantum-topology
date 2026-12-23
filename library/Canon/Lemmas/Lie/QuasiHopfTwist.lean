import Canon.Algebra.Lie.Bialgebra.Quantization
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.Tactic.NoncommRing

/-!
# First-order twists of the universal enveloping algebra

Over a commutative ring `k` with an element `ε` of square zero, a series of linear maps of the form
`a + h ε b` is composed and tensored by the Leibniz rule, with no terms of higher order. So a
quasi-Hopf structure on `U(g)⟦h⟧` whose structure maps have this form is the same as a solution of
the linearised laws.

## Main results

* `FormalLinearMap.seriesComp_seriesFirstOrder`, `FormalLinearMap.seriesTensor_seriesFirstOrder`:
  the Leibniz rule for composites and tensor products of the series `a + h ε b`.
* `QuasiHopfQUEAlgebra.exists_firstOrder`: a comultiplication `Δ + h ε D`, an associator
  `1 + h ε P` and elements `α = 1 + h ε a`, `β = 1 + h ε b` that satisfy the linearised laws
  make the undeformed `U(g)⟦h⟧` a quasi-Hopf QUE algebra.
* `QuasiHopfQUEAlgebra.exists_twist`: the twist of `U(g)⟦h⟧` by `F = 1 + h ε x ⊗ y²`, with
  comultiplication `Δ + h ε [x ⊗ y², Δ]` and associator `1 + 2 h ε x ⊗ y ⊗ y`.
-/

noncomputable section

open scoped TensorProduct

open FormalLinearMap (seriesComp seriesTensor seriesConst)
open TensorProduct (lid rid)

universe u v

namespace FormalLinearMap

variable {k : Type u} [CommRing k] {V W X V' W' : Type*} [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [AddCommMonoid X] [Module k X] [AddCommMonoid V'] [Module k V']
  [AddCommMonoid W'] [Module k W']

/-- The sequence `a, ε b, 0, 0, …` of linear maps: a series that stops after its term of index
`1`, which is a multiple of `ε`. -/
def seriesFirstOrder (ε : k) (a b : V →ₗ[k] W) : ℕ → V →ₗ[k] W
  | 0 => a
  | 1 => ε • b
  | _ + 2 => 0

/-- A series with a single term of index `0` is the series `f + h ε 0`. -/
theorem seriesConst_eq_seriesFirstOrder (ε : k) (f : V →ₗ[k] W) :
    seriesConst f = seriesFirstOrder ε f 0 := by
  funext n
  match n with
  | 0 => simp [seriesConst, seriesFirstOrder]
  | 1 => simp [seriesConst, seriesFirstOrder]
  | n + 2 => simp [seriesConst, seriesFirstOrder]

/-- The Leibniz rule for composites: `(a + h ε b) ∘ (a' + h ε b') = a ∘ a' + h ε (a ∘ b' + b ∘ a')`
when `ε² = 0`. -/
theorem seriesComp_seriesFirstOrder {ε : k} (hε : ε * ε = 0) (a b : W →ₗ[k] X)
    (a' b' : V →ₗ[k] W) :
    seriesComp (seriesFirstOrder ε a b) (seriesFirstOrder ε a' b') =
      seriesFirstOrder ε (a ∘ₗ a') (a ∘ₗ b' + b ∘ₗ a') := by
  funext n
  match n with
  | 0 => simp [seriesComp, seriesFirstOrder]
  | 1 =>
    simp [seriesComp, seriesFirstOrder, Finset.Nat.antidiagonal_succ, LinearMap.comp_smul,
      LinearMap.smul_comp, smul_add]
  | 2 =>
    simp [seriesComp, seriesFirstOrder, Finset.Nat.antidiagonal_succ, LinearMap.comp_smul,
      LinearMap.smul_comp, smul_smul, hε]
  | n + 3 =>
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    obtain ⟨i, j⟩ := p
    match i, j, hp with
    | 0, j + 2, _ => simp [seriesFirstOrder]
    | 1, j + 2, _ => simp [seriesFirstOrder]
    | i + 2, j, _ => simp [seriesFirstOrder]
    | 0, 0, h => simp at h
    | 0, 1, h => simp at h
    | 1, 0, h => simp at h
    | 1, 1, h => simp at h

/-- The Leibniz rule for tensor products:
`(a + h ε b) ⊗ (a' + h ε b') = a ⊗ a' + h ε (a ⊗ b' + b ⊗ a')` when `ε² = 0`. -/
theorem seriesTensor_seriesFirstOrder {ε : k} (hε : ε * ε = 0) (a b : V →ₗ[k] W)
    (a' b' : V' →ₗ[k] W') :
    seriesTensor (seriesFirstOrder ε a b) (seriesFirstOrder ε a' b') =
      seriesFirstOrder ε (TensorProduct.map a a')
        (TensorProduct.map a b' + TensorProduct.map b a') := by
  funext n
  match n with
  | 0 => simp [seriesTensor, seriesFirstOrder]
  | 1 =>
    simp [seriesTensor, seriesFirstOrder, Finset.Nat.antidiagonal_succ,
      TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_add]
  | 2 =>
    simp [seriesTensor, seriesFirstOrder, Finset.Nat.antidiagonal_succ,
      TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul, hε]
  | n + 3 =>
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    obtain ⟨i, j⟩ := p
    match i, j, hp with
    | 0, j + 2, _ => simp [seriesFirstOrder]
    | 1, j + 2, _ => simp [seriesFirstOrder]
    | i + 2, j, _ => simp [seriesFirstOrder]
    | 0, 0, h => simp at h
    | 0, 1, h => simp at h
    | 1, 0, h => simp at h
    | 1, 1, h => simp at h

end FormalLinearMap

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace QuasiHopfQUEAlgebra

open FormalLinearMap

section Shuffle

variable {k : Type u} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- A map that multiplies pure tensors multiplies after the middle shuffle `(13)(24)`. -/
theorem map_mul_shuffle (f : B ⊗[k] B →ₗ[k] B) (hf : ∀ x y, f (x ⊗ₜ y) = x * y)
    (X Y : A ⊗[k] B) :
    TensorProduct.map (LinearMap.mul' k A) f
      (TensorProduct.tensorTensorTensorComm k A B A B (X ⊗ₜ Y)) = X * Y := by
  induction X with
  | zero => simp
  | add a b ha hb => simp [TensorProduct.add_tmul, add_mul, ha, hb]
  | tmul a b =>
    induction Y with
    | zero => simp
    | add c d hc hd => simp [TensorProduct.tmul_add, mul_add, hc, hd]
    | tmul c d => simp [hf]

/-- `1 * X = X` in a tensor product of algebras. -/
theorem one_mul_tensor (X : A ⊗[k] B) : 1 * X = X := one_mul X

/-- `X * 1 = X` in a tensor product of algebras. -/
theorem mul_one_tensor (X : A ⊗[k] B) : X * 1 = X := mul_one X

end Shuffle

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- The multiplication of `U(g) ⊗ U(g)`, as the structure maps of a quasi-Hopf QUE algebra spell
it. -/
theorem m₂_tmul (X Y : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
      (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
      (TensorProduct.tensorTensorTensorComm k _ _ _ _ (X ⊗ₜ Y)) = X * Y :=
  map_mul_shuffle _ (fun _ _ => LinearMap.mul'_apply) X Y

/-- The multiplication of `U(g)^{⊗3}`, as the structure maps of a quasi-Hopf QUE algebra spell
it. -/
theorem m₃_tmul (X Y : UniversalEnvelopingAlgebra k g ⊗[k]
    (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) :
    TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
      (TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
        (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) ∘ₗ
        (TensorProduct.tensorTensorTensorComm k _ _ _ _).toLinearMap)
      (TensorProduct.tensorTensorTensorComm k _ _ _ _ (X ⊗ₜ Y)) = X * Y :=
  map_mul_shuffle _ (fun x y => by simpa using m₂_tmul x y) X Y

/-- The multiplication of `U(g)^{⊗4}`, as the structure maps of a quasi-Hopf QUE algebra spell
it. -/
theorem m₄_tmul (X Y : UniversalEnvelopingAlgebra k g ⊗[k] (UniversalEnvelopingAlgebra k g ⊗[k]
    (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g))) :
    TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
      (TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
        (TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
          (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) ∘ₗ
          (TensorProduct.tensorTensorTensorComm k _ _ _ _).toLinearMap) ∘ₗ
        (TensorProduct.tensorTensorTensorComm k _ _ _ _).toLinearMap)
      (TensorProduct.tensorTensorTensorComm k _ _ _ _ (X ⊗ₜ Y)) = X * Y :=
  map_mul_shuffle _ (fun x y => by simpa using m₃_tmul x y) X Y

/-- First-order deformations of the undeformed `U(g)⟦h⟧` over a ring with `ε² = 0`: a linear map
`D`, an element `P` of `U(g)^{⊗3}` and elements `a`, `b` of `U(g)` that satisfy the linearised
laws of a quasi-Hopf algebra give the quasi-Hopf QUE algebra with the multiplication, unit and
counit of `U(g)`, comultiplication `Δ + h ε D`, associator `1 + h ε P` and antipode
`(S, 1 + h ε a, 1 + h ε b)`. The linearised laws are: `D` is a derivation along `Δ`
(`hD_mul`) killed by the counit on either side, the defect of coassociativity of `D` is the
commutator with `P` (`hDP`), `P` is a cocycle (`hP`) killed by the counit in the middle, and
`a`, `b` satisfy the linearised antipode identities (`hα`, `hβ`, `h3`, `h4`). -/
theorem exists_firstOrder {ε : k} (hε : ε * ε = 0)
    (D : UniversalEnvelopingAlgebra k g →ₗ[k]
      UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)
    (P : UniversalEnvelopingAlgebra k g ⊗[k]
      (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g))
    (a b : UniversalEnvelopingAlgebra k g)
    (hD_mul : ∀ x y, D (x * y) = D x * Coalgebra.comul y + Coalgebra.comul x * D y)
    (hD_counit : TensorProduct.map Coalgebra.counit LinearMap.id ∘ₗ D = 0)
    (hD_counit' : TensorProduct.map LinearMap.id Coalgebra.counit ∘ₗ D = 0)
    (hDP : ∀ x, TensorProduct.map LinearMap.id Coalgebra.comul (D x) +
        TensorProduct.map LinearMap.id D (Coalgebra.comul x) +
        TensorProduct.map LinearMap.id Coalgebra.comul (Coalgebra.comul x) * P =
      P * TensorProduct.map LinearMap.id Coalgebra.comul (Coalgebra.comul x) +
        TensorProduct.assoc k _ _ _ (TensorProduct.map Coalgebra.comul LinearMap.id (D x) +
          TensorProduct.map D LinearMap.id (Coalgebra.comul x)))
    (hP : TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id Coalgebra.comul) P +
        TensorProduct.assoc k _ _ _ (TensorProduct.map Coalgebra.comul LinearMap.id P) =
      (1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] P +
        TensorProduct.congr (.refl k _) (TensorProduct.assoc k _ _ _)
          (TensorProduct.map LinearMap.id (TensorProduct.map Coalgebra.comul LinearMap.id) P) +
        TensorProduct.congr (.refl k _) (TensorProduct.assoc k _ _ _)
          (TensorProduct.assoc k _ _ _ (P ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g))))
    (hP_counit : TensorProduct.map LinearMap.id
      (TensorProduct.map Coalgebra.counit LinearMap.id) P = 0)
    (hα : ∀ x, LinearMap.mul' k _ (TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id (D x)) +
        LinearMap.mul' k _ (TensorProduct.map (LinearMap.mulRight k a ∘ₗ HopfAlgebra.antipode k)
          LinearMap.id (Coalgebra.comul x)) = Coalgebra.counit (R := k) x • a)
    (hβ : ∀ x, LinearMap.mul' k _ (TensorProduct.map LinearMap.id (HopfAlgebra.antipode k) (D x)) +
        LinearMap.mul' k _ (TensorProduct.map (LinearMap.mulRight k b) (HopfAlgebra.antipode k)
          (Coalgebra.comul x)) = Coalgebra.counit (R := k) x • b)
    (h3 : LinearMap.mul' k _ (TensorProduct.map LinearMap.id
      (LinearMap.mul' k _ ∘ₗ TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id) P) +
        (a + b) = 0)
    (h4 : LinearMap.mul' k _ (TensorProduct.map (HopfAlgebra.antipode k)
      (LinearMap.mul' k _ ∘ₗ TensorProduct.map LinearMap.id (HopfAlgebra.antipode k)) P) = a + b)
    (hS : Function.Bijective (HopfAlgebra.antipode k :
      UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g)) :
    ∃ A : QuasiHopfQUEAlgebra k g,
      A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) ∧
      A.unit = seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)) ∧
      A.counit = seriesConst Coalgebra.counit ∧
      A.comul 1 = ε • D ∧ A.assoc 1 1 = ε • P := by
  have hD_one : D 1 = 0 := by
    have h := hD_mul 1 1
    simpa using h
  refine ⟨{ mul := seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
            unit := seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g))
            comul := seriesFirstOrder ε Coalgebra.comul D
            counit := seriesConst Coalgebra.counit
            mul_zero := Pi.single_eq_same _ _
            unit_zero := Pi.single_eq_same _ _
            comul_zero := rfl
            counit_zero := Pi.single_eq_same _ _
            mul_assoc := ?_
            unit_mul := ?_
            mul_unit := ?_
            comul_mul := ?_
            comul_unit := ?_
            counit_mul := ?_
            counit_unit := ?_
            counit_comul := ?_
            comul_counit := ?_
            assoc := seriesFirstOrder ε (Algebra.linearMap k _) (LinearMap.toSpanSingleton k _ P)
            assocInv := seriesFirstOrder ε (Algebra.linearMap k _)
              (LinearMap.toSpanSingleton k _ (-P))
            assoc_zero := rfl
            assoc_inv := ?_
            comul_comul := ?_
            pentagon := ?_
            assoc_counit := ?_
            exists_antipode := ⟨seriesConst (HopfAlgebra.antipode k),
              seriesFirstOrder ε (Algebra.linearMap k _) (LinearMap.toSpanSingleton k _ a),
              seriesFirstOrder ε (Algebra.linearMap k _) (LinearMap.toSpanSingleton k _ b), ?_⟩ },
    rfl, rfl, rfl, rfl, ?_⟩ <;>
    (try dsimp only) <;>
    (try simp only [seriesConst_eq_seriesFirstOrder ε, seriesComp_seriesFirstOrder hε,
      seriesTensor_seriesFirstOrder hε, LinearMap.comp_zero, LinearMap.zero_comp,
      TensorProduct.map_zero_left, TensorProduct.map_zero_right, add_zero, zero_add])
  · congr 1
    exact TensorProduct.ext_threefold fun x y z => by simp [_root_.mul_assoc]
  · congr 1
    exact TensorProduct.ext' fun r x => by simp [Algebra.smul_def]
  · congr 1
    exact TensorProduct.ext' fun x r => by simp [Algebra.smul_def, Algebra.commutes]
  · refine congrArg₂ _ ?_ ?_
    · exact TensorProduct.ext' fun x y => by simp [m₂_tmul]
    · exact TensorProduct.ext' fun x y => by simp [m₂_tmul, hD_mul, add_comm]
  · refine congrArg₂ _ ?_ ?_
    · exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
    · exact LinearMap.ext_ring (by simp [hD_one])
  · congr 1
    exact TensorProduct.ext' fun x y => by simp
  · congr 1
    exact LinearMap.ext_ring (by simp)
  · refine congrArg₂ _ ?_ hD_counit
    refine (Coalgebra.rTensor_counit_comp_comul (R := k)
      (A := UniversalEnvelopingAlgebra k g)).trans ?_
    exact LinearMap.ext fun x => by simp
  · refine congrArg₂ _ ?_ hD_counit'
    refine (Coalgebra.lTensor_counit_comp_comul (R := k)
      (A := UniversalEnvelopingAlgebra k g)).trans ?_
    exact LinearMap.ext fun x => by simp
  · constructor
    · refine congrArg₂ _ ?_ ?_
      · exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
      · refine LinearMap.ext_ring ?_
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_symm_apply,
          LinearMap.add_apply, TensorProduct.map_tmul, Algebra.linearMap_apply, map_one,
          LinearMap.toSpanSingleton_apply, one_smul, map_add, m₃_tmul, one_mul, mul_one,
          LinearMap.zero_apply, neg_add_cancel]
    · refine congrArg₂ _ ?_ ?_
      · exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
      · refine LinearMap.ext_ring ?_
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_symm_apply,
          LinearMap.add_apply, TensorProduct.map_tmul, Algebra.linearMap_apply, map_one,
          LinearMap.toSpanSingleton_apply, one_smul, map_add, m₃_tmul, one_mul, mul_one,
          LinearMap.zero_apply, add_neg_cancel]
  · refine congrArg₂ _ ?_ ?_
    · refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
        TensorProduct.lid_symm_apply, TensorProduct.map_tmul, Algebra.linearMap_apply, map_one,
        m₃_tmul, mul_one, one_mul]
      exact (Coalgebra.coassoc_apply x).symm
    · refine LinearMap.ext fun x => ?_
      have h := hDP x
      have hco : TensorProduct.assoc k _ _ _ (TensorProduct.map Coalgebra.comul LinearMap.id
          (Coalgebra.comul x)) = TensorProduct.map LinearMap.id Coalgebra.comul
          (Coalgebra.comul x) := Coalgebra.coassoc_apply x
      rw [map_add, ← sub_eq_zero] at h
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
        TensorProduct.lid_symm_apply, LinearMap.add_apply, TensorProduct.map_tmul,
        Algebra.linearMap_apply, map_one, LinearMap.toSpanSingleton_apply, one_smul, m₃_tmul,
        mul_one, one_mul, map_add, hco]
      rw [← sub_eq_zero, ← h]
      abel
  · refine congrArg₂ _ ?_ ?_
    · exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
    · refine LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_symm_apply,
        LinearMap.add_apply, TensorProduct.map_tmul, Algebra.linearMap_apply, map_one,
        LinearMap.toSpanSingleton_apply, one_smul, map_add, m₄_tmul, LinearMap.id_apply,
        Algebra.TensorProduct.one_def, hD_one, Bialgebra.comul_one, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, add_zero, TensorProduct.assoc_tmul, LinearEquiv.refl_apply,
        TensorProduct.congr_tmul, LinearEquiv.trans_apply]
      simp only [← Algebra.TensorProduct.one_def, one_mul_tensor, mul_one_tensor]
      rw [add_comm, hP]
      abel
  · refine congrArg₂ _ ?_ ?_
    · exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
    · refine LinearMap.ext_ring ?_
      simp [hP_counit]
  · have hr : LinearMap.mul' k (UniversalEnvelopingAlgebra k g) ∘ₗ
        (TensorProduct.map LinearMap.id (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)) ∘ₗ
        (rid k (UniversalEnvelopingAlgebra k g)).symm.toLinearMap) = LinearMap.id :=
      LinearMap.ext fun x => by simp
    have hr' : ∀ c : UniversalEnvelopingAlgebra k g,
        LinearMap.mul' k (UniversalEnvelopingAlgebra k g) ∘ₗ (TensorProduct.map LinearMap.id
          (LinearMap.toSpanSingleton k (UniversalEnvelopingAlgebra k g) c) ∘ₗ
          (rid k (UniversalEnvelopingAlgebra k g)).symm.toLinearMap) = LinearMap.mulRight k c :=
      fun c => LinearMap.ext fun x => by simp
    simp only [hr, hr', LinearMap.id_comp]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · congr 1
      exact TensorProduct.ext' fun x y => by simp [HopfAlgebra.antipode_mul_antidistrib]
    · congr 1
      exact LinearMap.ext_ring (by simp)
    · refine congrArg₂ _ HopfAlgebra.mul_antipode_rTensor_comul ?_
      refine LinearMap.ext fun x => ?_
      simpa using hα x
    · refine congrArg₂ _ HopfAlgebra.mul_antipode_lTensor_comul ?_
      refine LinearMap.ext fun x => ?_
      simpa using hβ x
    · refine congrArg₂ _ ?_ ?_
      · exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
      · refine LinearMap.ext_ring ?_
        simpa [Algebra.TensorProduct.one_def] using h3
    · refine congrArg₂ _ ?_ ?_
      · exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
      · refine LinearMap.ext_ring ?_
        simp only [LinearMap.comp_apply, LinearMap.add_apply,
          TensorProduct.map_tmul, Algebra.linearMap_apply, map_one,
          LinearMap.toSpanSingleton_apply, one_smul, map_add, one_mul, mul_one,
          LinearMap.id_apply, Algebra.TensorProduct.one_def, LinearMap.mul'_apply,
          LinearMap.mulRight_apply, map_neg, h4, LinearMap.zero_apply, HopfAlgebra.antipode_one]
        abel
    · exact hS
  · simp [seriesFirstOrder]

section Enveloping

variable (k g)

/-- The elements of `g` are primitive in `U(g)`. -/
theorem comul_ι_eq (x : g) :
    Coalgebra.comul (R := k) (UniversalEnvelopingAlgebra.ι k x) =
      UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g) +
        (1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k x := by
  change UniversalEnvelopingAlgebra.comulAlgHom k g (UniversalEnvelopingAlgebra.ι k x) = _
  rw [UniversalEnvelopingAlgebra.comulAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- The counit of `U(g)` vanishes on `g`. -/
theorem counit_ι_eq (x : g) :
    Coalgebra.counit (R := k) (UniversalEnvelopingAlgebra.ι k x) = 0 := by
  change UniversalEnvelopingAlgebra.counitAlgHom k g (UniversalEnvelopingAlgebra.ι k x) = 0
  rw [UniversalEnvelopingAlgebra.counitAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- The antipode of `U(g)` is `-1` on `g`. -/
theorem antipode_ι_eq (x : g) :
    HopfAlgebra.antipode k (UniversalEnvelopingAlgebra.ι k x) =
      -UniversalEnvelopingAlgebra.ι k x := by
  change UniversalEnvelopingAlgebra.antipode k g _ = _
  simp [UniversalEnvelopingAlgebra.antipode, UniversalEnvelopingAlgebra.antipodeLieHom]

/-- The antipode of `U(g)` is an involution. -/
theorem antipode_involutive : Function.Involutive (HopfAlgebra.antipode k :
    UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g) := by
  let T : UniversalEnvelopingAlgebra k g →ₐ[k] UniversalEnvelopingAlgebra k g :=
    AlgHom.ofLinearMap (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k)
      (by simp) (fun x y => by simp [HopfAlgebra.antipode_mul_antidistrib])
  have hT : T = AlgHom.id k _ := UniversalEnvelopingAlgebra.hom_ext k <| LieHom.ext fun x => by
    change HopfAlgebra.antipode k (HopfAlgebra.antipode k (UniversalEnvelopingAlgebra.ι k x)) =
      UniversalEnvelopingAlgebra.ι k x
    rw [antipode_ι_eq, map_neg, antipode_ι_eq, neg_neg]
  intro a
  simpa [T] using congr($hT a)

end Enveloping

section Twist

variable (p q : UniversalEnvelopingAlgebra k g)

/-- If `ε(p) = 0`, the counit on the first factor kills the left and right multiples of
`p ⊗ q`. -/
theorem map_counit_id_tmul_mul (hp : Coalgebra.counit (R := k) p = 0)
    (z : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    TensorProduct.map Coalgebra.counit LinearMap.id (p ⊗ₜ[k] q * z) = 0 ∧
      TensorProduct.map Coalgebra.counit LinearMap.id (z * p ⊗ₜ[k] q) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [mul_add, add_mul, ha.1, ha.2, hb.1, hb.2]
  | tmul c d => simp [hp]

/-- If `ε(q) = 0`, the counit on the second factor kills the left and right multiples of
`p ⊗ q`. -/
theorem map_id_counit_tmul_mul (hq : Coalgebra.counit (R := k) q = 0)
    (z : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    TensorProduct.map LinearMap.id Coalgebra.counit (p ⊗ₜ[k] q * z) = 0 ∧
      TensorProduct.map LinearMap.id Coalgebra.counit (z * p ⊗ₜ[k] q) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [mul_add, add_mul, ha.1, ha.2, hb.1, hb.2]
  | tmul c d => simp [hq]

/-- The map `c ⊗ d ↦ S(c) d` on a commutator with `p ⊗ q`: with `a = -S(p) q`,
`∑ S([p ⊗ q, z]¹) [p ⊗ q, z]² + ∑ S(z¹) a z² = -S(p) (∑ S(z¹) z²) q`. -/
theorem mul_map_antipode_id_commutator
    (z : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    LinearMap.mul' k _ (TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id
        (p ⊗ₜ[k] q * z - z * p ⊗ₜ[k] q)) +
      LinearMap.mul' k _ (TensorProduct.map
        (LinearMap.mulRight k (-(HopfAlgebra.antipode k p * q)) ∘ₗ HopfAlgebra.antipode k)
        LinearMap.id z) =
      -(HopfAlgebra.antipode k p *
        LinearMap.mul' k _ (TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id z) * q) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [mul_add, add_mul, map_add, map_sub, neg_add] at ha hb ⊢
    rw [← ha, ← hb]
    abel
  | tmul c d =>
    simp [HopfAlgebra.antipode_mul_antidistrib]
    noncomm_ring

/-- The map `c ⊗ d ↦ c S(d)` on a commutator with `p ⊗ q`: with `b = p S(q)`,
`∑ [p ⊗ q, z]¹ S([p ⊗ q, z]²) + ∑ z¹ b S(z²) = p (∑ z¹ S(z²)) S(q)`. -/
theorem mul_map_id_antipode_commutator
    (z : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    LinearMap.mul' k _ (TensorProduct.map LinearMap.id (HopfAlgebra.antipode k)
        (p ⊗ₜ[k] q * z - z * p ⊗ₜ[k] q)) +
      LinearMap.mul' k _ (TensorProduct.map
        (LinearMap.mulRight k (p * HopfAlgebra.antipode k q)) (HopfAlgebra.antipode k) z) =
      p * LinearMap.mul' k _ (TensorProduct.map LinearMap.id (HopfAlgebra.antipode k) z) *
        HopfAlgebra.antipode k q := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [mul_add, add_mul, map_add, map_sub] at ha hb ⊢
    rw [← ha, ← hb]
    abel
  | tmul c d =>
    simp [HopfAlgebra.antipode_mul_antidistrib]
    noncomm_ring

/-- `(id ⊗ D)(z) = [1 ⊗ (p ⊗ q), (id ⊗ Δ)(z)]` for `D = [p ⊗ q, Δ]`. -/
theorem map_id_commutator_comul
    (z : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    TensorProduct.map LinearMap.id ((LinearMap.mulLeft k (p ⊗ₜ[k] q) -
        LinearMap.mulRight k (p ⊗ₜ[k] q)) ∘ₗ Coalgebra.comul) z =
      (1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] (p ⊗ₜ[k] q) *
          TensorProduct.map LinearMap.id Coalgebra.comul z -
        TensorProduct.map LinearMap.id Coalgebra.comul z *
          (1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] (p ⊗ₜ[k] q) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [mul_add, add_mul, map_add, ha, hb]
    abel
  | tmul c d => simp [TensorProduct.tmul_sub]

/-- `id ⊗ Δ` is multiplicative. -/
theorem map_id_comul_mul
    (z w : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    TensorProduct.map LinearMap.id Coalgebra.comul (z * w) =
      TensorProduct.map LinearMap.id Coalgebra.comul z *
        TensorProduct.map (LinearMap.id : UniversalEnvelopingAlgebra k g →ₗ[k] _)
          Coalgebra.comul w := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]
  | tmul c d =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [mul_add, map_add, ha, hb]
    | tmul c' d' => simp

/-- `[p ⊗ q, w] ⊗ d = [(p ⊗ q) ⊗ 1, w ⊗ d]`, read in `U(g) ⊗ (U(g) ⊗ U(g))`. -/
theorem assoc_commutator_tmul
    (w : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)
    (d : UniversalEnvelopingAlgebra k g) :
    TensorProduct.assoc k _ _ _ ((p ⊗ₜ[k] q * w - w * p ⊗ₜ[k] q) ⊗ₜ[k] d) =
      TensorProduct.assoc k _ _ _ ((p ⊗ₜ[k] q) ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g)) *
          TensorProduct.assoc k _ _ _ (w ⊗ₜ[k] d) -
        TensorProduct.assoc k _ _ _ (w ⊗ₜ[k] d) *
          TensorProduct.assoc k _ _ _ ((p ⊗ₜ[k] q) ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g)) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [mul_add, add_mul, TensorProduct.add_tmul, TensorProduct.sub_tmul, map_add,
      map_sub] at ha hb ⊢
    rw [sub_eq_iff_eq_add] at ha hb
    rw [ha, hb]
    abel
  | tmul c c' => simp [TensorProduct.sub_tmul]

/-- `(D ⊗ id)(z) = [(p ⊗ q) ⊗ 1, (Δ ⊗ id)(z)]` for `D = [p ⊗ q, Δ]`, read in
`U(g) ⊗ (U(g) ⊗ U(g))`. -/
theorem assoc_map_commutator_comul_id
    (z : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    TensorProduct.assoc k _ _ _ (TensorProduct.map ((LinearMap.mulLeft k (p ⊗ₜ[k] q) -
        LinearMap.mulRight k (p ⊗ₜ[k] q)) ∘ₗ Coalgebra.comul) LinearMap.id z) =
      TensorProduct.assoc k _ _ _ ((p ⊗ₜ[k] q) ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g)) *
          TensorProduct.assoc k _ _ _ (TensorProduct.map Coalgebra.comul LinearMap.id z) -
        TensorProduct.assoc k _ _ _ (TensorProduct.map Coalgebra.comul LinearMap.id z) *
          TensorProduct.assoc k _ _ _ ((p ⊗ₜ[k] q) ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [mul_add, add_mul, map_add, ha, hb]
    abel
  | tmul c d =>
    simpa using assoc_commutator_tmul p q (Coalgebra.comul c) d

/-- `(X Y) ⊗ (d d') = (X ⊗ d) (Y ⊗ d')`, read in `U(g) ⊗ (U(g) ⊗ U(g))`. -/
theorem assoc_mul_tmul
    (X Y : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)
    (d d' : UniversalEnvelopingAlgebra k g) :
    TensorProduct.assoc k _ _ _ ((X * Y) ⊗ₜ[k] (d * d')) =
      TensorProduct.assoc k _ _ _ (X ⊗ₜ[k] d) * TensorProduct.assoc k _ _ _ (Y ⊗ₜ[k] d') := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_mul, TensorProduct.add_tmul, map_add, ha, hb]
  | tmul c c' =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [mul_add, TensorProduct.add_tmul, map_add, ha, hb]
    | tmul e e' => simp

/-- `Δ ⊗ id` is multiplicative, read in `U(g) ⊗ (U(g) ⊗ U(g))`. -/
theorem assoc_map_comul_id_mul
    (z w : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    TensorProduct.assoc k _ _ _ (TensorProduct.map Coalgebra.comul LinearMap.id (z * w)) =
      TensorProduct.assoc k _ _ _ (TensorProduct.map Coalgebra.comul LinearMap.id z) *
        TensorProduct.assoc k _ _ _ (TensorProduct.map Coalgebra.comul
          (LinearMap.id : UniversalEnvelopingAlgebra k g →ₗ[k] _) w) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]
  | tmul c d =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [mul_add, map_add, ha, hb]
    | tmul c' d' => simpa using assoc_mul_tmul (Coalgebra.comul c) (Coalgebra.comul c') d d'

/-- The linearised law of coassociativity up to conjugation for the twist by `p ⊗ q`: the
comultiplication `Δ + h ε [p ⊗ q, Δ]` is coassociative up to conjugation by `1 + h ε P`, where
`P = 1 ⊗ f + (id ⊗ Δ) f - (Δ ⊗ id) f - f ⊗ 1` for `f = p ⊗ q`. -/
theorem commutator_comul_comul
    {P : UniversalEnvelopingAlgebra k g ⊗[k]
      (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)}
    (hP : (1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] (p ⊗ₜ[k] q) +
        TensorProduct.map LinearMap.id Coalgebra.comul (p ⊗ₜ[k] q) -
        TensorProduct.assoc k _ _ _ (TensorProduct.map Coalgebra.comul LinearMap.id (p ⊗ₜ[k] q)) -
        TensorProduct.assoc k _ _ _ ((p ⊗ₜ[k] q) ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g)) = P)
    (u : UniversalEnvelopingAlgebra k g) :
    TensorProduct.map LinearMap.id Coalgebra.comul
          (((LinearMap.mulLeft k (p ⊗ₜ[k] q) - LinearMap.mulRight k (p ⊗ₜ[k] q)) ∘ₗ
            Coalgebra.comul) u) +
        TensorProduct.map LinearMap.id ((LinearMap.mulLeft k (p ⊗ₜ[k] q) -
          LinearMap.mulRight k (p ⊗ₜ[k] q)) ∘ₗ Coalgebra.comul) (Coalgebra.comul u) +
        TensorProduct.map LinearMap.id Coalgebra.comul (Coalgebra.comul u) * P =
      P * TensorProduct.map LinearMap.id Coalgebra.comul (Coalgebra.comul u) +
        TensorProduct.assoc k _ _ _ (TensorProduct.map Coalgebra.comul LinearMap.id
            (((LinearMap.mulLeft k (p ⊗ₜ[k] q) - LinearMap.mulRight k (p ⊗ₜ[k] q)) ∘ₗ
              Coalgebra.comul) u) +
          TensorProduct.map ((LinearMap.mulLeft k (p ⊗ₜ[k] q) -
            LinearMap.mulRight k (p ⊗ₜ[k] q)) ∘ₗ Coalgebra.comul) LinearMap.id
            (Coalgebra.comul u)) := by
  have hco : TensorProduct.assoc k _ _ _ (TensorProduct.map Coalgebra.comul LinearMap.id
      (Coalgebra.comul u)) = TensorProduct.map LinearMap.id Coalgebra.comul
      (Coalgebra.comul u) := Coalgebra.coassoc_apply u
  rw [map_add, map_id_commutator_comul, assoc_map_commutator_comul_id]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, map_sub, map_id_comul_mul, assoc_map_comul_id_mul, hco]
  rw [← hP]
  simp only [mul_sub, sub_mul, mul_add, add_mul]
  abel

end Twist

/-- The twist of the undeformed `U(g)⟦h⟧` by `F = 1 + h ε x ⊗ y²`, for `x`, `y` in `g` and `ε` of
square zero: the multiplication, unit and counit are those of `U(g)`, the comultiplication is
`Δ + h ε [x ⊗ y², Δ]` and the associator is `1 + 2 h ε x ⊗ y ⊗ y`. -/
theorem exists_twist {ε : k} (hε : ε * ε = 0) (x y : g) :
    ∃ A : QuasiHopfQUEAlgebra k g,
      A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) ∧
      A.unit = seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)) ∧
      A.counit = seriesConst Coalgebra.counit ∧
      A.comul 1 = ε • ((LinearMap.mulLeft k (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k]
          (UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k y)) -
        LinearMap.mulRight k (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k]
          (UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k y))) ∘ₗ
        Coalgebra.comul) ∧
      A.assoc 1 1 = (2 * ε) • (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k]
        (UniversalEnvelopingAlgebra.ι k y ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k y)) := by
  have hp : Coalgebra.counit (R := k) (UniversalEnvelopingAlgebra.ι k x) = 0 := counit_ι_eq k g x
  have hq : Coalgebra.counit (R := k)
      (UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k y) = 0 := by
    rw [Bialgebra.counit_mul, counit_ι_eq, MulZeroClass.mul_zero]
  have hP : (1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k]
        (UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k y)) +
      TensorProduct.map LinearMap.id Coalgebra.comul (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k]
        (UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k y)) -
      TensorProduct.assoc k _ _ _ (TensorProduct.map Coalgebra.comul LinearMap.id
        (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k]
          (UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k y))) -
      TensorProduct.assoc k _ _ _ ((UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k]
        (UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k y)) ⊗ₜ[k]
        (1 : UniversalEnvelopingAlgebra k g)) =
      UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k]
          (UniversalEnvelopingAlgebra.ι k y ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k y) +
        UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k]
          (UniversalEnvelopingAlgebra.ι k y ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k y) := by
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, Bialgebra.comul_mul, comul_ι_eq,
      add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, TensorProduct.assoc_tmul]
    abel
  obtain ⟨A, h1, h2, h3, h4, h5⟩ := exists_firstOrder hε
    ((LinearMap.mulLeft k (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k]
        (UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k y)) -
      LinearMap.mulRight k (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k]
        (UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k y))) ∘ₗ
      Coalgebra.comul)
    (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k]
        (UniversalEnvelopingAlgebra.ι k y ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k y) +
      UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k]
        (UniversalEnvelopingAlgebra.ι k y ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k y))
    (-(HopfAlgebra.antipode k (UniversalEnvelopingAlgebra.ι k x) *
      (UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k y)))
    (UniversalEnvelopingAlgebra.ι k x * HopfAlgebra.antipode k
      (UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k y))
    (fun u v => by
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, Bialgebra.comul_mul]
      noncomm_ring)
    (LinearMap.ext fun u => by
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, map_sub, (map_counit_id_tmul_mul _ _ hp _).1,
        (map_counit_id_tmul_mul _ _ hp _).2, sub_zero, LinearMap.zero_apply])
    (LinearMap.ext fun u => by
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, map_sub, (map_id_counit_tmul_mul _ _ hq _).1,
        (map_id_counit_tmul_mul _ _ hq _).2, sub_zero, LinearMap.zero_apply])
    (commutator_comul_comul _ _ hP)
    (by
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, comul_ι_eq,
        TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, TensorProduct.assoc_tmul,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply]
      abel)
    (by
      simp only [map_add, TensorProduct.map_tmul, LinearMap.id_apply, counit_ι_eq,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero])
    (fun u => by
      have h := mul_map_antipode_id_commutator (UniversalEnvelopingAlgebra.ι k x)
        (UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k y) (Coalgebra.comul u)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply]
      rw [h]
      have hu : LinearMap.mul' k _ (TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id
          (Coalgebra.comul u)) = algebraMap k _ (Coalgebra.counit u) :=
        HopfAlgebra.mul_antipode_rTensor_comul_apply u
      rw [hu, Algebra.algebraMap_eq_smul_one]
      simp)
    (fun u => by
      have h := mul_map_id_antipode_commutator (UniversalEnvelopingAlgebra.ι k x)
        (UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k y) (Coalgebra.comul u)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply]
      rw [h]
      have hu : LinearMap.mul' k _ (TensorProduct.map LinearMap.id (HopfAlgebra.antipode k)
          (Coalgebra.comul u)) = algebraMap k _ (Coalgebra.counit u) :=
        HopfAlgebra.mul_antipode_lTensor_comul_apply u
      rw [hu, Algebra.algebraMap_eq_smul_one]
      simp)
    (by
      simp only [map_add, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        LinearMap.mul'_apply, antipode_ι_eq, HopfAlgebra.antipode_mul_antidistrib]
      noncomm_ring)
    (by
      simp only [map_add, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        LinearMap.mul'_apply, antipode_ι_eq, HopfAlgebra.antipode_mul_antidistrib]
      noncomm_ring)
    (antipode_involutive k g).bijective
  refine ⟨A, h1, h2, h3, h4, ?_⟩
  rw [h5, ← two_smul k, smul_smul, mul_comm]

end QuasiHopfQUEAlgebra
