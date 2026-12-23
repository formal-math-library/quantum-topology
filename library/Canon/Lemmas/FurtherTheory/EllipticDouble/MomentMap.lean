/-
The quantum moment map of the algebra of quantum differential operators.
-/
import Canon.Lemmas.FurtherTheory.EllipticDouble.Conjugated
import Canon.Lemmas.FurtherNotions.QuantumDModule.MomentMapEquation
import Canon.Lemmas.QuantumGroup.QuantumDModule.EllipticDoubleLift
import Canon.Lemmas.QuantumGroup.QuantumDModule.EntryFix
import Canon.Lemmas.QuantumGroup.QuantumDModule.LOperators
import Canon.Lemmas.QuantumGroup.QuantumDModule.MomentInvariants

/-!
# The moment matrices give a quantum moment map

Let `t` be a matrix in `End W ⊗ U` that acts as `R₂₁ R` on `W ⊗ V` for every module `V`
(`IsMonodromy`). `U` acts on its entries by the adjoint action as `S(x₁) t x₂`
(`IsMonodromy.adjointAction`), and their coproducts are the entries of `R₂₁ t₁₃ R₁₂`
(`IsMonodromy.join_comul`).  So an algebra map `U' → D_q(U)` that takes the entries of these
matrices to those of the moment matrices is a quantum moment map (`isQuantumMomentMap_of_matrix`).
-/

open TensorProduct Coalgebra Hopf Hopf.RibbonCompletion QuantumGroup.QuiverFrobenius
open Hopf.RibbonCompletion.EllipticDouble FurtherNotions.QuantumDModule

universe u v w

noncomputable section

namespace FurtherTheory.EllipticAction

section Join

variable {k V W X : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [Ring X] [Algebra k X]

variable (k V W X) in
/-- A matrix of matrices as a matrix on the tensor product. -/
def join : Module.End k V ⊗[k] (Module.End k W ⊗[k] X) →ₐ[k] Module.End k (V ⊗[k] W) ⊗[k] X :=
  (Algebra.TensorProduct.map (Module.endTensorEndAlgHom (R := k) (S := k) (A := k))
    (AlgHom.id k X)).comp
      (Algebra.TensorProduct.assoc k k k (Module.End k V) (Module.End k W) X).symm.toAlgHom

variable (k V W X) in
/-- Joining matrices is injective. -/
theorem join_injective [FiniteDimensional k V] : Function.Injective (join k V W X) := by
  exact (Module.Flat.rTensor_preserves_injective_linearMap (M := X)
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).toLinearMap
      endTensorEnd_injective).comp
    (Algebra.TensorProduct.assoc k k k (Module.End k V) (Module.End k W) X).symm.injective

/-- A matrix on the second factor. -/
theorem join_one_tmul (c : Module.End k W ⊗[k] X) : join k V W X (1 ⊗ₜ[k] c) =
    secondLeg k V W X c := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul T x => rfl
  | add p q hp hq => simp only [map_add, tmul_add, hp, hq]

/-- Joining matrices is natural in the algebra of coefficients. -/
theorem map_join {Y : Type*} [Ring Y] [Algebra k Y] (f : X →ₐ[k] Y)
    (t : Module.End k V ⊗[k] (Module.End k W ⊗[k] X)) :
    Algebra.TensorProduct.map (AlgHom.id k _) f (join k V W X t) =
      join k V W Y (Algebra.TensorProduct.map (AlgHom.id k _)
        (Algebra.TensorProduct.map (AlgHom.id k _) f) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul T c =>
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul T x => rfl
    | add p q hp hq => simp only [map_add, tmul_add, hp, hq]

/-- Two maps of the coefficients of a matrix after each other. -/
private theorem map_id_map_id {E X Y Z : Type*} [Ring E] [Algebra k E] [Ring X] [Algebra k X]
    [Ring Y] [Algebra k Y] [Ring Z] [Algebra k Z] (g : Y →ₐ[k] Z) (f : X →ₐ[k] Y) (t : E ⊗[k] X) :
    Algebra.TensorProduct.map (AlgHom.id k E) g (Algebra.TensorProduct.map (AlgHom.id k E) f t) =
      Algebra.TensorProduct.map (AlgHom.id k E) (g.comp f) t :=
  (congrArg (fun h : E ⊗[k] X →ₐ[k] E ⊗[k] Z => h t)
    (Algebra.TensorProduct.map_id_comp (S := k) g f)).symm

/-- An entry of a matrix commutes with what the matrix commutes with. -/
theorem commute_entry {t : Module.End k V ⊗[k] X} {x : X} (h : Commute t (1 ⊗ₜ[k] x))
    (ω : Module.Dual k (Module.End k V)) : Commute (entry X ω t) x := by
  have e₁ : ∀ t : Module.End k V ⊗[k] X, entry X ω (t * 1 ⊗ₜ[k] x) = entry X ω t * x := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g => simp [entry]
    | add p q hp hq => simp only [add_mul, map_add, hp, hq]
  have e₂ : ∀ t : Module.End k V ⊗[k] X, entry X ω (1 ⊗ₜ[k] x * t) = x * entry X ω t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g => simp [entry]
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]
  exact (e₁ t).symm.trans ((congrArg (entry X ω) h).trans (e₂ t))

end Join

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}

variable (𝓡) in
/-- A matrix over `U` acts as `R₂₁ R` on `W ⊗ V` for every module `V`. -/
def IsMonodromy (W : Hopf.FDRep k U) (hW : 𝓡.category W) (t : Module.End k W.V ⊗[k] U) : Prop :=
  ∀ (V : Hopf.FDRep k U) (hV : 𝓡.category V), actOn k W.V U V.ρ t =
    (𝓡.rMatrixSwap W V hW hV).val * (𝓡.rMatrix W V hW hV).val

private theorem conj_mul {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (e : M ≃ₗ[k] N) (f g : Module.End k M) : e.conj (f * g) = e.conj f * e.conj g :=
  LinearEquiv.conj_comp e g f

section Monodromy

variable (hU : 𝓡.HasEnoughModules) {W : Hopf.FDRep k U} {hW : 𝓡.category W}
  {t : Module.End k W.V ⊗[k] U} (ht : IsMonodromy 𝓡 W hW t)

include hU ht

/-- The matrix commutes with the coproducts. -/
theorem IsMonodromy.commute_comul (x : U) :
    Commute t (Algebra.TensorProduct.map W.ρ (AlgHom.id k U) (comul x)) :=
  hU.ext_of_actOn fun V hV => by
    rw [map_mul, map_mul, ht V hV, actOn_map]
    exact 𝓡.monodromy_isRepHom W V hW hV x

/-- The adjoint action of `U` on the entries of the matrix is by conjugation of the matrix. -/
theorem IsMonodromy.adjointAction (x : U) :
    (HopfAlgebra.adjointAction x).lTensor _ t = sandwich W t (comul x) := by
  set u := unitOver U W.ρ
  set v := convUnit (Algebra.TensorProduct.includeRight : U →ₐ[k] Module.End k W.V ⊗[k] U)
  have h₁ : ∀ t, (v.val * constHom t * v⁻¹.val).ofConv x =
      (HopfAlgebra.adjointAction x).lTensor (Module.End k W.V) t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, mul_add, add_mul, WithConv.ofConv_add,
        LinearMap.add_apply, hs, ht]
    | tmul e y =>
      rw [(ℛ k x).convMul_apply, LinearMap.lTensor_tmul, HopfAlgebra.adjointAction,
        LinearMap.comp_apply, LinearMap.comp_apply, ← (ℛ k x).eq, map_sum, map_sum,
        LinearMap.sum_apply, tmul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mul_constHom_apply]
        simp [v, convUnit, HopfAlgebra.sandwich]
  have h₂ : Commute (constHom t) (u.val * v.val) := commute_constHom fun x => by
    have e : (u.val * v.val).ofConv x =
        Algebra.TensorProduct.map W.ρ (AlgHom.id k U) (comul x) := by
      rw [(ℛ k x).convMul_apply, ← (ℛ k x).eq, map_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [u, v, convUnit]
    rw [e]
    exact ht.commute_comul hU x
  have h₃ : v.val * constHom t * v⁻¹.val = u⁻¹.val * constHom t * u.val := by
    rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, h₂.eq, mul_assoc,
      Units.inv_mul_cancel_left]
  rw [← h₁, h₃, conj_convUnit_apply, ← (ℛ k x).eq, map_sum]
  rfl

/-- **The coproducts of the entries of the matrix**, `R₂₁ t₁₃ R₁₂`, with their first factor on a
module. -/
theorem IsMonodromy.join_comul (V : Hopf.FDRep k U) (hV : 𝓡.category V) :
    join k W.V V.V U (Algebra.TensorProduct.map (AlgHom.id k _)
        ((Algebra.TensorProduct.map V.ρ (AlgHom.id k U)).comp (Bialgebra.comulAlgHom k U)) t) =
      (𝓡.rMatrixSwap W V hW hV).val ⊗ₜ[k] 1 * firstLeg k W.V V.V U t *
        (𝓡.rMatrix W V hW hV).val ⊗ₜ[k] 1 := by
  have e₁ : ∀ (Z : Hopf.FDRep k U) (t : Module.End k W.V ⊗[k] U),
      actOn k (W.V ⊗[k] V.V) U Z.ρ (join k W.V V.V U (Algebra.TensorProduct.map (AlgHom.id k _)
        ((Algebra.TensorProduct.map V.ρ (AlgHom.id k U)).comp (Bialgebra.comulAlgHom k U)) t)) =
          (TensorProduct.assoc k W.V V.V Z.V).symm.conj (actOn k W.V U (V.tensor Z).ρ t) :=
    fun Z t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul f x =>
        have e : ∀ y : U ⊗[k] U, actOn k (W.V ⊗[k] V.V) U Z.ρ (join k W.V V.V U
            (f ⊗ₜ[k] Algebra.TensorProduct.map V.ρ (AlgHom.id k U) y)) =
              (TensorProduct.assoc k W.V V.V Z.V).symm.conj (TensorProduct.map f
                (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
                  (Algebra.TensorProduct.map V.ρ Z.ρ y))) := fun y => by
          induction y using TensorProduct.induction_on with
          | zero => simp
          | add p q hp hq =>
            simp only [map_add, tmul_add, TensorProduct.map_add_right, hp, hq]
          | tmul a b => exact TensorProduct.ext_threefold fun w v z => rfl
        exact e (comul x)
  have e₂ : ∀ (Z : Hopf.FDRep k U) (t : Module.End k W.V ⊗[k] U),
      actOn k (W.V ⊗[k] V.V) U Z.ρ (firstLeg k W.V V.V U t) =
        (TensorProduct.rightComm k W.V Z.V V.V).conj ((actOn k W.V U Z.ρ t).rTensor V.V) :=
    fun Z t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, LinearMap.rTensor_add, hp, hq]
      | tmul f x => exact TensorProduct.ext_threefold fun w v z => rfl
  have e₃ : ∀ (Z : Hopf.FDRep k U) (g : Module.End k (W.V ⊗[k] Z.V)),
      (TensorProduct.assoc k W.V V.V Z.V).symm.conj
          ((TensorProduct.leftComm k V.V W.V Z.V).conj (g.lTensor V.V)) =
        (TensorProduct.rightComm k W.V Z.V V.V).conj (g.rTensor V.V) := fun Z g =>
    TensorProduct.ext_threefold fun w v z => by
      simp only [LinearEquiv.conj_apply]
      simp
      generalize g (w ⊗ₜ[k] z) = y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [tmul_add, add_tmul, map_add, hp, hq]
      | tmul a b => rfl
  refine hU.ext_of_actOn fun Z hZ => ?_
  have h := congrArg₂ (· * ·) (𝓡.rMatrixSwap_tensor_right V Z hV hZ W hW)
    (𝓡.rMatrix_tensor_right W V Z hW hV hZ)
  rw [e₁, ht (V.tensor Z) (𝓡.tensor_mem V Z hV hZ)]
  refine (congrArg _ h).trans ?_
  rw [map_mul (actOn k _ U Z.ρ), map_mul (actOn k _ U Z.ρ), actOn_tmul_one, actOn_tmul_one, e₂,
    ht Z hZ, ← e₃, conj_mul, conj_mul, conj_mul, LinearEquiv.conj_symm_conj,
    LinearEquiv.conj_symm_conj, LinearMap.lTensor_mul, conj_mul, conj_mul]
  simp only [mul_assoc]

end Monodromy

/-- The matrix `S(a) c b` is natural in the algebra of coefficients. -/
theorem lTensor_sandwich {X Y : Type*} [Ring X] [Algebra k X] [Ring Y] [Algebra k Y] (f : X →ₐ[k] Y)
    (W : Hopf.FDRep k U) (c : Module.End k W.V ⊗[k] X) (t : U ⊗[k] U) :
    f.toLinearMap.lTensor _ (sandwich W c t) = sandwich W (f.toLinearMap.lTensor _ c) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [sandwich_tmul, sandwich_tmul, ← map_id_eq_lTensor, ← map_id_eq_lTensor]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]

section Subalgebra

variable {U' : Subalgebra k U} {δ : Bialgebra.ComoduleAlgebra k U U'}
  {ad : Bialgebra.ModuleAlgebra k U U'}
  (hδ : ∀ y : U', U'.val.toLinearMap.lTensor U (δ.coact y) = comul (y : U))
  (had : ∀ (x : U) (y : U'), (ad.act x y : U) = HopfAlgebra.adjointAction (k := k) x (y : U))
  (hU : 𝓡.HasEnoughModules) {W : Hopf.FDRep k U} {hW : 𝓡.category W}
  {m : Module.End k W.V ⊗[k] U'}
  (hm : IsMonodromy 𝓡 W hW (U'.val.toLinearMap.lTensor _ m))

include hδ hU hm

/-- The coaction on the entries of a matrix over `U'`. -/
theorem join_coact {D : Type*} [Ring D] [Algebra k D] (μ : U' →ₐ[k] D) (V : Hopf.FDRep k U)
    (hV : 𝓡.category V) :
    join k W.V V.V D (Algebra.TensorProduct.map (AlgHom.id k _)
        ((Algebra.TensorProduct.map V.ρ μ).comp δ.coact) m) =
      (𝓡.rMatrixSwap W V hW hV).val ⊗ₜ[k] 1 *
          firstLeg k W.V V.V D (μ.toLinearMap.lTensor _ m) *
        (𝓡.rMatrix W V hW hV).val ⊗ₜ[k] 1 := by
  have hδ' : (Algebra.TensorProduct.map (AlgHom.id k _) U'.val).comp
      ((Algebra.TensorProduct.map V.ρ (AlgHom.id k U')).comp δ.coact) =
        ((Algebra.TensorProduct.map V.ρ (AlgHom.id k U)).comp (Bialgebra.comulAlgHom k U)).comp
          U'.val := AlgHom.ext fun y => by
    change _ = Algebra.TensorProduct.map V.ρ (AlgHom.id k U) (comul (y : U))
    rw [← hδ y]
    change Algebra.TensorProduct.map (AlgHom.id k _) U'.val
      (Algebra.TensorProduct.map V.ρ (AlgHom.id k U') (δ.coact y)) = _
    generalize δ.coact y = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  have h : join k W.V V.V U' (Algebra.TensorProduct.map (AlgHom.id k _)
      ((Algebra.TensorProduct.map V.ρ (AlgHom.id k U')).comp δ.coact) m) =
        (𝓡.rMatrixSwap W V hW hV).val ⊗ₜ[k] 1 * firstLeg k W.V V.V U' m *
          (𝓡.rMatrix W V hW hV).val ⊗ₜ[k] 1 := by
    refine Module.Flat.lTensor_preserves_injective_linearMap (M := Module.End k (W.V ⊗[k] V.V))
      U'.val.toLinearMap Subtype.val_injective ?_
    rw [← map_id_eq_lTensor, ← map_id_eq_lTensor, map_join, map_id_map_id, hδ', ← map_id_map_id,
      map_id_eq_lTensor U'.val, hm.join_comul hU V hV, map_mul, map_mul, map_id_tmul_one,
      map_id_tmul_one, map_id_firstLeg, map_id_eq_lTensor]
  have hμ : (Algebra.TensorProduct.map (AlgHom.id k _) μ).comp
      ((Algebra.TensorProduct.map V.ρ (AlgHom.id k U')).comp δ.coact) =
        (Algebra.TensorProduct.map V.ρ μ).comp δ.coact := AlgHom.ext fun y => by
    change Algebra.TensorProduct.map (AlgHom.id k _) μ
      (Algebra.TensorProduct.map V.ρ (AlgHom.id k U') (δ.coact y)) =
        Algebra.TensorProduct.map V.ρ μ (δ.coact y)
    generalize δ.coact y = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  rw [← hμ, ← map_id_map_id, ← map_join, h, map_mul, map_mul, map_id_tmul_one, map_id_tmul_one,
    map_id_firstLeg, map_id_eq_lTensor]

variable {μ : U' →ₐ[k] 𝓡.EllipticDouble}
  (hμ : μ.toLinearMap.lTensor _ m = 𝓡.momentMatrix W hW (matA 𝓡 W hW) (matB 𝓡 W hW))

include hμ

/-- The entries of the moment matrices act on `V` and `D_q(U)` through operators that commute with
the canonical matrices. -/
theorem commute_map_coact_entry (ω : Module.Dual k (Module.End k W.V)) (V : Hopf.FDRep k U)
    (hV : 𝓡.category V) :
    Commute (Algebra.TensorProduct.map V.ρ μ (δ.coact (entry _ ω m))) (matA 𝓡 V hV) ∧
      Commute (Algebra.TensorProduct.map V.ρ μ (δ.coact (entry _ ω m))) (matB 𝓡 V hV) := by
  let F : U' →ₐ[k] Module.End k V.V ⊗[k] 𝓡.EllipticDouble :=
    (Algebra.TensorProduct.map V.ρ μ).comp δ.coact
  have e : F (entry _ ω m) = entry _ ω (Algebra.TensorProduct.map (AlgHom.id k _) F m) := by
    rw [map_id_eq_lTensor]
    exact (lid_rTensor_lTensor ω F.toLinearMap m).symm
  have h := join_coact hδ hU hm μ V hV
  rw [hμ] at h
  have key : ∀ c : Module.End k V.V ⊗[k] 𝓡.EllipticDouble,
      Commute ((𝓡.rMatrixSwap W V hW hV).val ⊗ₜ[k] (1 : 𝓡.EllipticDouble) *
          firstLeg k W.V V.V _ (𝓡.momentMatrix W hW (matA 𝓡 W hW) (matB 𝓡 W hW)) *
          (𝓡.rMatrix W V hW hV).val ⊗ₜ[k] 1) (secondLeg k W.V V.V _ c) →
        Commute (F (entry _ ω m)) c := fun c hc => by
    rw [e]
    refine commute_entry (join_injective k W.V V.V 𝓡.EllipticDouble ?_) ω
    rw [map_mul, map_mul, join_one_tmul, h]
    exact hc
  have hx : 𝓡.IsCrossed (matA 𝓡) (matB 𝓡) := fun V W hV hW => cross_matB_matA 𝓡 V W hV hW
  exact ⟨key _ (commute_momentLeg_fst W V hW hV (isFusionFamily_matA 𝓡) (isFusionFamily_matB 𝓡) hx),
    key _ (commute_momentLeg_snd W V hW hV (isFusionFamily_matA 𝓡) (isFusionFamily_matB 𝓡) hx)⟩

omit hm hμ in
include had in
/-- **An algebra map from a subalgebra of entries of matrices that act as `R₂₁ R` is a quantum
moment map** if it takes these matrices to the moment matrices. -/
theorem isQuantumMomentMap_of_matrix (h : ∀ y : U', ∃ (W : Hopf.FDRep k U) (hW : 𝓡.category W)
      (ω : Module.Dual k (Module.End k W.V)) (m : Module.End k W.V ⊗[k] U'),
      y = entry _ ω m ∧ IsMonodromy 𝓡 W hW (U'.val.toLinearMap.lTensor _ m) ∧
        μ.toLinearMap.lTensor _ m = 𝓡.momentMatrix W hW (matA 𝓡 W hW) (matB 𝓡 W hW)) :
    IsQuantumMomentMap δ ad 𝓡.EllipticDouble.2.1 μ := by
  have key : ∀ y V hV, Commute (Algebra.TensorProduct.map V.ρ μ (δ.coact y)) (matA 𝓡 V hV) ∧
      Commute (Algebra.TensorProduct.map V.ρ μ (δ.coact y)) (matB 𝓡 V hV) := fun y V hV => by
    obtain ⟨W, hW, ω, m, rfl, hm, hμ⟩ := h y
    exact commute_map_coact_entry hδ hU hm hμ ω V hV
  refine ⟨fun x y => ?_, fun y d => ?_⟩
  · obtain ⟨W, hW, ω, m, rfl, hm, hμ⟩ := h y
    have e := lid_rTensor_lTensor ω (HopfAlgebra.adjointAction x) (U'.val.toLinearMap.lTensor _ m)
    rw [hm.adjointAction hU, ← lTensor_sandwich, lid_rTensor_lTensor, lid_rTensor_lTensor] at e
    have e' := lid_rTensor_lTensor ω (𝓡.EllipticDouble.2.1.act x)
      (𝓡.momentMatrix W hW (matA 𝓡 W hW) (matB 𝓡 W hW))
    rw [act_momentMatrix, ← hμ, ← lTensor_sandwich, lid_rTensor_lTensor, lid_rTensor_lTensor] at e'
    exact (congrArg μ (Subtype.ext ((had x _).trans e.symm))).trans e'
  · have hd : d ∈ momentSubalgebra 𝓡.EllipticDouble.2.1 δ μ := double_induction 𝓡
      (P := (· ∈ momentSubalgebra 𝓡.EllipticDouble.2.1 δ μ))
      (fun V hV ω => entry_mem_momentSubalgebra (isConjugated_matA V hV)
        (fun y => (key y V hV).1) ω)
      (fun V hV ω => entry_mem_momentSubalgebra (isConjugated_matB V hV)
        (fun y => (key y V hV).2) ω)
      (fun c => Subalgebra.algebraMap_mem _ c) (fun _ _ hc hd => add_mem hc hd)
      (fun _ _ hc hd => mul_mem hc hd) d
    exact hd y

end Subalgebra

end FurtherTheory.EllipticAction
