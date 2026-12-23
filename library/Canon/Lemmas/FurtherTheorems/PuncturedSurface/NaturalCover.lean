/-
Natural covers of the objects of Rep_q(G) by transparent objects times a fixed object.
-/
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.SmallGeneration
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.TransparentCover

/-!
# A natural cover by transparent objects times a fixed object

There is an object `P` of finite rank of `Rep_q(G)` with vectors `p i` such that every vector `v`
of every object `V` of finite rank is a sum of contractions of the `p i` with invariants
`t V i v` of the small quantum group `u_q` in `V ⊗ P*`, and `t V i v` is linear in `v`, natural in
`V` and compatible with the product with an object on which `u_q` acts trivially.

* `FurtherTheorems.PuncturedSurface.exists_natural_cover`: the vectors and the invariants.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup
open ChainFactorization ChainFactorization.SmallImage

noncomputable section

namespace FurtherTheorems.PuncturedSurface

/-- The contraction of `V ⊗ P*` with a vector of `P`. -/
def contract (V : Type*) {P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
    (x : P) : V ⊗[ℂ] Module.Dual ℂ P →ₗ[ℂ] V :=
  (TensorProduct.rid ℂ V).toLinearMap ∘ₗ (Module.Dual.eval ℂ P x).lTensor V

/-- The value on a pure tensor. -/
@[simp]
theorem contract_tmul {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
    (x : P) (v : V) (φ : Module.Dual ℂ P) : contract V x (v ⊗ₜ[ℂ] φ) = φ x • v := by
  simp [contract]

/-- The contraction of a map with a vector is its value there. -/
theorem contract_rTensor_coevaluation {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P]
    [Module ℂ P] [Module.Finite ℂ P] (f : P →ₗ[ℂ] V) (x : P) :
    contract V x (f.rTensor _ (Module.projectiveCoevaluation ℂ P 1)) = f x := by
  have h : ∀ s : P ⊗[ℂ] Module.Dual ℂ P, contract V x (f.rTensor _ s) =
      f (dualTensorHom ℂ P P (TensorProduct.comm ℂ P (Module.Dual ℂ P) s) x) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul v φ => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  rw [h, Module.projectiveCoevaluation_apply_one,
    Module.dualTensorHom_comm_projectiveCoevaluationElement, LinearMap.id_apply]

/-- A Hopf subalgebra acts on the product with one of its invariants through the other factor. -/
theorem tensorRep_tmul_of_invariant {U : Type*} [Ring U] [HopfAlgebra ℂ U] {K : Subalgebra ℂ U}
    (hK : HopfAlgebra.IsHopfSubalgebra K) {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (ρ : U →ₐ[ℂ] Module.End ℂ A) (σ : U →ₐ[ℂ] Module.End ℂ B)
    {x : A} (hx : ∀ a ∈ K, ρ a x = Coalgebra.counit (R := ℂ) a • x) {a : U} (ha : a ∈ K) (y : B) :
    Hopf.tensorRep ρ σ a (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] σ a y := by
  obtain ⟨z, hz⟩ := hK.comul_mem a ha
  have key : ∀ z : K ⊗[ℂ] K, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map ρ σ (Algebra.TensorProduct.map K.val K.val z)) (x ⊗ₜ[ℂ] y) =
        x ⊗ₜ[ℂ] σ (TensorProduct.lid ℂ U ((Coalgebra.counit (R := ℂ) (A := U)).rTensor U
          (Algebra.TensorProduct.map K.val K.val z))) y := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      have hb := hx b b.2
      simp [Module.endTensorEndAlgHom, hb, TensorProduct.smul_tmul']
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, hz, hw]
  change Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map ρ σ (Coalgebra.comul a)) (x ⊗ₜ[ℂ] y) = _
  have h := key z
  rw [show Algebra.TensorProduct.map K.val K.val z = Coalgebra.comul (R := ℂ) a from hz] at h
  rw [h]
  congr 2
  simp

/-- Tensoring on the left with a vector commutes with a map of the other factors. -/
theorem rTensor_mk_comp {T V P D : Type*} [AddCommGroup T] [Module ℂ T] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup P] [Module ℂ P] [AddCommGroup D] [Module ℂ D] (x : T)
    (F : P →ₗ[ℂ] V) (c : P ⊗[ℂ] D) :
    (TensorProduct.mk ℂ T V x ∘ₗ F).rTensor D c =
      (TensorProduct.assoc ℂ T V D).symm (x ⊗ₜ[ℂ] F.rTensor D c) := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul y φ => simp
  | add c d hc hd => simp only [map_add, TensorProduct.tmul_add, hc, hd]

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The map `x ↦ r x v` of representations of the small quantum group, tensored with the dual of
its source and taken at the coevaluation. -/
def coverVector {P : Type*} [AddCommGroup P] [Module ℂ P] [Module.Finite ℂ P]
    (r : P →ₗ[ℂ] RestrictedUq G.latticeDatum ℂ q) (V : LusztigRep G ℂ q) :
    V.V →ₗ[ℂ] V.V ⊗[ℂ] Module.Dual ℂ P where
  toFun v := (LinearMap.applyₗ (R := ℂ) v ∘ₗ V.ρ.toLinearMap ∘ₗ r).rTensor _
    (Module.projectiveCoevaluation ℂ P 1)
  map_add' v w := by rw [map_add, LinearMap.add_comp, LinearMap.rTensor_add, LinearMap.add_apply]
  map_smul' c v := by
    rw [map_smul, LinearMap.smul_comp, LinearMap.rTensor_smul, LinearMap.smul_apply,
      RingHom.id_apply]

/-- **The natural cover**: for one fixed object `P` with vectors `p i` every vector `v` of every
object `V` is the sum of the contractions with the `p i` of invariants `t V i v` of the small
quantum group in `V ⊗ P*`, which are natural in `V` and linear in `v`, and on the product with a
transparent object come from the other factor. -/
theorem exists_natural_cover (hq : G.IsFrobeniusOrder q) :
    ∃ (P : FreeLusztigRep G ℂ q) (n : ℕ) (p : Fin n → P.obj.V)
      (t : ∀ V : FreeLusztigRep G ℂ q, Fin n → V.obj.V →ₗ[ℂ] V.obj.V ⊗[ℂ] Module.Dual ℂ P.obj.V),
      (∀ (V W : FreeLusztigRep G ℂ q) (f : V ⟶ W) (i : Fin n) (v : V.obj.V),
        t W i (f.hom.1 v) = f.hom.1.rTensor _ (t V i v)) ∧
      (∀ (V : FreeLusztigRep G ℂ q) (i : Fin n) (v : V.obj.V),
        t V i v ∈ (LusztigRep.tensorObj V.obj P.obj.dual).smallInvariants) ∧
      (∀ (V : FreeLusztigRep G ℂ q) (v : V.obj.V), ∑ i, contract V.obj.V (p i) (t V i v) = v) ∧
      ∀ (T V : FreeLusztigRep G ℂ q), T.obj.smallInvariants = ⊤ →
        ∀ (i : Fin n) (x : T.obj.V) (v : V.obj.V),
          t (ModuliGenerators.tensorObj T V) i (x ⊗ₜ[ℂ] v) =
            (TensorProduct.assoc ℂ T.obj.V V.obj.V (Module.Dual ℂ P.obj.V)).symm
              (x ⊗ₜ[ℂ] t V i v) := by
  obtain ⟨P, hP⟩ := exists_faithful_object hq
  have : Module.Finite ℂ P.obj.V := P.property.1
  let Pd : FreeLusztigRep G ℂ q := ⟨P.obj.dual, Module.dual_finite, Module.dual_free⟩
  have hK : HopfAlgebra.IsHopfSubalgebra (G.smallSubalgebra q) :=
    RestrictedUq.isHopfSubalgebra_firstPowers G.latticeDatum ℂ q
  have hε : ∀ a ∈ G.smallSubalgebra q, P.obj.ρ a = 0 → Coalgebra.counit (R := ℂ) a = 0 :=
    fun a ha hx => by
      have h := LinearMap.congr_fun (hP ⟨LusztigRep.trivial G ℂ q,
        inferInstanceAs (Module.Finite ℂ ℂ), inferInstanceAs (Module.Free ℂ ℂ)⟩ a ha hx) (1 : ℂ)
      rw [trivial_rho_eq ha] at h
      exact (mul_one _).symm.trans h
  have hΔ : ∀ a ∈ G.smallSubalgebra q, P.obj.ρ a = 0 →
      Hopf.tensorRep P.obj.ρ P.obj.ρ a = 0 := fun a ha hx => by
    have h := hP (ModuliGenerators.tensorObj P P) a ha hx
    change RestrictedUq.tensorRep G.isFiniteType P.obj.ρ P.obj.ρ a = 0 at h
    rwa [restrictedTensorRep_eq] at h
  have hS : ∀ a ∈ G.smallSubalgebra q, P.obj.ρ a = 0 → Hopf.dualRep P.obj.ρ a = 0 :=
    fun a ha hx => by
      have h := hP Pd a ha hx
      change RestrictedUq.contragredient P.obj.ρ a = 0 at h
      rwa [RestrictedUq.contragredient_eq_dualRep] at h
  obtain ⟨n, r, p, hr, h⟩ :=
    exists_natural_generation_of_isHopfSubalgebra.{0} hK P.obj.ρ hε hΔ hS
  refine ⟨P, n, p, fun V i => coverVector (r i) V.obj, fun V W f i v => ?_, fun V i v => ?_,
    fun V v => ?_, fun T V hT i x v => ?_⟩
  · have e : LinearMap.applyₗ (R := ℂ) (f.hom.1 v) ∘ₗ W.obj.ρ.toLinearMap ∘ₗ r i =
        f.hom.1 ∘ₗ LinearMap.applyₗ (R := ℂ) v ∘ₗ V.obj.ρ.toLinearMap ∘ₗ r i :=
      LinearMap.ext fun x => (LinearMap.congr_fun (f.hom.2.1 (r i x)) v).symm
    change (LinearMap.applyₗ (R := ℂ) (f.hom.1 v) ∘ₗ W.obj.ρ.toLinearMap ∘ₗ r i).rTensor _ _ = _
    rw [e, LinearMap.rTensor_comp]
    rfl
  · intro a ha
    change RestrictedUq.tensorRep G.isFiniteType V.obj.ρ P.obj.dual.ρ a _ = _
    rw [restrictedTensorRep_eq]
    refine ((tensorRep_map_apply hK P.obj.ρ V.obj.ρ P.obj.dual.ρ _ (fun b hb => ?_) ha
      _).symm.trans (congrArg _ (tensorRep_coevaluation P ha))).trans (map_smul _ _ _)
    exact LinearMap.ext fun x => LinearMap.congr_fun
      ((h V.obj.ρ fun a ha hx => hP V a ha hx).1 i b hb x) v
  · refine (Finset.sum_congr rfl fun i _ => contract_rTensor_coevaluation _ _).trans ?_
    have h1 := LinearMap.congr_fun (h V.obj.ρ fun a ha hx => hP V a ha hx).2 v
    simpa [LinearMap.sum_apply] using h1
  · have e : LinearMap.applyₗ (R := ℂ) (x ⊗ₜ[ℂ] v) ∘ₗ
          (ModuliGenerators.tensorObj T V).obj.ρ.toLinearMap ∘ₗ r i =
        TensorProduct.mk ℂ T.obj.V V.obj.V x ∘ₗ
          LinearMap.applyₗ (R := ℂ) v ∘ₗ V.obj.ρ.toLinearMap ∘ₗ r i :=
      LinearMap.ext fun y => by
        change RestrictedUq.tensorRep G.isFiniteType T.obj.ρ V.obj.ρ (r i y) (x ⊗ₜ[ℂ] v) = _
        rw [restrictedTensorRep_eq]
        exact tensorRep_tmul_of_invariant hK T.obj.ρ V.obj.ρ (hT.ge Submodule.mem_top) (hr i y) v
    exact (congrArg (fun F => LinearMap.rTensor (Module.Dual ℂ P.obj.V) F
      (Module.projectiveCoevaluation ℂ P.obj.V 1)) e).trans (rTensor_mk_comp _ _ _)

end FurtherTheorems.PuncturedSurface

end
