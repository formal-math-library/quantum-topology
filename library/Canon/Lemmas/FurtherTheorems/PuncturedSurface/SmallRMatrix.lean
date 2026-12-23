/-
The R-matrices as elements of the small quantum group.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.RMatrixFamily
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.TransparentRMatrix
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.SmallFamily

/-!
# The R-matrices as elements of the small quantum group

At a root of unity the R-matrix of `V` with an object fixed by the small quantum group `u_q` is the
identity.  So for fixed `V` the operators `R` and `R₂₁` on `V ⊗ Z` and their inverses are, for all
objects `Z` at once, the action of elements of `End V ⊗ u_q`.

* `FurtherTheorems.PuncturedSurface.smallLeg`: the action of `End V ⊗ u_q` on `V ⊗ N`.
* `FurtherTheorems.PuncturedSurface.exists_crossing_eq_smallLeg`: the R-matrices.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace FurtherTheorems.PuncturedSurface

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (V : FreeLusztigRep G ℂ q)

/-- The action of an element of `End V ⊗ u_q` on `V ⊗ N`, for a representation `N` of `U_q`. -/
def smallLeg {N : Type*} [AddCommGroup N] [Module ℂ N]
    (σ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ N) :
    Module.End ℂ V.obj.V ⊗[ℂ] G.smallSubalgebra q →ₐ[ℂ] Module.End ℂ (V.obj.V ⊗[ℂ] N) :=
  Module.endTensorEndAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℂ _) (σ.comp (G.smallSubalgebra q).val))

/-- The value on pure tensors. -/
@[simp]
theorem smallLeg_tmul {N : Type*} [AddCommGroup N] [Module ℂ N]
    (σ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ N) (e : Module.End ℂ V.obj.V)
    (a : G.smallSubalgebra q) (v : V.obj.V) (n : N) :
    smallLeg V σ (e ⊗ₜ[ℂ] a) (v ⊗ₜ[ℂ] n) = e v ⊗ₜ[ℂ] σ a n :=
  rfl

/-- A map of representations commutes with the action of `End V ⊗ u_q`. -/
theorem lTensor_smallLeg {N N' : Type*} [AddCommGroup N] [Module ℂ N] [AddCommGroup N']
    [Module ℂ N'] {σ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ N}
    {σ' : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ N'} {f : N →ₗ[ℂ] N'}
    (hf : ∀ a ∈ G.smallSubalgebra q, ∀ n, f (σ a n) = σ' a (f n))
    (Ω : Module.End ℂ V.obj.V ⊗[ℂ] G.smallSubalgebra q) (x : V.obj.V ⊗[ℂ] N) :
    f.lTensor V.obj.V (smallLeg V σ Ω x) = smallLeg V σ' Ω (f.lTensor V.obj.V x) := by
  induction Ω using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul e a =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul v n => simp [hf a a.2]
    | add s t hs ht => simp only [map_add, hs, ht]

/-- A natural family of operators on `V ⊗ Z` that does not see the objects fixed by the small
quantum group is the action of an element of `End V ⊗ u_q`. -/
theorem exists_eq_smallLeg (hq : G.IsFrobeniusOrder q)
    {S : ∀ Z : FreeLusztigRep G ℂ q, Module.End ℂ (V.obj.V ⊗[ℂ] Z.obj.V)}
    (hn : ∀ {Z Z' : FreeLusztigRep G ℂ q} (f : Z ⟶ Z') (x : V.obj.V ⊗[ℂ] Z.obj.V),
      S Z' (f.hom.1.lTensor V.obj.V x) = f.hom.1.lTensor V.obj.V (S Z x))
    (ht : ∀ T Z : FreeLusztigRep G ℂ q, T.obj.smallInvariants = ⊤ → ∀ v t z,
      S (ModuliGenerators.tensorObj T Z) (v ⊗ₜ[ℂ] (t ⊗ₜ[ℂ] z)) =
        TensorProduct.leftComm ℂ T.obj.V V.obj.V Z.obj.V (t ⊗ₜ[ℂ] S Z (v ⊗ₜ[ℂ] z))) :
    ∃ Ω, ∀ Z, S Z = smallLeg V Z.obj.ρ Ω := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  let b := Module.finBasis ℂ V.obj.V
  have h : ∀ v : V.obj.V, IsSmallFamily fun Z : FreeLusztigRep G ℂ q =>
      (TensorProduct.comm ℂ V.obj.V Z.obj.V).toLinearMap ∘ₗ S Z ∘ₗ
        TensorProduct.mk ℂ V.obj.V Z.obj.V v := fun v =>
    { natural := fun {Z Z'} f z => by
        have h1 := hn f (v ⊗ₜ[ℂ] z)
        rw [LinearMap.lTensor_tmul] at h1
        change TensorProduct.comm ℂ V.obj.V Z'.obj.V (S Z' (v ⊗ₜ[ℂ] f.hom.1 z)) =
          f.hom.1.rTensor V.obj.V (TensorProduct.comm ℂ V.obj.V Z.obj.V (S Z (v ⊗ₜ[ℂ] z)))
        rw [h1]
        induction S Z (v ⊗ₜ[ℂ] z) using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => simp
        | add x y hx hy => simp only [map_add, hx, hy]
      transparent := fun T Z hT t z => by
        change TensorProduct.comm ℂ V.obj.V (T.obj.V ⊗[ℂ] Z.obj.V)
          (S (ModuliGenerators.tensorObj T Z) (v ⊗ₜ[ℂ] (t ⊗ₜ[ℂ] z))) =
            (TensorProduct.assoc ℂ T.obj.V Z.obj.V V.obj.V).symm
              (t ⊗ₜ[ℂ] TensorProduct.comm ℂ V.obj.V Z.obj.V (S Z (v ⊗ₜ[ℂ] z)))
        rw [ht T Z hT v t z]
        induction S Z (v ⊗ₜ[ℂ] z) using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => simp
        | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy] }
  choose t ht' using fun i => (h (b i)).exists_eq_smallAct hq
  let ω : Fin (Module.finrank ℂ V.obj.V) → G.smallSubalgebra q ⊗[ℂ] V.obj.V →ₗ[ℂ]
      Module.End ℂ V.obj.V ⊗[ℂ] G.smallSubalgebra q := fun i =>
    (LinearMap.smulRightₗ (R := ℂ) (M := V.obj.V) (M₂ := V.obj.V) (b.coord i)).rTensor _ ∘ₗ
      (TensorProduct.comm ℂ (G.smallSubalgebra q) V.obj.V).toLinearMap
  have hω : ∀ i (Z : FreeLusztigRep G ℂ q) (s : G.smallSubalgebra q ⊗[ℂ] V.obj.V) (v : V.obj.V)
      (z : Z.obj.V), smallLeg V Z.obj.ρ (ω i s) (v ⊗ₜ[ℂ] z) =
        b.coord i v • TensorProduct.comm ℂ Z.obj.V V.obj.V ((smallAct Z z).rTensor _ s) := by
    intro i Z s v z
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a x => simp [ω, TensorProduct.smul_tmul']
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht, smul_add]
  refine ⟨∑ i, ω i (t i), fun Z => TensorProduct.ext' fun v z => ?_⟩
  rw [map_sum, LinearMap.sum_apply]
  simp only [hω]
  conv_lhs => rw [← b.sum_repr v, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ht' i Z z, ← TensorProduct.smul_tmul', map_smul, b.coord_apply]
  congr 1
  exact ((TensorProduct.comm ℂ V.obj.V Z.obj.V).symm_apply_apply _).symm

/-- The operator on the outer two of three factors. -/
theorem assoc_p13_tmul {U W Z : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z] (f : Module.End ℂ (U ⊗[ℂ] Z)) (u : U) (w : W) (z : Z) :
    TensorProduct.assoc ℂ U W Z (Slot.p13 ℂ U W Z f ((u ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] z)) =
      TensorProduct.leftComm ℂ W U Z (w ⊗ₜ[ℂ] f (u ⊗ₜ[ℂ] z)) := by
  change TensorProduct.assoc ℂ U W Z (Slot.exchangeLast ℂ U W Z (f (u ⊗ₜ[ℂ] z) ⊗ₜ[ℂ] w)) = _
  induction f (u ⊗ₜ[ℂ] z) using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [Slot.exchangeLast]
  | add x y hx hy => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hy]

/-- An R-matrix family that is trivial on the objects fixed by the small quantum group is given by
elements of `End V ⊗ u_q`, and so is its inverse. -/
theorem exists_eq_smallLeg_of_isRMatrixFamily (hq : G.IsFrobeniusOrder q) {R : RFamily G ℂ q}
    (hR : IsRMatrixFamily R)
    (h1 : ∀ T : FreeLusztigRep G ℂ q, T.obj.smallInvariants = ⊤ → R V T = 1) :
    (∃ Ω, ∀ Z, (R V Z).1 = smallLeg V Z.obj.ρ Ω) ∧
      ∃ Ω, ∀ Z, (R V Z)⁻¹.1 = smallLeg V Z.obj.ρ Ω := by
  have hT : ∀ T Z : FreeLusztigRep G ℂ q, T.obj.smallInvariants = ⊤ → ∀ v t z,
      (R V (T ⊗ Z)).1 (v ⊗ₜ[ℂ] (t ⊗ₜ[ℂ] z)) =
        TensorProduct.leftComm ℂ T.obj.V V.obj.V Z.obj.V (t ⊗ₜ[ℂ] (R V Z).1 (v ⊗ₜ[ℂ] z)) :=
    fun T Z hT v t z => by
      have h := hR.tensor_right V T Z ((v ⊗ₜ[ℂ] t) ⊗ₜ[ℂ] z)
      rw [h1 T hT, Units.val_one, map_one, Module.End.one_apply] at h
      have h' := congrArg (TensorProduct.assoc ℂ V.obj.V T.obj.V Z.obj.V) h
      rw [assoc_p13_tmul] at h'
      exact ((TensorProduct.assoc ℂ V.obj.V T.obj.V Z.obj.V).apply_symm_apply _).symm.trans h'
  refine ⟨exists_eq_smallLeg V hq (fun f x => ?_) hT,
    exists_eq_smallLeg V hq (fun f x => ?_) fun T Z hT' v t z => ?_⟩
  · exact (LinearMap.congr_fun (hR.natural (𝟙 V) f) x).symm
  · exact (LinearMap.congr_fun (hR.natural_inv (𝟙 V) f) x).symm
  · refine inv_apply_eq (R V (T ⊗ Z)) ?_
    have key : ∀ y : V.obj.V ⊗[ℂ] Z.obj.V, (R V (T ⊗ Z)).1
        (TensorProduct.leftComm ℂ T.obj.V V.obj.V Z.obj.V (t ⊗ₜ[ℂ] y)) =
          TensorProduct.leftComm ℂ T.obj.V V.obj.V Z.obj.V (t ⊗ₜ[ℂ] (R V Z).1 y) := fun y => by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.tmul_zero]; exact map_zero _
      | tmul v z => exact hT T Z hT' v t z
      | add x y hx hy =>
        simp only [TensorProduct.tmul_add, map_add]
        exact (map_add (R V (T ⊗ Z)).1 _ _).trans (congrArg₂ (· + ·) hx hy)
    refine (key _).trans ((congrArg (fun y => TensorProduct.leftComm ℂ T.obj.V V.obj.V Z.obj.V
      (t ⊗ₜ[ℂ] y)) ?_).trans (TensorProduct.leftComm_tmul ..))
    rw [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]

variable (D : RibbonDatum G ℂ q)

/-- **The R-matrices with `V` are elements of `End V ⊗ u_q`**: `R` for `b = true` and the inverse of
`R₂₁` for `b = false`, and their inverses. -/
theorem exists_crossing_eq_smallLeg (hq : G.IsFrobeniusOrder q) (hD : D.qRoot ^ orderOf q = 1)
    (b : Bool) :
    (∃ Ω, ∀ Z, (crossing (rFamily D) b V Z).1 = smallLeg V Z.obj.ρ Ω) ∧
      ∃ Ω, ∀ Z, (crossing (rFamily D) b V Z)⁻¹.1 = smallLeg V Z.obj.ρ Ω := by
  refine exists_eq_smallLeg_of_isRMatrixFamily V hq
    ((isRMatrixFamily_rFamily D).isRMatrixFamily_crossing b) fun T hT => ?_
  cases b
  · refine inv_eq_one.2 (Units.ext ?_)
    exact rMatrixOp_eq_one_right hq (RibbonDatum.bicharacter_nsmul_left hD) hT V
  · exact Units.ext (rMatrix_eq_one_right hq (RibbonDatum.bicharacter_nsmul_left hD) hT V)

end FurtherTheorems.PuncturedSurface

end
