/-
The braiding of the moduli algebra with an object at a root of unity.
-/
import Canon.Lemmas.FurtherTheory.CharacterVariety.Grading
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.SmallRMatrix

/-!
# The braiding of the moduli algebra with an object

The R-matrices of an object `V` are elements of `End V ⊗ u_q`, for the small quantum group `u_q`.
Their inverses act on the moduli algebra `A`, by `a ↦ ∑ e ⊗ u · a`, and this is an algebra map
from `A` to the matrices `End V ⊗ A`.  The matrix of the boundary moves the map of `R` to that of
the inverse of `R₂₁`.

* `FurtherTheorems.PuncturedSurface.braidAction`: the map `a ↦ ∑ e ⊗ u · a`.
* `FurtherTheorems.PuncturedSurface.braidHom`: the algebra map of the inverse of an R-matrix.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace FurtherTheorems.PuncturedSurface

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (V : FreeLusztigRep G ℂ q)

/-- The unit acts as the identity. -/
theorem smallLeg_one {N : Type*} [AddCommGroup N] [Module ℂ N]
    (σ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ N) : smallLeg V σ 1 = 1 :=
  TensorProduct.ext' fun v n => by
    rw [Algebra.TensorProduct.one_def, smallLeg_tmul, OneMemClass.coe_one, map_one]
    rfl

/-- Products act as composites. -/
theorem smallLeg_mul {N : Type*} [AddCommGroup N] [Module ℂ N]
    (σ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ N)
    (Ω Ω' : Module.End ℂ V.obj.V ⊗[ℂ] G.smallSubalgebra q) :
    smallLeg V σ (Ω * Ω') = smallLeg V σ Ω * smallLeg V σ Ω' :=
  map_mul _ _ _

section Action

variable {A : Type*} [Ring A] [Algebra ℂ A]
  (σ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ A)

/-- The map `a ↦ ∑ e ⊗ u · a`, for an element `∑ e ⊗ u` of `End V ⊗ u_q`. -/
def braidAction : A →ₗ[ℂ] Module.End ℂ V.obj.V ⊗[ℂ] G.smallSubalgebra q →ₗ[ℂ]
    Module.End ℂ V.obj.V ⊗[ℂ] A :=
  LinearMap.lTensorHom (Module.End ℂ V.obj.V) ∘ₗ
    (σ.toLinearMap ∘ₗ (G.smallSubalgebra q).val.toLinearMap).flip

/-- The value on a pure tensor. -/
@[simp]
theorem braidAction_tmul (a : A) (e : Module.End ℂ V.obj.V) (u : G.smallSubalgebra q) :
    braidAction V σ a (e ⊗ₜ[ℂ] u) = e ⊗ₜ[ℂ] σ u a :=
  rfl

/-- Applied to a vector, the matrix is the action of `Ω` on the vector and `a`. -/
theorem applyMatrix_braidAction (a : A) (Ω : Module.End ℂ V.obj.V ⊗[ℂ] G.smallSubalgebra q)
    (v : V.obj.V) : applyMatrix (braidAction V σ a Ω) v = smallLeg V σ Ω (v ⊗ₜ[ℂ] a) := by
  induction Ω using TensorProduct.induction_on with
  | zero => simp
  | tmul e u => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

end Action

/-- The elements of the braided pairs are braided by the action of `End V ⊗ u_q`. -/
theorem eq_braidAction_of_mem_braidedPairs {A : Type*} [Ring A] [Algebra ℂ A]
    {act : Bialgebra.ModuleAlgebra ℂ (RestrictedUq G.latticeDatum ℂ q) A} {R : RFamily G ℂ q}
    {Ω : Module.End ℂ V.obj.V ⊗[ℂ] G.smallSubalgebra q}
    (hΩ : ∀ Z, (R V Z)⁻¹.1 = smallLeg V Z.obj.ρ Ω) {p : (Module.End ℂ V.obj.V ⊗[ℂ] A) × A}
    (hp : p ∈ braidedPairs act R V) : p.1 = braidAction V act.act p.2 Ω := by
  induction hp using Submodule.span_induction with
  | zero => simp
  | add p p' _ _ h h' => rw [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, h, h']
  | smul c p _ h => rw [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, h]
  | mem p h =>
    obtain ⟨Z, ι, z, hι, -, rfl⟩ := h
    refine matrix_ext_apply fun v => ?_
    rw [applyMatrix_contractMap, applyMatrix_braidAction, hΩ,
      lTensor_smallLeg V (fun a _ n => hι a n), LinearMap.lTensor_tmul]

variable (D : RibbonDatum G ℂ q) (hq : G.IsFrobeniusOrder q) (hD : D.qRoot ^ orderOf q = 1)
  (b : Bool)

/-- The element of `End V ⊗ u_q` of the R-matrices of `V`: of `R` for `b = true` and of the inverse
of `R₂₁` for `b = false`. -/
def legElement : Module.End ℂ V.obj.V ⊗[ℂ] G.smallSubalgebra q :=
  (exists_crossing_eq_smallLeg V D hq hD b).1.choose

/-- The element of `End V ⊗ u_q` of the inverses of the R-matrices of `V`. -/
def legInverse : Module.End ℂ V.obj.V ⊗[ℂ] G.smallSubalgebra q :=
  (exists_crossing_eq_smallLeg V D hq hD b).2.choose

/-- The crossings with `V` are the actions of one element. -/
theorem crossing_eq_smallLeg (Z : FreeLusztigRep G ℂ q) :
    (crossing (rFamily D) b V Z).1 = smallLeg V Z.obj.ρ (legElement V D hq hD b) :=
  (exists_crossing_eq_smallLeg V D hq hD b).1.choose_spec Z

/-- The inverses of the crossings with `V` are the actions of one element. -/
theorem crossing_inv_eq_smallLeg (Z : FreeLusztigRep G ℂ q) :
    (crossing (rFamily D) b V Z)⁻¹.1 = smallLeg V Z.obj.ρ (legInverse V D hq hD b) :=
  (exists_crossing_eq_smallLeg V D hq hD b).2.choose_spec Z

variable {g : ℕ}

/-- The map of the free algebra is the action of the element of the inverse crossing. -/
theorem braidLift_eq_braidAction (t : TensorAlgebra ℂ (ModuliGenerators.Space G q g)) :
    braidLift (D := D) V (crossing (rFamily D) b) t =
      braidAction V (moduliAlgebra.action D g).act (moduliAlgebra.mk D g t)
        (legInverse V D hq hD b) :=
  eq_braidAction_of_mem_braidedPairs V (crossing_inv_eq_smallLeg V D hq hD b)
    (braidLift_mem_braidedPairs V ((isRMatrixFamily_rFamily D).isRMatrixFamily_crossing b) t)

variable (g) in
/-- **The braiding of the moduli algebra with `V`**: the algebra map `a ↦ ∑ e ⊗ u · a` for the
inverse `∑ e ⊗ u` of an R-matrix. -/
def braidHom : moduliAlgebra D g →ₐ[ℂ] Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g :=
  AlgHom.ofLinearMap
    ((braidAction V (moduliAlgebra.action D g).act).flip (legInverse V D hq hD b))
    ((congrArg (fun a => braidAction V (moduliAlgebra.action D g).act a (legInverse V D hq hD b))
      (map_one (moduliAlgebra.mk D g)).symm).trans
        ((braidLift_eq_braidAction V D hq hD b 1).symm.trans
          (braidLift (D := D) V (crossing (rFamily D) b)).toRingHom.map_one))
    (fun x y => by
      obtain ⟨s, rfl⟩ : ∃ t, moduliAlgebra.mk D g t = x := RingQuot.mkAlgHom_surjective _ _ x
      obtain ⟨t, rfl⟩ : ∃ t, moduliAlgebra.mk D g t = y := RingQuot.mkAlgHom_surjective _ _ y
      have h := braidLift_eq_braidAction V D hq hD b (g := g) (s * t)
      rw [map_mul, map_mul, braidLift_eq_braidAction V D hq hD, braidLift_eq_braidAction V D hq hD]
        at h
      exact h.symm)

/-- The map of the moduli algebra on the class of an element of the free algebra. -/
theorem braidHom_mk (t : TensorAlgebra ℂ (ModuliGenerators.Space G q g)) :
    braidHom V D hq hD b g (moduliAlgebra.mk D g t) =
      braidLift (D := D) V (crossing (rFamily D) b) t :=
  (braidLift_eq_braidAction V D hq hD b t).symm

/-- Applied to a vector, the map is the action of the element of the inverse crossing. -/
theorem applyMatrix_braidHom (a : moduliAlgebra D g) (v : V.obj.V) :
    applyMatrix (braidHom V D hq hD b g a) v =
      smallLeg V (moduliAlgebra.action D g).act (legInverse V D hq hD b) (v ⊗ₜ[ℂ] a) :=
  applyMatrix_braidAction V _ a _ v

/-- **The matrix of the boundary moves one braiding to the other.** -/
theorem momentMatrix_mul_braidHom (a : moduliAlgebra D g) :
    momentMatrix D g V * braidHom V D hq hD true g a =
      braidHom V D hq hD false g a * momentMatrix D g V := by
  obtain ⟨t, rfl⟩ : ∃ t, moduliAlgebra.mk D g t = a := RingQuot.mkAlgHom_surjective _ _ a
  rw [braidHom_mk, braidHom_mk]
  exact momentMatrix_mul_braidLift D V t

/-- The braiding of an entry of the matrix of a loop. -/
theorem braidHom_entriesOf (l : SurfaceLoop g) (W : FreeLusztigRep G ℂ q)
    (ξ : Module.Dual ℂ (Module.End ℂ W.obj.V)) :
    braidHom V D hq hD b g (entriesOf (loopMatrix D g l W) ξ) =
      contractRight V.obj.V _ ξ (conjugatedLoop V (crossing (rFamily D) b) W l) := by
  let _ : DecidableEq (SurfaceLoop g × FreeLusztigRep G ℂ q) := fun a b =>
    Classical.propDecidable (a = b)
  have h := braidLift_ι (D := D) V (crossing (rFamily D) b) (l, W) ξ
  rw [← braidHom_mk V D hq hD] at h
  refine Eq.trans (congrArg (braidHom V D hq hD b g) ?_) h
  rw [loopMatrix, entriesOf_map, ModuliGenerators.matrix, universalMatrix, entriesOf_ofEntries,
    LinearMap.comp_apply, DFinsupp.lsingle_apply]
  congr! 3

/-- Operators of `End V ⊗ u_q` that are equal on all objects are equal on the moduli algebra. -/
theorem smallLeg_moduliAlgebra_eq {Ω Ω' : Module.End ℂ V.obj.V ⊗[ℂ] G.smallSubalgebra q}
    (h : ∀ Z : FreeLusztigRep G ℂ q, smallLeg V Z.obj.ρ Ω = smallLeg V Z.obj.ρ Ω') :
    smallLeg V (moduliAlgebra.action D g).act Ω = smallLeg V (moduliAlgebra.action D g).act Ω' := by
  refine TensorProduct.ext' fun v a => ?_
  have ha : a ∈ ⨆ x, FurtherTheory.CharacterVariety.weightSpan (moduliAlgebra.action D g) x :=
    (FurtherTheory.CharacterVariety.iSup_weightSpan_moduliAlgebra D g).ge Submodule.mem_top
  suffices e : ⨆ x, FurtherTheory.CharacterVariety.weightSpan (moduliAlgebra.action D g) x ≤
      LinearMap.eqLocus (smallLeg V (moduliAlgebra.action D g).act Ω ∘ₗ TensorProduct.mk ℂ _ _ v)
        (smallLeg V (moduliAlgebra.action D g).act Ω' ∘ₗ TensorProduct.mk ℂ _ _ v) from e ha
  refine iSup_le fun x => Submodule.span_le.2 ?_
  rintro _ ⟨-, Z, f, hf, z, -, rfl⟩
  have e := fun Ω => lTensor_smallLeg V (f := f) (fun a _ n => hf a n) Ω (v ⊗ₜ[ℂ] z)
  simp only [LinearMap.lTensor_tmul] at e
  change smallLeg V _ Ω (v ⊗ₜ[ℂ] f z) = smallLeg V _ Ω' (v ⊗ₜ[ℂ] f z)
  rw [← e, ← e, h]

/-- The elements of an R-matrix and of its inverse act on the moduli algebra as inverses. -/
theorem smallLeg_legElement_legInverse (x : V.obj.V ⊗[ℂ] moduliAlgebra D g) :
    smallLeg V (moduliAlgebra.action D g).act (legElement V D hq hD b)
        (smallLeg V (moduliAlgebra.action D g).act (legInverse V D hq hD b) x) = x ∧
      smallLeg V (moduliAlgebra.action D g).act (legInverse V D hq hD b)
        (smallLeg V (moduliAlgebra.action D g).act (legElement V D hq hD b) x) = x := by
  have h1 := smallLeg_moduliAlgebra_eq V D (g := g)
    (Ω := legElement V D hq hD b * legInverse V D hq hD b) (Ω' := 1) fun Z => by
      rw [smallLeg_mul, smallLeg_one, ← crossing_eq_smallLeg V D hq hD b,
        ← crossing_inv_eq_smallLeg V D hq hD b]
      exact Units.mul_inv _
  have h2 := smallLeg_moduliAlgebra_eq V D (g := g)
    (Ω := legInverse V D hq hD b * legElement V D hq hD b) (Ω' := 1) fun Z => by
      rw [smallLeg_mul, smallLeg_one, ← crossing_eq_smallLeg V D hq hD b,
        ← crossing_inv_eq_smallLeg V D hq hD b]
      exact Units.inv_mul _
  rw [smallLeg_mul, smallLeg_one] at h1 h2
  exact ⟨LinearMap.congr_fun h1 x, LinearMap.congr_fun h2 x⟩

end FurtherTheorems.PuncturedSurface

end
