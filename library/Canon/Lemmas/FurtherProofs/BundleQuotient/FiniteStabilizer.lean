/-
Finite stabilisers have no tangent vectors.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.BlockDerivations
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameAction
import Canon.Lemmas.FurtherProofs.BundleQuotient.OrbitDimension
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Separation.Connected

/-!
# Finite stabilisers

The tangent vectors of the group of invertible matrices in blocks are the tangent vectors of its
one-parameter groups.  If such a vector is tangent to the stabiliser of a linear form, its
one-parameter group lies in the stabiliser, so it is trivial if the stabiliser is finite.

## Main results

* `BundleQuotient.IsBlockLinear.exists_exp`: one-parameter groups.
* `BundleQuotient.IsBlockLinear.lieStabilizer_eq_bot`: a finite stabiliser has no tangent vectors.
-/

noncomputable section

open Coalgebra RightComodule TensorProduct WithConv NormedSpace
open HopfAlgebra (PointDerivation)
open scoped Matrix.Norms.Operator

namespace BundleQuotient

variable {L : Type} [CommRing L] [HopfAlgebra ℂ L] {a : ℕ} {block : Fin a → ℕ}
  {γ : Fin a → Fin a → L}

/-- A point of the group of invertible matrices in blocks is determined by its matrix. -/
theorem IsBlockLinear.algHom_ext (hγ : IsBlockLinear ℂ block γ) {S : Type} [CommRing S]
    [Algebra ℂ S] {φ φ' : L →ₐ[ℂ] S} (h : ∀ i j, φ (γ i j) = φ' (γ i j)) : φ = φ' :=
  (hγ.existsUnique S (Matrix.of fun i j => φ (γ i j)) (hγ.isUnit φ) fun i j hij => by
    simp [hγ.eq_zero_of_block_ne i j hij]).unique (fun _ _ => rfl) fun i j => (h i j).symm

/-- One-parameter groups of invertible matrices in blocks. -/
theorem IsBlockLinear.exists_exp (hγ : IsBlockLinear ℂ block γ) {X : Matrix (Fin a) (Fin a) ℂ}
    (hX : ∀ i j, block i ≠ block j → X i j = 0) : ∃ s : ℂ → L →ₐ[ℂ] ℂ,
      (∀ t i j, s t (γ i j) = exp (t • X) i j) ∧ ∀ l, Differentiable ℂ fun t => s t l := by
  let S : Subalgebra ℂ (ℂ → ℂ) :=
    { carrier := {f | Differentiable ℂ f}
      mul_mem' := fun hf hg => hf.mul hg
      add_mem' := fun hf hg => hf.add hg
      algebraMap_mem' := fun r => differentiable_const r }
  have hd : ∀ (Y : Matrix (Fin a) (Fin a) ℂ) i j, Differentiable ℂ fun t : ℂ => exp (t • Y) i j :=
    fun Y i j t => ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.differentiableAt).comp t
      (hasDerivAt_exp_smul_const Y t).differentiableAt
  let e : ℂ → S →ₐ[ℂ] ℂ := fun t => (Pi.evalAlgHom ℂ (fun _ => ℂ) t).comp S.val
  let M : Matrix (Fin a) (Fin a) ℂ → Matrix (Fin a) (Fin a) S := fun Y =>
    Matrix.of fun i j => ⟨fun t => exp (t • Y) i j, hd Y i j⟩
  have hM : M X * M (-X) = 1 := by
    refine Matrix.ext fun i j => Subtype.ext (funext fun t => ?_)
    have h1 : ((M X * M (-X)).map (e t)) = 1 := by
      rw [Matrix.map_mul]
      refine (Matrix.exp_add_of_commute (t • X) (t • -X) ?_).symm.trans ?_
      · rw [smul_neg]
        exact (Commute.refl _).neg_right
      · rw [smul_neg, add_neg_cancel, exp_zero]
    refine (congrFun (congrFun h1 i) j).trans ?_
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hb : ∀ i j, block i ≠ block j → M X i j = 0 := fun i j hij => by
    refine Subtype.ext (funext fun t => ?_)
    have h1 : Commute (Matrix.diagonal fun i => (block i : ℂ)) (t • X) := Matrix.ext fun i j => by
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h : block i = block j
      · rw [h, mul_comm]
      · simp [hX i j h]
    have h2 := congrFun (congrFun h1.exp_right i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm, ← sub_eq_zero, ← mul_sub] at h2
    exact (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 (Nat.cast_injective.ne hij))
  obtain ⟨ψ, hψ, -⟩ := hγ.existsUnique S (M X) ⟨⟨_, _, hM, mul_eq_one_comm.1 hM⟩, rfl⟩ hb
  exact ⟨fun t => ((Pi.evalAlgHom ℂ (fun _ => ℂ) t).comp S.val).comp ψ,
    fun t i j => congrFun (congrArg Subtype.val (hψ i j)) t, fun l => (ψ l).2⟩

/-- **A finite stabiliser has no tangent vectors.** -/
theorem IsBlockLinear.lieStabilizer_eq_bot (hγ : IsBlockLinear ℂ block γ) {B : Type*}
    [AddCommGroup B] [Module ℂ B] {P : RightComodule ℂ L B} {x : B →ₗ[ℂ] ℂ}
    (hfin : {s : L →ₐ[ℂ] ℂ | ∀ b, s (P.orbitForm x b) = x b}.Finite) : P.lieStabilizer x = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun ξ hξ => ?_
  have hξ' : ∀ b, PointDerivation.toForm ℂ L ξ (P.orbitForm x b) = 0 := LinearMap.ext_iff.1 hξ
  let X : Matrix (Fin a) (Fin a) ℂ := Matrix.of fun i j => PointDerivation.toForm ℂ L ξ (γ i j)
  obtain ⟨s, hs, hd⟩ := hγ.exists_exp (X := X) fun i j hij => by
    simp [X, hγ.eq_zero_of_block_ne i j hij]
  have h0 : s 0 = Bialgebra.counitAlgHom ℂ L := hγ.algHom_ext fun i j => by
    simp [hs, hγ.isComatrix.2, Matrix.one_apply]
  have hadd : ∀ t u, toConv (s (t + u)) = toConv (s t) * toConv (s u) := fun t u =>
    WithConv.ext (hγ.algHom_ext fun i j => by
      rw [AlgHom.convMul_apply, hγ.isComatrix.1]
      simp only [map_sum, Algebra.TensorProduct.lift_tmul, hs]
      rw [add_smul, Matrix.exp_add_of_commute _ _ ((Commute.refl X).smul_left t |>.smul_right u),
        Matrix.mul_apply])
  have hX : ∀ i j, HasDerivAt (fun t => s t (γ i j)) (X i j) 0 := fun i j => by
    have h := ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt
      (0 : ℂ) (hasDerivAt_exp_smul_const X 0)
    rw [zero_smul, exp_zero, one_mul] at h
    simp only [hs]
    exact h
  let η : PointDerivation ℂ L := PointDerivation.mk
    { toFun := fun l => deriv (fun t => s t l) 0
      map_add' := fun l l' => by
        simp only [map_add]
        exact deriv_fun_add (hd l 0) (hd l' 0)
      map_smul' := fun r l => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        exact deriv_const_mul r (hd l 0) } fun l l' => by
      have h1 : ∀ l, s 0 l = counit (R := ℂ) l := fun l => by rw [h0]; rfl
      refine Eq.trans ?_ (add_comm _ _)
      rw [← h1, ← h1]
      change deriv (fun t => s t (l * l')) 0 = _
      simp only [map_mul]
      exact deriv_fun_mul (hd l 0) (hd l' 0)
  have hη : η = ξ := hγ.pointDerivation_ext fun i j => (hX i j).deriv
  have hη' : ∀ l, HasDerivAt (fun t => s t l) (PointDerivation.toForm ℂ L ξ l) 0 := fun l =>
    hη ▸ (hd l 0).hasDerivAt
  have hconst : ∀ t b, s t (P.orbitForm x b) = x b := fun t b => by
    have h1 : ∀ (t : ℂ) (z : B ⊗[ℂ] L), HasDerivAt (fun u => Algebra.TensorProduct.lift (s (u - t))
        (s t) (fun _ _ => .all _ _) ((P.orbitForm x).rTensor L z)) 0 t := fun t z => by
      induction z using TensorProduct.induction_on with
      | zero => simpa using hasDerivAt_const t (0 : ℂ)
      | add z w hz hw => simpa only [map_add, add_zero] using hz.fun_add hw
      | tmul b l =>
        have h2 := hη' (P.orbitForm x b)
        rw [hξ', ← sub_self t] at h2
        simpa using (h2.comp_sub_const t t).mul_const (s t l)
    have h2 : ∀ t, HasDerivAt (fun u => s u (P.orbitForm x b)) 0 t := fun t => by
      convert h1 t (P.coact b) using 2 with u
      rw [P.rTensor_orbitForm_coact]
      conv_lhs => rw [← sub_add_cancel u t]
      refine (DFunLike.congr_fun (congrArg WithConv.ofConv (hadd (u - t) t)) _).trans ?_
      rw [AlgHom.convMul_apply]
    rw [is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt) (fun t => (h2 t).deriv) t 0,
      h0]
    exact P.counit_orbitForm x b
  have hX0 : ∀ i j, X i j = 0 := fun i j => by
    have h1 : (Set.range fun t => s t (γ i j)).Finite := by
      refine (hfin.image fun φ => φ (γ i j)).subset ?_
      rintro _ ⟨t, rfl⟩
      exact ⟨s t, hconst t, rfl⟩
    have h2 : (Set.range fun t => s t (γ i j)).Subsingleton := by
      by_contra h
      exact IsPreconnected.infinite_of_nontrivial (isPreconnected_range (hd (γ i j)).continuous)
        (Set.not_subsingleton_iff.1 h) h1
    have h3 : (fun t => s t (γ i j)) = fun _ => s 0 (γ i j) :=
      funext fun t => h2 ⟨t, rfl⟩ ⟨0, rfl⟩
    have h4 := hX i j
    rw [h3] at h4
    exact h4.unique (hasDerivAt_const _ _)
  exact hγ.pointDerivation_ext fun i j => by
    rw [map_zero]
    exact hX0 i j

end BundleQuotient
