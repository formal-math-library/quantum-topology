/-
Automorphisms of the cotangent bundle of a group.
-/
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.CotangentScaling
import Canon.Lemmas.Hopf.PointTranslation
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-!
# Automorphisms of the cotangent bundle of a group

## Main results

* `FurtherTheorems.MooreTachikawa.Correspondence.IsTrivialization.exists_source_act`: a map of the
  functions on `T*G` to themselves that respects the right action, its moment map and the scaling is
  a left translation.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup WithConv
open LaurentPolynomial (T)

namespace FurtherTheorems.MooreTachikawa

/-- A polynomial function on a vector space that all nonzero scalars fix is constant. -/
theorem eq_algebraMap_of_lift_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {p : SymmetricAlgebra ℂ V}
    (h : ∀ c : ℂ, c ≠ 0 → SymmetricAlgebra.lift (c • SymmetricAlgebra.ι ℂ V) p = p) :
    p = algebraMap ℂ _ (SymmetricAlgebra.algebraMapInv p) := by
  let F : SymmetricAlgebra ℂ V →ₐ[ℂ] Polynomial (SymmetricAlgebra ℂ V) := SymmetricAlgebra.lift
    (LinearMap.mulLeft ℂ Polynomial.X ∘ₗ Polynomial.CAlgHom.toLinearMap ∘ₗ SymmetricAlgebra.ι ℂ V)
  have hF : ∀ (c : ℂ) q, (F q).eval (algebraMap ℂ _ c) =
      SymmetricAlgebra.lift (c • SymmetricAlgebra.ι ℂ V) q := fun c ↦ DFunLike.congr_fun
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun v ↦ by simp [F, mul_comm _ (algebraMap ℂ _ c),
      ← Algebra.smul_def]) :
      ((Polynomial.aeval (algebraMap ℂ (SymmetricAlgebra ℂ V) c)).restrictScalars ℂ).comp F = _)
  have h0 : F p = Polynomial.C p := Polynomial.eq_of_infinite_eval_eq _ _
    (((Set.finite_singleton (0 : ℂ)).infinite_compl.image
      (algebraMap ℂ (SymmetricAlgebra ℂ V)).injective.injOn).mono (by
        rintro _ ⟨c, hc, rfl⟩
        simp [hF, h c hc]))
  have h1 := hF 0 p
  rw [h0, Polynomial.eval_C, zero_smul] at h1
  exact h1.trans (DFunLike.congr_fun (SymmetricAlgebra.algHom_ext (LinearMap.ext fun v ↦ by
      simp [SymmetricAlgebra.algebraMapInv_ι]) :
    SymmetricAlgebra.lift 0 = (Algebra.ofId ℂ _).comp SymmetricAlgebra.algebraMapInv) p)

/-- Every nonzero number is the square of a point of `ℂ^×`. -/
theorem exists_point_T_two {c : ℂ} (hc : c ≠ 0) :
    ∃ t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ, t (T 2) = c := by
  obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c zero_lt_two
  let u : ℂˣ := Units.mk0 d fun h ↦ hc (by rw [h, zero_pow two_ne_zero])
  exact ⟨{ LaurentPolynomial.eval₂ (RingHom.id ℂ) u with
    commutes' := LaurentPolynomial.eval₂_C _ _ }, LaurentPolynomial.eval₂_T _ _ 2⟩

namespace Correspondence

variable {G : ComplexAlgebraicGroup} {C : Correspondence G G}
  {e : G.CotangentFunctions ≃ₐ[ℂ] C.carrier}

/-- A map of the functions on `T*G` to themselves that respects the right action, its moment map and
the scaling is a left translation. -/
theorem IsTrivialization.exists_source_act (he : C.IsTrivialization e)
    {φ : C.carrier →ₐ[ℂ] C.carrier} (hact : ∀ g x, φ (C.target.act g x) = C.target.act g (φ x))
    (hmom : ∀ η, φ (C.target.comoment η) = C.target.comoment η)
    (hscale : ∀ t x, φ (C.scaling.act t x) = C.scaling.act t (φ x)) :
    ∃ g, φ = C.source.act g := by
  have := G.finiteType
  have := smooth_of_finiteType_of_charZero ℂ G.functions
  -- evaluation at a point of the zero section
  let v (g : G.Point) : C.carrier →ₐ[ℂ] ℂ :=
    SymmetricAlgebra.algebraMapInv.comp ((restrictFibre g).comp e.symm.toAlgHom)
  have hvb : ∀ g f, v g (e (baseFunction f)) = g f := fun g f ↦ by
    simp [v, restrictFibre]
  have hvf : ∀ g η, v g (e (fibreFunction η)) = 0 := fun g f ↦ by
    simp [v, restrictFibre, SymmetricAlgebra.algebraMapInv_ι]
  have hv : ∀ g x, v unitPoint (C.target.act g x) = v g x := fun g x ↦
    DFunLike.congr_fun (algHom_ext e (F := (v unitPoint).comp (C.target.act g)) (F' := v g)
      (fun f ↦ by
        rw [AlgHom.comp_apply, he.target_base, hvb, hvb, apply_rightShift]
        exact congrArg (fun p : WithConv G.Point ↦ p.ofConv f) (one_mul (toConv g))) fun η ↦ by
        rw [AlgHom.comp_apply, he.target_fibre, hvf, hvf]) x
  let k : G.Point := (v unitPoint).comp (φ.comp (e.toAlgHom.comp Algebra.TensorProduct.includeLeft))
  have hbase : ∀ f, φ (e (baseFunction f)) = e (baseFunction (leftShift k f)) := fun f ↦ by
    refine e.symm.injective (restrictFibre_ext fun g ↦ ?_)
    have hs : ∀ t x, restrictFibre g (e.symm (C.scaling.act t x)) = SymmetricAlgebra.lift
        (t (T 2) • SymmetricAlgebra.ι ℂ G.LieAlg) (restrictFibre g (e.symm x)) := fun t ↦
      DFunLike.congr_fun (algHom_ext e
        (F := (restrictFibre g).comp (e.symm.toAlgHom.comp (C.scaling.act t)))
        (F' := (SymmetricAlgebra.lift (t (T 2) • SymmetricAlgebra.ι ℂ G.LieAlg)).comp
          ((restrictFibre g).comp e.symm.toAlgHom))
        (fun f ↦ by simp [he.scaling_base, restrictFibre])
        fun η ↦ by simp [he.scaling_fibre, restrictFibre])
    rw [eq_algebraMap_of_lift_smul (p := restrictFibre g (e.symm (φ (e (baseFunction f)))))
      fun c hc ↦ (exists_point_T_two hc).elim fun t ht ↦ by
        rw [← ht, ← hs, ← hscale, he.scaling_base]]
    have hk : v g (φ (e (baseFunction f))) = g (leftShift k f) := by
      rw [← hv, ← hact, he.target_base, apply_leftShift, ← apply_rightShift]
      rfl
    rw [e.symm_apply_apply, Algebra.algebraMap_eq_smul_one]
    exact (congrArg (· • _) hk).trans (by simp [restrictFibre])
  refine ⟨pointInv k, algHom_ext e (fun f ↦ ?_) fun η ↦ ?_⟩
  · rw [hbase, he.source_base]
    exact congrArg (fun p : WithConv G.Point ↦ e (baseFunction (leftShift p.ofConv f)))
      (inv_inv (toConv k)).symm
  · have h := hmom η
    rw [he.target_comoment, map_neg, neg_inj] at h
    rw [h, he.source_fibre]

end Correspondence

end FurtherTheorems.MooreTachikawa
