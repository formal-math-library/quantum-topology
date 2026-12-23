/-
The trace form of a unitary representation on the complexified Lie algebra.
-/
import Canon.Lemmas.FurtherProofs.ThetaMetric.AlgebraicTraceForm
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Conjugation
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The trace form of a unitary representation

The conjugate of a regular function on a compact group is regular, so the Lie algebra of the
complexification has a conjugation.  In a unitary representation it is minus the conjugate
transpose, so the trace form of a faithful unitary representation is nondegenerate.

## Main results

* `HopfAlgebra.IsComplexification.exists_pointDerivation_star`: the conjugation.
* `HopfAlgebra.IsComplexification.nondegenerate_traceForm`
-/

open scoped ComplexOrder

namespace HopfAlgebra.IsComplexification

variable {A K : Type*} [CommRing A] [HopfAlgebra ℂ A] [Group K] [TopologicalSpace K]
  {ι : K →* WithConv (A →ₐ[ℂ] ℂ)}

/-- **The conjugate of a point derivation.** -/
theorem exists_pointDerivation_star (hι : IsComplexification ι) (ξ : PointDerivation ℂ A) :
    ∃ η : PointDerivation ℂ A, ∀ a b, (∀ k, (ι k).ofConv b = star ((ι k).ofConv a)) →
      PointDerivation.toForm ℂ A η a = star (PointDerivation.toForm ℂ A ξ b) := by
  have hex (a : A) : ∃ b, ∀ k, (ι k).ofConv b = star ((ι k).ofConv a) := by
    have h1 : IsRepresentativeFunction fun k ↦ (ι k).ofConv a := hι.range_eq.subset ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := hι.range_eq.superset h1.star
    exact ⟨b, congrFun hb⟩
  choose S hS using hex
  have huniq {a b : A} (h : ∀ k, (ι k).ofConv b = star ((ι k).ofConv a)) : S a = b :=
    hι.injective (funext fun k ↦ (hS a k).trans (h k).symm)
  have hadd (a b) : S (a + b) = S a + S b := huniq fun k ↦ by simp [hS]
  have hsmul (r : ℂ) (a) : S (r • a) = star r • S a := huniq fun k ↦ by simp [hS]
  have hmul (a b) : S (a * b) = S a * S b := huniq fun k ↦ by simp [hS]
  have hcounit (a) : Coalgebra.counit (R := ℂ) (S a) = star (Coalgebra.counit (R := ℂ) a) := by
    have h1 := hS a 1
    rwa [map_one] at h1
  let f : A →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ star (PointDerivation.toForm ℂ A ξ (S a))
      map_add' := fun a b ↦ by simp [hadd]
      map_smul' := fun r a ↦ by simp [hsmul] }
  refine ⟨.mk f fun a b ↦ ?_, fun a b h ↦ ?_⟩
  · simp [f, hmul, PointDerivation.toForm_mul, hcounit]
  · rw [PointDerivation.toForm_mk, ← huniq h]
    rfl

/-- **The trace form of a unitary representation is nondegenerate.** -/
theorem nondegenerate_traceForm {A : Type} [CommRing A] [HopfAlgebra ℂ A]
    {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} (hι : IsComplexification ι) {n : ℕ} {c : Fin n → Fin n → A}
    (hc : FDComod.IsComatrix (k := ℂ) c)
    (htop : Algebra.adjoin ℂ (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    (hu : ∀ k, Matrix.of (fun i j ↦ (ι k).ofConv (c i j)) ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (FDComod.ofMatrix c hc).traceForm.Nondegenerate := by
  have hanti (ξ : PointDerivation ℂ A) (i j) : PointDerivation.toForm ℂ A ξ (antipode ℂ (c i j)) =
      -PointDerivation.toForm ℂ A ξ (c i j) := by
    have h := congrArg (PointDerivation.toForm ℂ A ξ) (hc.sum_mul_antipode i j)
    rw [apply_ite (PointDerivation.toForm ℂ A ξ), PointDerivation.toForm_one, map_zero, ite_self,
      map_sum] at h
    simp only [PointDerivation.toForm_mul, hc.2, HopfAlgebra.counit_antipode, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact eq_neg_of_add_eq_zero_left h
  have hstar (k i j) : (ι k).ofConv (antipode ℂ (c j i)) = star ((ι k).ofConv (c i j)) := by
    have h1 : Matrix.of (fun i j ↦ (ι k).ofConv (c i j)) *
        Matrix.of (fun i j ↦ (ι k).ofConv (antipode ℂ (c i j))) = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [apply_ite (ι k).ofConv] using congrArg (ι k).ofConv (hc.sum_mul_antipode i j)
    have h2 := left_inv_eq_right_inv (Matrix.mem_unitaryGroup_iff'.1 (hu k)) h1
    exact (congrFun (congrFun h2 j) i).symm
  have hleft : ∀ ξ, (∀ η, (FDComod.ofMatrix c hc).traceForm ξ η = 0) → ξ = 0 := fun ξ hξ ↦ by
    obtain ⟨η, hη⟩ := hι.exists_pointDerivation_star ξ
    have h1 := hξ η
    rw [BundleQuotient.traceForm_ofMatrix] at h1
    have h2 : (Matrix.of fun i j ↦ PointDerivation.toForm ℂ A η (c i j)) =
        -(Matrix.of fun i j ↦ PointDerivation.toForm ℂ A ξ (c i j)).conjTranspose := by
      ext i j
      simp [hη _ _ fun k ↦ hstar k i j, hanti]
    rw [h2, mul_neg, Matrix.trace_neg, neg_eq_zero, Matrix.trace_mul_conjTranspose_self_eq_zero_iff]
      at h1
    refine PointDerivation.ext fun a ↦ ?_
    have ha : a ∈ Algebra.adjoin ℂ (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) := htop ▸ trivial
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨p, rfl⟩ := ha
      exact (congrFun₂ h1 p.1 p.2).trans (by simp)
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, PointDerivation.toForm_one,
        PointDerivation.toForm_one]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | mul a b _ _ ha hb => rw [PointDerivation.toForm_mul, PointDerivation.toForm_mul, ha, hb]
  refine ⟨hleft, fun η hη ↦ hleft η fun ξ ↦ (?_ : _ = _).trans (hη ξ)⟩
  rw [BundleQuotient.traceForm_ofMatrix, BundleQuotient.traceForm_ofMatrix, Matrix.trace_mul_comm]

end HopfAlgebra.IsComplexification
