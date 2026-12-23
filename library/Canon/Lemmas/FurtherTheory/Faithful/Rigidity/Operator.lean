/-
First order operators on the powers of the prequantum line bundle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Quantum
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Quantum

/-!
# First order operators on the powers of the prequantum line bundle

A linear operator that keeps sections holomorphic on open sets and has symbol zero in degree two is
a first order operator on the holomorphic line bundle.

## Main results

* `FurtherTheory.Faithful.exists_curvatureForm_eq`: the curvature form is not degenerate;
* `FurtherTheory.Faithful.isFirstOrder_moduliLine`: the operators.
-/

open Filter FlatConnection Function QuantumRep.SUn Set
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)
  {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- Every linear form on a tangent space is the curvature form with a tangent vector. -/
theorem exists_curvatureForm_eq (hh : IsTeichmullerPoint h) (m : irreducibleModuli g n d)
    (ℓ : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] ℝ) :
    ∃ X, ∀ Y, Q.curvatureForm m X Y = ℓ Y := by
  let := Q.charted
  let B : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
    ℝ := Q.symplecticForm m
  let A : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ]
      Module.Dual ℝ (EuclideanSpace ℝ (Fin (moduliDim g n))) :=
    (2 * Real.pi) • ContinuousLinearMap.coeLM ℝ ∘ₗ B.toLinearMap
  have hA : ∀ X Y, A X Y = Q.curvatureForm m X Y := fun X Y => rfl
  have hinj : Injective A := (injective_iff_map_eq_zero A).2 fun X hX => by
    by_contra h0
    have h1 := hA X (Q.complexStructure h hh m X)
    rw [hX, LinearMap.zero_apply] at h1
    exact (mul_pos Real.two_pi_pos (form_complexStructure_pos Q h hh m h0)).ne h1
  obtain ⟨X, hX⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ)).symm).1 hinj ℓ
  exact ⟨X, fun Y => by rw [← hA, hX]⟩

variable {Q} {k : ℕ+} {D : (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- An operator with symbol zero in degree two kills the product with the square of a complex
function that vanishes at the point. -/
theorem apply_sq_mul_eq_zero (hh : IsTeichmullerPoint h) {s : IrrTotal Q → ℂ} {p : IrrTotal Q}
    (hD : ∀ f : irreducibleModuli g n d → ℝ, Q.IsSmoothFunction f →
      ∀ X : EuclideanSpace ℝ (Fin (moduliDim g n)), f (Q.projIrr p) = 0 →
        (∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y) →
          D (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p = 0)
    {f : irreducibleModuli g n d → ℂ}
    (hf : letI := Q.charted; ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ f)
    (h0 : f (Q.projIrr p) = 0) : D (fun q => f (Q.projIrr q) ^ 2 * s q) p = 0 := by
  let := Q.charted
  have hsq : ∀ f : irreducibleModuli g n d → ℝ, Q.IsSmoothFunction f → f (Q.projIrr p) = 0 →
      D (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p = 0 := fun f hf hf0 => by
    obtain ⟨X, hX⟩ := exists_curvatureForm_eq Q hh (Q.projIrr p)
      (show EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ from
        mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) f (Q.projIrr p)).toLinearMap
    exact hD f hf X hf0 hX
  have hre : Q.IsSmoothFunction fun x => (f x).re := Complex.reCLM.contMDiff.comp hf
  have him : Q.IsSmoothFunction fun x => (f x).im := Complex.imCLM.contMDiff.comp hf
  have h1 : (fun q => f (Q.projIrr q) ^ 2 * s q) =
      (1 - Complex.I) • (fun q => ((f (Q.projIrr q)).re ^ 2 : ℝ) * s q) -
        (1 + Complex.I) • (fun q => ((f (Q.projIrr q)).im ^ 2 : ℝ) * s q) +
        Complex.I • fun q => (((f (Q.projIrr q)).re + (f (Q.projIrr q)).im) ^ 2 : ℝ) * s q := by
    funext q
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [← Complex.re_add_im (f (Q.projIrr q))]
    push_cast
    linear_combination ((f (Q.projIrr q)).im : ℂ) ^ 2 * s q * Complex.I_sq
  have h2 := hsq _ hre (by rw [h0, Complex.zero_re])
  have h3 := hsq _ him (by rw [h0, Complex.zero_im])
  have h4 := hsq (fun x => (f x).re + (f x).im) (ContMDiff.add hre him) (by
    rw [h0, Complex.zero_re, Complex.zero_im, add_zero])
  rw [h1, map_add, map_sub, map_smul, map_smul, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.smul_apply, Pi.smul_apply, h2, h3, h4, smul_zero, smul_zero, smul_zero, sub_zero, add_zero]

/-- A linear operator that keeps sections holomorphic on open sets and has symbol zero in degree two
is a first order operator on the holomorphic line bundle. -/
theorem isFirstOrder_moduliLine (hh : IsTeichmullerPoint h)
    (hol : ∀ U, IsOpen U → ∀ s ∈ holomorphicOn Q k h hh U, D s ∈ holomorphicOn Q k h hh U)
    (hD : ∀ s ∈ Q.smoothSections k, ∀ f : irreducibleModuli g n d → ℝ, Q.IsSmoothFunction f →
      ∀ (p : IrrTotal Q) (X : EuclideanSpace ℝ (Fin (moduliDim g n))), f (Q.projIrr p) = 0 →
        (∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y) →
          D (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p = 0) :
    letI := Q.charted
    (moduliLine Q h hh k).IsFirstOrder D := by
  let := Q.charted
  refine ⟨fun s _ s' _ => map_add D s s', fun a s _ => map_smul D a s,
    fun s hs => (hol ∅ isOpen_empty s ⟨hs, fun p hp => hp.elim⟩).1, fun s hs m hm => ?_,
    fun s hs m _ f hf f' hf' p hp => ?_⟩
  · obtain ⟨V, hV, hVo, hmV⟩ := eventually_nhds_iff.1 hm
    have hc : Continuous Q.projIrr := Q.contMDiff_proj.continuous
    have h1 := hol _ (hVo.preimage hc) s ⟨hs, fun p hp => hV _ hp p rfl⟩
    filter_upwards [hVo.mem_nhds hmV] with x hx p hp
    subst hp
    exact h1.2 p hx
  · obtain rfl : Q.projIrr p = m := hp
    have h1 := apply_sq_mul_eq_zero hh (fun u hu => hD s hs u hu p) (f := f + f')
      (hf.1.add hf'.1) (by rw [Pi.add_apply, hf.2.2, hf'.2.2, add_zero])
    have h2 := apply_sq_mul_eq_zero hh (fun u hu => hD s hs u hu p) (f := f - f')
      (hf.1.sub hf'.1) (by rw [Pi.sub_apply, hf.2.2, hf'.2.2, sub_zero])
    have h3 : (fun q => f (Q.projIrr q) * (f' (Q.projIrr q) * s q)) =
        (1 / 4 : ℂ) • ((fun q => (f + f') (Q.projIrr q) ^ 2 * s q) -
          fun q => (f - f') (Q.projIrr q) ^ 2 * s q) := by
      funext q
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    change D (fun q => f (Q.projIrr q) * (f' (Q.projIrr q) * s q)) p = 0
    rw [h3, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, h1, h2, sub_zero, smul_zero]

end FurtherTheory.Faithful

end
