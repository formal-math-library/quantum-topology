/-
The 3-sphere as the quotient of a branched double cover.
-/
import Canon.Lemmas.Manifold.NullZeros
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Tangent
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Space

/-!
# The 3-sphere as an orbifold

The exchange of the sheets of a branched double cover is a smooth involution, and the 3-sphere is
its quotient.  So the sphere is an orbifold with the group of order two at the zeros of a function.

## Main definitions

* `FurtherProofs.Orbifold.ConeSphere ζ`: the sphere.
* `FurtherProofs.Orbifold.DoubleCover.proj`: the projection.

## Main result

* `FurtherProofs.Orbifold.DoubleCover.isFiniteQuotient`: the sphere is the quotient.
-/

open scoped Manifold ContDiff Quaternion
open Set Metric SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

/-- The 3-sphere of unit quaternions, as an orbifold which is singular at the zeros of `ζ`. -/
def ConeSphere (_ζ : SimpleFunction) : Type := sphere (0 : ℍ[ℝ]) 1

variable (ζ : SimpleFunction)

instance : TopologicalSpace (ConeSphere ζ) :=
  inferInstanceAs (TopologicalSpace (sphere (0 : ℍ[ℝ]) 1))

instance : T2Space (ConeSphere ζ) := inferInstanceAs (T2Space (sphere (0 : ℍ[ℝ]) 1))

instance : CompactSpace (ConeSphere ζ) := inferInstanceAs (CompactSpace (sphere (0 : ℍ[ℝ]) 1))

namespace DoubleCover

variable {ζ}

/-- The projection of the double cover to the sphere. -/
def proj (y : DoubleCover ζ) : ConeSphere ζ := ⟨y.point, mem_sphere_zero_iff_norm.2 y.norm_point⟩

theorem proj_eq_iff {y z : DoubleCover ζ} : proj y = proj z ↔ ∃ u : ℤˣ, u • y = z := by
  refine ⟨fun h => ?_, fun ⟨u, hu⟩ => hu ▸ rfl⟩
  have hp : y.point = z.point := congrArg Subtype.val h
  have h1 : y.root ^ 2 = z.root ^ 2 := by rw [root_sq, root_sq, hp]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
  · exact ⟨1, Subtype.ext (Prod.ext hp ((one_smul ℤ _).trans h2))⟩
  · exact ⟨-1, Subtype.ext (Prod.ext hp (by
      show (((-1 : ℤˣ) : ℤ) • y.root) = z.root
      rw [h2]
      simp))⟩

theorem surjective_proj : Function.Surjective (proj (ζ := ζ)) := fun x =>
  ⟨⟨(x.1, _), mem_sphere_zero_iff_norm.1 x.2, Complex.cpow_nat_inv_pow (ζ.toFun x.1) two_ne_zero⟩,
    rfl⟩

theorem continuous_smul (u : ℤˣ) : Continuous (u • · : DoubleCover ζ → DoubleCover ζ) :=
  (contMDiff_point.continuous.prodMk (contMDiff_root.continuous.const_smul (u : ℤ))).subtype_mk _

theorem contMDiff_smul (u : ℤˣ) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (u • · : DoubleCover ζ → DoubleCover ζ) := fun y =>
  ζ.isSubmersiveLevelSet.contMDiffAt_of_val SimpleFunction.finrank_equation
    (continuous_smul u).continuousAt (contMDiff_point.contMDiffAt.prodMk_space
      (((u : ℤ) • ContinuousLinearMap.id ℝ ℂ).contMDiff.contMDiffAt.comp y
        contMDiff_root.contMDiffAt))

theorem continuous_proj : Continuous (proj (ζ := ζ)) := contMDiff_point.continuous.subtype_mk _

theorem isOpenMap_proj : IsOpenMap (proj (ζ := ζ)) := fun U hU => by
  have h1 : Topology.IsQuotientMap (proj (ζ := ζ)) :=
    continuous_proj.isClosedMap.isQuotientMap continuous_proj surjective_proj
  rw [← h1.isOpen_preimage]
  have h2 : proj ⁻¹' (proj '' U) = ⋃ u : ℤˣ, (u • · : DoubleCover ζ → DoubleCover ζ) ⁻¹' U := by
    ext y
    simp only [mem_preimage, mem_image, mem_iUnion]
    refine ⟨fun ⟨z, hz, h⟩ => ?_,
      fun ⟨u, hu⟩ => ⟨u • y, hu, proj_eq_iff.2 ⟨u⁻¹, inv_smul_smul u y⟩⟩⟩
    obtain ⟨u, hu⟩ := proj_eq_iff.1 h.symm
    exact ⟨u, by rwa [hu]⟩
  rw [h2]
  exact isOpen_iUnion fun u => hU.preimage (continuous_smul u)

/-- The sheets meet at the zeros of the root. -/
theorem neg_one_smul_eq_iff {y : DoubleCover ζ} : (-1 : ℤˣ) • y = y ↔ y.root = 0 := by
  have h1 : ((-1 : ℤˣ) • y).root = -y.root := by simp [root_smul]
  refine ⟨fun h => ?_, fun h => Subtype.ext (Prod.ext rfl ?_)⟩
  · rw [h] at h1
    exact self_eq_neg.1 h1
  · exact h1.trans (by rw [h, neg_zero]; exact h.symm)

/-- At its zeros the root is not critical. -/
private theorem mvfderiv_root_ne_zero {y : DoubleCover ζ} (h : y.root = 0) :
    mvfderiv (𝓡 3) root y ≠ 0 := fun h0 => by
  have h1 : IsTangent y 0 1 := by simp [IsTangent, h]
  have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) root y =
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] ℂ).comp (ambient y) :=
    (((ContinuousLinearMap.snd ℝ ℍ[ℝ] ℂ).hasMFDerivAt (x := y.pair)).comp y
      (contMDiff_pair.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have h3 : mvfderiv (𝓡 3) root y (tangent y 0 1) = 1 :=
    (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℂ => L (tangent y 0 1)) h2).trans
      (congrArg Prod.snd (ambient_tangent h1))
  rw [h0] at h3
  exact zero_ne_one h3

theorem isFiniteQuotient : IsFiniteQuotient (𝓡 3) ℤˣ (proj (ζ := ζ)) where
  contMDiff_smul := contMDiff_smul
  continuous := continuous_proj
  isOpenMap := isOpenMap_proj
  surjective := surjective_proj
  eq_iff := proj_eq_iff
  null_fixed {_ _ g} c hg := by
    obtain rfl : g = -1 := (Int.units_eq_one_or g).resolve_left hg
    simp only [neg_one_smul_eq_iff]
    exact Manifold.addHaar_zeros _ (contMDiff_root.of_le (by simp))
      (fun _ => mvfderiv_root_ne_zero) c

end DoubleCover

instance : OrbifoldSpace (𝓡 3) (ConeSphere ζ) := DoubleCover.isFiniteQuotient.orbifoldSpace

end FurtherProofs.Orbifold
