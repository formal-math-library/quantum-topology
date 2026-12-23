/-
Homomorphisms of Lie groups and the cup pairing of velocities.
-/
import Canon.Goldman.CupPairing

/-!
# Homomorphisms of Lie groups and the cup pairing

Composition with a smooth homomorphism of Lie groups carries the velocities of curves of
representations along its differential at the identity.  If the differential carries one invariant
form to the other, it preserves the cup pairing of cochains.

## Main results

* `FurtherTheorems.GoldmanNaturality.velocity_hom`: velocities of the composites.
* `FurtherTheorems.GoldmanNaturality.cupPairing_hom`: the cup pairing.
-/

open Goldman
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GoldmanNaturality

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G']
  [Group G'] [LieGroup I' ∞ G'] {π : Type*} [Group π] {f : G →* G'}

/-- The differential at the identity of a smooth homomorphism of Lie groups. -/
abbrev lieDifferential (I : ModelWithCorners 𝕜 E H) (I' : ModelWithCorners 𝕜 E' H') (f : G →* G') :
    GroupLieAlgebra I G →L[𝕜] GroupLieAlgebra I' G' :=
  @id (E →L[𝕜] E') (mfderiv I I' f 1)

omit [LieGroup I' ∞ G'] in
/-- The velocity of a curve of representations composed with a homomorphism. -/
theorem velocity_hom (hf : ContMDiff I I' ∞ f) {c : 𝕜 → (π →* G)} {γ : π}
    (hc : ContMDiffAt 𝓘(𝕜, 𝕜) I ∞ (fun t => c t γ) 0) :
    velocity I' (fun t => f.comp (c t)) γ = lieDifferential I I' f (velocity I c γ) := by
  have hd : MDifferentiableAt 𝓘(𝕜, 𝕜) I (fun t => c t γ * (c 0 γ)⁻¹) 0 :=
    (hc.mul contMDiffAt_const).mdifferentiableAt (n := ∞) (by simp)
  have hcomp : (fun t => f.comp (c t) γ * (f.comp (c 0) γ)⁻¹) =
      f ∘ fun t => c t γ * (c 0 γ)⁻¹ := funext fun t => by simp
  have h := mfderiv_comp_apply (0 : 𝕜) ((hf _).mdifferentiableAt (by simp)) hd (1 : 𝕜)
  refine Eq.trans (congrArg (fun z => @id E' (mfderiv 𝓘(𝕜, 𝕜) I' z 0 (1 : 𝕜))) hcomp) (h.trans ?_)
  exact congrArg (fun y => @id E' (mfderiv I I' f y (velocity I c γ : E))) (mul_inv_cancel _)

/-- The differential of a homomorphism commutes with the adjoint actions. -/
theorem lieDifferential_adRepresentation (hf : ContMDiff I I' ∞ f) (k : G)
    (X : GroupLieAlgebra I G) :
    lieDifferential I I' f (LieGroup.adRepresentation I G k X) =
      LieGroup.adRepresentation I' G' (f k) (lieDifferential I I' f X) := by
  have hk : ∀ x : G, MDifferentiableAt I I (fun z : G => k * z * k⁻¹) x := fun x =>
    ((contMDiff_mul_right (I := I) (n := ∞) (a := k⁻¹)).comp
      (contMDiff_mul_left (I := I) (n := ∞) (a := k))).contMDiffAt.mdifferentiableAt (by simp)
  have hk' : ∀ x : G', MDifferentiableAt I' I' (fun z : G' => f k * z * (f k)⁻¹) x := fun x =>
    ((contMDiff_mul_right (I := I') (n := ∞) (a := (f k)⁻¹)).comp
      (contMDiff_mul_left (I := I') (n := ∞) (a := f k))).contMDiffAt.mdifferentiableAt (by simp)
  have hfd : ∀ x : G, MDifferentiableAt I I' f x := fun x => (hf x).mdifferentiableAt (by simp)
  have hcomp : (f ∘ fun z : G => k * z * k⁻¹) = (fun z : G' => f k * z * (f k)⁻¹) ∘ f :=
    funext fun z => by simp
  have h1 := mfderiv_comp_apply (1 : G) (hfd _) (hk 1) X
  have h2 := mfderiv_comp_apply (1 : G) (hk' _) (hfd 1) X
  rw [hcomp] at h1
  have h3 := h1.symm.trans h2
  refine Eq.trans ?_ (h3.trans ?_)
  · exact congrArg (fun y => @id E' (mfderiv I I' f y (LieGroup.adRepresentation I G k X : E)))
      (by simp)
  · exact congrArg (fun y => @id E' (mfderiv I' I' (fun z : G' => f k * z * (f k)⁻¹) y
      (lieDifferential I I' f X : E'))) (map_one f)

/-- A homomorphism that carries one invariant form to the other preserves the cup pairing. -/
theorem cupPairing_hom (hf : ContMDiff I I' ∞ f) {B : LinearMap.BilinForm 𝕜 (GroupLieAlgebra I G)}
    {B' : LinearMap.BilinForm 𝕜 (GroupLieAlgebra I' G')}
    (hB : ∀ X Y, B' (lieDifferential I I' f X) (lieDifferential I I' f Y) = B X Y)
    (φ : π →* G) (c : π × π →₀ ℤ) (u v : π → GroupLieAlgebra I G) :
    cupPairing I' B' (f.comp φ) c (fun γ => lieDifferential I I' f (u γ))
      (fun γ => lieDifferential I I' f (v γ)) = cupPairing I B φ c u v := by
  refine Finsupp.sum_congr fun ab _ => ?_
  rw [MonoidHom.comp_apply, ← lieDifferential_adRepresentation hf, hB]

end FurtherTheorems.GoldmanNaturality
