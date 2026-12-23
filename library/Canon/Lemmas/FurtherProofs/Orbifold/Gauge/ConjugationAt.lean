/-
Isomorphisms of bundles over orbifolds near points where constants are smooth.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ByFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Reidentify
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation

/-!
# Isomorphisms near points where constants are smooth

Near a regular point a bundle of quaternion algebras can be given such that the constant quaternions
are smooth sections.  If in a second bundle their conjugates by unit quaternions are smooth, then
these are an isomorphism of the two bundles near the point.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isConjugation_of_mem`
-/

open scoped Manifold Quaternion Topology
open Set Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (Official.conjugation)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n}

/-- **Isomorphisms near a regular point.** -/
theorem QuaternionBundle.exists_isConjugation_of_mem (F : QuaternionBundle T)
    (F' : QuaternionBundle T') {j : OpenPartialHomeomorph X X'} {x : X}
    (hx : x ∈ j.source) (hj : ∃ e, OrbifoldSpace.IsLift (I := I') (I' := I) j x e)
    (hF : ∀ᶠ y in 𝓝 x, ∀ q, F.IsSmoothAt (fun _ => q) y) {p : X' → ℍ[ℝ]} (hp : ∀ y, ‖p y‖ = 1)
    (hF' : ∀ᶠ y in 𝓝 (j x), ∀ q, F'.IsSmoothAt (fun z => p z * q * (p z)⁻¹) y) (V : Set X) :
    ∃ (A : Set X) (hA : IsOpen A), x ∈ A ∧ F.IsConjugation F' (j.restrOpen A hA) V (p ∘ j) := by
  have hs (y : X') : (p y)⁻¹ = star (p y) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp, mul_one,
      Quaternion.coe_one]
  obtain ⟨e, he⟩ := hj
  obtain ⟨A₁, h1, hA₁, hx₁⟩ := eventually_nhds_iff.1 hF
  obtain ⟨A₂, h2, hA₂, hx₂⟩ := eventually_nhds_iff.1 ((j.continuousAt hx).eventually hF')
  have hA : IsOpen (A₁ ∩ A₂ ∩ proj '' e.source) :=
    (hA₁.inter hA₂).inter (isOpenMap_proj _ e.open_source)
  refine ⟨_, hA, ⟨⟨hx₁, hx₂⟩, lift x, he.lift_mem_source, proj_lift x⟩, fun y => hp _,
    fun y => Official.conjugation (p (j y)) (hp _), fun y hy => ?_, fun y a b => ?_,
    fun y _ q => ?_⟩
  · obtain ⟨-, ⟨hy₁, hy₂⟩, z, hz, rfl⟩ := hy
    obtain ⟨e₁, he₁, -⟩ := he.exists_comp_move_eventuallyEq hz
    have h3 := he₁.restrOpen hA ⟨⟨hy₁, hy₂⟩, z, hz, rfl⟩
    refine ⟨_, fun w => Official.conjugation (p (proj (e₁ w))) (hp _), h3,
      InstantonKnot.MetricBundle.isCovered_of_frames (P := fun _ => .refl ℝ ℍ[ℝ])
        (K := fun _ => .refl ℝ ℍ[ℝ]) (Q := fun w => Official.conjugation (p (proj w)) (hp _))
        h3.contMDiffOn (fun q w hw => ?_) (fun q w hw => ?_) fun _ _ _ => contMDiffAt_const,
      fun hw _ => ?_⟩
    · exact MetricBundle.isSmoothAt_proj.1 (h1 _ hw.2.1.1 q)
    · refine MetricBundle.isSmoothAt_proj (f := fun z => p z * q * star (p z)) |>.1 ?_
      have h4 := h2 _ hw.2.1.2 q
      simp only [hs] at h4
      rwa [← he₁.proj_apply hw.1] at h4
    · exact LinearIsometryEquiv.ext fun q =>
        congrArg (fun z => p z * q * star (p z)) (h3.proj_apply hw)
  · show p (j y) * (a * b) * star (p (j y)) =
      p (j y) * a * star (p (j y)) * (p (j y) * b * star (p (j y)))
    have h0 : p (j y) ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
    simp [← hs, mul_assoc, h0]
  · show p (j y) * q * star (p (j y)) = _
    rw [← hs]
    rfl

end FurtherProofs.Orbifold
