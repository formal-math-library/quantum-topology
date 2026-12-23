/-
Bent cylinders of isomorphisms which differ by a gauge transformation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.CircleTurn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.MappingCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.TurnedIsomorphism

/-!
# Bent cylinders and gauge transformations

If two isomorphisms of closed three-manifolds differ by a gauge transformation, then their bent
cylinders are isomorphic up to this gauge transformation on the ends.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceIso.IsConjugate e e'`: the isomorphisms `e` and `e'` differ by
  a gauge transformation.

## Main results

* `FurtherProofs.InstantonKnot.LineData.isTurnedIsomorphism`: bordisms on the line.
* `FurtherProofs.InstantonKnot.SliceIso.IsConjugate.isTurnedIsomorphism`: bent cylinders.
* `FurtherProofs.InstantonKnot.SliceIso.isConjugate_phase_phase`: the automorphism of a map to the
  circle, done twice.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {K N : FloerSlice}

/-- Two isomorphisms of slices over the same map differ by a gauge transformation. -/
def SliceIso.IsConjugate (e e' : SliceIso K N) : Prop :=
  e'.map = e.map ∧ ∃ g ∈ K.bundle.gaugeGroup, ∀ y p, e'.turn y p = e.turn y (g y * p * (g y)⁻¹)

/-- Two bordisms on the line are isomorphic up to gauge transformations on the ends if the ends
differ by gauge transformations. -/
theorem LineData.isTurnedIsomorphism {ι κ : Type} {A : ι → FloerSlice} {B : κ → FloerSlice}
    {X X' : LineData N A B} (ht : X.time = X'.time) (hs : X.side = X'.side)
    (hi : ∀ i, (X.incoming i).IsConjugate (X'.incoming i))
    (ho : ∀ k, (X.outgoing k).IsConjugate (X'.outgoing k)) :
    X.toBordism.IsTurnedIsomorphism X'.toBordism (.refl (ℝ × N.Space))
      fun x => (X.turn x).symm.trans (X'.turn x) := by
  have key {K : FloerSlice} {f f' : SliceIso K N} {g : K.Space → ℍ[ℝ]}
      (hg : g ∈ K.bundle.gaugeGroup) {x : ℝ × N.Space} {y : K.Space}
      (hf : ∀ p, f'.turn y p = f.turn y (g y * p * (g y)⁻¹)) (h : ∀ p, X.turn x (f.turn y p) = p)
      (h' : ∀ p, X'.turn x (f'.turn y p) = p) (q : ℍ[ℝ]) :
      X'.turn x ((X.turn x).symm q) = (g y)⁻¹ * q * (g y)⁻¹⁻¹ := by
    have h0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hg y
    rw [← h' (_ * _ * _), hf, inv_inv, mul_assoc (_⁻¹ : ℍ[ℝ]), mul_inv_cancel_left₀ h0,
      mul_inv_cancel_right₀ h0]
    exact congrArg _ ((X.turn x).symm_apply_eq.2 (h q).symm)
  have hmul (x : ℝ × N.Space) (p q : ℍ[ℝ]) :
      (X.turn x).symm (p * q) = (X.turn x).symm p * (X.turn x).symm q :=
    (X.turn x).injective (by simp [X.turn_mul])
  have h1 := N.isPositive_prod (τ := .refl ℝ) contDiff_id.contDiffOn contDiff_id.contDiffOn
    (strictMono_id.strictMonoOn _)
  have h2 := X.isCovered X' (.refl ℝ)
  rw [OpenPartialHomeomorph.refl_prod_refl] at h1 h2
  refine ⟨rfl, rfl, h1, fun x p q => (congrArg (X'.turn x) (hmul x p q)).trans (X'.turn_mul x _ _),
    h2, fun i => ?_, fun k => ?_⟩
  · obtain ⟨hm, g, hg, h⟩ := hi i
    refine ⟨_, QuaternionBundle.inv_mem_gaugeGroup hg, 0, fun p hp => ⟨?_, key hg (h p.2)
      (fun q => X.turn_incoming i p.1 p.2 q (by simpa using hp)) fun q => ?_⟩⟩
    · show X.incomingMap i p = X'.incomingMap i p
      rw [incomingMap, incomingMap, ht, hs, hm]
    · have h3 := X'.turn_incoming i p.1 p.2 q (by simpa using hp)
      rwa [← ht, ← hs, hm] at h3
  · obtain ⟨hm, g, hg, h⟩ := ho k
    refine ⟨_, QuaternionBundle.inv_mem_gaugeGroup hg, 0, fun p hp => ⟨?_, key hg (h p.2)
      (fun q => X.turn_outgoing k p.1 p.2 q hp) fun q => ?_⟩⟩
    · show X.outgoingMap k p = X'.outgoingMap k p
      rw [outgoingMap, outgoingMap, ht, hs, hm]
    · have h3 := X'.turn_outgoing k p.1 p.2 q hp
      rwa [← ht, ← hs, hm] at h3

namespace SliceIso

variable {e e' : SliceIso K N}

theorem isConjugate_refl (e : SliceIso K N) : e.IsConjugate e :=
  ⟨rfl, 1, one_mem _, fun y p => by simp⟩

/-- The bent cylinders are isomorphic up to a gauge transformation on one end. -/
theorem IsConjugate.isTurnedIsomorphism (h : e.IsConjugate e') (he : e.HasSign false)
    (he' : e'.HasSign false) :
    (e.evaluation he).toBordism.IsTurnedIsomorphism (e'.evaluation he').toBordism
      (.refl (ℝ × N.Space)) fun x =>
        ((e.evaluation he).turn x).symm.trans ((e'.evaluation he').turn x) :=
  LineData.isTurnedIsomorphism rfl rfl (Sum.rec (fun _ => isConjugate_refl _) fun _ => h)
    (Sum.rec (fun k => k.elim) fun k => k.elim)

/-- **The square of the automorphism** of a map to the circle is a gauge transformation. -/
theorem isConjugate_phase_phase {m : ℕ} {P : N.Space → Matrix (Fin m) (Fin m) ℂ}
    {U : N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : N.Space → Circle} (h : N.bundle.IsLineBy P U)
    (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (c x : ℂ)) (e : SliceIso K N) :
    e.IsConjugate ((e.trans (phase h hc)).trans (phase h hc)) :=
  ⟨Diffeomorph.ext fun _ => rfl, exists_turn_phase_phase h hc e⟩

end SliceIso

end FurtherProofs.InstantonKnot
