/-
A framing of real projective space whose scalar is the trace of the antipode.
-/
import Canon.Lemmas.Kuperberg.ObjectValueInvariance
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.Oriented
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.RegluedCode
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.RegluedSpace
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.Value
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Spiral.Spirals

/-!
# Kuperberg's invariant of real projective space

Real projective space has a framing for which Kuperberg's rule gives the trace of the antipode.

The space is glued from two solid tori by a double twist of the torus, and the two meridians are a
Heegaard diagram with two crossings. A framing which slants near the crossings is presented by this
diagram. The two circles pass the crossings in the same order, and one spiral at the base point of
the upper circle makes the exponents of the antipode vanish.

## Main results

* `FurtherProofs.KuperbergFramed.exists_isFramedValue_trace_antipode`.
-/

open HopfAlgebra Kuperberg Manifold3
open scoped Manifold ContDiff

universe u

namespace FurtherProofs.KuperbergFramed

open ProjectiveSpace

/-- **The trace of the antipode** is a scalar of real projective space, with either orientation. -/
theorem exists_isFramedValue_trace_antipode {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A]
    [Module.Finite k A] (Q : Integrals (Hopf.fgObject k A).X) {B : Type} [TopologicalSpace B]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B) (M : Type) [TopologicalSpace M]
    [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    (o : Manifold.Orientation I M) (hM : Nonempty (M ≃ₜ LensSpace 2 1)) :
    ∃ F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p,
      Manifold.IsFraming o F ∧ Q.IsFramedValue k o F (LinearMap.trace k A (antipode k)) := by
  obtain ⟨e⟩ := hM
  obtain ⟨G, x, h, hG, hG₀, hG₁⟩ := exists_isTwistProfile 2
  obtain ⟨f, hf, hfx⟩ := exists_slope h (σ := 1) (one_pow 2) fun i => by simpa using hG i
  obtain ⟨N, j₁, j₂, κ, F, H⟩ := exists_isRegluing h.toIsTwist hf
  obtain ⟨e'⟩ := H.nonempty_homeomorph h.toIsTwist (m := -2) (by simp [hG₀, hG₁]) (by decide)
  obtain ⟨χ, hχ⟩ := H.isPresented h.toIsTwist hf
  obtain ⟨q, -, -, hcode, hpres, -⟩ := exists_spirals (n' := fun _ => -1) (t' := fun _ => -2)
    (H.isFramedHeegaardCode h hf (fun i => (hfx i).2) (.inl ⟨rfl, fun i => by
      simpa using (hfx i).1⟩)) hχ (fun _ => 1) fun _ _ _ => ⟨rfl, rfl⟩
  have hv := isFramedValue_trace_antipode hcode ⟨χ, hpres⟩ Q
  obtain ⟨Y, _, _, _, _, _, o', Φ, hΦ⟩ := Skein.OtherBridge.exists_euclidean_model (I := I) (M := M)
    (by simp) o
  obtain ⟨Ψ, hΨ⟩ := exists_diffeomorph_preserves N.orientation o' e' (Φ.toHomeomorph.symm.trans e)
  have hΘ : N.orientation.Preserves o (Ψ.trans Φ.symm) := fun p =>
    (hΦ.diffeomorph_symm _).comp (hΨ p) (Φ.symm.contMDiff.mdifferentiableAt (by simp))
      (Ψ.contMDiff.mdifferentiableAt (by simp))
  obtain ⟨F', hF'⟩ := Manifold.exists_frame_map_diffeomorph (Ψ.trans Φ.symm) _
  exact ⟨F', hcode.1.map_diffeomorph _ hΘ hF', hv.map_diffeomorph _ hΘ hF'⟩

end FurtherProofs.KuperbergFramed
