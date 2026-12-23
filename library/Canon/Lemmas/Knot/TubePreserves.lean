/-
Parametrizations of tubes and orientations.
-/
import Canon.Knot.Tube
import Canon.Knot.Complement
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold3.SolidTorusOrientation

/-!
# Tubes and orientations

Each parametrization `T i : ℝ × ℂ → M` of a solid torus of a tube is a local diffeomorphism of
the connected space `ℝ × ℂ`, so it either preserves or reverses orientation, and which of the two
can be tested at a single point.
-/

open Module
open scoped Manifold ContDiff Topology

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- Each parametrization of a tube is smooth for the manifold structure of the vector space
`ℝ × ℂ`. -/
theorem contMDiff_self (T : Tube L) (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) := by
  have h := T.contMDiff i
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h

/-- The differential of each parametrization of a tube, for the manifold structure of the vector
space `ℝ × ℂ`, is injective. -/
theorem mfderiv_self_injective (T : Tube L) (i : Fin n) (p : ℝ × ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p) := by
  have h := T.mfderiv_injective i p
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h

/-- The differential of each parametrization of a tube is bijective. -/
theorem mfderiv_self_bijective (T : Tube L) (i : Fin n) (p : ℝ × ℂ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p) := by
  have hinj := T.mfderiv_self_injective i p
  have hfin : finrank ℝ (ℝ × ℂ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [Manifold3.finrank_real_prod_complex, finrank_euclideanSpace_fin]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p).toLinearMap) hfin).mp hinj⟩

variable [IsManifold (𝓡 3) ∞ M]

/-- A parametrization of a tube that carries a given orientation of `ℝ × ℂ` to the orientation
of the manifold at one point does so at every point. -/
theorem preserves_of_preservesAt (T : Tube L) (i : Fin n) {o : Manifold.Orientation (𝓡 3) M}
    {w : _root_.Orientation ℝ (ℝ × ℂ) (Fin (finrank ℝ (ℝ × ℂ)))} {x₀ : ℝ × ℂ}
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) w).PreservesAt o (T i) x₀) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) w).Preserves o (T i) := fun x =>
  Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
    (fun y _ => ((T.contMDiff_self i).of_le (by simp)).contMDiffAt)
    (fun y _ => T.mfderiv_self_bijective i y) (Set.mem_univ x₀) h (Set.mem_univ x)

/-- Each parametrization of a tube either preserves or reverses orientation. -/
theorem preserves_or_preserves_neg (T : Tube L) (i : Fin n) (o : Manifold.Orientation (𝓡 3) M)
    (w : _root_.Orientation ℝ (ℝ × ℂ) (Fin (finrank ℝ (ℝ × ℂ)))) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) w).Preserves o (T i) ∨
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) w).Preserves (-o) (T i) := by
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) w) o
    (T.mfderiv_self_bijective i 0) with h | h
  · exact Or.inl (T.preserves_of_preservesAt i h)
  · exact Or.inr (T.preserves_of_preservesAt i h)

/-- No parametrization of a tube both preserves and reverses orientation. -/
theorem not_preserves_neg (T : Tube L) (i : Fin n) {o : Manifold.Orientation (𝓡 3) M}
    {w : _root_.Orientation ℝ (ℝ × ℂ) (Fin (finrank ℝ (ℝ × ℂ)))}
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) w).Preserves o (T i)) :
    ¬ (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) w).Preserves (-o) (T i) := fun h' =>
  (h 0).not_neg (h' 0)

end Knot.Tube
