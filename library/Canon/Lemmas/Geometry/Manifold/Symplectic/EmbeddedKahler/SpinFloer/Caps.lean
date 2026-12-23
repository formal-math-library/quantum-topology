/-
Frames at the common points of two Lagrangian submanifolds with spin structures.
-/
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Frames
import Canon.Lemmas.Manifold.FrameBundleConnected

/-!
# Choices at the common points

For connected submanifolds of dimension at least two frames can be chosen at the common points so
that they differ by rotations, and the spin structures carry them to each other.

## Main results

* `SpinFloer.nonempty_caps`
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation Module
open Manifold (OrientedFrameBundle RigidSpinStructure)
open SeidelSmith (realMap)
open SeidelSmith.StripIndex (IsEndBasis)
open scoped Manifold ContDiff

noncomputable section

/-- In dimension at least two any two frames of a connected manifold are joined by a path that
keeps the marked sheets of a spin structure. -/
theorem Manifold.RigidSpinStructure.exists_path {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M] {o : Manifold.Orientation I M}
    (q : RigidSpinStructure o) (h : 2 ≤ finrank ℝ E) (f f' : OrientedFrameBundle o) :
    ∃ γ : Path f f', q.toFun γ = 1 := by
  obtain ⟨γ⟩ := OrientedFrameBundle.joined f f'
  rcases Int.units_eq_one_or (q.toFun γ) with hγ | hγ
  · exact ⟨γ, hγ⟩
  · let i : Fin (finrank ℝ E) := ⟨0, by omega⟩
    let j : Fin (finrank ℝ E) := ⟨1, by omega⟩
    have hij : i ≠ j := fun e => absurd (congrArg Fin.val e) zero_ne_one
    have hcast : ∀ {p p' : OrientedFrameBundle o} (δ : Path p' p') (e : p = p'),
        q.toFun (δ.cast e e) = q.toFun δ := by
      rintro p _ δ rfl
      rfl
    have e : f = OrientedFrameBundle.rotationLoop f i j hij 1 :=
      (OrientedFrameBundle.rotationLoop_one f i j hij).symm
    refine ⟨((FundamentalGroup.circleLoop _).cast e e).trans γ, ?_⟩
    rw [q.map_trans, hcast, q.map_rotationLoop, hγ]
    rfl

namespace SpinFloer

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {T₀ T₁ : Set M}
  {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁}

/-- **Choices at the common points exist** for connected submanifolds. -/
theorem nonempty_caps (hd : 2 ≤ d) [ConnectedSpace A₀.S] [ConnectedSpace A₁.S]
    (h : ∀ x ∈ T₀ ∩ T₁, ∃ B θ, IsEndBasis (d := d) T₀ T₁ x B θ) : Nonempty (Caps A₀ A₁) := by
  have hr : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simpa
  have key : ∀ x : ↥(T₀ ∩ T₁), ∃ (f : A₀.Frame) (g : A₁.Frame) (φ : Fin d → ℝ),
      A₀.incl f.1.1 = x ∧ A₁.incl g.1.1 = x ∧ IsGeneric φ ∧
        ∀ v, A₀.complexFrame f v = A₁.complexFrame g (TR.endRotation φ 1 v) := by
    rintro ⟨x, hx⟩
    obtain ⟨s, hs⟩ : x ∈ range A₀.incl := A₀.range_eq.symm.subset hx.1
    obtain ⟨t, ht⟩ : x ∈ range A₁.incl := A₁.range_eq.symm.subset hx.2
    obtain ⟨f₀, rfl⟩ := OrientedFrameBundle.exists_proj_eq A₀.orientation (by omega) s
    obtain ⟨g₀, rfl⟩ := OrientedFrameBundle.exists_proj_eq A₁.orientation (by omega) t
    obtain ⟨B, θ, hB⟩ := h x hx
    obtain ⟨φ, P, Q, hφ, hP, hQ, hPQ⟩ := SeidelSmith.exists_matrices_of_isEndBasis (by omega)
      (A₀.bijective_complexFrame_of_isUnit f₀ (hB.isUnit.mul (isUnit_endRotation θ 1))
        (hB.commute.mul_left (commute_endRotation θ 1)) (hs ▸ hB.fst))
      (A₁.bijective_complexFrame_of_isUnit g₀ hB.isUnit hB.commute (ht ▸ hB.snd))
      (hs ▸ A₀.image_complexFrame f₀) (ht ▸ A₁.image_complexFrame g₀) hB
    obtain ⟨f, hf, hfv⟩ := A₀.exists_frame f₀ hP
    obtain ⟨g, hg, hgv⟩ := A₁.exists_frame g₀ hQ
    exact ⟨f, g, φ, hf ▸ hs, hg ▸ ht, hφ, fun v => by rw [hfv, hgv, hPQ]⟩
  choose f g φ hf hg hφ hv using key
  exact ⟨⟨f, g, φ, hf, hg, hφ, hv, fun x y => A₀.spin.exists_path hr _ _,
    fun x y => A₁.spin.exists_path hr _ _⟩⟩

end SpinFloer
