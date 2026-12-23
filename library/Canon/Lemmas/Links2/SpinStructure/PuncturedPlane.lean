/-
Framings of the punctured plane.
-/
import Canon.Lemmas.Links2.SpinStructure.OpenFrames
import Canon.Lemmas.Links2.SpinStructure.TurnedFraming
import Canon.Lemmas.Links2.SpinStructure.VectorSpace
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The punctured plane

The plane without the origin is an example of an open subset with more than one spin structure.  It
is framed by the vectors of a frame of the plane, and by these vectors turned by the angle of the
point; the unit circle tells the two framings apart.

## Main definitions and results

* `Published2.SpinStructure.puncturedPlane`: the plane without the origin.
* `Published2.SpinStructure.unitCircle`, `Published2.SpinStructure.angle`: the unit circle in it and
  the direction of a point.
* `Published2.SpinStructure.exists_constantFraming_restrict`: the vectors of a frame of a vector
  space frame every open subset.
* `Published2.SpinStructure.exists_ne_puncturedPlane`: the punctured plane has several spin
  structures.
-/

open scoped Manifold
open Module Manifold Published2.OrientedFrames

noncomputable section

namespace Published2.SpinStructure

/-- The vectors of a frame `q` of an oriented vector space form a framing of every open subset. -/
theorem exists_constantFraming_restrict {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {w : _root_.Orientation ℝ V (Fin (finrank ℝ V))}
    (U : TopologicalSpace.Opens V)
    (q : OrientedFrameBundle (Manifold.Orientation.ofModel 𝓘(ℝ, V) w)) :
    ∃ s : C(U, OrientedFrameBundle
        (ManifoldOrientation.restrict (Manifold.Orientation.ofModel 𝓘(ℝ, V) w) U)),
      (∀ x, projection _ (s x) = x) ∧
        (differential (ManifoldOrientation.preserves_restrict _ U) contMDiff_subtype_val rfl).comp
          s = (constantFraming q).comp ⟨Subtype.val, continuous_subtype_val⟩ := by
  obtain ⟨s, hs⟩ := exists_lift_restrict U
    ((constantFraming q).comp ⟨Subtype.val, continuous_subtype_val⟩) fun x => x.2
  refine ⟨s, fun x => Subtype.ext ?_, hs⟩
  exact congrArg (fun c => projection _ (c x)) hs

/-- The plane without the origin. -/
def puncturedPlane : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The plane without the origin is connected. -/
instance instConnectedSpacePuncturedPlane : ConnectedSpace puncturedPlane :=
  isConnected_iff_connectedSpace.1
    (isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0)

/-- The unit circle in the punctured plane. -/
def unitCircle : C(Circle, puncturedPlane) :=
  ⟨fun z => ⟨z, z.coe_ne_zero⟩, Continuous.subtype_mk continuous_subtype_val _⟩

/-- The direction of a point of the punctured plane, as a point of the unit circle. -/
def angle : C(puncturedPlane, Circle) :=
  ⟨fun x => ⟨(x : ℂ) / ‖(x : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
      have hx : ‖(x : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
      simp [hx])⟩, by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.div (by fun_prop) fun x => by
      have hx : (x : ℂ) ≠ 0 := x.2
      simpa using hx⟩

/-- The direction of a point of the unit circle is the point. -/
theorem angle_unitCircle (z : Circle) : angle (unitCircle z) = z := by
  refine Circle.ext ?_
  change (z : ℂ) / ‖(z : ℂ)‖ = z
  rw [Circle.norm_coe, Complex.ofReal_one, div_one]

/-- The punctured plane has more than one spin structure. -/
theorem exists_ne_puncturedPlane {w : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))}
    {p₀ : OrientedFrameBundle (ManifoldOrientation.restrict
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) puncturedPlane)}
    (σ : SpinStructureB (ManifoldOrientation.restrict
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) puncturedPlane) p₀) : ∃ τ, τ ≠ σ := by
  obtain ⟨s, hs, -⟩ := exists_constantFraming_restrict puncturedPlane
    (differential (ManifoldOrientation.preserves_restrict _ _) contMDiff_subtype_val rfl p₀)
  let i : Fin (finrank ℝ ℂ) := ⟨0, by rw [Complex.finrank_real_complex]; omega⟩
  let j : Fin (finrank ℝ ℂ) := ⟨1, by rw [Complex.finrank_real_complex]; omega⟩
  have hij : i ≠ j := fun e => absurd (congrArg Fin.val e) zero_ne_one
  obtain ⟨σ₁, h1, -⟩ := existsUnique_framing s hs p₀
  obtain ⟨σ₂, h2, -⟩ := existsUnique_framing (turnedFraming s i j hij angle)
    (proj_turnedFraming hs hij angle) p₀
  have : PathConnectedSpace (OrientedFrameBundle (ManifoldOrientation.restrict
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) puncturedPlane)) :=
    ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀ (s.comp unitCircle)
  have h3 : σ₁ ≠ σ₂ := fun h => absurd ((h1 unitCircle g hg).symm.trans (h ▸
    turnedFraming_apply hs hij h2 unitCircle angle_unitCircle hg)) (by decide)
  by_contra! h4
  exact h3 ((h4 σ₁).trans (h4 σ₂).symm)

end Published2.SpinStructure
