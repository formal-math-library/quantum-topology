/-
Maps of orbifolds which keep the orientation, from maps of the manifolds over them.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Descent
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Deriv
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Positive
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RegularIdentification

/-!
# Positive maps of orbifolds from their covers

A partial diffeomorphism of the manifolds over two orbifolds which carries fibres to fibres gives a
partial homeomorphism of the orbifolds.  If the partial diffeomorphism keeps the orientation of the
frames, then so does the partial homeomorphism.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.exists_isPositive_of_cover`
-/

open Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

/-- **Partial diffeomorphisms of the manifolds** which keep the orientation and respect the fibres
lie over maps of the orbifolds which keep the orientation. -/
theorem MetricFrame.exists_isPositive_of_cover {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*} [TopologicalSpace X']
    [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n}
    (hX' : IsSharp I' X') (hX : IsSharp I X)
    {φ : OpenPartialHomeomorph (Cover I' X') (Cover I X)} (hφ : T'.cover.IsPositive T.cover φ)
    (h : ∀ u ∈ φ.source, ∀ v ∈ φ.source, proj (φ u) = proj (φ v) ↔ proj u = proj v) :
    ∃ j : OpenPartialHomeomorph X' X, j.source = proj '' φ.source ∧
      (∀ u ∈ φ.source, j (proj u) = proj (φ u)) ∧ T'.IsPositive T j := by
  obtain ⟨j, hj, hjφ, -⟩ :=
    hX'.exists_openPartialHomeomorph hX hφ.contMDiffOn hφ.contMDiffOn_symm h
  refine ⟨j, hj, hjφ, fun x hx => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hj ▸ hx
  set a := move (base u)
  set b := move (base (φ u))
  have ha : a (lift (proj u)) = u := move_base u
  have hb : b (lift (proj (φ u))) = φ u := move_base (φ u)
  have hb' : lift (proj (φ u)) ∈ b.source := lift_mem_source (φ u)
  have h1 : T'.cover.IsPositive T'.cover a :=
    (((MetricBundle.trivial T' ℝ).isIdentificationOn_move _).isIsometry dense_regular).isPositive
  have h2 : T.cover.IsPositive T.cover b :=
    (((MetricBundle.trivial T ℝ).isIdentificationOn_move _).isIsometry dense_regular).isPositive
  have h3 := (h1.trans hφ).trans h2.symm
  refine ⟨_, hX'.isLift hX h3.contMDiffOn h3.contMDiffOn_symm ⟨⟨lift_mem_source u, ?_⟩, ?_⟩ ?_
    fun v hv => ?_, h3⟩
  · show a (lift (proj u)) ∈ φ.source
    rwa [ha]
  · show φ (a (lift (proj u))) ∈ b.target
    rw [ha, ← hb]
    exact b.map_source hb'
  · show b.symm (φ (a (lift (proj u)))) = lift (j (proj u))
    rw [ha, hjφ u hu, ← hb, b.left_inv hb', hb]
  · have h4 : proj (a v) = proj v := proj_move _ hv.1.1
    have h5 : proj (b.symm (φ (a v))) = proj (φ (a v)) :=
      (proj_move _ (b.map_target hv.2)).symm.trans (congrArg proj (b.right_inv hv.2))
    exact ⟨hj ▸ h4 ▸ mem_image_of_mem proj hv.1.2, h5.trans ((hjφ _ hv.1.2).symm.trans
      (congrArg j h4))⟩

end FurtherProofs.Orbifold
