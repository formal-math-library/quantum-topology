/-
Bundles over four-dimensional orbifolds which are a given cylinder on one part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DenseRegauge
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.JoinedBundle

/-!
# Bundles which are a given cylinder on one part

A bundle which is a cylinder on one part of a four-dimensional orbifold, up to an isomorphism which
is the identity over the regular points, is word for word this cylinder after a change of the frames
and of the fibres over the singular set.

## Main result

* `FurtherProofs.Orbifold.exists_joinedBundle_isIdentification`
-/

open scoped Manifold ContDiff
open Set Manifold

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

omit [I.Boundaryless] in
/-- The regular points are those over the images of regular points. -/
private theorem preimage_image_regular :
    proj ⁻¹' (proj '' (regular : Set (Cover I X))) = (regular : Set (Cover I X)) := by
  refine Subset.antisymm (fun y ⟨z, hz, hzy⟩ => ?_) (subset_preimage_image _ _)
  rwa [← lift_mem_regular_iff, ← hzy, lift_mem_regular_iff]

/-- **Bundles which are a given cylinder on one part**, word for word, and consist of functions and
self-dual forms on the other. -/
theorem exists_joinedBundle_isIdentification [T2Space X] {T₀ : MetricFrame I X 4} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {Y : Type*}
    [TopologicalSpace Y] [OrbifoldSpace I' Y] {S : MetricFrame I' Y 3} {B : QuaternionBundle S}
    {j : OpenPartialHomeomorph (ℝ × Y) X} (hj : S.cylinder.IsPositive T₀ j) {P C : Set X}
    (hP : IsOpen P) (hC : IsClosed C) (hCj : C ⊆ j.target) (hPC : P ∪ C = univ) {O : Set Y}
    (hO : IsOpen O) (hB : S.formAlgebra.AgreesAlong B.toMetricBundle (.ofSet O hO))
    (hPO : ∀ q ∈ j.source, j q ∈ P → q.2 ∈ O) {V : Set (ℝ × Y)} (hV : IsOpen V)
    (hVC : ∀ q ∈ j.source, q ∈ V → j q ∈ C) :
    ∃ (T : MetricFrame I X 4) (F : QuaternionBundle T), T.IsPositive T₀ (.refl X) ∧
      B.cylinder.toMetricBundle.IsIdentification F.toMetricBundle (j.restrOpen V hV) ∧
      T.selfDualAlgebra.AgreesAlong F.toMetricBundle (.ofSet P hP) := by
  obtain ⟨T₁, F₁, W, -, h1, hCW, h2, h3⟩ := exists_joinedBundle hj hP hC hCj hPC hO hB hPO
  -- the regular points of the cylinder
  have hD := preimage_image_regular (I := 𝓘(ℝ, ℝ).prod I') (X := ℝ × Y)
  have hD' {D : Set (Cover (𝓘(ℝ, ℝ).prod I') (ℝ × Y))} (hD : D = regular) (ho : IsOpen D) {e}
      (h : B.cylinder.cover.IsIdentificationOn F₁.cover e isOpen_regular) {s} (hs : IsOpen s) :
      B.cylinder.cover.IsIdentificationOn F₁.cover (e.restrOpen s hs) ho := by
    subst hD
    obtain ⟨U, hU, h1⟩ := h.exists_isCovered
    exact ⟨h.contMDiffOn.mono inter_subset_left,
      h.contMDiffOn_symm.mono inter_subset_left,
      (h.isIdentification.restrOpen hs).of_eqOnSource ⟨inter_right_comm .., fun _ _ => rfl⟩,
      U, fun k l x hx => hU k l x hx.1, fun x hx => h1 x ⟨hx.1.1, hx.2⟩⟩
  obtain ⟨R, hR, hRm, U, hU, hmul, h5, h6⟩ := QuaternionBundle.exists_regauge_isIdentification
    (F := F₁) (F' := B.cylinder) (j := j.restrOpen V hV) (isOpenMap_proj _ isOpen_regular)
    ((congrArg Dense hD).mpr dense_regular) hD.le fun x hx => by
      obtain ⟨e, he, h4⟩ := h2 x hx.1 (hCW (hVC x hx.1 hx.2))
      exact ⟨_, he.restrOpen hV hx.2, hD' hD _ h4 _⟩
  have h7 : (T₁.regauge R hR hRm).IsPositive T₀ (.refl X) := by
    simpa using (T₁.isPositive_regauge hR hRm).symm.trans h1
  refine ⟨T₁.regauge R hR hRm, F₁.regauge hR hRm U hU hmul, h7, h5, ?_⟩
  set j' := j.restrOpen V hV
  have h8 := hB.prod (τ := .refl ℝ) contDiffOn_id contDiffOn_id (by simp)
  have h9 : B.cylinder.AgreesAlong (F₁.regauge hR hRm U hU hmul).toMetricBundle j' :=
    ⟨h5.toIsIdentification.isPositive, h5.isCovered⟩
  refine agreesAlong_regauge (Q := j'.target) hP (hP.inter j'.open_target) hR hRm hU hmul h3
    (fun x hx => h6 x fun y hy hyx => ?_) ((h5.toIsIdentification.selfDualAlgebra.symm.trans
      (S.agreesAlong_cylinder.symm.trans (h8.trans h9))).of_eqOn (fun x hx => ?_)
        fun x hx => (j'.right_inv hx.2).symm)
  · obtain ⟨e, he, -⟩ := h2 y hy.1 (hCW (hVC y hy.1 hy.2))
    refine ⟨lift y, (he.mem_regular_iff he.lift_mem_source).1 (lift_mem_regular_iff.1 ?_),
      proj_lift y⟩
    have h10 : proj (e (lift y)) = x := (he.proj_apply he.lift_mem_source).trans
      ((congrArg j (proj_lift y)).trans hyx)
    exact h10 ▸ hx.resolve_left fun h => h (hyx ▸ j'.map_source hy)
  · exact ⟨hx.2, trivial, ⟨trivial, hPO _ (j'.map_target hx.2).1
      ((congrArg (· ∈ P) (j'.right_inv hx.2)).mpr hx.1)⟩, j'.map_target hx.2⟩

end FurtherProofs.Orbifold
