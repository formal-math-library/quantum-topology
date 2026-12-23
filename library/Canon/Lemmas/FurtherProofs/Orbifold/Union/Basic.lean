/-
Spaces which are the union of two orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Sum

/-!
# Unions of orbifolds

Let a space be covered by two open parts which are orbifolds with bundles, such that the bundles are
identified on the overlap.  Then the space is an orbifold with a bundle which is the given one on
both parts.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_union`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Filter Function Module MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {n : ℕ}
  {X X' Z : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [TopologicalSpace X']
  [OrbifoldSpace I X'] [TopologicalSpace Z] {T : MetricFrame I X n} {T' : MetricFrame I X' n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {a : OpenPartialHomeomorph X Z}
  {a' : OpenPartialHomeomorph X' Z}

open scoped Classical in
/-- The point over each point of a union of two orbifolds. -/
private def unionLift (a : OpenPartialHomeomorph X Z) (a' : OpenPartialHomeomorph X' Z) (z : Z) :
    Cover I X ⊕ Cover I X' :=
  if z ∈ a.target then .inl (lift (a.symm z)) else .inr (lift (a'.symm z))

omit [I.Boundaryless] in
private theorem measurable_unionLift (hZ : a.target ∪ a'.target = univ) :
    Measurable[borel Z, borel (Cover I X ⊕ Cover I X')] (unionLift (I := I) a a') := by
  borelize Z
  borelize X
  borelize X'
  borelize (Cover I X ⊕ Cover I X')
  refine measurable_of_restrict_of_restrict_compl a.open_target.measurableSet ?_ ?_
  · have h : a.target.domRestrict (unionLift (I := I) a a') =
        fun z => .inl (lift (a.symm z)) := funext fun z => if_pos z.2
    rw [h]
    exact continuous_inl.measurable.comp
      (measurable_lift.comp a.continuousOn_symm.domRestrict.measurable)
  · have h : (a.target)ᶜ.domRestrict (unionLift (I := I) a a') =
        fun z => .inr (lift (a'.symm z)) := funext fun z => if_neg z.2
    rw [h]
    have h1 := a'.continuousOn_symm.mono fun z hz => (hZ.ge (mem_univ z)).resolve_left hz
    exact continuous_inr.measurable.comp (measurable_lift.comp h1.domRestrict.measurable)

/-- **The union** of two orbifolds with bundles which are identified on the overlap. -/
theorem QuaternionBundle.exists_union [Nonempty Z] (ha : ∀ x, x ∈ a.source)
    (ha' : ∀ x, x ∈ a'.source) (hZ : a.target ∪ a'.target = univ)
    (h : F'.IsIdentification F.toMetricBundle (a'.trans a.symm)) :
    ∃ (_ : OrbifoldSpace I Z) (T₀ : MetricFrame I Z n) (F₀ : QuaternionBundle T₀),
      F.IsIdentification F₀.toMetricBundle a ∧ F'.IsIdentification F₀.toMetricBundle a' := by
  have : Nonempty X := .map a.symm ‹_›
  have : Nonempty X' := .map a'.symm ‹_›
  have : Nonempty (Cover I X) := .map lift ‹_›
  have : Nonempty (Cover I X') := .map lift ‹_›
  let P := (F.piece a).sum (F'.piece a')
  have hP : P.IsOrbifold := (F.isOrbifold_piece ha).sum (F'.isOrbifold_piece ha')
    fun y z hyz => joins_of_isIdentification h ha ha' hyz
  have hl (z : Z) : P.proj (unionLift a a' z) = z := by
    rw [unionLift]
    split_ifs with hz
    · show a (proj (lift (a.symm z))) = z
      rw [proj_lift, a.right_inv hz]
    · show a' (proj (lift (a'.symm z))) = z
      rw [proj_lift, a'.right_inv ((hZ.ge (mem_univ z)).resolve_left hz)]
  borelize (Cover I X ⊕ Cover I X')
  let O := hP.orbifoldSpace hl (measurable_unionLift hZ)
  have hm (m : Move I Z) : P.bundle.IsIdentificationOn P.bundle.toMetricBundle (move m)
      (isOpen_regular (I := I) (X := Z)) :=
    (hP.move_mem hl (measurable_unionLift hZ) m).isIdentificationOn
  have hF : F.IsIdentification (bundleOfMoves hm).toMetricBundle a := fun x hx => by
    refine ⟨Piece.left _ _, isLift_bundleOfMoves hm ?_ ((F.piece a).isIdentification_left _)⟩
    have h1 := (F.piece a).isMove_left (F'.piece a')
    refine ⟨h1.isIdentificationOn.contMDiffOn, h1.isIdentificationOn.contMDiffOn_symm, mem_univ _,
      ?_, fun _ => ha _, fun _ => rfl, h1.mem_regular_iff⟩
    refine Eq.trans ?_ (if_pos (a.map_source hx)).symm
    rw [a.left_inv hx]
    rfl
  refine ⟨O, frameOfMoves hm, bundleOfMoves hm, hF, fun x hx => ?_⟩
  by_cases hx' : a' x ∈ a.target
  · obtain ⟨e, he⟩ := (h.trans hF) x ⟨⟨hx, hx'⟩, ha _⟩
    refine ⟨e, ⟨he.toIsLift.congr fun y hy => ⟨ha' _, ?_⟩, he.mfderiv_frame⟩, he.isIdentification,
      ?_⟩
    · exact (a.right_inv (he.proj_mem_source hy).1.2).symm
    · have h1 : a' x = ((a'.trans a.symm).trans a) x := (a.right_inv hx').symm
      rw [h1]
      exact he.exists_transition_index
  · refine ⟨Piece.right _ _, isLift_bundleOfMoves hm ?_
      ((F.piece a).isIdentification_right (F'.piece a'))⟩
    have h1 := (F.piece a).isMove_right (F'.piece a')
    refine ⟨h1.isIdentificationOn.contMDiffOn, h1.isIdentificationOn.contMDiffOn_symm, mem_univ _,
      ?_, fun _ => ha' _, fun _ => rfl, h1.mem_regular_iff⟩
    refine Eq.trans ?_ (if_neg hx').symm
    rw [a'.left_inv hx]
    rfl

end FurtherProofs.Orbifold
