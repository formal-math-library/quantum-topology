import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Mathlib.CategoryTheory.Groupoid.Discrete

/-!
# Changes of frames, and a point without frames

Every map of trivial torsors into that of a frame gives a frame related to it by that change.
On two copies of the point, with the classifying prestack mapped to the first, the points of the
second copy have no frame.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry LanglandsStatement

namespace LanglandsTheory.Frames

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ}
  {Y : Prestack k} {η : powerClassifying k H n ⟶ Y.obj}
  {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}

omit [Algebra ℚ k] in
/-- **A change of torsors acts on frames**: a frame and a map into its torsor give a frame on the
source that differs from it by the map. -/
theorem exists_changed_frame (e' : TorsorFrame η y) {o : PowerTorsor k H n}
    (m : o ⟶ e'.torsor) :
    ∃ g : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ o)) y.1.1,
      Nonempty (SSet.Edge.CompStruct ((nerve.edgeMk m).map η.left) e'.edge g) := by
  have := animatedAlgebras.quasicategory k
  have := SSet.leftFibrations.innerFibration Y.property
  have : SSet.Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  have := SSet.quasicategory₂_truncation (E := Y.points)
  obtain ⟨⟨g, c⟩⟩ := SSet.Truncated.Quasicategory₂.fill21
    ((nerve.edgeMk m).map η.left).toTruncated e'.edge.toTruncated
  exact ⟨.ofTruncated g, ⟨SSet.Edge.CompStruct.ofTruncated c⟩⟩

/-- Two points, as a simplicial set. -/
abbrev twoSet : SSet.{u + 1} := nerve (Discrete (ULift.{u + 1} Bool))

variable (k) in
/-- Two copies of the point. -/
def twoPoints : Prestack k :=
  ⟨Over.mk (fst (animatedAlgebras k) twoSet), by
    have : SSet.KanComplex twoSet.{u} := HigherCat.kanComplex_nerve_of_groupoid _
    rintro _ _ _ ⟨i, hi⟩
    refine ⟨fun {a b} sq => ?_⟩
    obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling (a ≫ snd _ _)
    exact ⟨⟨⟨lift b σ, CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst]; exact sq.w.symm) (by rw [Category.assoc, lift_snd, ← hσ]),
      lift_fst _ _⟩⟩⟩⟩

variable (k H n) in
/-- The map to the first copy. -/
def toFirst : powerClassifying k H n ⟶ (twoPoints k).obj :=
  Over.homMk (lift (powerClassifying k H n).hom (SSet.const (ComposableArrows.mk₀ ⟨⟨false⟩⟩)))
    (lift_fst _ _)

omit [Algebra ℚ k] in
/-- **Non-example**: a point of the second copy has no frame. -/
theorem isEmpty_torsorFrame_twoPoints (y : (Prestack.dgPoints (twoPoints k) : SSet.{u + 1}) _⦋0⦌)
    (hy : ((snd (animatedAlgebras k) twoSet).app _ y.1.1).obj 0 = ⟨⟨true⟩⟩) :
    IsEmpty (TorsorFrame (toFirst k H n) y) := by
  refine ⟨fun e => ?_⟩
  have h := Discrete.eq_of_hom (nerve.homEquiv (e.edge.map (snd (animatedAlgebras k) twoSet)))
  have h' : (⟨false⟩ : ULift.{u + 1} Bool) = ⟨true⟩ :=
    (h.trans (congrArg Discrete.as hy) :)
  exact Bool.noConfusion (congrArg ULift.down h')

omit [Algebra ℚ k] in
/-- The second copy has a dg point. -/
theorem exists_secondPoint : ∃ y : (Prestack.dgPoints (twoPoints k) : SSet.{u + 1}) _⦋0⦌,
    ((snd (animatedAlgebras k) twoSet).app _ y.1.1).obj 0 = ⟨⟨true⟩⟩ :=
  ⟨⟨(((toAnimated k).app _ (algebraVertex (groundSemifree k)), ComposableArrows.mk₀ ⟨⟨true⟩⟩),
    algebraVertex (groundSemifree k)), rfl⟩, rfl⟩

end LanglandsTheory.Frames

end
