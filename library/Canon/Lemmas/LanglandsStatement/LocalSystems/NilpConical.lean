import Canon.DerivedGeometry.QuasiSmoothStack
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.SingularSupport.AnnihilatesImageScaling
import Canon.Lemmas.DerivedGeometry.SingularSupport.ImageLocusPullback
import Canon.Lemmas.DerivedGeometry.SmoothPoints.FiniteType
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpotentPoints

/-!
# The global nilpotent cone is conical and compatible with smooth maps

When the stack of local systems of `G` and those of its parabolic subgroups are quasi-smooth,
the points of the global nilpotent cone pull back along smooth maps of smooth points, so that on
each smooth point the cone consists of them.  With each point it contains the generic point of its
orbit under scaling; so it is a conical support condition as soon as it is closed.

## Main results

* `LanglandsStatement.nilpotentSupport_apply`: the cone on a smooth point.
* `LanglandsStatement.mem_nilpotentPoints_of_annihilatesImageAt`: points given by evaluations.
* `LanglandsStatement.genericScaling_mem_nilpotentPoints`: scaling.
* `LanglandsStatement.isConicalSupportCondition_nilpotentSupport`: the support condition.
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open InfinityCat (IsEquivalence)

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k]
  (X : Over (Spec (CommRingCat.of k))) {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

variable [CharZero k] (hT : IsEquivalence (toAnimated k))
  (hLS : IsQuasiSmoothStack (localSystems X Z))
  (hP : ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H') (Z' : Prestack k)
    (η' : classifyingPoints k H' ⟶ Z'.obj), HopfAlgebra.IsParabolic π →
      IsClassifyingStack k H' η' → IsQuasiSmoothStack (localSystems X Z'))

include hLS in
/-- Evaluations that annihilate an image give a point of the cone. -/
theorem mem_nilpotentPoints_of_annihilatesImageAt
    {y : (smoothPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌}
    {p : ChartSingularities (localSystems X Z) y} {H' : Type u} [CommRing H'] [HopfAlgebra k H']
    {π : H →ₐc[k] H'} {Z' : Prestack k} {η' : classifyingPoints k H' ⟶ Z'.obj} {f : Z' ⟶ Z}
    (hπ : HopfAlgebra.IsParabolic π) (hη' : IsClassifyingStack k H' η')
    (hf : IsInducedClassifyingMap π η' η f)
    (h : ∃ (y' : (smoothPoints (localSystems X Z') : SSet.{u + 1}) _⦋0⦌)
        (e : SSet.Edge y.1 ((dgPointsMap (localSystemsMap X f)).app _ y'.1))
        (φ : (algebraOf ((smoothPoints.algebra (localSystems X Z)).app _ y)).1 ⟶
          (algebraOf ((smoothPoints.algebra (localSystems X Z')).app _ y')).1)
        (q : PrimeSpectrum (CommDGAlgCat.zeroHomology
          (algebraOf ((smoothPoints.algebra (localSystems X Z')).app _ y')).1)),
      (algebraEdge φ).edge = (dgPoints.algebra (localSystems X Z)).app _ e.edge ∧
        DG.AnnihilatesImageAt φ p q) :
    p ∈ nilpotentPoints X H η y := by
  obtain ⟨y', e, φ, q, hφ, hq⟩ := h
  have := finiteType_zeroHomology_smoothPoints hLS.2.1 y
  obtain ⟨x, hx⟩ := hq.exists_annihilatesImage (algebraOf _).2 (algebraOf _).2
    (hLS.isQuasiSmoothAlgebra y)
  exact ⟨H', _, _, π, Z', η', f, hπ, hη', hf, y', e, φ, x, hφ, hx⟩

include hLS in
/-- **The cone is stable under scaling.** -/
theorem genericScaling_mem_nilpotentPoints
    {y : (smoothPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌}
    {p : ChartSingularities (localSystems X Z) y} (hp : p ∈ nilpotentPoints X H η y) :
    DG.genericScaling _ p ∈ nilpotentPoints X H η y := by
  obtain ⟨H', i₁, i₂, π, Z', η', f, hπ, hη', hf, y', e, φ, x, hφ, hx, rfl⟩ := hp
  exact mem_nilpotentPoints_of_annihilatesImageAt X hLS hπ hη' hf
    ⟨y', e, φ, _, hφ, hx.annihilatesImageAt.genericScaling⟩

include hT hLS hP

/-- **On each smooth point the cone consists of its points there.** -/
theorem nilpotentSupport_apply (y : (smoothPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) :
    nilpotentSupport X H η y = nilpotentPoints X H η y := by
  refine SupportCondition.ofCharts_apply (fun y y₁ e ψ hψ q₁ p hq => ?_) y
  have key : ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H') (Z' : Prestack k)
      (η' : classifyingPoints k H' ⟶ Z'.obj) (f : Z' ⟶ Z), HopfAlgebra.IsParabolic π →
        IsClassifyingStack k H' η' → _ :=
    fun H' _ _ π Z' η' f hπ hη' =>
      exists_annihilatesImage_iff_of_smooth hT (localSystemsMap X f)
        (finiteType_zeroHomology_smoothPoints hLS.2.1) hLS.isQuasiSmoothAlgebra
        (finiteType_zeroHomology_smoothPoints (hP H' π Z' η' hπ hη').2.1)
        (hP H' π Z' η' hπ hη').isQuasiSmoothAlgebra y y₁ e hψ hq
  constructor
  · rintro ⟨H', i₁, i₂, π, Z', η', f, hπ, hη', hf, h⟩
    exact ⟨H', i₁, i₂, π, Z', η', f, hπ, hη', hf, (key H' π Z' η' f hπ hη').1 h⟩
  · rintro ⟨H', i₁, i₂, π, Z', η', f, hπ, hη', hf, h⟩
    exact ⟨H', i₁, i₂, π, Z', η', f, hπ, hη', hf, (key H' π Z' η' f hπ hη').2 h⟩

/-- **A closed global nilpotent cone is a conical support condition.** -/
theorem isConicalSupportCondition_nilpotentSupport
    (hclosed : ∀ y, IsClosed (nilpotentSupport X H η y)) :
    IsConicalSupportCondition (localSystems X Z) (nilpotentSupport X H η) :=
  fun y => ⟨hclosed y, DG.vanishingIdeal_le_span_degreePart _ fun p hp => by
    rw [nilpotentSupport_apply X hT hLS hP] at hp ⊢
    exact genericScaling_mem_nilpotentPoints X hLS hp⟩

end LanglandsStatement

end
