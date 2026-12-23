import Canon.Lemmas.Links.Proofs.Surface.PseudoAnosov.ReduciblePower
import Canon.Lemmas.Surface.PuncturedBorderedType
import Canon.Other.Proofs.Manifold.Surface.PseudoAnosov

/-!
# Two definitions of pseudo-Anosov mapping classes

`Surface.Mod.IsPseudoAnosov` asks that a mapping class be neither reducible nor periodic.
`Canon.IsPseudoAnosov` asks that it have infinite order and that no positive power of it keep an
essential simple closed curve up to isotopy. On a closed surface with finitely many marked points,
where the two mapping class groups are the same, the two definitions agree.

The second condition on curves is the stronger one: a power that keeps a curve need not come from a
reducible class. By the Nielsen–Thurston trichotomy such a class is then periodic.

## Main results

* `Published.Links.PseudoAnosov.hasPeriodicCurve_iff`: the conditions on curves.
* `Published.Links.PseudoAnosov.isPseudoAnosov_iff`: the two definitions agree.
-/

noncomputable section

open Set Function Topology Surface
open scoped Manifold ContDiff

namespace Published.Links.PseudoAnosov

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  (o : Manifold.Orientation (𝓡 2) M) {P : Set M}

include o in
/-- A connected closed oriented surface has a genus. -/
theorem exists_isOfType [ConnectedSpace M] : ∃ g : ℕ, IsOfType M g 0 0 := by
  let Φ := Manifold.OverHalfSpace.diffeomorph 2 M ∞
  obtain ⟨oK, -⟩ :=
    (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) o Φ).exists
  have := Φ.toHomeomorph.t2Space
  have := Φ.toHomeomorph.compactSpace
  have : ConnectedSpace (Manifold.OverHalfSpace 2 M) :=
    Φ.toHomeomorph.surjective.connectedSpace Φ.toHomeomorph.continuous
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨g, hg⟩ := exists_isOfType_connectedComponent_of_boundary_eq_empty oK
    ModelWithCorners.Boundaryless.boundary_eq_empty (Φ x)
  exact ⟨g, hg.of_homeomorph ((Homeomorph.setCongr
    (PreconnectedSpace.connectedComponent_eq_univ _)).trans
      ((Homeomorph.Set.univ _).trans Φ.toHomeomorph.symm))⟩

/-- On a closed surface with finitely many marked points a class has a periodic essential curve, in
the sense of `Canon.HasPeriodicCurve`, exactly when one of its positive powers is reducible, in the
sense of `Surface.Mod.IsReducible`. -/
theorem hasPeriodicCurve_iff (hP : P.Finite) (φ : Mod o P) :
    Canon.HasPeriodicCurve (Checks.FiniteMarking.modEquiv o hP φ) ↔
      ∃ m, 0 < m ∧ Mod.IsReducible (φ ^ m) := by
  constructor
  · intro h
    obtain ⟨m, hm, f, hf, c, hc, hfc⟩ := h.exists_image_eq hP.isClosed
    obtain ⟨f, rfl⟩ := (diffeoGroupEquivOther o P).surjective f
    exact ⟨m, hm, f, (Checks.FiniteMarking.modEquiv o hP).injective (by rw [map_pow, ← hf]; rfl),
      c.range, (isEssentialCurveSystem_range_iff hP c).2 hc, hfc⟩
  · rintro ⟨m, hm, h⟩
    obtain ⟨k, f, c, hk, hf, hc, hfc⟩ := Checks.KeptCurve.exists_pow_image_eq o hP h
    have hc' := (isEssentialCurveSystem_range_iff hP c).1 hc
    refine ⟨m * k, Nat.mul_pos hm hk, diffeoGroupEquivOther o P f, ?_, c, c, hc', hfc.symm,
      fun _ => c, c.contMDiff_toFun.comp contMDiff_snd, fun _ => ?_, rfl, rfl⟩
    · rw [pow_mul, ← map_pow, ← map_pow, ← hf]
      rfl
    · exact hc'.1.mono_right subset_union_left

/-- **The two definitions of pseudo-Anosov classes agree.** For every closed oriented surface with
finitely many marked points, a mapping class is pseudo-Anosov in the sense of
`Surface.Mod.IsPseudoAnosov` exactly when it is so in the sense of `Canon.IsPseudoAnosov`. Here
`Checks.FiniteMarking.modEquiv` is the isomorphism of the two mapping class groups that keeps the
diffeomorphism. -/
theorem isPseudoAnosov_iff (hP : P.Finite) (φ : Mod o P) :
    Canon.IsPseudoAnosov (Checks.FiniteMarking.modEquiv o hP φ) ↔ Mod.IsPseudoAnosov φ := by
  have hfin : IsOfFinOrder (Checks.FiniteMarking.modEquiv o hP φ) ↔ Mod.IsPeriodic φ := by
    rw [Mod.isPeriodic_iff_isOfFinOrder]
    exact Injective.isOfFinOrder_iff (f := (Checks.FiniteMarking.modEquiv o hP).toMonoidHom)
      (Checks.FiniteMarking.modEquiv o hP).injective
  unfold Canon.IsPseudoAnosov
  rw [hfin, hasPeriodicCurve_iff]
  constructor
  · rintro ⟨⟨-, -, hM, -, -, -⟩, hper, hred⟩
    obtain ⟨g, hg⟩ := exists_isOfType o
    exact ⟨⟨g, 0, 0, hg⟩, hP, by simp [ModelWithCorners.interior_eq_univ],
      fun h => hred ⟨1, one_pos, by rwa [pow_one]⟩, hper⟩
  · rintro ⟨⟨g, n, p, hM⟩, -, -, hred, hper⟩
    have := hM.connectedSpace
    obtain ⟨g, hM⟩ := exists_isOfType o
    exact ⟨⟨‹_›, ‹_›, ‹_›, finrank_euclideanSpace_fin, hP, by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
      exact disjoint_empty P⟩, hper, fun ⟨m, hm, h⟩ =>
        (isReducible_or_isPeriodic_of_pow hM hP hm h).elim hred hper⟩

end Published.Links.PseudoAnosov
