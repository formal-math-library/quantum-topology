import Canon.Lemmas.Supplements.HeegaardFloer.ManifoldDegrees
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Proofs.OfDegree.Handles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Proofs.OfDegree.SingleGenerator

/-!
# The absolute grading of a degree with the laws

A rational degree of the generators of pointed diagrams that the moves keep, with the laws of two-
and one-handles, read on the pointed diagrams of diagrams with analytic data, is an absolute
grading (Ozsváth and Szabó, *Holomorphic triangles and
invariants for smooth four-manifolds*, Theorem 7.1).  The clause of invariance also compares the
degrees of the zero class, so it asks that `HF⁺` of a torsion structure does not vanish.

## Main definitions

* `FloerTheory.AbsoluteGrading.gradingFamily δ`: the family of a degree.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.HasNonzeroPlus`: `HF⁺` of a torsion
  structure is not zero.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_isAbsoluteGrading`: the absolute
  grading. -/

open scoped Manifold ContDiff Polynomial

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

/-- The family of a degree: in positive genus the degree on the pointed diagram, zero in genus
zero. -/
def gradingFamily (δ : PointedDegree) : DegreeFamily :=
  fun _ _ _ _ _ _ _ D x =>
    if h : 0 < D.genus + 1 - 1 then δ (pointed D h) x else 0

/-- The family is the degree in positive genus. -/
theorem gradingFamily_eq (δ : PointedDegree) {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)
    (x : D.Generator) : gradingFamily δ D x = δ (pointed D hd) x :=
  dif_pos hd

/-- `HF⁺` of a torsion structure of a connected manifold is not zero at generic paths of an
admitted diagram. -/
def HasNonzeroPlus : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
    (s : Manifold.VectorFieldClass (𝓡 3) Y),
    HasTorsionChernClass o s → 0 < D.genus → D.IsAdmissibleFor .plus s →
      D.HoldsForGenericPath fun J : D.StructurePath =>
        ∃ h : D.homology J .plus (D.spinGenerators s), h ≠ 0

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- A non-zero `HF⁺` has a non-zero homogeneous class. -/
theorem exists_ne_zero_hasPlusDegree {deg : DegreeFamily} {D : AnalyticDiagram o}
    {s : Manifold.VectorFieldClass (𝓡 3) Y}
    (h0 : D.gradingIndeterminacy (D.spinGenerators s) = 0) {J : D.StructurePath}
    {M : D.Generator → ℤ} {a : ℚ} (hM : IsLiftedGrading deg D s M a)
    {h : D.homology J .plus (D.spinGenerators s)} (hne : h ≠ 0) :
    ∃ g q, g ≠ 0 ∧ HasPlusDegree deg D s J q g := by
  have := AnalyticBridge.finite_generator D
  obtain ⟨x₀, hx₀⟩ := nonempty_of_ne_zero hne
  have H := GradedTower.isGradedBy_levelCount J hM.1 h0
  by_contra! hall
  refine hne ?_
  clear hne
  obtain ⟨v, rfl⟩ := (GradedTower.isInternal_piece H Flavour.plus).surjective h
  induction v using DirectSum.induction_on with
  | zero => exact map_zero _
  | of k g =>
    rw [DirectSum.coeAddMonoidHom_of]
    by_contra hg
    exact hall g.1 (k + a) hg ((hasPlusDegree_iff h0 hx₀ hM _ _).2 ⟨k, g.2, rfl⟩)
  | add u v hu hv => exact (map_add _ u v).trans ((congrArg₂ (· + ·) hu hv).trans (add_zero _))

/-- **An absolute grading** from a degree with the laws of moves and handles. -/
theorem exists_isAbsoluteGrading {δ : PointedDegree} (hδ : IsMoveDegree δ)
    (htwo : HasTwoHandleLaw δ) (hone : HasOneHandleLaw δ) (hne : HasNonzeroPlus) :
    ∃ deg, IsAbsoluteGrading deg := by
  refine ⟨gradingFamily δ, Supplements.isAbsoluteGrading_of_hasInvariantDegrees
    (fun D s hg hs =>
      have hd : 0 < D.genus + 1 - 1 := by omega
      exists_isLiftedGrading_of_isGradedSet hδ hs (fun x _ => gradingFamily_eq δ D hd x)
        (isGradedSet_spinGenerators hs D hd))
    (fun Φ s s' D D' hΦ hcar hs hg hg' hD hD' => ?_)
    (fun D s hg hD =>
      holdsForGenericPath_hasPlusBottomZero hδ (hasSingleGeneratorValue hδ)
        (fun D hd x _ => gradingFamily_eq δ D hd x) D s hg hD)
    ⟨fun D D' s s' e h c n x y θ p ψ r F hs hs' hx hy hg hlow hc hp htri hθ hF hr => ?_,
      fun D D' s s' f a b x x₁ x₂ θ₁ θ₂ hs hs' hg hsum hx hx₁ hx₂ hne' hθ h₁ h₂ => ?_⟩⟩
  · have hd : 0 < D.genus + 1 - 1 := by omega
    have hd' : 0 < D'.genus + 1 - 1 := by omega
    have hgr := isGradedSet_spinGenerators hs D hd
    obtain ⟨M, a, hM⟩ := exists_isLiftedGrading_of_isGradedSet hδ hs
      (fun x _ => gradingFamily_eq δ D hd x) hgr
    have h0 := gradingIndeterminacy_eq_zero_of_isGradedSet hgr
    refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
      (hne D s hs hg hD) (holdsForGenericPath_exists_equiv_hasPlusDegree_iff hδ hΦ hcar hs D D'
        hd hd' (fun x _ => gradingFamily_eq δ D hd x) (fun x _ => gradingFamily_eq δ D' hd' x)
        hD hD')) fun J hJ => ?_
    obtain ⟨⟨h₁, hh₁⟩, hJ'⟩ := hJ
    refine AnalyticDiagram.holdsForGenericPath_mono hJ' fun J' hφ => ?_
    obtain ⟨φ, hφ⟩ := hφ
    obtain ⟨g, q₀, hg₀, hq₀⟩ := exists_ne_zero_hasPlusDegree h0 hM hh₁
    refine ⟨φ, fun q h => ?_⟩
    by_cases h' : h = 0
    · subst h'
      rw [map_zero]
      have hq₀' := (hφ q₀ g hg₀).1 hq₀
      constructor
      · rintro ⟨M₁, a₁, k, hM₁, -, rfl⟩
        obtain ⟨M₂, a₂, j, hM₂, -, hj⟩ := hq₀
        obtain ⟨M₃, a₃, i, hM₃, -, hi⟩ := hq₀'
        obtain ⟨x₀, hx₀⟩ := nonempty_of_ne_zero hg₀
        have e₁ := hM₁.2 x₀ hx₀
        have e₂ := hM₂.2 x₀ hx₀
        refine ⟨M₃, a₃, k + M₂ x₀ - M₁ x₀ - j + i, hM₃, AddSubgroup.zero_mem _, ?_⟩
        push_cast
        linarith
      · rintro ⟨M₁, a₁, k, hM₁, -, rfl⟩
        obtain ⟨M₂, a₂, j, hM₂, -, hj⟩ := hq₀
        obtain ⟨M₃, a₃, i, hM₃, -, hi⟩ := hq₀'
        obtain ⟨y₀, hy₀⟩ := nonempty_of_ne_zero
          (fun e => hg₀ (φ.map_eq_zero_iff.1 e) : φ g ≠ 0)
        have e₁ := hM₁.2 y₀ hy₀
        have e₃ := hM₃.2 y₀ hy₀
        refine ⟨M₂, a₂, k + M₃ y₀ - M₁ y₀ - i + j, hM₂, AddSubgroup.zero_mem _, ?_⟩
        push_cast
        linarith
    · exact hφ q h h'
  · have hd : 0 < D.genus + 1 - 1 := by omega
    have hd' : 0 < D'.genus + 1 - 1 := by omega
    rw [gradingFamily_eq δ D hd, gradingFamily_eq δ D' hd']
    exact sub_eq_triangleDegree hδ htwo D D' hd hd' e h c n x y θ p ψ r F
      (isTorsionAt_of_mem_spinGenerators hs D hd hx)
      (isTorsionAt_of_mem_spinGenerators hs' D' hd' hy) hlow hc hp htri hθ hF hr
  · have hd : 0 < D.genus + 1 - 1 := by omega
    have hd' : 0 < D'.genus + 1 - 1 := by have := hsum.1; omega
    rw [gradingFamily_eq δ D hd, gradingFamily_eq δ D' hd', gradingFamily_eq δ D' hd']
    exact hone D D' hd hd' f a b x x₁ x₂ θ₁ θ₂ hsum (isTorsionAt_of_mem_spinGenerators hs D hd hx)
      (isTorsionAt_of_mem_spinGenerators hs' D' hd' hx₁)
      (isTorsionAt_of_mem_spinGenerators hs' D' hd' hx₂) hne' hθ h₁ h₂

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
