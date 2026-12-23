/-
Diagrams of rational homology spheres: admissibility, and relative gradings by the integers.
-/
import Canon.HeegaardFloer.RelativeGrading
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.DiagramPeriodic
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Rigid

/-!
# Diagrams of rational homology spheres

A diagram with one basepoint of a rational homology sphere has no periodic domain.  So it is
admissible for every flavour and every structure, the relative grading of any set of generators
has no indeterminacy, and one exists.

## Main results

* `FloerAnalysis.RationalGrading.isAdmissibleFor`.
* `FloerAnalysis.RationalGrading.gradingIndeterminacy_eq_zero`.
* `FloerAnalysis.RationalGrading.exists_isRelativeGrading`.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.RationalGrading

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **Every diagram of a rational homology sphere is admissible** for every flavour and every
`Spin^c` structure. -/
theorem isAdmissibleFor (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o)
    (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) Y) : D.IsAdmissibleFor f s := by
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have h0 : ∀ φ : Y → ℤ, Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (Manifold3.circleSet fun i => D.inclusion ∘ D.lower i)
      (Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) {D.inclusion D.basepoint} φ →
      ¬ ∃ y ∈ (D.lowerBody ∩ D.upperBody) \
        ((Manifold3.circleSet fun i => D.inclusion ∘ D.lower i) ∪
          Manifold3.circleSet fun i => D.inclusion ∘ D.upper i), φ y ≠ 0 := by
    rintro φ hφ ⟨y, hy, hne⟩
    exact hne (Diag.eq_zero_of_forall_isNull (Diag.isNull_of_isRationalHomologySphere hY)
      D.isDiagram.isPointed (Set.mem_singleton _) hφ y hy)
  exact ⟨fun _ φ hφ hne => absurd hne (h0 φ hφ), fun _ φ hφ hne => absurd hne (h0 φ hφ)⟩

omit [CompactSpace Y] in
/-- On the surface of a diagram of a rational homology sphere a periodic domain vanishes off the
circles. -/
theorem periodic_null (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o)
    (hg : 0 < D.genus + 1 - 1) (φ : D.Surface → ℤ)
    (hφ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (range (AnalyticBridge.pointed D hg).w) φ)
    (p : D.Surface) (hp : p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) :
    φ p = 0 := by
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  exact (PointedDiagram.isDiagramOf_ofComplex D.isDiagram hg (fun _ _ => ⟨rfl, rfl⟩)
    fun _ => rfl).eq_zero_of_forall_isNull rfl
      (Diag.isNull_of_isRationalHomologySphere hY) hφ p hp

omit [CompactSpace Y] in
/-- The number `μ - 2 n_z` of a class depends only on its ends. -/
theorem shiftedIndex_eq (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o)
    (hg : 0 < D.genus) {x y : D.Generator}
    {φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y} {μ μ' n n' : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hμ' : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ')
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n)
    (hn' : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ' n') :
    μ - 2 * n = μ' - 2 * n' := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have : Subsingleton (Fin (AnalyticBridge.pointed D hd).k) :=
    inferInstanceAs (Subsingleton (Fin 1))
  exact (PointedDiagram.rigid_of_periodic_null (AnalyticBridge.pointed D hd)
    (periodic_null hY D hd) ⟨0, Nat.one_pos⟩ ((AnalyticBridge.pointed D hd).w_notMem
      ⟨0, Nat.one_pos⟩)
    hμ hμ' hn hn' hn hn').1

omit [CompactSpace Y] in
/-- The circles of a diagram with analytic data form two crossing families of curves. -/
theorem crossing_families (D : AnalyticDiagram o) :
    CurveFamily.IsCurveFamily D.lower ∧ CurveFamily.IsCurveFamily D.upper ∧
      CurveFamily.Crosses D.lower D.upper :=
  DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower) (b := D.upper)
    fun _ _ => ⟨rfl, rfl⟩

omit [CompactSpace Y] in
/-- The basepoint is off the circles. -/
theorem basepoint_mem_offCurves (D : AnalyticDiagram o) :
    D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
  exact ⟨fun i => (DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
      (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ : Fin 1 => D.basepoint) (fun _ => rfl) 0 i).1,
    fun i => (DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
      (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ : Fin 1 => D.basepoint) (fun _ => rfl) 0 i).2⟩

omit [CompactSpace Y] in
/-- **No indeterminacy.**  The relative grading of a diagram of positive genus of a rational
homology sphere is by the integers. -/
theorem gradingIndeterminacy_eq_zero (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus) (G : Set D.Generator) :
    D.gradingIndeterminacy G = 0 := by
  obtain ⟨ha, hb, hab⟩ := crossing_families D
  have hw := basepoint_mem_offCurves D
  unfold AnalyticDiagram.gradingIndeterminacy gradingIndeterminacyModel
  rw [Int.natAbs_eq_zero, ← Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero, eq_bot_iff,
    Ideal.span_le]
  rintro k ⟨x, -, ψ, μ, n, hμ, hn, rfl⟩
  have h := shiftedIndex_eq hY D hg (x := x) (y := x) hμ
    ((isMaslovIndex_juxtapose ha hb hab x.2 x.2 x.2 hμ hμ _).2 rfl) hn
    (isClassMultiplicity_juxtapose hw x.2 x.2 x.2 hn hn)
  simp only [SetLike.mem_coe, Submodule.mem_bot]
  linarith

omit [CompactSpace Y] in
/-- **Relative gradings exist** on the generators of a diagram of positive genus of a rational
homology sphere. -/
theorem exists_isRelativeGrading (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus) :
    ∃ M : D.Generator → ℤ, ∀ G, D.IsRelativeGrading G M := by
  classical
  obtain ⟨ha, hb, hab⟩ := crossing_families D
  have hw := basepoint_mem_offCurves D
  let r : Setoid D.Generator :=
    ⟨fun x y => Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) y),
      ⟨fun x => ⟨(WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _)⟩,
        fun {x y} ⟨φ⟩ => ⟨(exists_inverse_class ha hb hab x.2 y.2 φ).choose⟩,
        fun ⟨φ⟩ ⟨ψ⟩ => ⟨juxtapose φ ψ⟩⟩⟩
  let rep : D.Generator → D.Generator := fun x => (Quotient.mk r x).out
  have hrep : ∀ x, r x (rep x) := fun x =>
    r.symm (Quotient.exact (Quotient.out_eq (Quotient.mk r x)))
  have ψ' := fun x => (hrep x).some
  choose μ₀ hμ₀ using fun x =>
    (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab (ψ' x)).exists
  obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves hw
  choose n₀ hn₀ using fun x => CLS.exists_hasClassMultiplicity hwa hwb (ψ' x)
  refine ⟨fun x => μ₀ x - 2 * n₀ x, fun G x _ y _ φ μ n hμ hn => ?_⟩
  rw [show gradingIndeterminacyModel SymmetricProductSpace.mk (range ∘ D.lower)
    (range ∘ D.upper) D.basepoint G = 0 from gradingIndeterminacy_eq_zero hY D hg G,
    Nat.cast_zero, Int.modEq_zero_iff]
  have he : rep x = rep y := congrArg Quotient.out (Quotient.sound (s := r) ⟨φ⟩)
  suffices ∀ z (χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (y : D.SymProduct) z.1) (ν m : ℤ), z = rep x →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ ν →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint χ m →
      μ₀ x - 2 * n₀ x = μ - 2 * n + (ν - 2 * m) by
    have := this (rep y) (ψ' y) _ _ he.symm (hμ₀ y) (hn₀ y)
    linarith
  rintro z χ ν m rfl hν hm
  have h := shiftedIndex_eq hY D hg (hμ₀ x)
    ((isMaslovIndex_juxtapose ha hb hab x.2 y.2 (rep x).2 hμ hν _).2 rfl) (hn₀ x)
    (isClassMultiplicity_juxtapose hw x.2 y.2 (rep x).2 hn hm)
  linarith

end FurtherProofs.RationalSurgery.FloerAnalysis.RationalGrading

end
