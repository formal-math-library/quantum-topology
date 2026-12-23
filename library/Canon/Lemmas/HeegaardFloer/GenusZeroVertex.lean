/-
The diagram of genus zero of the three-sphere as a vertex of the system of its based manifold.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FloerAnalysis.Naturality.GenusZeroPaths
import Canon.HeegaardFloer.RelativeGrading
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram
import Canon.Lemmas.HeegaardFloer.SphereSpinClass
import Canon.Lemmas.HeegaardFloer.PointModel

/-!
# A vertex of genus zero

The three-sphere, based at the basepoint of its diagram of genus zero, has for the minus flavour
a vertex on that diagram.  It has a generator, and
every integer function on its generators is a relative grading.  A diagram of genus zero has no
class of index one, so its differential vanishes in every flavour.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer.SphereDiagram

open FloerAnalysis

/-- Between generators of a diagram without circles every function is a relative grading. -/
theorem isRelativeGrading_analyticDiagram (G : Set analyticDiagram.Generator)
    (M : analyticDiagram.Generator → ℤ) : analyticDiagram.IsRelativeGrading G M := by
  intro x hx y _ φ μ n hμ hn
  obtain rfl : x = y := Subtype.ext ((subsingleton_symmetricProduct (OnePoint ℂ)).elim _ _)
  rw [sub_self]
  refine (Int.modEq_zero_iff_dvd.2 ?_).symm
  refine Int.natAbs_dvd.2 ((Submodule.IsPrincipal.mem_iff_generator_dvd _).1 ?_)
  exact Ideal.subset_span ⟨x, hx, φ, μ, n, hμ, hn, rfl⟩

/-- The generator of the diagram has the class of the first field of the quaternion frame. -/
theorem spinGenerators_nonempty :
    (analyticDiagram.spinGenerators (Manifold.VectorFieldClass.mk _
      Manifold3.isRelativeVectorField_quatFrame_single)).Nonempty := by
  have hsub := subsingleton_symmetricProduct (OnePoint ℂ)
  let x₀ : analyticDiagram.Generator := ⟨SymmetricProductSpace.mk fun k => k.elim0,
    ⟨fun k => k.elim0, fun k => k.elim0, hsub.elim _ _⟩,
    ⟨fun k => k.elim0, fun k => k.elim0, hsub.elim _ _⟩⟩
  refine ⟨x₀, fun k => k.elim0, hsub.elim _ _, ?_⟩
  have hb : SpinClassSanity.basepoint = embed ((0 : ℂ) : OnePoint ℂ) := by
    rw [embed_zero]
    refine Subtype.ext ?_
    rw [coe_wPt]
    ext i
    fin_cases i <;> simp [SpinClassSanity.basepoint, SpinClassSanity.pole]
  have h := SpinClassSanity.sphere_isGeneratorSpinClass
    (fun i => analyticDiagram.inclusion ∘ analyticDiagram.lower i)
    (fun i => analyticDiagram.inclusion ∘ analyticDiagram.upper i)
    (analyticDiagram.inclusion ∘ fun k : Fin 0 => k.elim0)
    (c := fun _ => EuclideanSpace.single 0 (1 : ℝ)) continuous_const (fun _ => by simp)
    Manifold3.isRelativeVectorField_quatFrame_single
  rw [show SpinClassSanity.upperHemisphere = Manifold3.UnknotDiagram.lower from
      Set.ext fun x => by
        simp [SpinClassSanity.upperHemisphere, Manifold3.UnknotDiagram.lower,
          EuclideanSpace.inner_single_right],
    show SpinClassSanity.lowerHemisphere = Manifold3.UnknotDiagram.upper from
      Set.ext fun x => by
        simp [SpinClassSanity.lowerHemisphere, Manifold3.UnknotDiagram.upper,
          EuclideanSpace.inner_single_right], hb] at h
  exact h

/-- Without circles no class has index one, so the differential of every flavour vanishes. -/
theorem levelDifferential_levelCount_eq_zero {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) (hD : D.genus = 0)
    (J : D.StructurePath) (G : Set D.Generator) (L : Set ℤ) :
    levelDifferential (fun x y : G => levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint J x.1.1 y.1.1) L = 0 := by
  have key : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
      (m : ℕ), m = 0 → ∀ (a b : Fin m → Set S) (u v : SymmetricProductSpace S m)
      (φ : WhitneyClass (torus a) (torus b) u v),
      ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 := by
    rintro S _ _ _ _ _ rfl a b u v φ h
    have := subsingleton_symmetricProduct S
    exact one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).mp h)
  have hc : (fun (x y : G) => levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint J x.1.1 y.1.1) = fun _ _ _ => 0 := by
    funext x y k
    unfold levelCount
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
        key D.Surface _ (by omega) _ _ _ _ φ h.1
  rw [hc]
  exact Finsupp.lhom_ext fun p r => by simp [levelDifferential]

/-- A based three-sphere has a vertex of genus zero with a generator, on which every integer
function is a relative grading. -/
theorem exists_vertex :
    ∃ (X : BasedThreeManifold) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
      (n : FloerVertex X Flavour.minus s),
      n.diagram.genus = 0 ∧ (n.diagram.spinGenerators s).Nonempty ∧
        ∀ M, n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.connectedSpace
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  let X : BasedThreeManifold :=
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3
      basepoint := analyticDiagram.inclusion analyticDiagram.basepoint }
  let s : Manifold.VectorFieldClass (𝓡 3) X.carrier :=
    Manifold.VectorFieldClass.mk _ Manifold3.isRelativeVectorField_quatFrame_single
  have hsc := analyticDiagram.isDiagram.complexStructure
  have hp : IsPreconnected (Set.range analyticDiagram.inclusion) := by
    have : PreconnectedSpace analyticDiagram.Surface :=
      inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
    exact isPreconnected_range hsc.isEmbedding.continuous
  have hzero : ∀ φ : X.carrier → ℤ,
      Manifold3.IsPeriodicDomain (analyticDiagram.lowerBody ∩ analyticDiagram.upperBody)
        (Manifold3.circleSet fun i => analyticDiagram.inclusion ∘ analyticDiagram.lower i)
        (Manifold3.circleSet fun i => analyticDiagram.inclusion ∘ analyticDiagram.upper i)
        {analyticDiagram.inclusion analyticDiagram.basepoint} φ →
      ∀ y ∈ (analyticDiagram.lowerBody ∩ analyticDiagram.upperBody) \
        (Manifold3.circleSet (fun i => analyticDiagram.inclusion ∘ analyticDiagram.lower i) ∪
          Manifold3.circleSet fun i => analyticDiagram.inclusion ∘ analyticDiagram.upper i),
        φ y = 0 := by
    intro φ hφ y hy
    obtain ⟨hc, hb, -⟩ := hφ
    have hyr : y ∈ Set.range analyticDiagram.inclusion := hsc.range_eq ▸ hy.1
    have hoff : Set.range analyticDiagram.inclusion ⊆
        (analyticDiagram.lowerBody ∩ analyticDiagram.upperBody) \
        (Manifold3.circleSet (fun i => analyticDiagram.inclusion ∘ analyticDiagram.lower i) ∪
          Manifold3.circleSet fun i => analyticDiagram.inclusion ∘ analyticDiagram.upper i) :=
      fun q hq => ⟨hsc.range_eq ▸ hq, by
      rintro (h | h) <;> obtain ⟨k, -⟩ := Set.mem_iUnion.1 h <;> exact k.elim0⟩
    have hmem := hp.subset_connectedComponentIn hyr hoff ⟨analyticDiagram.basepoint, rfl⟩
    rw [← hc _ hy _ hmem, hb _ rfl]
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero analyticDiagram rfl
  exact ⟨X, s, ⟨analyticDiagram, J, rfl,
    ⟨fun _ φ hφ ⟨y, hy, hne⟩ => absurd (hzero φ hφ y hy) hne,
      fun _ φ hφ ⟨y, hy, hne⟩ => absurd (hzero φ hφ y hy) hne⟩,
    hJ⟩,
    rfl, spinGenerators_nonempty, fun M => isRelativeGrading_analyticDiagram _ M⟩

end HeegaardFloer.SphereDiagram
