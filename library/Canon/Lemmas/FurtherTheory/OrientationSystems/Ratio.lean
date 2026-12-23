/-
The sign by which two systems of orientations of a diagram differ over a class of disks.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Domains
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Diagram

/-!
# The ratio of two systems of orientations

On a diagram of positive genus two systems of orientations differ over every class of disks by one
sign, their ratio.  Ratios multiply under juxtaposition and are one over constant domains, so the
ratio over a class from a generator to itself depends on its domain up to a constant only, and is
the same at all generators that are joined by disks.

## Main definitions

* `FurtherTheory.OrientationSystems.ratio or or₂ φ`: the ratio over the class `φ`.

## Main results

* `FurtherTheory.OrientationSystems.ratio_juxtapose`: ratios multiply.
* `FurtherTheory.OrientationSystems.ratio_eq_of_isDomain`: the ratio is read off the domain.
* `FurtherTheory.OrientationSystems.exists_class_of_isPeriodicDomain`: every periodic domain is,
  up to a constant, the domain of a class at every generator.
-/

open Set HeegaardFloer HeegaardFloer.WhitneyPath FloerAnalysis FloerAnalysis.Orientation Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.OrientationSystems

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}

variable (D) in
/-- The homotopy classes of Whitney disks of the diagram from `x` to `y`. -/
abbrev DiskClass (x y : D.Generator) :=
  WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y

variable (D) in
/-- The points of the surface off the curves of the diagram. -/
abbrev offDiagram : Set D.Surface := offCurves (range ∘ D.lower) (range ∘ D.upper)

variable (D) in
/-- The function `f` is a periodic domain of the diagram, zero at its basepoint. -/
abbrev IsPeriodic (f : D.Surface → ℤ) : Prop :=
  IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) {D.basepoint} f

/-- The basepoint lies off the curves. -/
theorem basepoint_mem : D.basepoint ∈ offDiagram D := by
  have h := fun j => DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
    (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ : Fin 1 => D.basepoint) (fun _ => rfl) 0 j
  simp only [offDiagram, offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or,
    not_exists]
  exact ⟨fun j => (h j).1, fun j => (h j).2⟩

/-- The domain of a class from a generator to itself, less its value at the basepoint, is
periodic. -/
theorem isPeriodic_sub {x : D.Generator} {φ : DiskClass D x x} {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) :
    IsPeriodic D fun p => f p - f D.basepoint := by
  have : T2Space D.Surface := D.isDiagram.complexStructure.isEmbedding.t2Space
  obtain ⟨ha, hb, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  exact hf.isPeriodicDomain_sub_const (fun k => (isCompact_range (ha.continuous k)).isClosed)
    (fun k => (isCompact_range (hb.continuous k)).isClosed)
    fun p hp => by rw [mem_singleton_iff.1 hp]

open Classical in
/-- The *ratio* of two systems of orientations over the class `φ`: the sign by which the second
differs from the first on every operator over the class. -/
def ratio (or or₂ : D.Orientations) {x y : D.Generator} (φ : DiskClass D x y) : ℤˣ :=
  if h : ∃ ε : ℤˣ, HasSignRatio or or₂ φ ε then h.choose else 1

variable (hg : 0 < D.genus) {or or₂ : D.Orientations} {x y z : D.Generator}
include hg

/-- The two systems differ by the ratio on every operator over the class. -/
theorem hasSignRatio_ratio (or or₂ : D.Orientations) (φ : DiskClass D x y) :
    HasSignRatio or or₂ φ (ratio or or₂ φ) := by
  have h := exists_hasSignRatio_of_analyticDiagram D hg or or₂ φ
  rw [ratio, dif_pos h]
  exact h.choose_spec

/-- One framed operator over the class determines the ratio. -/
theorem ratio_eq_of_sign {φ : DiskClass D x y} {J : D.StructurePath}
    {r : StripRep (D.genus + 1 - 1) D.SymProduct} {b : StripBorder (D.genus + 1 - 1)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (hr : r.IsOver φ)
    (hb : b.IsFraming (r.operator J) (stripSections (D.genus + 1 - 1))
      (stripTargets (D.genus + 1 - 1)) (stripForms (D.genus + 1 - 1))) {ε : ℤˣ}
    (h : CoherentOrientation.sign or₂ φ J r b = ε * CoherentOrientation.sign or φ J r b) :
    ratio or or₂ φ = ε :=
  (hasSignRatio_ratio hg or or₂ φ J r hJ hr).unique (isRatioAt_of_framing hJ hr hb h) hJ hr hb

/-- A sign by which the two systems differ over the class is their ratio. -/
theorem ratio_eq {φ : DiskClass D x y} {ε : ℤˣ} (h : HasSignRatio or or₂ φ ε) :
    ratio or or₂ φ = ε := by
  obtain ⟨J, r, b, hJ, hr, hb⟩ := exists_framed_operator D hg φ
  exact ratio_eq_of_sign hg hJ hr hb (h J r hJ hr b hb)

/-- **Ratios multiply** under juxtaposition. -/
theorem ratio_juxtapose (φ : DiskClass D x y) (ψ : DiskClass D y z) :
    ratio (x := x) (y := z) or or₂ (juxtapose φ ψ) = ratio or or₂ φ * ratio or or₂ ψ :=
  ratio_eq hg (hasSignRatio_juxtapose_of_analyticDiagram D hg or or₂
    (hasSignRatio_ratio hg or or₂ φ) (hasSignRatio_ratio hg or or₂ ψ))

/-- **Two systems agree over constant domains**: such a class has a disk that is constant on the
boundary. -/
theorem ratio_eq_one {φ : DiskClass D x x} {f : D.Surface → ℤ} {c : ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) (hc : ∀ p ∈ offDiagram D, f p = c) :
    ratio or or₂ φ = 1 := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have : Nonempty D.Surface := ⟨D.basepoint⟩
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨v, hv, huv, hbd⟩ := DomainDetermines.exists_homotopicWith_boundary_const ha hb hab hu
    (n := c) fun w hwa hwb => by
      have h := hasWindingAt_of_isDomain hu hf (w := w) hwa hwb
      rwa [hc w (by
        simp only [offDiagram, offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion,
          not_or, not_exists]
        exact ⟨hwa, hwb⟩)] at h
  have e : (Quot.mk _ ⟨u, hu⟩ : DiskClass D x x) = Quot.mk _ ⟨v, hv⟩ := Quot.sound huv
  rw [e]
  exact ratio_eq hg (hasSignRatio_one_of_analyticDiagram D hg or or₂ ⟨v, hv, rfl, hbd⟩)

/-- A class and its inverse have one ratio, and the domain of the inverse is the opposite. -/
theorem exists_inverse (φ : DiskClass D x y) : ∃ ψ : DiskClass D y x,
    (∀ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ (-f)) ∧
    ∀ or or₂ : D.Orientations, ratio or or₂ ψ = ratio or or₂ φ := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨ψ, -, -, hψ, -⟩ := exists_inverse_class ha hb hab x.2 y.2 φ
  refine ⟨ψ, hψ, fun or or₂ => ?_⟩
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have h : ratio or or₂ φ * ratio or or₂ ψ = 1 := by
    rw [← ratio_juxtapose hg]
    exact ratio_eq_one hg (c := 0) (isDomain_juxtapose x.2 y.2 x.2 hf (hψ f hf))
      fun p _ => add_neg_cancel _
  exact mul_left_cancel (h.trans (Int.units_mul_self _).symm)

/-- **The ratio is read off the domain**: over two classes from generators to themselves, joined by
a disk, whose domains differ by a constant it is the same. -/
theorem ratio_eq_of_isDomain (η : DiskClass D x y) {φ : DiskClass D x x} {ψ : DiskClass D y y}
    {f h : D.Surface → ℤ} {c : ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hh : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ h)
    (hc : ∀ p ∈ offDiagram D, f p = h p + c) : ratio or or₂ φ = ratio or or₂ ψ := by
  obtain ⟨k, hk⟩ := exists_isDomain η
  obtain ⟨η', hη', hηr⟩ := exists_inverse hg η
  obtain ⟨φ', hφ', hφr⟩ := exists_inverse hg φ
  have e : ratio or or₂ φ * (ratio or or₂ η * ratio or or₂ ψ * ratio or or₂ η) = 1 := by
    have h1 := ratio_eq_one hg (or := or) (or₂ := or₂) (c := -c)
      (isDomain_juxtapose x.2 x.2 x.2 (hφ' f hf) (isDomain_juxtapose x.2 y.2 x.2
        (isDomain_juxtapose x.2 y.2 y.2 hk hh) (hη' k hk))) fun p hp => by
          simp only [Pi.add_apply, Pi.neg_apply, hc p hp]
          ring
    rwa [ratio_juxtapose hg, ratio_juxtapose hg (y := y), ratio_juxtapose hg, hφr, hηr] at h1
  rw [mul_right_comm, Int.units_mul_self, one_mul] at e
  exact mul_right_cancel (e.trans (Int.units_mul_self _).symm)

/-- **Every periodic domain is the domain of a class**, up to a constant, at every generator; the
constant is zero unless the genus is one. -/
theorem exists_class_of_isPeriodicDomain (x : D.Generator) {f : D.Surface → ℤ}
    (hf : IsPeriodic D f) : ∃ (φ : DiskClass D x x) (c : ℤ), D.IsComparedClass x φ ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ fun p => f p + c := by
  rcases (show 1 ≤ D.genus + 1 - 1 by omega).eq_or_lt with hd | hd
  · obtain ⟨φ, c, h⟩ := PointedDiagram.exists_isDomain_add_of_isPeriodicDomain
      (D := AnalyticBridge.pointed D (by omega)) hd.symm x.2 hf
    exact ⟨φ, c, Or.inr (by omega), h⟩
  · obtain ⟨φ, h⟩ := PointedDiagram.exists_isDomain_of_isPeriodicDomain
      (D := AnalyticBridge.pointed D (by omega)) hd x hf
    refine ⟨φ, 0, Or.inl ?_, by simpa only [add_zero] using h⟩
    exact (h _ basepoint_mem 0).2 (hf.2.1 _ rfl).symm

end FurtherTheory.OrientationSystems
