import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.TowerBottoms
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InvolutiveCobordism.Proofs.SpinClass

/-!
# Spreading integral degrees

Over an integral homology sphere there is one `Spin^c` structure, so all generators of a diagram
have degrees in one coset of the integers, the coset of the bottom of the tower.  The coset is
that of every diagram and of every diffeomorphic manifold, it is that of the integers for the
three-sphere, and a class of triangles of integral shift carries it to the other end of a
two-handle.

## Main definitions

* `FurtherProofs.InvolutiveCobordism.HasIntegralDegrees deg o`: all generators have integral
  degrees.

## Main results

* `FurtherProofs.InvolutiveCobordism.HasIntegralDegrees.of_exists`: one generator suffices.
* `FurtherProofs.InvolutiveCobordism.HasIntegralDegrees.of_diffeomorph_sphere`: the three-sphere.
* `FurtherProofs.InvolutiveCobordism.HasIntegralDegrees.of_triangle`: along a two-handle.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
open FurtherProofs.DInvariant.FloerTheory FurtherProofs.DInvariant.FloerTheory.InvolutiveCobordism
open FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

variable {deg : DegreeFamily}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'}

/-- The degrees of all generators of all diagrams of positive genus are integers. -/
def HasIntegralDegrees (deg : DegreeFamily) (o : Manifold.Orientation (𝓡 3) Y) : Prop :=
  ∀ D : AnalyticDiagram o, 0 < D.genus → ∀ x, ∃ k : ℤ, deg D x = k

include o in
/-- An integral homology sphere has one class of fields. -/
theorem subsingleton_vectorFieldClass (h : Manifold3.IsIntegralHomologySphere (𝓡 3) Y) :
    Subsingleton (Manifold.VectorFieldClass (𝓡 3) Y) := by
  have : ConnectedSpace Y := h.2.2.2.2.1
  obtain ⟨w⟩ := (inferInstance : Nonempty Y)
  obtain ⟨u⟩ := nonempty_unique_spinClass ⟨Y, o, w⟩ h
  exact ⟨fun s t => (u.uniq s).trans (u.uniq t).symm⟩

/-- Every generator is in the one structure of an integral homology sphere. -/
theorem mem_spinGenerators (h : Manifold3.IsIntegralHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (t : Manifold.VectorFieldClass (𝓡 3) Y) (x : D.Generator) :
    x ∈ D.spinGenerators t := by
  obtain ⟨s, hs, -⟩ := SpinClass.existsUnique_mem_spinGenerators D x
  have := subsingleton_vectorFieldClass (o := o) h
  rwa [Subsingleton.elim t s]

/-- The bottom of the tower is an integer when the degrees of the generators are. -/
theorem exists_int_of_hasBottom {D : AnalyticDiagram o} {t : Manifold.VectorFieldClass (𝓡 3) Y}
    {J : D.StructurePath} {d : ℚ} (hd : CorrectionTerm.HasTowerBottom deg D t J d) :
    ∀ x ∈ D.spinGenerators t, ((∃ k : ℤ, deg D x = k) ↔ ∃ k : ℤ, d = k) := by
  intro x hx
  obtain ⟨M, a, hM, ⟨⟨k, g, -, -, -, rfl⟩, -⟩⟩ := hd
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨k + j - M x, ?_⟩
    have := hM.2 x hx
    push_cast
    linarith
  · rintro ⟨j, hj⟩
    refine ⟨M x + j - k, ?_⟩
    have := hM.2 x hx
    push_cast at hj ⊢
    linarith

/-- **One integral degree makes all degrees integral**, on every diagram of every manifold
diffeomorphic to an integral homology sphere with orientation. -/
theorem HasIntegralDegrees.of_exists_diffeomorph (hdeg : IsAbsoluteGrading deg)
    (h : Manifold3.IsIntegralHomologySphere (𝓡 3) Y)
    (h' : Manifold3.IsIntegralHomologySphere (𝓡 3) Y') (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y')
    (hΦ : o.Preserves o' Φ) {D : AnalyticDiagram o} (hg : 0 < D.genus) {x : D.Generator} {k : ℤ}
    (hx : deg D x = k) : HasIntegralDegrees deg o' := by
  intro D' hg' y
  have hY := isRationalHomologySphere h
  have hY' := isRationalHomologySphere h'
  have : ConnectedSpace Y := hY.2.2.2.2.1
  have : ConnectedSpace Y' := hY'.2.2.2.2.1
  obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators D x
  obtain ⟨t', htt'⟩ := exists_isCarriedBy Φ t
  have hy := mem_spinGenerators h' D' t' y
  obtain ⟨d, hd⟩ := CorrectionTerm.exists_holdsForGenericPath_bottom hY hdeg D hg t
  obtain ⟨d', hd'⟩ := CorrectionTerm.exists_holdsForGenericPath_bottom hY' hdeg D' hg' t'
  obtain ⟨J, hJ, h₁⟩ := exists_path D (holdsForGenericPath_and D hd
    (hdeg.invariant Φ t t' D D' hΦ htt'
      (hasTorsionChernClass_of_isRationalHomologySphere o hY t) hg hg'
      (RationalGrading.isAdmissibleFor hY D .plus t)
      (RationalGrading.isAdmissibleFor hY' D' .plus t')))
  obtain ⟨J', hJ', φ, hφ⟩ := exists_path D' (holdsForGenericPath_and D' hd' h₁)
  refine (exists_int_of_hasBottom hJ' y hy).2 ?_
  rw [← CorrectionTerm.HasTowerBottom.congr hY hY' hg hg' ⟨φ, hφ⟩ hJ hJ']
  exact (exists_int_of_hasBottom hJ x ht).1 ⟨k, hx⟩

/-- One generator with an integral degree suffices. -/
theorem HasIntegralDegrees.of_exists (hdeg : IsAbsoluteGrading deg)
    (h : Manifold3.IsIntegralHomologySphere (𝓡 3) Y) {D : AnalyticDiagram o} (hg : 0 < D.genus)
    {x : D.Generator} {k : ℤ} (hx : deg D x = k) : HasIntegralDegrees deg o :=
  .of_exists_diffeomorph hdeg h h (Diffeomorph.refl (𝓡 3) Y ∞) o.preserves_diffeomorph_refl hg hx

/-- **The degrees on a manifold diffeomorphic to the three-sphere are integers.** -/
theorem HasIntegralDegrees.of_diffeomorph_sphere (hdeg : IsAbsoluteGrading deg)
    (h : Manifold3.IsIntegralHomologySphere (𝓡 3) Y)
    (hS : Manifold3.IsIntegralHomologySphere (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) :
    HasIntegralDegrees deg o := by
  have hQ := isRationalHomologySphere hS
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := hS.2.2.2.2.1
  have hc : ContMDiff (𝓡 3) (𝓡 3) 1 Φ := Φ.contMDiff.of_le (by exact_mod_cast le_top)
  have hb : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) Φ x) := fun x =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).bijective
  obtain ⟨D, hg, -⟩ := RationalGrading.exists_diagram (o.comap Φ hc hb) hQ
  obtain ⟨a, b, u, lab, -, -, -, -, -, hodd⟩ :=
    CrossingRing.exists_label_of_isRationalHomologySphere hQ D hg
  obtain ⟨x, -⟩ := Set.nonempty_of_ncard_ne_zero (hodd 0).pos.ne'
  obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators D x
  obtain ⟨J, ⟨g, -, M, a, k, hM, -, hzero⟩, -⟩ := exists_path D
    (hdeg.sphere D t hg (RationalGrading.isAdmissibleFor hQ D .plus t))
  refine .of_exists_diffeomorph hdeg hS h Φ
    (Manifold.Orientation.preserves_comap o Φ hc hb) hg (x := x) (k := M x - k) ?_
  rw [hM.2 x ht]
  push_cast
  linarith

/-- **A class of triangles of integral shift carries integral degrees.** -/
theorem HasIntegralDegrees.of_triangle (hdeg : IsAbsoluteGrading deg)
    (h : Manifold3.IsIntegralHomologySphere (𝓡 3) Y)
    (h' : Manifold3.IsIntegralHomologySphere (𝓡 3) Y')
    {D : AnalyticDiagram o} {D' : AnalyticDiagram o'} (hg : 0 < D.genus) (hg' : 0 < D'.genus)
    {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} (he : HasSameLowerHalf D D' e)
    {hD : D.genus + 1 - 1 = D'.genus + 1 - 1}
    {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    (hc : ∀ i u, c i u = e.symm (D'.upper (Fin.cast hD i) u)) {n : ℕ}
    (hT : IsTwoHandleTriple D.lower D.upper c D.basepoint n) {θ : D.SymProduct}
    (hθ : IsTopIntersectionPoint (range ∘ D.upper) (range ∘ c) D.basepoint θ)
    {x : D.Generator} {y : D'.Generator} {p : Fin (D.genus + 1 - 1) → D.Surface}
    (hp : SymmetricProductSpace.mk (fun i => e (p (Fin.cast hD.symm i))) = y.1)
    {ψ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (torus (range ∘ c))
      x.1 θ (SymmetricProductSpace.mk p)} {k F : ℤ}
    (hF : HasShiftedIndex D.basepoint ψ F) (hr : HasTriangleShift D.basepoint n ψ k) :
    HasIntegralDegrees deg o ↔ HasIntegralDegrees deg o' := by
  have hY := isRationalHomologySphere h
  have hY' := isRationalHomologySphere h'
  obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators D x
  obtain ⟨t', ht', -⟩ := SpinClass.existsUnique_mem_spinGenerators D' y
  have heq := hdeg.cobordisms.1 D D' t t' e hD c n x y θ p ψ k F
    (hasTorsionChernClass_of_isRationalHomologySphere o hY t)
    (hasTorsionChernClass_of_isRationalHomologySphere o' hY' t') ht ht' hg he hc hp hT hθ hF hr
  rw [triangleDegree] at heq
  constructor
  · intro hi
    obtain ⟨j, hj⟩ := hi D hg x
    refine .of_exists hdeg h' hg' (x := y) (k := j + k - F) ?_
    push_cast
    linarith
  · intro hi
    obtain ⟨j, hj⟩ := hi D' hg' y
    refine .of_exists hdeg h hg (x := x) (k := j - k + F) ?_
    push_cast
    linarith

end FurtherProofs.InvolutiveCobordism

end
