/-
Realisations of a pair of systems of circles, and the exchange of the two.
-/
import Canon.Lemmas.FloerTheory.GradingAgreement.DualSpan
import Canon.Lemmas.FloerTheory.GradingAgreement.Swap
import Canon.Lemmas.FloerTheory.GradingDefect.Defect
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.IntersectionSymmetry

/-!
# Realised pairs of systems

A diagram realises two systems of circles on a pointed surface with a sign when a diffeomorphism
of the surfaces of that orientation sign carries them and the point to its two systems and its
basepoint.  The conjugate diagram realises the exchanged systems with the opposite sign, so the
vanishing of a defect at the realisations of a pair is that at those of the exchanged pair, and a
move of the first system follows from a move of the second.

## Main definitions

* `FloerTheory.GradingAgreement.IsAdmissiblePair a b z`: two transverse attaching systems with
  non-singular intersection matrix.
* `FloerTheory.GradingAgreement.IsRealisedBy a b z ε D`: `D` realises them with the sign `ε`.
* `FloerTheory.GradingAgreement.VanishesAt f a b z ε`, `VanishesSomewhere f a b z ε`: `f` is zero at
  all realisations, or at some.

## Main results

* `FloerTheory.GradingAgreement.vanishesAt_swap`, `vanishesSomewhere_swap`: the exchange.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis FloerTheory.GradingDefect

noncomputable section

namespace FloerTheory.GradingAgreement

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}

/-- The matrix of the exchanged systems is singular when that of the systems is. -/
theorem det_intersectionMatrix_swap_ne_zero {a b : Fin g → Circle → S}
    (h : (intersectionMatrix a b).det ≠ 0) : (intersectionMatrix b a).det ≠ 0 := by
  have e : intersectionMatrix b a = -(intersectionMatrix a b).transpose := by
    ext i j
    simpa using algebraicIntersection_swap (a j) (b i)
  rw [e, Matrix.det_neg, Matrix.det_transpose]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h

/-- Two systems of attaching circles off `z` that cross transversally with a non-singular matrix
of intersection numbers. -/
structure IsAdmissiblePair [RiemannSurface S] (a b : Fin g → Circle → S) (z : S) : Prop where
  /-- The first system attaches. -/
  lower : IsAttachingFamily a z
  /-- The second system attaches. -/
  upper : IsAttachingFamily b z
  /-- The systems cross transversally. -/
  transverse : IsTransversePair a b
  /-- The matrix is non-singular. -/
  det_ne_zero : (intersectionMatrix a b).det ≠ 0

/-- The exchanged pair is admissible. -/
theorem IsAdmissiblePair.symm [RiemannSurface S] {a b : Fin g → Circle → S} {z : S}
    (h : IsAdmissiblePair a b z) : IsAdmissiblePair b a z where
  lower := h.upper
  upper := h.lower
  transverse i j s t e := by
    rw [Reflection.crossingSign_swap]
    simpa using h.transverse j i t s e.symm
  det_ne_zero := det_intersectionMatrix_swap_ne_zero h.det_ne_zero

section Diagram

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- The diagram `D` of genus `g` realises the systems `a`, `b` and the point `z` with the sign `ε`:
a diffeomorphism of that orientation sign carries them to its two systems and its basepoint. -/
def IsRealisedBy (a b : Fin g → Circle → S) (z : S) (ε : ℝ) (D : AnalyticDiagram o) : Prop :=
  D.genus = g ∧ ∃ e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface,
    (∀ x, 0 < ε * (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) ∧
    range (fun i => range (e ∘ a i)) = range (range ∘ D.lower) ∧
    range (fun i => range (e ∘ b i)) = range (range ∘ D.upper) ∧
    e z = D.basepoint

omit [CompactSpace Y] in
/-- The conjugate diagram realises the exchanged pair with the opposite sign. -/
theorem IsRealisedBy.conjugate {a b : Fin g → Circle → S} {z : S} {ε : ℝ}
    {D : AnalyticDiagram o} (h : IsRealisedBy a b z ε D) :
    IsRealisedBy b a z (-ε) (conjugateDiagram D) := by
  obtain ⟨hg, e, he, hl, hu, hz⟩ := h
  obtain ⟨e', -, hdet, hlow, hup, hb⟩ := exists_diffeomorph_conjugateDiagram D e he
  refine ⟨hg, e', hdet, ?_, ?_, hb z hz⟩
  · ext A
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hu.subset ⟨i, rfl⟩
      exact ⟨j, (hlow j (b i) hj.symm).symm⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hu.symm.subset ⟨j, rfl⟩
      exact ⟨i, hlow j (b i) hi⟩
  · ext A
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hl.subset ⟨i, rfl⟩
      exact ⟨j, (hup j (a i) hj.symm).symm⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hl.symm.subset ⟨j, rfl⟩
      exact ⟨i, hup j (a i) hi⟩

end Diagram

variable (f : DegreeFamily)

/-- The family `f` vanishes at every realisation of the pair by a rational homology sphere. -/
def VanishesAt (a b : Fin g → Circle → S) (z : S) (ε : ℝ) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y}, Manifold3.IsRationalHomologySphere (𝓡 3) Y →
    ∀ D : AnalyticDiagram o, IsRealisedBy a b z ε D → ∀ t, ∀ x ∈ D.spinGenerators t, f D x = 0

/-- The family `f` vanishes at some realisation of the pair by a rational homology sphere. -/
def VanishesSomewhere (a b : Fin g → Circle → S) (z : S) (ε : ℝ) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y) (_ : IsManifold (𝓡 3) ∞ Y)
    (o : Manifold.Orientation (𝓡 3) Y) (D : AnalyticDiagram o),
    Manifold3.IsRationalHomologySphere (𝓡 3) Y ∧ IsRealisedBy a b z ε D ∧
      ∀ t, ∀ x ∈ D.spinGenerators t, f D x = 0

variable {f}

/-- **Exchange at all realisations.** -/
theorem vanishesAt_swap (hf : IsDefect f) (hg : 0 < g) {a b : Fin g → Circle → S} {z : S} {ε : ℝ}
    (h : VanishesAt f a b z ε) : VanishesAt f b a z (-ε) := by
  intro Y _ _ _ _ _ o hY D hD
  have hc : IsRealisedBy a b z ε (conjugateDiagram D) := neg_neg ε ▸ hD.conjugate
  exact (eq_zero_conjugateDiagram_iff hf hY D (hD.1 ▸ hg)).1 (h hY _ hc)

/-- **Exchange at some realisation.** -/
theorem vanishesSomewhere_swap (hf : IsDefect f) (hg : 0 < g) {a b : Fin g → Circle → S} {z : S}
    {ε : ℝ} (h : VanishesSomewhere f a b z ε) : VanishesSomewhere f b a z (-ε) := by
  obtain ⟨Y, _, _, _, _, _, o, D, hY, hD, hzero⟩ := h
  exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o,
    conjugateDiagram D, hY, hD.conjugate, (eq_zero_conjugateDiagram_iff hf hY D (hD.1 ▸ hg)).2 hzero⟩

end FloerTheory.GradingAgreement

end
