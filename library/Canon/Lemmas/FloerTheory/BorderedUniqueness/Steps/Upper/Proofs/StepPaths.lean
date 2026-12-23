/-
Lemmas only: paths of a step and the differential on the second coordinate of its pairs.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.SplitQuotient
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Parameters
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Step
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Transfer
import Canon.Lemmas.FloerAnalysis.CONT.Deformation
import Canon.Lemmas.Sutured.PathClamp

/-!
# Paths of a step

A split path
of data is, on the interval, the scaled product of its right path for a cut-off, and has the same
neighbourhoods.  The second differential of a split quotient is unique, and two maps that act on
the second coordinate compose to a step map.

## Main results

* `FloerTheory.BorderedUniqueness.exists_cutoff_of_isPath`: the cut-off of a split path of data.
* `FloerTheory.BorderedUniqueness.eq_of_isSplitQuotient`: uniqueness.
* `FloerTheory.BorderedUniqueness.hasStepMap_of_halves`: the step map.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis FarFloer.Based
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {dL dR : ℕ}

/-- **The cut-off of a split path of data.** -/
theorem exists_cutoff_of_isPath {D : BasedDiagram} (e : D.d = dL + dR)
    (E : AnalyticData (D.recount e)) {O₁ O₂ C K : Set D.Surface} (hO₁ : IsOpen O₁)
    (hO₂ : IsOpen O₂) (hd : Disjoint O₁ O₂) (hCO : C ⊆ O₁) (hKO : K ⊆ O₂) (hC : IsClosed C)
    {V : Set (SymmetricProductSpace D.Surface dR)}
    (hV : SymmetricProductSpace.mk '' {p : Fin dR → D.Surface | ¬ Function.Injective p} ⊆ V)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : D.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : ∀ (p : D.Surface) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {J : EndomorphismPath 𝓘(ℝ, Fin dR → ℂ) (SymmetricProductSpace D.Surface dR)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    (hJK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : SymmetricProductSpace D.Surface dR,
      (∃ p ∈ points y, p ∉ K) → ∀ v : Fin dR → ℂ, J s y v = Complex.I • v)
    {U : Set (SymmetricProductSpace D.Surface dL)} (hU : IsOpen U)
    {P : EndomorphismPath 𝓘(ℝ, Fin (dL + dR) → ℂ) (SymmetricProductSpace D.Surface (dL + dR))}
    (hP : E.IsPath P) (hsplit : IsScaledSplit C K J U P)
    (hMU : {x : SymmetricProductSpace D.Surface dL |
      x ∈ SymmetricProductSpace.mk '' {p : Fin dL → D.Surface | ¬ Function.Injective p} ∨
        ∃ p ∈ points x, p ∈ E.marked ∨ p ∉ interior C} ⊆ U) :
    ∃ (χ : SymmetricProductSpace D.Surface dL → ℝ) (V₁ : Set (SymmetricProductSpace D.Surface dL)),
      ContMDiff 𝓘(ℝ, Fin dL → ℂ) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∉ U, χ x = 1) ∧ IsOpen V₁ ∧
      SymmetricProductSpace.mk '' {p : Fin dL → D.Surface | ¬ Function.Injective p} ⊆ V₁ ∧
      (∀ x, (∃ p ∈ points x, p ∉ C) → x ∈ V₁) ∧
      (∀ x, (∃ p ∈ points x, p ∈ E.marked) → x ∈ V₁) ∧ (∀ x ∈ V₁, χ x = 0) ∧
      E.IsPath (blockPath hO₁ hO₂ hd χ J) ∧ 𝓝 (blockPath hO₁ hO₂ hd χ J) = 𝓝 P := by
  obtain ⟨hBf, -, hEo, hEd, hEB, -, -⟩ := E.isData
  obtain ⟨χ, V₁, hχ, hI, hχ1, hV₁, hV₁d, hV₁C, hV₁M, hχ0, h⟩ :=
    exists_cutoff_of_isScaledSplit hO₁ hO₂ hd hCO hKO hJK hV hg hJ hC hU hsplit hBf.isClosed hMU
      hEo hEd (fun z ⟨p, hp, hpM⟩ => by
        obtain ⟨r, rfl⟩ := SymmetricProductSpace.mk_surjective z
        obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
        exact hEB ⟨r, ⟨k, hpM⟩, rfl⟩) hP.2.1
  exact ⟨χ, V₁, hχ, hI, hχ1, hV₁, hV₁d, hV₁C, hV₁M, hχ0,
    IsNearlySymmetricPathFor.congr hP fun s hs => (h s hs).symm,
    nhds_eq_of_eqOn_Icc fun s hs => (h s hs).symm⟩

section Quotient

variable {A Y X : Type*} [DecidableEq A] [DecidableEq Y] {s : A → ZMod 2} {t : Y → ZMod 2}
  {e : {p : A × Y // s p.1 = t p.2} → X} {d : Matrix X X (ZMod 2)} {dA : Matrix A A (ZMod 2)}
  {dR dR' : Matrix Y Y (ZMod 2)}

/-- **Uniqueness of the second differential.** -/
theorem eq_of_isSplitQuotient (hR : IsIdemCompatible t t dR) (hR' : IsIdemCompatible t t dR')
    (h : IsSplitQuotient e d dA dR) (h' : IsSplitQuotient e d dA dR')
    (hsur : ∀ y, ∃ a, s a = t y) : dR = dR' := by
  ext y y'
  by_cases hy : t y = t y'
  · obtain ⟨a, ha⟩ := hsur y
    have := (h.2.2 ⟨(a, y), ha⟩ ⟨(a, y'), ha.trans hy⟩).symm.trans
      (h'.2.2 ⟨(a, y), ha⟩ ⟨(a, y'), ha.trans hy⟩)
    simpa using this
  · rw [hR y y' hy, hR' y y' hy]

/-- **The step map of two halves**, read at numberings that differ by equivalences at the ends. -/
theorem hasStepMap_of_halves {A Y Y₁ Y₂ X X₂ Z Z₁ Z₂ : Type*} [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] [Fintype Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype X]
    [Fintype X₂] [Fintype Z] [Fintype Z₁] [Fintype Z₂] {s : A → ZMod 2} {t : Y → ZMod 2}
    {t₁ : Y₁ → ZMod 2} {t₂ : Y₂ → ZMod 2} {e : {p : A × Y // s p.1 = t p.2} → X}
    {e₁ : {p : A × Y₁ // s p.1 = t₁ p.2} → Z₁} {e₂ : {p : A × Y₂ // s p.1 = t₂ p.2} → X₂}
    (γ : X ≃ Z) (γ₂ : X₂ ≃ Z₂) (he₁ : Function.Injective e₁) {d : Matrix X X (ZMod 2)}
    {d₂ : Matrix X₂ X₂ (ZMod 2)} {D : Matrix Z Z (ZMod 2)} {D₁ : Matrix Z₁ Z₁ (ZMod 2)}
    {D₂ : Matrix Z₂ Z₂ (ZMod 2)} (hd : d = D.submatrix γ γ) (hd₂ : d₂ = D₂.submatrix γ₂ γ₂)
    (hsq : d * d = 0) (hsq₂ : d₂ * d₂ = 0) {dA : Matrix A A (ZMod 2)} {dR : Matrix Y Y (ZMod 2)}
    {dR₂ : Matrix Y₂ Y₂ (ZMod 2)} (hR : IsIdemCompatible t t dR)
    (hR₂ : IsIdemCompatible t₂ t₂ dR₂) (hq : IsSplitQuotient e d dA dR)
    (hq₂ : IsSplitQuotient e₂ d₂ dA dR₂) (hsur : ∀ y, ∃ a, s a = t y)
    {F : Matrix Z Z₁ (ZMod 2)} {F' : Matrix Z₁ Z₂ (ZMod 2)} {G : Matrix Y Y₁ (ZMod 2)}
    {G' : Matrix Y₁ Y₂ (ZMod 2)} (hG : IsIdemCompatible t t₁ G)
    (hG' : IsIdemCompatible t₁ t₂ G') (hF : D * F = F * D₁) (hF' : D₁ * F' = F' * D₂)
    (hout : ∀ x, x ∉ Set.range (γ ∘ e) → ∀ q, F x (e₁ q) = 0)
    (hblock : ∀ p q, F (γ (e p)) (e₁ q) = if p.1.1 = q.1.1 then G p.1.2 q.1.2 else 0)
    (hout' : ∀ x, x ∉ Set.range e₁ → ∀ q, F' x (γ₂ (e₂ q)) = 0)
    (hblock' : ∀ p q, F' (e₁ p) (γ₂ (e₂ q)) = if p.1.1 = q.1.1 then G' p.1.2 q.1.2 else 0)
    (hequiv : dR * dR = 0 → dR₂ * dR₂ = 0 → dR * (G * G') = (G * G') * dR₂ →
      IsMatrixEquivalence t dR t₂ dR₂ (G * G')) :
    HasStepMap e e₂ d d₂ dA := by
  obtain ⟨hout, hblock, hGG⟩ :=
    actsOnSecond_mul (e := γ ∘ e) (e'' := γ₂ ∘ e₂) he₁ hG hG' hout hblock hout' hblock'
  refine ⟨hsq, hsq₂, fun dR' hR' hq' => ?_⟩
  obtain rfl : dR' = dR := eq_of_isSplitQuotient hR' hR hq' hq hsur
  refine ⟨dR₂, (F * F').submatrix γ γ₂, G * G', hR₂, hq₂, hGG, ?_, fun x hx q => ?_,
    fun p q => hblock p q, hequiv⟩
  · rw [hd, hd₂, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_assoc, hF,
      Matrix.mul_assoc, hF', ← Matrix.mul_assoc]
  · exact hout (γ x) (fun ⟨p, hp⟩ => hx ⟨p, γ.injective hp⟩) q

end Quotient

end FloerTheory.BorderedUniqueness
