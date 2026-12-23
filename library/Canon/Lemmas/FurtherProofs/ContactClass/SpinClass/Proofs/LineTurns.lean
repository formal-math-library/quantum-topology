/-
The turns of fields across the pages along the lines of the bands of an open book.
-/
import Canon.Lemmas.EulerStructure.Homologous
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.BookBands
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.BookField
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.Proofs.FrameSign

/-!
# Turns along the lines of the bands

A lift to spinors of a field across the pages, over the half of the open book swept by the turned
page, turns zero times against the velocity of the lines of the bands.

## Main results

* `FurtherProofs.ContactClass.IsBookField.isRelativeVectorField`
* `FurtherProofs.ContactClass.IsBookField.winds_line`: the turns.
-/

open Set Function Filter PoleDegree FloerAnalysis.SpinClass HeegaardFloer Manifold3
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace FurtherProofs.ContactClass.IsBookField

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {θ : M → ℂ}
  {u : ∀ q : M, TangentSpace (𝓡 3) q} (hu : IsBookField L θ u)
include hu

omit [IsManifold (𝓡 3) ∞ M] in
/-- Along the field the angle changes. -/
theorem mfderiv_ne_zero {q : M} (hq : q ∉ ⋃ i, range (L i)) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ q (u q) ≠ 0 := fun e => by
  have h : 0 < ((starRingEnd ℂ) (θ q) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ q (u q))).im :=
    hu.pos q hq
  rw [show (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ q (u q)) = 0 from e, mul_zero] at h
  exact lt_irrefl _ h

omit [IsManifold (𝓡 3) ∞ M] in
/-- The field has no zeros. -/
theorem ne_zero (q : M) : u q ≠ 0 := fun e => by
  by_cases hq : q ∈ ⋃ i, range (L i)
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨a, ha, ha'⟩ := hu.core i t
    exact L.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring
      ((smul_eq_zero.1 (ha'.symm.trans e)).resolve_left ha.ne'))
  · exact hu.mfderiv_ne_zero hq (by rw [e, map_zero])

/-- A continuous field across the pages has a class. -/
theorem isRelativeVectorField
    (hc : Continuous fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u := by
  refine ⟨hc, hu.ne_zero, fun q hq => ?_⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq
  exact absurd hq (notMem_empty q)

omit [IsManifold (𝓡 3) ∞ M] in
/-- On the binding the field is a positive multiple of the direction of the core. -/
theorem exists_tubeFrame (E : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ) (T : Knot.Tube L)
    (i : Fin n) (t : ℝ) : ∃ a : ℝ, 0 < a ∧
      E (T i (t, 0)) (u (T i (t, 0))) = a • tubeFrame E T i t (1, 0) := by
  obtain ⟨a, ha, ha'⟩ := hu.core i t
  have key : ∀ q, q = L i t → ∀ X : EuclideanSpace ℝ (Fin 3),
      X = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ) → E q (u q) = a • E q X := by
    rintro q rfl X rfl
    rw [ha']
    exact map_smul _ _ _
  exact ⟨a, ha, key _ (T.core i t) _ (mfderiv_core T i t)⟩

variable {o : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {κ : Type*} {δ : ℝ} {F : κ → ℝ × ℝ → M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **The turns along the lines.** -/
theorem winds_line [ConnectedSpace M]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hθ : ∀ x ∉ ⋃ i, range (L i), MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) θ x)
    (hT : T.PreservesOrientation o)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)
    (hH : IsContactDiagram.IsPageTurn L θ fun t => (H t).toHomeomorph)
    (hHT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
      H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2))
    (h : FarFloer.Contact.IsStripSystem θ T δ F) {ε a : ℝ} (hε : ε = 1 ∨ ε = -1) (ha : ε * π = a)
    (hK : IsHalfTurn θ T (H a)) {s : M → ℂ × ℂ}
    (hs : ContinuousOn s {q | q ∈ ⋃ i, range (L i) ∨ ε * (θ q).im ≤ 0})
    (hsu : ∀ q ∈ {q | q ∈ ⋃ i, range (L i) ∨ ε * (θ q).im ≤ 0},
      IsSpinor (frameMap he q (u q)) (s q) ∧ s q ≠ 0) (i : κ) (v : ℝ) :
    Winds (fun x => normal (s (turnBand (F i) (H a) (x, v)))
      (frameVel (fun q => frameMap he q) (fun x => turnBand (F i) (H a) (x, v)) x)) 0 := by
  obtain ⟨σ, hσ1, hσ⟩ := exists_tubeSign he hT
  refine (isDoubledArc_turnBand h ha hK i v).winds_zero hε hHs hH hHT hθ (continuous_frameMap he)
    (injective_frameMap he) (fun x hx => hu.mfderiv_ne_zero hx)
    (hu.exists_tubeFrame (fun q => frameMap he q) T) hσ1 (fun i t _ => hσ i t) hs hsu
    fun t ht τ hτ => ?_
  obtain ⟨-, -, hfix, hang⟩ := hH
  have hmem : turnBand (F i) (H a) (t, v) ∈ ⋃ i, range (L i) ∨
      turnBand (F i) (H a) (t, v) ∉ ⋃ i, range (L i) ∧ θ (turnBand (F i) (H a) (t, v)) = -1 := by
    rcases turnBand_mem h hK i (t, v) with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · exact absurd (Real.sin_nonneg_of_mem_Icc ht) h1.not_ge
  rcases hmem with h1 | ⟨h1, h2⟩
  · left
    rwa [show H (ε * τ) _ = _ from hfix (ε * τ) _ h1]
  · right
    rw [show θ (H (ε * τ) _) = _ from hang (ε * τ) _ h1, h2, Circle.coe_exp, mul_neg_one,
      Complex.neg_im, Complex.exp_ofReal_mul_I_im]
    have h3 := Real.sin_nonneg_of_mem_Icc hτ
    rcases hε with rfl | rfl <;> simpa using h3

end FurtherProofs.ContactClass.IsBookField
