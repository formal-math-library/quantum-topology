/-
The values of the faces of a configuration space integral.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceReflect
import Canon.Lemmas.Jacobi.Invariance.FaceSplit
import Canon.Lemmas.Jacobi.Invariance.FaceStokes

/-!
# The values of the faces

The integral of the weighted form over the face where a set of vertices runs together depends on
the set alone, not on the anchor, the gauge or the tails.  The derivative of the configuration
space integral along an isotopy is minus the sum of these values.

## Main definitions

* `Jacobi.Invariance.faceValue`

## Main results

* `Jacobi.Invariance.faceValue_eq`
* `Jacobi.Invariance.hasDerivAt_sum_faceValue`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config)

variable {t s : ℕ} {Γ : CurveFamily} {u₀ : ℝ}

/-- Every set of at least two vertices has a gauged face. -/
theorem exists_gauged_face (Γ : CurveFamily) (u₀ : ℝ) {A : Finset (Fin t ⊕ Fin s)}
    (h : 2 ≤ A.card) : ∃ (F : Face t s) (ρ : Config t s → ℝ),
      F.A = A ∧ F.IsGauge (Γ.curve u₀) ρ := by
  obtain ⟨F, rfl⟩ := exists_face h
  obtain ⟨w, hw⟩ : F.moving.Nonempty := by
    rw [← Finset.card_pos, Face.moving, Finset.card_erase_of_mem F.a_mem]
    have := F.two_le
    omega
  exact ⟨F, _, rfl, Face.isGauge_screen hw⟩

variable (V : Variation Γ u₀) (D : Diagram (Fin t) (Fin s)) (q : (Fin s → ℝ) → ℝ)

/-- The integral of the form with the weight `q` over the face where the vertices of `A` run
together, in a chosen anchor and gauge. -/
def faceValue (A : Finset (Fin t ⊕ Fin s)) : ℝ :=
  if h : ∃ (p : Face t s × (Config t s → ℝ) × (Config t s → ℝ)),
      p.1.A = A ∧ p.1.IsGauge (Γ.curve u₀) p.2.1 ∧ p.1.HasWeight (Γ.curve u₀) q p.2.2 then
    ∫ c in h.choose.1.window (Γ.curve u₀) h.choose.2.1,
      h.choose.2.2 c * h.choose.1.density V D (isEdgeDirection_edgeTails D) h.choose.2.1 c
  else 0

variable {D q}

/-- **The value of a face can be computed in any anchor, gauge and tails.** -/
theorem faceValue_eq (hD : D.IsLoopFree) (hq : IsSectorWeight Γ u₀ t s q) (F : Face t s)
    {ρ qA : Config t s → ℝ} (hρ : F.IsGauge (Γ.curve u₀) ρ)
    (hqA : F.HasWeight (Γ.curve u₀) q qA) {T : Finset (HalfEdge (Fin t) (Fin s))}
    (hT : D.IsEdgeDirection T) :
    faceValue V D q F.A = ∫ c in F.window (Γ.curve u₀) ρ, qA c * F.density V D hT ρ c := by
  have h : ∃ (p : Face t s × (Config t s → ℝ) × (Config t s → ℝ)),
      p.1.A = F.A ∧ p.1.IsGauge (Γ.curve u₀) p.2.1 ∧ p.1.HasWeight (Γ.curve u₀) q p.2.2 :=
    ⟨(F, ρ, qA), rfl, hρ, hqA⟩
  rw [faceValue, dif_pos h,
    F.setIntegral_window_eq V hD (isEdgeDirection_edgeTails D) hρ hq hqA h.choose_spec.1
      h.choose_spec.2.1 h.choose_spec.2.2]
  exact integral_congr_ae (Eventually.of_forall fun c => by
    simp only [F.density_tails V (isEdgeDirection_edgeTails D) hT ρ c])

/-- The value is zero if the weighted form is. -/
theorem faceValue_eq_zero (hD : D.IsLoopFree) (hq : IsSectorWeight Γ u₀ t s q) (F : Face t s)
    {ρ qA : Config t s → ℝ} (hρ : F.IsGauge (Γ.curve u₀) ρ)
    (hqA : F.HasWeight (Γ.curve u₀) q qA)
    (h : ∀ c ∈ F.domain (Γ.curve u₀),
      qA c = 0 ∨ F.density V D (isEdgeDirection_edgeTails D) ρ c = 0) :
    faceValue V D q F.A = 0 := by
  rw [faceValue_eq V hD hq F hρ hqA (isEdgeDirection_edgeTails D)]
  exact setIntegral_eq_zero_of_forall_eq_zero fun c hc => mul_eq_zero.2 (h c hc.1)

/-- **The derivative of the integral is minus the sum of the values of the faces.** -/
theorem hasDerivAt_sum_faceValue (hD : D.IsLoopFree) (hq : IsSectorWeight Γ u₀ t s q)
    (hw : ∀ F : Face t s, ∃ qA, F.HasWeight (Γ.curve u₀) q qA) :
    HasDerivAt (fun u => ∫ c in knotTupleDomain (Γ.curve u),
        q c.1 * D.knotConfigurationDensity D.edgeTails (Γ.curve u) c)
      (-∑ A : {A : Finset (Fin t ⊕ Fin s) // 2 ≤ A.card}, faceValue V D q A.1) u₀ := by
  choose F ρ hF hρ using fun A : {A : Finset (Fin t ⊕ Fin s) // 2 ≤ A.card} =>
    exists_gauged_face Γ u₀ A.2
  choose qA hqA using hw
  convert hasDerivAt_faces (V := V) hD (isEdgeDirection_edgeTails D) hq F hF ρ hρ (fun A => qA (F A))
    (fun A => hqA (F A)) using 3 with A
  rw [← hF A, faceValue_eq V hD hq (F A) (hρ A) (hqA (F A)) (isEdgeDirection_edgeTails D)]

end Jacobi.Invariance
