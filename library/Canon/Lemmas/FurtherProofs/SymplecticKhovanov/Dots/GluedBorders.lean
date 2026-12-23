/-
The borders glued from a complex and a real form.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.BallCoordinate

/-!
# Glued borders of a condition and a form

The border glued from those of a complex and of a real form is that of the two forms moved apart.
If the real form comes first its equation is the first of three, which does not change the sign.

## Main results

* `SeidelSmith.gluedBorder_complexBorder_evalBorder`, `SeidelSmith.familySign_append`: the glued
  borders.
* `SeidelSmith.exists_equiv_of_functional`: a functional with the kernel of a complex form.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SingularInstanton
open FloerAnalysis.Orientation (fieldOperator gluedBorder sectionSubmodule)
open FloerAnalysis.TR (StripSections)
open FloerAnalysis.Continuation (evalBorder)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {q p₀ : ℝ × ℝ} {L : (Fin d → ℂ) →L[ℝ] ℂ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}

/-- A complex form on the first side, glued with a real form on the second one. -/
theorem gluedBorder_complexBorder_evalBorder (q p₀ : ℝ × ℝ) (L : (Fin d → ℂ) →L[ℝ] ℂ)
    (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (T : ℝ) :
    gluedBorder (complexBorder q L) (evalBorder p₀ ℓ) T =
      dotBorder (q.1, q.2 - T) L (p₀.1, p₀.2 + T) ℓ := by
  rw [← append_complexBorder_evalBorder]
  refine congrArg₂ Border.append (FarFloer.Signs.border_ext (n := 2) rfl)
    (FarFloer.Signs.border_ext (n := 1) (funext fun ξ => funext fun _ => congrArg ℓ ?_))
  simp [stripShift]

/-- A real form on the first side, glued with a complex form on the second one. -/
theorem gluedBorder_evalBorder_complexBorder (q p₀ : ℝ × ℝ) (L : (Fin d → ℂ) →L[ℝ] ℂ)
    (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (T : ℝ) :
    gluedBorder (evalBorder p₀ ℓ) (complexBorder q L) T =
      (evalBorder (p₀.1, p₀.2 - T) ℓ).append (complexBorder (q.1, q.2 + T) L) := by
  refine congrArg₂ Border.append (FarFloer.Signs.border_ext (n := 1) rfl)
    (FarFloer.Signs.border_ext (n := 2) (funext fun ξ => ?_))
  have : stripShift (-T) ξ q = ξ (q.1, q.2 + T) := by simp [stripShift]
  exact congrArg (fun v => ![(L v).re, (L v).im]) this

section Order

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {F : Orientation.FramedTori (d := d) Tα Tβ} {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {S : ℝ}
  {r : StripRep d X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {a a' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'}
  (hF : F.ExtendsLocally) (hK : Orientation.IsTamedJoining Tα Tβ K S) (hr : r.IsOver φ)
  (hb : (dotBorder q L p₀ ℓ).IsFraming (fieldOperator (Orientation.familyLead r K) r.potential)
    (stripSections d) (stripTargets d) (stripForms d))
include hF hK hr hb

/-- **The order of the forms.**  The border with the real form first frames too. -/
theorem isFraming_append_and_relSign_eq_one :
    ((evalBorder p₀ ℓ).append (complexBorder q L)).IsFraming
        (fieldOperator (Orientation.familyLead r K) r.potential) (stripSections d) (stripTargets d)
        (stripForms d) ∧
      relSign (fieldOperator (Orientation.familyLead r K) r.potential) (stripSections d)
        (stripTargets d) (stripForms d) ((evalBorder p₀ ℓ).append (complexBorder q L))
        (dotBorder q L p₀ ℓ) = 1 := by
  rw [← append_complexBorder_evalBorder] at hb ⊢
  obtain ⟨h₁, h₂⟩ := Orientation.relSign_append_comm (U0 := sectionSubmodule d)
    (T0 := Orientation.targetSubmodule d) (hK.realises (p := 4) Orientation.two_lt_four
      Orientation.four_ne_top hF hr).isLinearMap hb
  exact ⟨h₁, h₂.trans (show (-1 : ℤ) ^ (0 * 0 + 1 * 2) = 1 by norm_num)⟩

/-- **The order of the forms** does not change the sign. -/
theorem familySign_append (hI : Orientation.complexPath d X ∈ 𝒥) :
    Orientation.familySign o φ r K ((evalBorder p₀ ℓ).append (complexBorder q L)) =
      Orientation.familySign o φ r K (dotBorder q L p₀ ℓ) := by
  obtain ⟨h₁, h₂⟩ := isFraming_append_and_relSign_eq_one hF hK hr hb
  rw [Orientation.familySign_mul_relSign (o := o) hI hF hK hr h₁ hb, h₂, mul_one]

end Order

section Functional

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj}

/-- A functional of a piece that vanishes with the value of a complex form is that value up to a
linear equivalence. -/
theorem exists_equiv_of_functional (P : GLUA.Piece hW)
    (hfun : ∀ η, P.functional η = 0 ↔ L (CR.rep η q) = 0)
    (hs : Function.Surjective fun η : StripSections d p => L (CR.rep η q)) :
    ∃ e : (Fin P.rank → ℝ) ≃L[ℝ] ℂ, ∀ η, e (P.functional η) = L (CR.rep η q) := by
  obtain ⟨E, hE⟩ := P.exists_equiv
  let g : StripSections d p →ₗ[ℝ] ℂ := L.toLinearMap.comp ((LinearMap.proj q).comp CR.rep)
  have hf : Function.Surjective P.functional.toLinearMap := fun z =>
    ⟨E.symm (0, z), by simpa using congrArg Prod.snd ((hE (E.symm (0, z))).symm.trans
      (E.apply_symm_apply (0, z)))⟩
  have hk : P.functional.toLinearMap.ker = g.ker := Submodule.ext hfun
  refine ⟨((P.functional.toLinearMap.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans
      (g.quotKerEquivOfSurjective hs))).toContinuousLinearEquiv, fun η => ?_⟩
  have : (P.functional.toLinearMap.quotKerEquivOfSurjective hf).symm (P.functional η) =
      Submodule.Quotient.mk η := (LinearEquiv.symm_apply_eq _).2 rfl
  exact (congrArg _ (congrArg _ this)).trans rfl

/-- The value of a form at a point of a section moved in time is at most that of its norm and a
bound of the section. -/
theorem norm_apply_rep_shift_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : (Fin d → ℂ) →L[ℝ] G) (hq : q ∈ HeegaardFloer.strip) (T : ℝ) {m : ℝ}
    {w : StripSections d p} (hw : ∀ q ∈ HeegaardFloer.strip, ‖CR.rep w q‖ ≤ m) :
    ‖k (CR.rep (hW.shift T w) q)‖ ≤ ‖k‖ * m := by
  rw [FarFloer.Signs.rep_shift hW _ _ hq]
  exact (k.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hw _ ⟨hq.1, mem_univ _⟩) (norm_nonneg _))

/-- The same for a functional that is the value of a complex form up to an equivalence. -/
theorem norm_functional_shift_le {P : GLUA.Piece hW} {e : (Fin P.rank → ℝ) ≃L[ℝ] ℂ}
    (he : ∀ η, e (P.functional η) = L (CR.rep η q)) (hq : q ∈ HeegaardFloer.strip) (T : ℝ) {m : ℝ}
    {w : StripSections d p} (hw : ∀ q ∈ HeegaardFloer.strip, ‖CR.rep w q‖ ≤ m) :
    ‖P.functional (hW.shift T w)‖ ≤ ‖(e.symm : ℂ →L[ℝ] Fin P.rank → ℝ)‖ * (‖L‖ * m) := by
  rw [← e.symm_apply_apply (P.functional (hW.shift T w)), he]
  exact ((e.symm : ℂ →L[ℝ] Fin P.rank → ℝ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_apply_rep_shift_le L hq T hw) (norm_nonneg _))

end Functional

end SeidelSmith
