/-
A component with one leg running together.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceVanish

/-!
# A component with one leg

When a component with a single leg runs together, its screen is made of vectors of space, so the
differences of the ends of its edges do not see where the collision is on the curve, and the form
on the face vanishes.

## Main results

* `Jacobi.Invariance.Face.density_eq_zero_of_oneLeg`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config configBasis)

variable {t s : ℕ} {Γ : CurveFamily} {u₀ : ℝ}

namespace Face

variable {F : Face t s} (V : Variation Γ u₀) (D : Diagram (Fin t) (Fin s))
  {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) {ρ : Config t s → ℝ}

/-- **A component with one leg running together has the form zero.** -/
theorem density_eq_zero_of_oneLeg (hρ : F.IsGauge (Γ.curve u₀) ρ) {c : Config t s}
    (hc : c ∈ F.domain (Γ.curve u₀)) {l : Fin s} (hl : F.a = Sum.inr l)
    (hone : ∀ l', Sum.inr l' ∈ F.A → l' = l)
    (hclosed : ∀ h, Diagram.vertexOf h ∈ F.A → Diagram.vertexOf (D.pair h) ∈ F.A) :
    F.density V D hT ρ c = 0 := by
  have hlm : Sum.inr l ∉ F.moving := hl ▸ F.anchor_not_moving
  set k := fderiv ℝ ρ c (Pi.single l 1, 0)
  set K : Config t s := (Pi.single l 1, 0) - k • (c - F.scale 0 c) with hKdef
  have hρK : fderiv ℝ ρ c K = 0 := by
    rw [hKdef, map_sub, map_smul, show fderiv ℝ ρ c (c - F.scale 0 c) = 1 from
      IsGauge.fderiv_euler F hρ hc, smul_eq_mul, mul_one, sub_self]
  have hK : K ≠ 0 := fun h0 => by
    have h := congrFun (congrArg Prod.fst h0) l
    simp [hKdef, scale, hlm] at h
  have hscr : ∀ (r : ℝ) v, F.screen (Γ.curve u₀) (c + r • K) v =
      (1 - r * k) • F.screen (Γ.curve u₀) c v := fun r v => by
    by_cases hv : v ∈ F.moving
    · rcases v with i | l'
      · simp [screen, hv, hKdef, scale]
        module
      · exact absurd (hone l' (F.mem_moving.1 hv).1) fun e => hlm (e ▸ hv)
    · simp [screen, hv]
  have hcol : ∀ (r : ℝ) v, v ∉ F.A →
      F.collapsed (Γ.curve u₀) (c + r • K) v = F.collapsed (Γ.curve u₀) c v := fun r v hv => by
    have hm : v ∉ F.moving := fun h => hv (F.mem_moving.1 h).1
    rcases v with i | l'
    · simp [collapsed, hv, Diagram.knotPosition, hKdef, scale, hm]
    · have hne : l' ≠ l := fun e => hv (e ▸ hl ▸ F.a_mem)
      simp [collapsed, hv, Diagram.knotPosition, hKdef, scale, hm, hne]
  refine density_eq_zero_of_motion V D hT hK hρK fun h => ?_
  by_cases hA : Diagram.vertexOf h ∈ F.A
  · have hI : F.Inside D h := ⟨hA, hclosed h hA⟩
    have h3 : HasDerivAt (fun r : ℝ => (1 - r * k) • F.edgeDiff V D h (u₀, c))
        ((-k) • F.edgeDiff V D h (u₀, c)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const k).const_sub 1).smul_const
        (F.edgeDiff V D h (u₀, c))
    refine ⟨-k, h3.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)⟩
    simp only [edgeDiff_center, restDiff, if_pos hI, hscr, smul_sub]
  · have hI : ¬F.Inside D h := fun e => hA e.1
    have hA' : Diagram.vertexOf (D.pair h) ∉ F.A := fun e =>
      hA (by simpa using hclosed (D.pair h) e)
    refine ⟨0, ?_⟩
    rw [zero_smul]
    refine (hasDerivAt_const (0 : ℝ) (F.edgeDiff V D h (u₀, c))).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_)
    simp only [edgeDiff_center, restDiff, if_neg hI, hcol r _ hA, hcol r _ hA']

end Face

end Jacobi.Invariance
