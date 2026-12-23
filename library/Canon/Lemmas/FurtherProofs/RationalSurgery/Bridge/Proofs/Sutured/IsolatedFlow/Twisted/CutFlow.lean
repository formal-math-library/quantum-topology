/-
Fields that agree on a side have the same orbits, traces and passages in it.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.MiddleForced
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Passage

/-!
# Orbits inside a side

Flows of two fields that agree on a side have the same segments in it, so the passages and traces
through it are the same.

## Main results

* `Canon.Sutured.exitTrace_congr`, `Canon.Sutured.passage_congr`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Canon.Sutured

open _root_.Canon _root_.Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ} {X Y : N → EuclideanSpace ℝ (Fin 3)} {Φ Ψ : ℝ → N → N}
  (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
  (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) N))
  (hΦ : IsFlowOf Φ X) (hΨ : IsFlowOf Ψ Y) (heq : ∀ x, 0 ≤ h x → X x = Y x)

include hY hΦ hΨ heq

/-- The flows agree along a segment in the side. -/
theorem flow_eq_of_side {x : N} {t : ℝ} (hin : ∀ r ∈ uIcc 0 t, 0 ≤ h (Φ r x)) :
    Φ t x = Ψ t x :=
  flow_eq_of_field_eq hY hΦ hΨ fun r hr => heq _ (hin r hr)

include hX

/-- The same orbits run inside the side to a point. -/
theorem exitTrace_congr (p : N) : exitTrace h Φ p = exitTrace h Ψ p := by
  have key : ∀ {X Y : N → EuclideanSpace ℝ (Fin 3)} {Φ Ψ : ℝ → N → N},
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) N)) →
      IsFlowOf Φ X → IsFlowOf Ψ Y → (∀ x, 0 ≤ h x → X x = Y x) →
      exitTrace h Φ p ⊆ exitTrace h Ψ p := by
    intro X Y Φ Ψ hY hΦ hΨ heq x hx
    have he : ∀ t ≤ (0 : ℝ), Φ t x = Ψ t x := fun t ht =>
      flow_eq_of_side hY hΦ hΨ heq fun r hr => by
        rw [uIcc_of_ge ht] at hr
        rcases hr.2.lt_or_eq with h' | h'
        · exact (hx.2.1 r h').le
        · rw [h', hΦ.map_zero, hx.1]
    exact ⟨hx.1, fun t ht => by rw [← he t ht.le]; exact hx.2.1 t ht,
      hx.2.2.congr' ((eventually_le_atBot 0).mono he)⟩
  exact (key hY hΦ hΨ heq).antisymm (key hX hΨ hΦ fun x hx => (heq x hx).symm)

/-- The passages of a set are the same. -/
theorem passage_congr (A : Set N) : passage h Φ A = passage h Ψ A := by
  have key : ∀ {X Y : N → EuclideanSpace ℝ (Fin 3)} {Φ Ψ : ℝ → N → N},
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) N)) →
      IsFlowOf Φ X → IsFlowOf Ψ Y → (∀ x, 0 ≤ h x → X x = Y x) →
      passage h Φ A ⊆ passage h Ψ A := by
    intro X Y Φ Ψ hY hΦ hΨ heq x hx
    obtain ⟨hx0, t, ht, htA, hin⟩ := hx
    have he : ∀ r ∈ Icc t 0, Φ r x = Ψ r x := fun r hr =>
      flow_eq_of_side hY hΦ hΨ heq fun v hv => hin v (by
        rw [uIcc_of_ge hr.2] at hv; exact ⟨hr.1.trans hv.1, hv.2⟩)
    exact ⟨hx0, t, ht, he t (left_mem_Icc.2 ht.le) ▸ htA, fun r hr => he r hr ▸ hin r hr⟩
  exact (key hY hΦ hΨ heq).antisymm (key hX hΨ hΦ fun x hx => (heq x hx).symm)

end FurtherProofs.RationalSurgery.Canon.Sutured

end
