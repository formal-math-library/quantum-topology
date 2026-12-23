/-
Horizontal segments in another parameter, and the ends of saddle connections.
-/
import Canon.Lemmas.Links2.HalfTranslation.Descent
import Canon.Published2.HalfTranslation.Leaf
import Mathlib.Topology.Algebra.Order.Group

/-!
# Horizontal segments and saddle connections

## Main results

* `Published2.Links.HalfTranslation.isHorizontal_comp`: a horizontal segment stays one when its
  parameter is shifted or reversed.
* `Published2.Links.HalfTranslation.isSaddleConnection_iff`: horizontal saddle connections, with the
  parameter measured from either end.
-/

open Filter Set Topology
open Published2.HalfTranslation

namespace Published2.Links.HalfTranslation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {F : FlatStructure X} {γ : ℝ → X}

/-- A horizontal segment stays one when its parameter is shifted or reversed. -/
theorem isHorizontal_comp {I J : Set ℝ} (h : F.IsHorizontal I γ) (σ : ℤˣ) (c : ℝ)
    (hJ : MapsTo (fun t => ((σ : ℤ) : ℝ) * t + c) J I) :
    F.IsHorizontal J fun t => γ (((σ : ℤ) : ℝ) * t + c) := fun t ht => by
  obtain ⟨e, he, τ, d, hev⟩ := h _ (hJ ht)
  have hc : Tendsto (fun t => ((σ : ℤ) : ℝ) * t + c) (𝓝[J] t) (𝓝[I] (((σ : ℤ) : ℝ) * t + c)) :=
    (Continuous.continuousWithinAt (by fun_prop)).tendsto_nhdsWithin hJ
  refine ⟨e, he, τ * σ, ((τ : ℤ) : ℂ) * c + d, (hc.eventually hev).mono fun s hs => ⟨hs.1, ?_⟩⟩
  rw [hs.2]
  push_cast
  ring

/-- A horizontal saddle connection, with the parameter measured from either end. -/
theorem isSaddleConnection_iff {j : X → Y} {a b : ℝ} :
    F.IsHorizontal (Ioo a b) γ ∧ F.IsSaddleConnection j a b γ ↔ a < b ∧ F.IsHorizontal (Ioo a b) γ ∧
      (∃ q ∈ specialPoints j F.singular, Tendsto (fun t => j (γ (a + t))) (𝓝[>] 0) (𝓝 q)) ∧
      ∃ q ∈ specialPoints j F.singular, Tendsto (fun t => j (γ (b - t))) (𝓝[>] 0) (𝓝 q) := by
  rw [FlatStructure.IsSaddleConnection, show 𝓝[>] a = map (a + ·) (𝓝[>] 0) by simp,
    show 𝓝[<] b = map (b - ·) (𝓝[>] 0) by simp]
  exact ⟨fun ⟨h, hab, _, h'⟩ => ⟨hab, h, h'⟩, fun ⟨hab, h, h'⟩ =>
    ⟨h, hab, ⟨1, isHorizontal_iff.1 h⟩, h'⟩⟩

end Published2.Links.HalfTranslation
