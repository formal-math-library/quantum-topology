/-
Connections near a connection on the slices of a disjoint union of halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NearSlice
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SteepUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumData
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumForms

/-!
# Limits on disjoint unions of halves

A connection on a disjoint union of halves tends to a connection on the slices if and only if it
does so on every part.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsSum.isAsymptotic_iff`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {α : Type} {K : α → Type} [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]}
  {L : TwistedHalf f A c} {M : ∀ a, TwistedHalf (e a) (B a) (b a)} {φ : ∀ a, K a → N}
  {j : ∀ a, (M a).toPiece → L.toPiece}

namespace TwistedHalf.IsSum

variable (h : L.IsSum M φ j)

include h

variable [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [∀ a, IsManifold J ∞ (K a)]
  {hf : IsLocalFrameOn J E' ∞ f univ} {he : ∀ a, IsLocalFrameOn J E' ∞ (e a) univ}
  {D : Fin 4 → L.toPiece → ℍ[ℝ]} (hD : IsConnection (𝓡 4) pairTwist D)
  {X : Fin 3 → N → ℍ[ℝ]} {x : ∀ a, Fin 3 → K a → ℍ[ℝ]} (hX : ∀ a i y, X i (φ a y) = x a i y)

include hD hX

/-- Slices near a connection on a disjoint union. -/
theorem isNearSlice_iff {t ε : ℝ} (ht : 0 < t) :
    IsNearSlice pairTwist hf (productForm A L.neck D) X t ε ↔ ∀ a, IsNearSlice pairTwist (he a)
      (productForm (B a) (M a).neck fun i x => D i (j a x)) (x a) t ε := by
  have hE : ∀ a y, energyDensity (isLocalFrameOn_cylinderFrame hf) (productForm A L.neck D)
      (t, φ a y) = energyDensity (isLocalFrameOn_cylinderFrame (he a))
        (productForm (B a) (M a).neck fun i x => D i (j a x)) (t, y) := fun a y => by
    have h1 := fun i => (hD i).1
    have h2 := (M a).isProductEnd.energyDensity_productForm (he a) (p := (t, y))
      (A := fun i x => D i (j a x)) (he := (M a).toPiece.isLocalFrameOn) ht fun i =>
        ((h1 i).comp (h.isEmbedding a).contMDiff).mdifferentiableAt (by simp)
    rw [h2, L.isProductEnd.energyDensity_productForm hf (he := L.toPiece.isLocalFrameOn) ht fun i =>
      (h1 i).mdifferentiableAt (by simp), h.neck_eq a t y ht,
      (h.isEmbedding a).energyDensity_comp h1]
  have hS : ∀ a, (fun i y => productForm A L.neck D i.succ (t, φ a y)) = fun (i : Fin 3) y =>
      productForm (B a) (M a).neck (fun i x => D i (j a x)) i.succ (t, y) := h.sliceForm_eq D ht
  refine ⟨fun H a => ⟨?_, fun y => hE a y ▸ H.energyDensity_le _⟩, fun H => ⟨?_, fun z => ?_⟩⟩
  · obtain ⟨w, hw, hwX⟩ := H.exists_gauge
    refine ⟨_, (h.isFrameEmbedding a).comp_mem_gaugeGroup hw, fun i y => ?_⟩
    rw [← hS, (h.isFrameEmbedding a).gaugeTransform_apply hw fun i y =>
      productForm A L.neck D i.succ (t, y), ← hX]
    exact hwX i (φ a y)
  · choose w hw hwX using fun a => (H a).exists_gauge
    obtain ⟨u, hu⟩ : ∃ u : N → ℍ[ℝ], ∀ a y, u (φ a y) = w a y :=
      ⟨fun z => (fun p : Σ a, K a => w p.1 p.2) ((Equiv.ofBijective _ h.bijective_slices).symm z),
        fun a y => congrArg (fun p : Σ a, K a => w p.1 p.2)
          ((Equiv.ofBijective _ h.bijective_slices).symm_apply_apply ⟨a, y⟩)⟩
    have h2 : u ∈ gaugeGroup J pairTwist := by
      refine ⟨fun z => ?_, fun z => ?_, fun g z => ?_⟩ <;>
        obtain ⟨⟨a, y⟩, rfl⟩ := h.bijective_slices.2 z
      · exact ((h.isFrameEmbedding a).isLocalDiffeomorph y).contMDiffAt_comp_iff.1
          (((hw a).1 y).congr_of_eventuallyEq (.of_forall (hu a)))
      · exact (congrArg _ (hu a y)).trans ((hw a).2.1 y)
      · show u (g • φ a y) * _ = _ * u (φ a y)
        rw [← (h.isFrameEmbedding a).map_smul, hu, hu]
        exact (hw a).2.2 g y
    refine ⟨u, h2, fun i z => ?_⟩
    obtain ⟨⟨a, y⟩, rfl⟩ := h.bijective_slices.2 z
    have h3 := hwX a i y
    rw [← hS, ← hX, ← funext (hu a)] at h3
    exact ((h.isFrameEmbedding a).gaugeTransform_apply h2 _ i y) ▸ h3
  · obtain ⟨⟨a, y⟩, rfl⟩ := h.bijective_slices.2 z
    exact (hE a y).symm ▸ (H a).energyDensity_le y

/-- **Connections on a disjoint union** which tend to a connection on the slices. -/
theorem isAsymptotic_iff [Finite α] : IsAsymptotic pairTwist hf A L.neck D X ↔
    ∀ a, IsAsymptotic pairTwist (he a) (B a) (M a).neck (fun i x => D i (j a x)) (x a) := by
  refine ⟨fun H a ε hε => ?_, fun H ε hε => ?_⟩
  · obtain ⟨r, hr, h1⟩ := H ε hε
    exact ⟨r, hr, fun t ht => (h.isNearSlice_iff hD hX (he := he) (hr.trans_le ht)).1 (h1 t ht) a⟩
  · choose r hr h1 using fun a => H a ε hε
    obtain ⟨s, hs⟩ := (finite_range r).bddAbove
    refine ⟨max s 1, by positivity, fun t ht => (h.isNearSlice_iff hD hX (he := he)
      (one_pos.trans_le ((le_max_right s 1).trans ht))).2 fun a => h1 a t ?_⟩
    exact (hs ⟨a, rfl⟩).trans ((le_max_left s 1).trans ht)

end TwistedHalf.IsSum

end FurtherProofs.PropertyP
