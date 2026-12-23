/-
Ends of a framed four-manifold which are products of a half line with a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductPart
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Product ends

The part of a framed four-manifold where a function `τ` is positive is the product of a half line
with a closed three-manifold `N`, which need not be connected.  The frame of the four-manifold may
turn against that of the product, by rotations which do not depend on the time.  On such an end the
deformation operator is `d/dt` plus an operator on the slices.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.formTurn_deformation`: the deformation operator.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Manifold
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The part of the manifold `M` where `τ` is positive is the product of a half line with the
manifold `N`, with the coordinates `j`: the frame of the product is that of `M` up to the rotations
`R`, which do not depend on the time, and the group acts on the slices. -/
structure IsProductEnd (G : Type*) [Group G] [MulAction G N] [MulAction G M]
    (f : Fin 3 → (y : N) → TangentSpace J y) (e : Fin 4 → (x : M) → TangentSpace I x) (τ : M → ℝ)
    (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : OpenPartialHomeomorph (ℝ × N) M) : Prop where
  source_eq : j.source = Ioi 0 ×ˢ univ
  target_eq : j.target = {x | 0 < τ x}
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod J) I ∞ j j.source
  contMDiffOn_symm : ContMDiffOn I (𝓘(ℝ, ℝ).prod J) ∞ j.symm j.target
  contMDiff_turn (i k : Fin 4) : ContMDiff J 𝓘(ℝ) ∞ fun y => R y i k
  turn_mem (y : N) : R y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ
  mfderiv_eq (p : ℝ × N) (i : Fin 4) : 0 < p.1 →
    mfderiv (𝓘(ℝ, ℝ).prod J) I j p (cylinderFrame f i p) = ∑ k, R p.2 i k • e k (j p)
  height (p : ℝ × N) : 0 < p.1 → τ (j p) = p.1
  smul (g : G) (t : ℝ) (y : N) : 0 < t → j (t, g • y) = g • j (t, y)

variable {f : Fin 3 → (y : N) → TangentSpace J y} {R : N → Matrix (Fin 4) (Fin 4) ℝ}

namespace IsProductEnd

variable {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  (h : IsProductEnd G f e τ R j) {p : ℝ × N}
include h

/-- Ends are product parts. -/
theorem isProductPart : IsProductPart G f e (Ioi 0) τ R j where
  source_eq := h.source_eq
  target_eq := h.target_eq
  contMDiffOn := h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm
  contMDiff_turn := h.contMDiff_turn
  turn_mem := h.turn_mem
  mfderiv_eq := h.mfderiv_eq
  height := h.height
  smul := h.smul

theorem mem_source (hp : 0 < p.1) : p ∈ j.source :=
  h.isProductPart.mem_source hp

theorem fst_symm {x : M} (hx : 0 < τ x) : (j.symm x).1 = τ x := by
  have h1 : x ∈ j.target := h.target_eq ▸ hx
  have h2 : 0 < (j.symm x).1 := (h.source_eq ▸ j.map_target h1 : j.symm x ∈ Ioi 0 ×ˢ univ).1
  rw [← h.height _ h2, j.right_inv h1]

/-- The group acts on the slices. -/
theorem symm_smul (g : G) {x : M} (hx : 0 < τ x) :
    j.symm (g • x) = ((j.symm x).1, g • (j.symm x).2) ∧ 0 < τ (g • x) := by
  have h1 : x ∈ j.target := h.target_eq ▸ hx
  have h2 : 0 < (j.symm x).1 := (h.source_eq ▸ j.map_target h1 : j.symm x ∈ Ioi 0 ×ˢ univ).1
  have h3 : g • x = j ((j.symm x).1, g • (j.symm x).2) := by
    rw [h.smul g _ _ h2, Prod.mk.eta, j.right_inv h1]
  rw [h3, h.height ((j.symm x).1, g • (j.symm x).2) h2]
  exact ⟨j.left_inv (h.mem_source h2), h2⟩

theorem pos_smul_iff (g : G) (x : M) : 0 < τ (g • x) ↔ 0 < τ x :=
  ⟨fun hx => by simpa using (h.symm_smul g⁻¹ hx).2, fun hx => (h.symm_smul g hx).2⟩

theorem contMDiffAt (hp : 0 < p.1) : ContMDiffAt (𝓘(ℝ, ℝ).prod J) I ∞ j p :=
  h.isProductPart.contMDiffAt hp

/-- The coordinates carry the turned frame to that of the manifold. -/
theorem mfderiv_turnedFrame (hp : 0 < p.1) (k : Fin 4) :
    mfderiv (𝓘(ℝ, ℝ).prod J) I j p (turnedFrame f R k p) = e k (j p) :=
  h.isProductPart.mfderiv_turnedFrame hp k

/-- Derivatives of functions on the end. -/
theorem frameDeriv_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (hp : 0 < p.1)
    {w : M → V} (hw : MDifferentiableAt I 𝓘(ℝ, V) w (j p)) (k : Fin 4) :
    frameDeriv (turnedFrame f R) k (fun p => w (j p)) p = frameDeriv e k w (j p) :=
  h.isProductPart.frameDeriv_comp hp hw k

variable [IsManifold J ∞ N]

/-- The turned frame is a frame. -/
theorem isLocalFrameOn (hf : IsLocalFrameOn J E' ∞ f univ) :
    IsLocalFrameOn (𝓘(ℝ, ℝ).prod J) (ℝ × E') ∞ (turnedFrame f R) univ :=
  h.isProductPart.isLocalFrameOn hf

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ)

/-- Structure functions on the end. -/
theorem structureFunction_eq (hp : 0 < p.1) (i k l : Fin 4) :
    structureFunction (h.isLocalFrameOn hf) i k l p = structureFunction he i k l (j p) :=
  h.isProductPart.structureFunction_eq hf he hp i k l

/-- **The deformation operator on the end**, in the turned frame. -/
theorem deformation_comp (hp : 0 < p.1) (A a : Fin 4 → M → ℍ[ℝ])
    (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (a i) (j p)) (i : Fin 4) :
    deformation (h.isLocalFrameOn hf) (fun i p => A i (j p)) (fun i p => a i (j p)) i p =
      deformation he A a i (j p) :=
  h.isProductPart.deformation_comp hf he hp A a ha i

variable [BoundarylessManifold J N] [CompactSpace N] [T2Space N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [BoundarylessManifold J N] [CompactSpace N]
  [T2Space N] [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- Forms in the frame of the product are smooth. -/
theorem contMDiffAt_formTurn (hp : 0 < p.1) {w : M → FormSpace}
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, FormSpace) ∞ (fun p => formTurn (R p.2) (w (j p))) p :=
  h.isProductPart.contMDiffAt_formTurn hp hw

/-- **The deformation operator on the end** in terms of the slices. -/
theorem formTurn_deformation (hp : 0 < p.1) (A : Fin 4 → M → ℍ[ℝ]) {w : M → FormSpace}
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) :
    formTurn (valueTurn (R p.2)) (WithLp.toLp 2 fun i => deformation he A (components w) i (j p)) =
      deriv (fun t => formTurn (R p.2) (w (j (t, p.2)))) p.1 +
        ∑ k, sliceSymbol k (frameDeriv f k (fun y => formTurn (R y) (w (j (p.1, y)))) p.2) +
        (halfField hf sliceSymbol p.2 + sliceField hf p.2 +
          formBracket (formTurn (R p.2) (WithLp.toLp 2 fun i => A i (j p))))
            (formTurn (R p.2) (w (j p))) :=
  h.isProductPart.formTurn_deformation hf he hp A hw

end IsProductEnd

end FurtherProofs.PropertyP
