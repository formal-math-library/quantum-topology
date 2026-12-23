/-
Families of solutions on disjoint unions of halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SolutionFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumRegular
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumToward

/-!
# Families of solutions on disjoint unions of halves

The solutions on a disjoint union of halves in general position are the families of solutions on the
parts.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsSum.exists_isSolutionFamily`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {α : Type} {K : α → Type} [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]}
  {L : TwistedHalf f A c} {M : ∀ a, TwistedHalf (e a) (B a) (b a)} {φ : ∀ a, K a → N}
  {j : ∀ a, (M a).toPiece → L.toPiece}

theorem IsSum.mem_gaugeGroup_slice_iff (h : L.IsSum M φ j) {u : N → ℍ[ℝ]} :
    u ∈ gaugeGroup J pairTwist ↔ ∀ a, (fun y => u (φ a y)) ∈ gaugeGroup J pairTwist := by
  refine ⟨fun hu a => (h.isFrameEmbedding a).comp_mem_gaugeGroup hu,
    fun hu => ⟨fun z => ?_, fun z => ?_, fun g z => ?_⟩⟩ <;>
    obtain ⟨⟨a, y⟩, rfl⟩ := h.bijective_slices.2 z
  · exact ((h.isFrameEmbedding a).isLocalDiffeomorph y).contMDiffAt_comp_iff.1 ((hu a).1 y)
  · exact (hu a).2.1 y
  · show u (g • φ a y) * _ = _ * u (φ a y)
    rw [← (h.isFrameEmbedding a).map_smul]
    exact (hu a).2.2 g y

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [∀ a, IsManifold J ∞ (K a)]
  [∀ a, MeasurableSpace (K a)] [∀ a, BorelSpace (K a)] [Fintype α] [DecidableEq α]
  [∀ a, MeasurableSpace (M a).toPiece] [∀ a, BorelSpace (M a).toPiece] [MeasurableSpace L.toPiece]
  [BorelSpace L.toPiece] {Q : ∀ a, Perturbation (I := 𝓡 4) (M a).toPiece.frame pairTwist}
  {hf : IsLocalFrameOn J E' ∞ f univ} {he : ∀ a, IsLocalFrameOn J E' ∞ (e a) univ}
  {S : SliceTerm hf pairTwist} {R : ∀ a, SliceTerm (he a) pairTwist}
  {κ : α → Type*} {x : ∀ a, κ a → Fin 3 → K a → ℍ[ℝ]} {X : (∀ a, κ a) → Fin 3 → N → ℍ[ℝ]}
  {m : ∀ a, κ a → ℝ} {u : α → ℝ} {ϑ : Type} [Fintype ϑ] {V : ∀ a, Set (K a)}
  {l : ∀ a, List (Place (M a).toPiece)}
  {C : ∀ a, Insertions (M a).toPiece.frame (Fin 2 → ℤˣ) (Fin (l a).length) ϑ ℂ}
  {Z : α → Type} [∀ a, Fintype (Z a)] {k : ∀ a, Z a → κ a}
  {z : ∀ a, Z a → (Fin 4 → (M a).toPiece → ℍ[ℝ]) × (Fin (l a).length → (M a).toPiece)}
  {ξ : ∀ a, Z a → Fin 4 → (M a).toPiece → ℍ[ℝ]} {w : ∀ a, Z a → K a → ℍ[ℝ]}

/-- **The solutions on a disjoint union** are the families of solutions on the parts. -/
theorem IsSum.exists_isSolutionFamily (h : L.IsSum M φ j)
    (hS : ∀ a D i y, S.toFun D i (φ a y) = (R a).toFun (fun i y => D i (φ a y)) i y)
    (hS' : ∀ a D d i y, S.deriv D d i (φ a y) =
      (R a).deriv (fun i y => D i (φ a y)) (fun i y => d i (φ a y)) i y)
    (hX : ∀ k a i y, X k i (φ a y) = x a (k a) i y)
    (hQ : ∀ a, (M a).IsSolutionFamily (R a) (V a) (x a) (m a) (u a) (Q a) (C a) (k a) (z a) (ξ a)
      (w a)) {l' : List (Place L.toPiece)} {i : (Σ a, Fin (l a).length) ≃ Fin l'.length}
    (hl : ∀ a n, ((l a).get n).IsImage (j a) (l'.get (i ⟨a, n⟩))) :
    ∃ (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
      (C' : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l'.length) ϑ ℂ), P.IsSum Q j ∧
      C'.IsSum C i j ∧
      ∀ W : (∀ a, Z a) → N → ℍ[ℝ], (∀ s a y, W s (φ a y) = w a (s a) y) →
        L.IsSolutionFamily S (⋃ a, φ a '' V a) X (fun k => ∑ a, m a (k a)) (∑ a, u a) P C'
          (fun s a => k a (s a)) (fun s => Piece.sigmaPair h.bijective i fun a => z a (s a))
          (fun s n => Piece.sigmaElim h.bijective fun a => ξ a (s a) n) W := by
  classical
  obtain ⟨P, C', hP, hC, h1, h2⟩ :=
    h.exists_isRegularData hS hS' hX (fun a => (hQ a).isRegularData) hl
  refine ⟨P, C', hP, hC, fun W hW => ?_⟩
  have h3 : ∀ s, W s ∈ gaugeGroup J pairTwist := fun s => h.mem_gaugeGroup_slice_iff.2 fun a => by
    simp only [hW]
    exact (hQ a).mem_gaugeGroup (s a)
  refine ⟨h1, fun {s s'} hs hz => ?_, ?_, fun s => ?_, fun s => ?_⟩
  · have h3 := Piece.sigmaPair_injective h.bijective i (fun a => (h.isEmbedding a).injective) hz
    exact funext fun a => (hQ a).injective (congrFun hs a) (congrFun h3 a)
  · convert h2 _ fun a => (hQ a).isSolutionSystem using 2 with k'
    ext y
    simp only [Finset.mem_image, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, fun a => ⟨s a, congrFun hs a, rfl⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      choose s hs hs' using hv
      exact ⟨s, funext hs, congrArg _ (funext hs')⟩
  · exact h3 s
  · have h4 := fun a => (hQ a).isRegularData.isCountData
    refine h.hasRegularLimit hP hC h1.isCountData.isAdmissible (fun a => (h4 a).isAdmissible)
      (fun a => (h4 a).runsIn) (Piece.sigmaPair_snd h.bijective i fun a => z a (s a)) fun a => ?_
    convert (hQ a).hasRegularLimit (s a) using 1
    · funext n y
      rw [← (h.isFrameEmbedding a).gaugeTransform_apply (h3 s)]
      simp only [hW, hX]
    · exact funext₂ fun n x => Piece.sigmaElim_apply h.bijective _ a x
    · exact Piece.sigmaPair_fst h.bijective i _ a

end FurtherProofs.PropertyP.TwistedHalf
