/-
Disjoint unions of halves of twisted spaces whose ends are at given places.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumHalf

/-!
# Disjoint unions of halves with given ends

The slices of halves of twisted spaces are copies of one three-manifold.  Finitely many halves are
put together, and their ends are put at given places of the slices.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.exists_isSum_of_ends`: the disjoint union of halves whose
  ends are put at given places.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {N S E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace S] [ChartedSpace H' S] [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) S]
  {u : Fin 3 → (y : S) → TangentSpace J y} {U : S → Matrix (Fin 4) (Fin 4) ℝ} {v : S → ℍ[ℝ]}

/-- A map is a frame embedding if its compositions with maps onto all parts are. -/
theorem IsFrameEmbedding.of_comp {ι P : Type} [TopologicalSpace P] [ChartedSpace H' P]
    [MulAction (Fin 2 → ℤˣ) P] {e : Fin 3 → (y : P) → TangentSpace J y}
    {g : ι → Fin 3 → (y : N) → TangentSpace J y} {χ : ι → N → P} {ψ : ι → N → S} {φ : P → S}
    (hχ : ∀ i, IsFrameEmbedding J J (Fin 2 → ℤˣ) (g i) e (χ i))
    (hχs : Surjective fun p : ι × N => χ p.1 p.2)
    (hψ : ∀ i, IsFrameEmbedding J J (Fin 2 → ℤˣ) (g i) u (ψ i))
    (hψi : Injective fun p : ι × N => ψ p.1 p.2) (h : ∀ i y, φ (χ i y) = ψ i y) :
    IsFrameEmbedding J J (Fin 2 → ℤˣ) e u φ := by
  have h1 : ∀ i, φ ∘ χ i = ψ i := fun i => funext (h i)
  have h2 : ∀ i y, IsLocalDiffeomorphAt J J ∞ φ (χ i y) := fun i y =>
    isLocalDiffeomorphAt_of_comp_right ((hχ i).isLocalDiffeomorph y)
      (h1 i ▸ (hψ i).isLocalDiffeomorph y)
  refine ⟨fun p => ?_, fun p p' hp => ?_, fun k p => ?_, fun k p => ?_⟩
  · obtain ⟨⟨i, y⟩, rfl⟩ := hχs p
    exact h2 i y
  · obtain ⟨⟨i, y⟩, rfl⟩ := hχs p
    obtain ⟨⟨i', y'⟩, rfl⟩ := hχs p'
    have h3 : (i, y) = (i', y') := hψi ((h i y).symm.trans (hp.trans (h i' y')))
    cases h3
    rfl
  · obtain ⟨⟨i, y⟩, rfl⟩ := hχs p
    show φ (k • χ i y) = k • φ (χ i y)
    rw [← (hχ i).map_smul, h, h, (hψ i).map_smul]
  · obtain ⟨⟨i, y⟩, rfl⟩ := hχs p
    show mfderiv J J φ (χ i y) (e k (χ i y)) = u k (φ (χ i y))
    rw [← (hχ i).mfderiv_eq, h, ← (hψ i).mfderiv_eq, ← h1]
    exact (mfderiv_comp_apply y ((h2 i y).mdifferentiableAt (by simp))
      (((hχ i).isLocalDiffeomorph y).mdifferentiableAt (by simp)) _).symm

namespace TwistedHalf

/-- **The disjoint union of halves** whose ends `χ b j` are put at the places `ψ b j`. -/
theorem exists_isSum_of_ends {β : Type} [Finite β] [Nonempty β] [Nonempty S] {P : β → Type}
    [∀ b, TopologicalSpace (P b)] [∀ b, ChartedSpace H' (P b)]
    [∀ b, MulAction (Fin 2 → ℤˣ) (P b)] {e : ∀ b, Fin 3 → (y : P b) → TangentSpace J y}
    {B : ∀ b, P b → Matrix (Fin 4) (Fin 4) ℝ} {c : ∀ b, P b → ℍ[ℝ]}
    (M : ∀ b, TwistedHalf (e b) (B b) (c b)) {ι : β → Type}
    {g : ∀ b, ι b → Fin 3 → (y : N) → TangentSpace J y} {χ : ∀ b, ι b → N → P b}
    {ψ : ∀ b, ι b → N → S}
    (hχ : ∀ b i, IsFrameEmbedding J J (Fin 2 → ℤˣ) (g b i) (e b) (χ b i))
    (hχb : ∀ b, Bijective fun p : ι b × N => χ b p.1 p.2)
    (hψ : ∀ b i, IsFrameEmbedding J J (Fin 2 → ℤˣ) (g b i) u (ψ b i))
    (hψb : Bijective fun p : Σ b, ι b × N => ψ p.1 p.2.1 p.2.2)
    (hU : ∀ b i y, U (ψ b i y) = B b (χ b i y)) (hv : ∀ b i y, v (ψ b i y) = c b (χ b i y)) :
    ∃ (L : TwistedHalf u U v) (φ : ∀ b, P b → S) (j : ∀ b, (M b).toPiece → L.toPiece),
      L.IsSum M φ j ∧ ∀ b i y, φ b (χ b i y) = ψ b i y := by
  let φ : ∀ b, P b → S := fun b p =>
    ψ b ((Equiv.ofBijective _ (hχb b)).symm p).1 ((Equiv.ofBijective _ (hχb b)).symm p).2
  have hφ : ∀ b i y, φ b (χ b i y) = ψ b i y := fun b i y =>
    congrArg (fun p : ι b × N => ψ b p.1 p.2) ((Equiv.ofBijective _ (hχb b)).symm_apply_apply (i, y))
  have hs : ∀ b p, ∃ i y, χ b i y = p := fun b p =>
    let ⟨⟨i, y⟩, h⟩ := (hχb b).2 p
    ⟨i, y, h⟩
  have hb : Bijective fun p : Σ b, P b => φ p.1 p.2 := by
    refine ⟨?_, fun z => ?_⟩
    · rintro ⟨b, p⟩ ⟨b', p'⟩ hp
      obtain ⟨i, y, rfl⟩ := hs b p
      obtain ⟨i', y', rfl⟩ := hs b' p'
      have h1 : (⟨b, i, y⟩ : Σ b, ι b × N) = ⟨b', i', y'⟩ :=
        hψb.1 ((hφ b i y).symm.trans (Eq.trans hp (hφ b' i' y')))
      cases h1
      rfl
    · obtain ⟨⟨b, i, y⟩, rfl⟩ := hψb.2 z
      exact ⟨⟨b, χ b i y⟩, hφ b i y⟩
  obtain ⟨L, j, hL⟩ := exists_isSum (A := U) (c := v) M (fun b => .of_comp (hχ b) (hχb b).2 (hψ b)
    (fun p p' hp => by
      have h1 := hψb.1 (a₁ := ⟨b, p⟩) (a₂ := ⟨b, p'⟩) hp
      cases h1
      rfl) (hφ b)) hb (fun b p => by
        obtain ⟨i, y, rfl⟩ := hs b p
        rw [hφ, hU]) fun b p => by
        obtain ⟨i, y, rfl⟩ := hs b p
        rw [hφ, hv]
  exact ⟨L, φ, j, hL, hφ⟩

end TwistedHalf

end FurtherProofs.PropertyP
