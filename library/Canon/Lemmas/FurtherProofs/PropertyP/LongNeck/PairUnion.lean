/-
Two halves are closed up to a ring.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ClosedRest
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumSteps

/-!
# Rings of two halves

Two halves with two ends each are closed up by two tubes.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_isUnion_pair`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] [Nonempty N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **Two halves whose ends have the frames `f` and `-f` are closed up to a ring** by two tubes. -/
theorem TwistedHalf.exists_isUnion_pair
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (ht : IsTwist f pairTwist)
    (hA : ∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y i k)
    (hA' : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c)
    (hc' : ∀ y, c y * c y = -1) (hcg : ∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y)
    (P : ∀ s : ℤˣ, TwistedHalf (sheetsFrame (fun _ => s) f)
      (fun y => ((s : ℤ) : ℝ) • A (Sheets.proj y)) fun y : Sheets ℤˣ N => c (Sheets.proj y))
    (hP : ∀ s, PreconnectedSpace (P s).toPiece) (hP' : ∃ s, 0 < (P s).card) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) S)
      (_ : MulAction (Fin 2 → ℤˣ) S) (e : Fin 3 → (y : S) → TangentSpace (𝓡 3) y)
      (B : S → Matrix (Fin 4) (Fin 4) ℝ) (v : S → ℍ[ℝ]) (U : TwistedHalf e B v)
      (χ : ℤˣ → Sheets ℤˣ N → S) (l : ∀ s, (P s).toPiece → U.toPiece)
      (R : TwistedHalf (fun i y => -e i y) (fun y => -B y) v) (τ : R.toPiece → ℝ)
      (j : OpenPartialHomeomorph (ℝ × Sheets ℤˣ N) R.toPiece) (X : TwistedSpace)
      (i : OpenPartialHomeomorph U.toPiece X) (k : OpenPartialHomeomorph R.toPiece X),
      U.IsSum P χ l ∧ R.IsTube (sheetsFrame (fun _ => 1) f) (fun y => A (Sheets.proj y))
        (fun y => c (Sheets.proj y)) χ τ j ∧ U.IsUnion R X i k 1 ∧ X.IsConnected := by
  have h1 (s : ℤˣ) : (fun i (y : Sheets ℤˣ N) => ((s : ℤ) : ℝ) • sheetsFrame (fun _ => 1) f i y) =
      sheetsFrame (fun _ => s) f := by
    funext i y
    simp [sheetsFrame]
  have hφ (s : ℤˣ) : IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ) (sheetsFrame (fun _ => s) f)
      (sheetsFrame id (sheetsFrame (fun _ : ℤˣ => 1) f)) (Sheets.mk s) :=
    h1 s ▸ isFrameEmbedding_sheetsMk id s
  obtain ⟨U, l, hU⟩ := exists_isSum (f := sheetsFrame id (sheetsFrame (fun _ : ℤˣ => 1) f))
    (A := fun y => ((y.index : ℤ) : ℝ) • A y.proj.proj) (c := fun y => c y.proj.proj) P hφ
    bijective_id (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨R, τ, j, X, i, k, hR, hX⟩ := exists_isUnion_tubes (by simp) hf ht hA hA' hAg hc hc' hcg U
    (χ := fun p y => Sheets.mk p.2 (Sheets.mk p.1 y))
    (fun p => (hφ p.2).comp (isFrameEmbedding_sheetsMk (fun _ => p.2) p.1))
    (bijective_iff_has_inverse.2 ⟨fun y => ((y.proj.index, y.index), y.proj.proj), fun _ => rfl,
      fun _ => rfl⟩) (fun _ _ => rfl) fun _ _ => rfl
  refine ⟨_, _, _, _, _, _, _, U, _, l, R, τ, j, X, i, k, hU, hR, hX,
    hX.isConnected_of_isTube hR ?_ fun V hV _ hne hVχ => ?_⟩
  · obtain ⟨s, hs⟩ := hP'
    have h2 : 0 < U.time (l s (((P s).ends ⟨0, hs⟩).toFun (1, 0))) := by
      rw [hU.time_eq, (P s).time_toFun _ _ _ one_pos]
      exact one_pos
    exact (U.exists_toFun_eq _ h2).choose.pos
  · have h2 (s) (hne : (l s ⁻¹' V).Nonempty) : l s ⁻¹' V = univ :=
      (hV.preimage (hU.isEmbedding s).contMDiff.continuous).eq_univ hne
    let y : Sheets ℤˣ N := Sheets.mk 1 (Classical.arbitrary N)
    have h3 (s) : (l s ⁻¹' V).Nonempty ↔ U.neck (1, Sheets.mk 1 y) ∈ V := by
      have h4 : U.neck (1, Sheets.mk s y) ∈ V ↔ U.neck (1, Sheets.mk 1 y) ∈ V := by
        rcases Int.units_eq_one_or s with rfl | rfl
        exacts [.rfl, (hVχ y).symm]
      rw [← h4, hU.neck_eq _ _ _ one_pos]
      exact ⟨fun h => (h2 s h).superset (mem_univ _), fun h => ⟨_, h⟩⟩
    obtain ⟨x, hx⟩ := hne
    obtain ⟨⟨s, z⟩, rfl⟩ := hU.bijective.2 x
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨⟨s', z'⟩, rfl⟩ := hU.bijective.2 x
    exact (h2 s' ((h3 s').2 ((h3 s).1 ⟨z, hx⟩))).superset (mem_univ z')

end FurtherProofs.PropertyP
