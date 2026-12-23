/-
Halves which are joined by tubes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ChainSum
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetPiece
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SheetsMap

/-!
# Nets of halves

The slices of finitely many halves of twisted spaces are copies of a three-manifold `N`, and there
are tubes over `N` whose ends correspond to those of the halves.  Then the halves and the tubes are
the parts of the two halves of a twisted space.

## Main definition

* `FurtherProofs.PropertyP.NetPiece.HasEnds`: the frame and the complex structure at the ends.

## Main result

* `FurtherProofs.PropertyP.NetPiece.exists_isSum`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP.NetPiece

variable {ϑ N K : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}

variable (f) in
/-- At the end `e` the slices are the copy `p.copy e` of `N` with the frame `σ e • f`, the frame of
the half is turned by `σ e • A e`, and the complex structure is `c e`. -/
structure HasEnds {E : Type} (p : NetPiece ϑ N E K) (σ : E → ℤˣ)
    (A : E → N → Matrix (Fin 4) (Fin 4) ℝ) (c : E → N → ℍ[ℝ]) : Prop where
  isFrameEmbedding (e : E) : IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
    (fun i y => ((σ e : ℤ) : ℝ) • f i y) p.frame (p.copy e)
  bijective : Bijective fun z : E × N => p.copy z.1 z.2
  turn_eq (e : E) (y : N) : p.turn (p.copy e y) = ((σ e : ℤ) : ℝ) • A e y
  field_eq (e : E) (y : N) : p.field (p.copy e y) = c e y

variable [IsManifold (𝓡 3) ∞ N] [Nonempty N] {α β : Type} [Finite α] [Nonempty α] [Finite β]
  [Nonempty β] {E : α → Type} {p : ∀ a, NetPiece ϑ N (E a) K} {q : β → NetPiece ϑ N ℤˣ K}
  {μ : (Σ a, E a) ≃ β × ℤˣ} {A : β → N → Matrix (Fin 4) (Fin 4) ℝ} {c : β → N → ℍ[ℝ]}

/-- **Halves which are joined by tubes**: the end `e` of the half `p a` is the end `μ ⟨a, e⟩` of a
tube. -/
theorem exists_isSum (hp : ∀ a, (p a).HasEnds f (fun e => (μ ⟨a, e⟩).2)
      (fun e => A (μ ⟨a, e⟩).1) fun e => c (μ ⟨a, e⟩).1)
    (hq : ∀ b, (q b).HasEnds f (fun s => -s) (fun _ => A b) fun _ => c b) :
    ∃ (L : TwistedHalf (sheetsFrame Prod.snd f)
        (fun y => (((Sheets.index y).2 : ℤ) : ℝ) • A (Sheets.index y).1 (Sheets.proj y))
        (fun y : Sheets (β × ℤˣ) N => c (Sheets.index y).1 (Sheets.proj y)))
      (R : TwistedHalf (fun i y => -sheetsFrame Prod.snd f i y)
        (fun y => -((((Sheets.index y).2 : ℤ) : ℝ) • A (Sheets.index y).1 (Sheets.proj y)))
        (fun y : Sheets (β × ℤˣ) N => c (Sheets.index y).1 (Sheets.proj y)))
      (φ : ∀ a, (p a).slices → _) (φ' : ∀ b, (q b).slices → _)
      (j : ∀ a, (p a).half.toPiece → L.toPiece) (j' : ∀ b, (q b).half.toPiece → R.toPiece),
      L.IsSum (fun a => (p a).half) φ j ∧ R.IsSum (fun b => (q b).half) φ' j' ∧
      (∀ a e y, φ a ((p a).copy e y) = Sheets.mk (μ ⟨a, e⟩) y) ∧
      ∀ b s y, φ' b ((q b).copy s y) = Sheets.mk (b, s) y := by
  have : Nonempty (Sheets (β × ℤˣ) N) :=
    ⟨Sheets.mk (Classical.arbitrary β, 1) (Classical.arbitrary N)⟩
  have hs := isFrameEmbedding_sheetsMk (f := f) (J := 𝓡 3) (G := Fin 2 → ℤˣ)
    (Prod.snd : β × ℤˣ → ℤˣ)
  have h1 : Bijective fun z : Σ a, E a × N => (Sheets.mk (μ ⟨z.1, z.2.1⟩) z.2.2 : Sheets _ N) := by
    refine ⟨fun ⟨a, e, y⟩ ⟨a', e', y'⟩ hz => ?_, fun y => ?_⟩
    · have h2 : (⟨a, e⟩ : Σ a, E a) = ⟨a', e'⟩ := μ.injective (congrArg Sheets.index hz)
      cases h2
      exact congrArg (fun y => (⟨a, e, y⟩ : Σ a, E a × N)) (congrArg Sheets.proj hz)
    · exact ⟨⟨(μ.symm (Sheets.index y)).1, (μ.symm (Sheets.index y)).2, Sheets.proj y⟩,
        congrArg (Sheets.mk · (Sheets.proj y)) (μ.apply_symm_apply _)⟩
  have h2 : Bijective fun z : Σ _ : β, ℤˣ × N => (Sheets.mk (z.1, z.2.1) z.2.2 : Sheets _ N) :=
    ⟨fun ⟨b, s, y⟩ ⟨b', s', y'⟩ hz => by
      cases hz
      rfl, fun y => ⟨⟨(Sheets.index y).1, (Sheets.index y).2, Sheets.proj y⟩, rfl⟩⟩
  have h3 (b : β) (s : ℤˣ) : IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => (((-s : ℤˣ) : ℤ) : ℝ) • f i y) (fun i y => -sheetsFrame Prod.snd f i y)
      (Sheets.mk (b, s)) :=
    ⟨(hs (b, s)).isLocalDiffeomorph, (hs (b, s)).injective, (hs (b, s)).map_smul, fun i y => by
      rw [Units.val_neg, Int.cast_neg, neg_smul, map_neg]
      exact congrArg _ ((hs (b, s)).mfderiv_eq i y)⟩
  obtain ⟨L, φ, j, hL, hφ⟩ := TwistedHalf.exists_isSum_of_ends (u := sheetsFrame Prod.snd f)
    (U := fun y => (((Sheets.index y).2 : ℤ) : ℝ) • A (Sheets.index y).1 (Sheets.proj y))
    (v := fun y : Sheets (β × ℤˣ) N => c (Sheets.index y).1 (Sheets.proj y))
    (fun a => (p a).half) (fun a => (hp a).isFrameEmbedding) (fun a => (hp a).bijective)
    (fun a e => hs _) h1 (fun a e y => ((hp a).turn_eq e y).symm)
    fun a e y => ((hp a).field_eq e y).symm
  obtain ⟨R, φ', j', hR, hφ'⟩ := TwistedHalf.exists_isSum_of_ends
    (U := fun y => -((((Sheets.index y).2 : ℤ) : ℝ) • A (Sheets.index y).1 (Sheets.proj y)))
    (v := fun y : Sheets (β × ℤˣ) N => c (Sheets.index y).1 (Sheets.proj y))
    (fun b => (q b).half) (fun b => (hq b).isFrameEmbedding) (fun b => (hq b).bijective) h3 h2
    (fun b s y => by
      rw [(hq b).turn_eq, Units.val_neg, Int.cast_neg, neg_smul]
      rfl) fun b s y => ((hq b).field_eq s y).symm
  exact ⟨L, R, φ, φ', j, j', hL, hR, hφ, hφ'⟩

end FurtherProofs.PropertyP.NetPiece
