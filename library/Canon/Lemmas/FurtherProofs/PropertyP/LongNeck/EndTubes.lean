/-
Tubes of several kinds which join the ends of a half in pairs.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Tubes
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SheetsMap

/-!
# Tubes which join ends in pairs

The ends of a half are copies of one three-manifold, with a sign, rotations and a complex structure
for each copy.  If they fall into pairs of opposite ends, each pair is joined by a tube.

## Main definitions

* `FurtherProofs.PropertyP.turnAtEnd`: the rotations on the copies.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_isTube_ends`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {ι κ N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {f : Fin 3 → (y : N) → TangentSpace J y}

/-- The rotations `A a` on the copy `a` of a three-manifold, with the sign `ε a`. -/
def turnAtEnd (ε : κ → ℤˣ) (A : κ → N → Matrix (Fin 4) (Fin 4) ℝ) (y : Sheets κ N) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  ((ε (Sheets.index y) : ℤ) : ℝ) • A (Sheets.index y) (Sheets.proj y)

variable [IsManifold J ∞ N] [FiniteDimensional ℝ E'] [J.Boundaryless] [CompactSpace N] [T2Space N]
  [Nonempty N] [MulAction (Fin 2 → ℤˣ) N] [Finite ι] [Nonempty ι]

/-- **Tubes of several kinds** which join ends in pairs: the tube `a` joins the ends `φ (a, 1)` and
`φ (a, -1)`. -/
theorem TwistedHalf.exists_isTube_ends (hE : Module.finrank ℝ E' = 3)
    (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist f pairTwist)
    {A : ι → N → Matrix (Fin 4) (Fin 4) ℝ} (hA : ∀ a i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A a y i k)
    (hA' : ∀ a y, A a y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ a (g : Fin 2 → ℤˣ) y, A a (g • y) = A a y) {b : ι → N → ℍ[ℝ]}
    (hb : ∀ a, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (b a)) (hb' : ∀ a y, b a y * b a y = -1)
    (hbg : ∀ a (g : Fin 2 → ℤˣ) y, b a (g • y) = b a y) (φ : ι × ℤˣ ≃ κ) {ε : κ → ℤˣ}
    (hε : ∀ k, ε (φ k) = k.2) {B : κ → N → Matrix (Fin 4) (Fin 4) ℝ} (hB : ∀ k, B (φ k) = A k.1)
    {c : κ → N → ℍ[ℝ]} (hc : ∀ k, c (φ k) = b k.1) :
    ∃ (R : TwistedHalf (fun i y => -sheetsFrame ε f i y) (fun y => -turnAtEnd ε B y)
        fun y => c (Sheets.index y) (Sheets.proj y)) (τ : R.toPiece → ℝ)
      (j : OpenPartialHomeomorph (ℝ × Sheets ι N) R.toPiece),
      R.IsTube (sheetsFrame (fun _ => 1) f) (fun y => A (Sheets.index y) (Sheets.proj y))
        (fun y => b (Sheets.index y) (Sheets.proj y)) (fun s => Sheets.map (fun a => φ (a, s)) id)
        τ j := by
  refine exists_isTube (A := fun y : Sheets ι N => A (Sheets.index y) (Sheets.proj y))
    (c := fun y => b (Sheets.index y) (Sheets.proj y)) hE (isLocalFrameOn_sheetsFrame hf)
    (isTwist_sheetsFrame ht) (fun i k => contMDiff_sheets fun a => hA a i k) (fun y => hA' _ _)
    (fun g y => hAg _ g _)
    (contMDiff_sheets hb) (fun y => hb' _ _) (fun g y => hbg _ g _) (fun s => ?_) ⟨?_, ?_⟩
    (fun s y => ?_) fun s y => congrFun (hc _) _
  · have h1 := isFrameEmbedding_sheetsMap (f := f) (J := J) (G := Fin 2 → ℤˣ)
      (p := fun a : ι => φ (a, s)) (fun a a' h => (Prod.ext_iff.1 (φ.injective h)).1) ε
    refine ⟨h1.isLocalDiffeomorph, h1.injective, h1.map_smul, fun i y => ?_⟩
    rw [← h1.mfderiv_eq, ← map_neg]
    refine congrArg _ ?_
    simp only [hε, sheetsFrame, Units.val_one, Int.cast_one, one_smul, neg_smul]
  · rintro ⟨s, y⟩ ⟨s', z⟩ h1
    have h2 := Prod.ext_iff.1 (φ.injective (congrArg Sheets.index h1))
    have h3 := congrArg Sheets.proj h1
    exact Prod.ext h2.2 (Sigma.ext h2.1 (heq_of_eq h3))
  · intro y
    refine ⟨((φ.symm (Sheets.index y)).2,
      Sheets.mk (φ.symm (Sheets.index y)).1 (Sheets.proj y)), ?_⟩
    exact congrArg (Sheets.mk · (Sheets.proj y)) (φ.apply_symm_apply (Sheets.index y))
  · show -turnAtEnd ε B (Sheets.map (fun a => φ (a, s)) id y) = _
    rw [neg_smul]
    show -(((ε (φ (Sheets.index y, s)) : ℤ) : ℝ) • B (φ (Sheets.index y, s)) (Sheets.proj y)) = _
    rw [hε, hB]

end FurtherProofs.PropertyP
