/-
Systems that follow a frame are wound round others on the surface of a stage.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.PushIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Proofs.WindingPaths
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Proofs.Wound

/-!
# Wound systems that follow a frame

A system on the surface of a stage that follows a frame and has room off its windows is isotopic to
one of this kind that makes strongly admissible pairs and admissible triples with given systems.

## Main results

* `FurtherProofs.ContactClass.FollowsFreely.exists_isWoundRound`: the wound system.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Isotopy

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {A : Stage X.toClosed} {κ : Type*} [Finite κ]
  {Z : Set A.diagram.Surface} {Ψ : κ → OpenPartialHomeomorph A.diagram.Surface ℂ} {ζ : ℂ}

/-- **Wound systems that follow a frame.** -/
theorem FollowsFreely.exists_isWoundRound (hside : IsSide A.side)
    (hw : A.map '' range A.diagram.w = {X.basepoint}) {avoid : Set A.diagram.Surface}
    (hfin : avoid.Finite) (hwa : range A.diagram.w ⊆ avoid) (hΨ : IsFrame Z Ψ)
    (hwZ : range A.diagram.w ⊆ Z) (hζ : ‖ζ‖ = 1)
    {β : Fin A.diagram.d → Circle → A.diagram.Surface}
    (hfree : FollowsFreely Z Ψ ζ (range fun i => range (β i))) (hβ : IsSystem avoid β)
    {κ' : Type*} [Finite κ']
    {α : κ' → Fin A.diagram.d → Circle → A.diagram.Surface}
    (hα : ∀ k, IsSystem (range A.diagram.w) (α k))
    (hαZ : ∀ k, Disjoint Z (Manifold3.circleSet (α k))) {P : Set A.diagram.Surface} (hP : P.Finite)
    (f : Flavour) (s : X.SpinClass) :
    ∃ β', IsSystem avoid β' ∧ IsSmoothCircleIsotopy avoid β β' ∧
      Disjoint P (Manifold3.circleSet β') ∧ A.IsWoundRound f s (range α) β' ∧
      FollowsFreely Z Ψ ζ (range fun i => range (β' i)) := by
  set m₀ : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  rw [Stage.range_w_eq (A := A) m₀] at hwa hα hwZ
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles hβ.isSmoothEmbedding hβ.disjoint
  obtain ⟨h, C, hh, hC⟩ := Stage.exists_pairingFunction hside F s
  obtain ⟨B, Q, hfree', hcross, hPd, -, hQU, hQF, hpath⟩ :=
    exists_wound hfin (hwZ rfl) hΨ hζ hβ hfree hα hαZ hP hF (C * A.diagram.d + 1)
  have hsys : IsSystem avoid fun i => B.map 1 ∘ β i := by
    have h := hβ.map (B.map 1)
    rwa [(image_congr fun z hz => B.map_eq_self 1 z hz).trans (image_id' avoid)] at h
  refine ⟨_, hsys, FloerTheory.BorderedUniqueness.Glue.isSmoothCircleIsotopy_of_ambient B
    hβ.isSmoothEmbedding hβ.disjoint (disjoint_iUnion_right.2 fun i => (hβ.disjoint_avoid i).symm),
    hPd, isWoundRound_of_hasWindingPaths hw m₀ hα (hsys.mono hwa) hcross
      (F := F.comap (B.back 1)) (fun i => ?_)
      (hh.congr (exists_combo_comap_eq (F := F) B.continuous_back B.back_zero)) hC hQU hQF hpath f,
    hfree'⟩
  rw [range_comp, ← hF]
  exact ((B.map 1).toEquiv.image_eq_preimage_symm _).symm

end FurtherProofs.ContactClass

end
