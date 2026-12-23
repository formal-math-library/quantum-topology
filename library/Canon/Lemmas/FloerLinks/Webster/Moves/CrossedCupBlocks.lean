/-
A crossed cup at the left end of a row, from its blocks.
-/
import Canon.Lemmas.FloerLinks.Webster.BoxCrossing
import Canon.Lemmas.FloerLinks.Webster.Moves.ArcLabels
import Canon.Lemmas.FloerLinks.Webster.Moves.CastBlocks
import Canon.Lemmas.FoamCategories.Webster.ZeroObjects

/-!
# A crossed cup, block by block

The functor of a cup is derived tensoring with the bimodule of the coevaluation followed by a
shift that depends on the arc alone, not on which of its ends is on the left. Crossing the ends
of a cup at the left end of a row therefore gives the reversed cup shifted as soon as this holds
in each block for the derived tensor products with the three bimodules.

## Main definitions

* `FloerLinks.Webster.HasCrossedCupBlocks`: in each block the bimodule of a first cup followed
  by that of the crossing of its ends is that of the reversed cup, shifted.

## Main results

* `FloerLinks.Webster.hasOrientedReversedFirstCups_of_blocks`
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (k : Type v) [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (w : List I) (D : ℕ)
  [NeZero D]

/-- In each block derived tensoring with the bimodule of a cup at the left end of a row and then
with that of the crossing of its ends is derived tensoring with the bimodule of the reversed cup,
shifted by `(a x)[t x]` for the left end `x`. -/
abbrev HasCrossedCupBlocks (a t : (I → ℕ) × Bool → ℤ) : Prop :=
  ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (i : Fin (n + 2 - 1)) (j : Fin (n + 1))
    (_hi : (i : ℕ) = 0) (_hj : (j : ℕ) = 0)
    (_h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    (e : labels C w r ∘ gapSkip j = (labels C w r ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j)
    (hg : capContent C w (labels C w r ∘ ⇑(crossingPerm i)⁻¹) j =
      capContent C w (labels C w r) j) (ν : Multiset I) K₁ K₂ K₃,
    IsDerivedTensor (cupBimodule C Q D w (labels C w r) j ν) K₁ →
    IsDerivedTensor (crossingBimodule C D Q (labels C w r) i
      (ν + capContent C w (labels C w r) j)) K₂ →
    IsDerivedTensor (cupBimodule C Q D w (labels C w r ∘ ⇑(crossingPerm i)⁻¹) j ν) K₃ →
    Nonempty (K₁ ⋙ K₂ ≅ castBlock C Q D e rfl ⋙ K₃ ⋙
      castBlock C Q D rfl (congrArg (ν + ·) hg) ⋙
        shift C Q D _ _ (a (r j.castSucc)) (t (r j.castSucc)))

variable {C k Q w D}

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- Two shifts of a block commute. -/
theorem nonempty_shift_comm {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I) (a t a' t' : ℤ) :
    Nonempty (shift C Q D ls ν a t ⋙ shift C Q D ls ν a' t' ≅
      shift C Q D ls ν a' t' ⋙ shift C Q D ls ν a t) :=
  ⟨derivedShiftAdd C Q D ls ν a t a' t' ≪≫
    eqToIso (by rw [add_comm a, add_comm t]) ≪≫ (derivedShiftAdd C Q D ls ν a' t' a t).symm⟩

/-- **A crossed cup at the left end of a row, from its blocks.** -/
theorem hasOrientedReversedFirstCups_of_blocks (hw : C.IsLongestWord w)
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    {a t : (I → ℕ) × Bool → ℤ} (hB : HasCrossedCupBlocks C k Q w D a t) :
    HasOrientedReversedFirstCups C k Q w D a t := by
  intro n r i j hi hj h h' e Φ Φ' hΦ hΦ'
  obtain ⟨U, Φ₂, hU, hΦ₂, ⟨e₁⟩⟩ := splitsFirst hΦ
  obtain ⟨σ, Φ₃, hσ, hΦ₃, ⟨e₂⟩⟩ := splitsFirst hΦ₂
  obtain ⟨e₃⟩ := exists_splitsFirst_iso e₂ hΦ₃
  obtain ⟨V, Φ₄, hV, hΦ₄, ⟨e₄⟩⟩ := splitsFirst hΦ'
  obtain ⟨e₅⟩ := exists_splitsFirst_iso e₄ hΦ₄
  let μ := labels C w r j.castSucc
  have hcon : content C w ((labels C w r ∘ ⇑(crossingPerm i)⁻¹) j.castSucc) = content C w μ := by
    have h1 : (labels C w r ∘ ⇑(crossingPerm i)⁻¹) j.castSucc = labels C w r j.succ :=
      (swapped_apply_of_eq_lo (labels C w r) i _ (by simp; omega)).trans
        (congrArg (labels C w r) (Fin.ext (by simp [hi, hj])))
    rw [h1, labels_arc hw h, content_dualWeight hw]
  have hg : capContent C w (labels C w r ∘ ⇑(crossingPerm i)⁻¹) j =
      capContent C w (labels C w r) j := hcon
  let e' := congrArg (labels C w) e
  refine ⟨e₁ ≪≫ Functor.isoWhiskerLeft U e₃ ≪≫ Nonempty.some ?_ ≪≫
    (Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight e₅ _)).symm⟩
  refine nonempty_iso_of_glue (fun ν => ν + capContent C w (labels C w r) j) (fun ν => ?_)
    (fun μ' hμ' X => ?_) fun μ' hμ' X => ?_
  · obtain ⟨K₁, hK₁, ⟨eU⟩⟩ := hU.1 ν
    obtain ⟨K₂, hK₂, ⟨eσ⟩⟩ := hσ (ν + capContent C w (labels C w r) j)
    obtain ⟨K₃, hK₃, ⟨eV⟩⟩ := hV.1 ν
    obtain ⟨c⟩ := hB r i j hi hj h e' hg ν K₁ K₂ K₃ hK₁ hK₂ hK₃
    let ν' := ν + capContent C w (labels C w r) j
    let x : ℤ := D * KLR.CupCap.twoRho C w μ
    let y : ℤ := -(twoRhoCheck C w μ : ℤ)
    let S := shift C Q D (labels C w r ∘ ⇑(crossingPerm i)⁻¹) ν' x y
    let T := shift C Q D (labels C w r ∘ ⇑(crossingPerm i)⁻¹) ν' (a (r j.castSucc))
      (t (r j.castSucc))
    let cE := castBlock (k := k) C Q D e' (rfl : ν = ν)
    let cG := castBlock (k := k) C Q D (rfl : labels C w r ∘ ⇑(crossingPerm i)⁻¹ = _)
      (congrArg (ν + ·) hg)
    obtain ⟨σ'⟩ := nonempty_shift_comp_derivedTensor_iso (hres _ _) hK₂ x y
    obtain ⟨com⟩ := nonempty_shift_comm (C := C) (Q := Q) (D := D)
      (labels C w r ∘ ⇑(crossingPerm i)⁻¹) ν' (a (r j.castSucc)) (t (r j.castSucc)) x y
    let S' := shift C Q D (labels C w r ∘ ⇑(crossingPerm i)⁻¹)
      (ν + capContent C w (labels C w r ∘ ⇑(crossingPerm i)⁻¹) j)
      (D * KLR.CupCap.twoRho C w ((labels C w r ∘ ⇑(crossingPerm i)⁻¹) j.castSucc))
      (-(twoRhoCheck C w ((labels C w r ∘ ⇑(crossingPerm i)⁻¹) j.castSucc) : ℤ))
    have hS : S' ⋙ cG ≅ cG ⋙ S := shiftCastIso rfl _ _ _ ≪≫ eqToIso (congrArg (cG ⋙ ·) (by
      simp only [S, x, y, twoRho_eq_sum_content, twoRhoCheck_eq_card_content, hcon]; rfl))
    have hl : (U ⋙ σ) ⋙ Pi.eval _ ν' ≅ Pi.eval _ ν ⋙ ((K₁ ⋙ K₂) ⋙ S) :=
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft U eσ ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eU K₂ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft K₁ σ' ≪≫ (Functor.associator _ _ _).symm)
    have hm : (K₁ ⋙ K₂) ⋙ S ≅ cE ⋙ (K₃ ⋙ S' ⋙ cG) ⋙ T :=
      Functor.isoWhiskerRight c S ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft cE (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft K₃
          (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft cG com ≪≫
            (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight hS.symm T) ≪≫
          (Functor.associator _ _ _).symm)
    have hr : (castFunctor (C := C) (Q := Q) (D := D) e' ⋙ V ⋙
        shiftAll C Q D (labels C w r ∘ ⇑(crossingPerm i)⁻¹) (a (r j.castSucc))
          (t (r j.castSucc))) ⋙ Pi.eval _ ν' ≅ Pi.eval _ ν ⋙ cE ⋙ (K₃ ⋙ S' ⋙ cG) ⋙ T :=
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
        (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft V (Iso.refl (Pi.eval _ ν' ⋙ T)) ≪≫
          (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
            (Functor.isoWhiskerLeft V (evalEqIso (congrArg (ν + ·) hg)).symm ≪≫
              (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eV cG ≪≫
              Functor.associator _ _ _ ≪≫
              Functor.isoWhiskerLeft _ (Functor.associator _ _ _)) T ≪≫
          Functor.associator _ _ _) ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (evalCastIso e' ν) _ ≪≫
        Functor.associator _ _ _
    exact ⟨hl ≪≫ Functor.isoWhiskerLeft _ hm ≪≫ hr.symm⟩
  · obtain ⟨K₂, hK₂, ⟨eσ⟩⟩ := hσ μ'
    exact (isZero_of_isDerivedTensor hK₂ (hU.2 μ' (forall_add_capContent_ne.1 hμ') X)).of_iso
      (eσ.app (U.obj X))
  · exact isZero_shift C Q D _ μ' _ _ (hV.2 μ' (hg ▸ forall_add_capContent_ne.1 hμ') _)

end FloerLinks.Webster

end
