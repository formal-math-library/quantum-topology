/-
Cylinders back.
-/
import Canon.Lemmas.ClarkMorrisonWalker.UpsideDown
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.DiscComponents
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.SphericalColours

/-!
# Cylinders back

Cylinders between smoothings with potentials are isomorphisms.  Over the Gaussian integers at
`ω = i` the inverse is a power of `i` times cylinders again: between circles without marks those
upside down.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.IsCylinders.exists_inverse`
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum DisorientedSurface DisCob PairCancel

variable {S T : DisorientedSmoothing}

namespace DisorientedSurface.IsCylinders

/-- Cylinders are told by where they lead the circles. -/
theorem endComp_eq_iff {Y Y' : DisorientedSurface S T} (hY : Y.IsCylinders) (hY' : Y'.IsCylinders)
    (h : ∀ c, ∃ e, Y.lowerComp c = Y.upperComp e ∧ Y'.lowerComp c = Y'.upperComp e) (c c') :
    Y.endComp c = Y.endComp c' ↔ Y'.endComp c = Y'.endComp c' := by
  obtain ⟨⟨hl, -⟩, hu, -⟩ := hY.bijective hY.euler
  obtain ⟨⟨hl', -⟩, hu', -⟩ := hY'.bijective hY'.euler
  have key : ∀ c e, Y.lowerComp c = Y.upperComp e ↔ Y'.lowerComp c = Y'.upperComp e := fun c e => by
    obtain ⟨f, h₁, h₂⟩ := h c
    rw [h₁, h₂, hu.eq_iff, hu'.eq_iff]
  rcases c with c | c <;> rcases c' with c' | c'
  exacts [hl.eq_iff.trans hl'.eq_iff.symm, key c c', eq_comm.trans ((key c' c).trans eq_comm),
    hu.eq_iff.trans hu'.eq_iff.symm]

/-- Cylinders are told by where the circles of the upper end come from. -/
theorem endComp_eq_iff' {Y Y' : DisorientedSurface S T} (hY : Y.IsCylinders) (hY' : Y'.IsCylinders)
    (h : ∀ e, ∃ c, Y.lowerComp c = Y.upperComp e ∧ Y'.lowerComp c = Y'.upperComp e) (c c') :
    Y.endComp c = Y.endComp c' ↔ Y'.endComp c = Y'.endComp c' := by
  refine hY.endComp_eq_iff hY' (fun c => ?_) c c'
  obtain ⟨e, he⟩ := hY.upper (Y.lowerComp c)
  obtain ⟨c₁, h₁, h₂⟩ := h e
  obtain rfl := (hY.bijective hY.euler).1.1 (h₁.trans he)
  exact ⟨e, h₁, h₂⟩

end DisorientedSurface.IsCylinders

section circles

variable [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty T.Source] [IsEmpty T.Sink]

/-- Cylinders between circles without marks have cylinders back. -/
theorem DisorientedSurface.IsCylinders.exists_inverse_circles {Y : DisorientedSurface S T}
    (hY : Y.IsCylinders) : ∃ Y' : DisorientedSurface T S, Y'.IsCylinders ∧ ∃ k : ℕ,
      (ofSurface Y : (of S : DisCob GaussianInt gaussianI) ⟶ of T) ≫ ofSurface Y' =
        (gaussianI : GaussianInt) ^ k • 𝟙 _ := by
  have : IsEmpty S.Mark := ⟨Sum.elim isEmptyElim isEmptyElim⟩
  have : IsEmpty T.Mark := ⟨Sum.elim isEmptyElim isEmptyElim⟩
  have hl : ∀ c, Y.upsideDown.lowerComp c = Y.upperComp c := by
    rintro ⟨c | m⟩
    exacts [rfl, isEmptyElim m]
  have hu : ∀ c, Y.upsideDown.upperComp c = Y.lowerComp c := by
    rintro ⟨c | m⟩
    exacts [rfl, isEmptyElim m]
  have hY' : Y.upsideDown.IsCylinders := by
    refine ⟨⟨fun k => ?_, fun k => ?_⟩, hY.dots, ?_⟩
    · obtain ⟨c, hc⟩ := hY.upper k
      exact ⟨c, (hl c).trans hc⟩
    · obtain ⟨c, hc⟩ := hY.lower k
      exact ⟨c, (hu c).trans hc⟩
    · rw [← hY.euler]
      have : IsEmpty (EndMark T S) := ⟨Sum.elim isEmptyElim isEmptyElim⟩
      have : IsEmpty (EndMark S T) := ⟨Sum.elim isEmptyElim isEmptyElim⟩
      simp only [eulerChar, Nat.card_of_isEmpty]
      rfl
  have hS := CircleSplit.hasPotential_of_isEmpty S
  have hT := CircleSplit.hasPotential_of_isEmpty T
  obtain ⟨col⟩ := hY.isSpherical.nonempty_colouring hS hT
  let a : S.Circle ⊕ S.Mark × Bool → Bool :=
    Sum.elim (fun c => col.1 (Y.regionOf (inl c))) fun x => isEmptyElim x.1
  let b : T.Circle ⊕ T.Mark × Bool → Bool :=
    Sum.elim (fun c => col.1 (Y.regionOf (inr (inl c)))) fun x => isEmptyElim x.1
  have hc : Y.IsColouredBy a b := ⟨col, ⟨fun _ => rfl, fun m => isEmptyElim m⟩, fun _ => rfl,
    fun m => isEmptyElim m⟩
  have hc' : Y.upsideDown.IsColouredBy b a := ⟨col, ⟨fun _ => rfl, fun m => isEmptyElim m⟩,
    fun _ => rfl, fun m => isEmptyElim m⟩
  have hY₃ := (hY.comp hY').comp hY
  obtain ⟨k, hk⟩ := exists_pow_smul_of_isSpherical hS hT hY₃.isSpherical hY.isSpherical
    (hY₃.endComp_eq_iff hY fun c => by
      obtain ⟨e, he⟩ := hY.upper (Y.lowerComp c)
      refine ⟨e, lowerComp_comp_eq (h := lowerComp_comp_eq (h := he.symm) (h' := ?_))
        (h' := he.symm), he.symm⟩
      rw [hl, hu, he]) ((hc.comp hc').comp hc) hc
  have := hY.isIso (R := GaussianInt) (ω := gaussianI) hS hT
  refine ⟨_, hY', k, (cancel_mono (ofSurface Y)).1 ?_⟩
  rw [SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
    SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _), hk, Linear.smul_comp, Category.id_comp]

end circles

/-- **Cylinders between smoothings with potentials have cylinders back.** -/
theorem DisorientedSurface.IsCylinders.exists_inverse (hS : HasPotential S) (hT : HasPotential T)
    {Y : DisorientedSurface S T} (hY : Y.IsCylinders) :
    ∃ Y' : DisorientedSurface T S, Y'.IsCylinders ∧ ∃ k : ℕ,
      (ofSurface Y : (of S : DisCob GaussianInt gaussianI) ⟶ of T) ≫ ofSurface Y' =
        (gaussianI : GaussianInt) ^ k • 𝟙 _ := by
  obtain ⟨U, _, _, -, E, -, hE, -⟩ := exists_unmark hS gaussianI
  obtain ⟨V, _, _, F, -, hF, -⟩ := exists_unmark hT gaussianI
  obtain ⟨Y', hY', k, hk⟩ := (hE.comp (hY.comp hF)).exists_inverse_circles
  have := hE.isIso (R := GaussianInt) (ω := gaussianI) (CircleSplit.hasPotential_of_isEmpty _) hS
  refine ⟨F.comp (Y'.comp E), hF.comp (hY'.comp hE), k, (cancel_epi (ofSurface E)).1 ?_⟩
  have h := congrArg (· ≫ ofSurface E) hk
  simp only [← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _), Category.assoc, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id] at h ⊢
  exact h

end ClarkMorrisonWalker
