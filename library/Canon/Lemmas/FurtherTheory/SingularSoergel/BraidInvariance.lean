import Canon.Lemmas.FurtherTheory.SingularSoergel.BraidProduct
import Canon.Lemmas.Soergel.Singular.Modelled

/-!
# The complex of a coloured braid word depends only on the braid

Two words of one braid have homotopy equivalent complexes of singular Soergel bimodules after
extension of the right ring to all polynomials in the strands of the cable.  With all colours one
no extension is needed, and a letter and its inverse cancel.

## Main results

* `FurtherTheory.SingularSoergel.htpyEquiv_extended_of_mk_eq`: any positive colours.
* `FurtherTheory.SingularSoergel.htpyEquiv_braidComplex_of_mk_eq`: all colours one.
* `FurtherTheory.SingularSoergel.htpyEquiv_braidComplex_cancel`: a letter and its inverse.
-/

noncomputable section

namespace FurtherTheory.SingularSoergel

open Soergel Soergel.Singular Soergel.GradedBimoduleComplex Braid Braid.BraidGroup MvPolynomial

section Unit

variable (k : Type) [CommRing k] {n N : ℕ} {c : Fin n → ℕ} (hN : ∑ a, c a = N)
  (hc : ∀ s, c s = 1)

include hc in
/-- With all colours one the strand in a slot is the only one of its block. -/
theorem cableBlock_injective : Function.Injective (cableBlock c hN) := fun x y hxy => by
  refine ((cableSlot c hN (Equiv.refl _)).symm).injective ?_
  unfold cableBlock at hxy
  revert hxy
  generalize (cableSlot c hN (Equiv.refl _)).symm x = p
  generalize (cableSlot c hN (Equiv.refl _)).symm y = q
  obtain ⟨a, i⟩ := p
  obtain ⟨b, j⟩ := q
  rintro rfl
  have : i = j := Fin.ext (by have := hc a; omega)
  rw [this]

include hc in
/-- With all colours one the variable of a slot is the negative of the variable of its strand. -/
theorem cableVar_eq (x : Fin N) (r : Fin (c (cableBlock c hN x))) :
    cableVar k c hN ⟨cableBlock c hN x, r⟩ = -X x := by
  have h : (Finset.univ.filter fun y => cableBlock c hN y = cableBlock c hN x) = {x} := by
    ext y
    simp [(cableBlock_injective hN hc).eq_iff]
  have hr : (r : ℕ) = 0 := by have := hc (cableBlock c hN x); omega
  simp [cableVar, blockVar, blockPoly, h, hr]

/-- With all colours one the variable of the block of a strand. -/
abbrev strandVar (x : Fin N) : ColourVar c :=
  ⟨cableBlock c hN x, ⟨0, by rw [hc]; exact one_pos⟩⟩

/-- The ring of the colours one is the polynomial ring in the strands. -/
def unitEquiv : MvPolynomial (ColourVar c) k ≃ₐ[k] MvPolynomial (Fin N) k :=
  AlgEquiv.ofAlgHom (aeval (cableVar k c hN)) (aeval fun x => -X (strandVar hN hc x))
    (algHom_ext fun x => by
      simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, map_neg]
      rw [cableVar_eq k hN hc, neg_neg])
    (algHom_ext fun y => by
      obtain ⟨s, r⟩ := y
      obtain ⟨x, rfl⟩ : ∃ x, cableBlock c hN x = s :=
        ⟨cableSlot c hN (Equiv.refl _) ⟨s, r⟩, by simp [cableBlock]⟩
      have hr : (⟨cableBlock c hN x, r⟩ : ColourVar c) = strandVar hN hc x :=
        congrArg (Sigma.mk _) (Fin.ext (by have := hc (cableBlock c hN x); simp; omega))
      simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
      rw [cableVar_eq k hN hc, map_neg, aeval_X, neg_neg, ← hr])

include hc in
/-- With all colours one the polynomials in the strands, with the ring of the colours on both
sides, are that ring. -/
theorem htpyEquiv_restrictRight_blockRegular :
    HtpyEquiv ((blockRegular k c hN).restrictRight (cableVar k c hN) (cableVar_family k c hN))
      (regularGraded k (colourWeight c)) := by
  have hmul : ∀ i f, unitEquiv k hN hc (X i * f) =
      cableVar k c hN i * unitEquiv k hN hc f := fun i f => by
    rw [map_mul]
    exact congrArg (· * _) (aeval_X _ i)
  refine HtpyEquiv.symm (HtpyEquiv.of_eq
    (((ofPoly k (colourWeight c)).symm.trans (unitEquiv k hN hc).toLinearEquiv).trans
      (ofPoly k (BimoduleComplex.twoWeight N))) (fun i f => ?_) (fun i f => ?_)
    (fun p q f hf => ?_) fun f => map_zero _)
  · obtain ⟨f, rfl⟩ := (ofPoly k _).surjective f
    exact (congrArg (ofPoly k (BimoduleComplex.twoWeight N)) (hmul i f)).trans
      (regular_leftAct _ _).symm
  · obtain ⟨f, rfl⟩ := (ofPoly k _).surjective f
    exact (congrArg (ofPoly k (BimoduleComplex.twoWeight N)) (hmul i f)).trans
      (regular_rightAct _ _).symm
  · obtain ⟨f, rfl⟩ := (ofPoly k _).surjective f
    change f ∈ (if q = 0 then weightedHomogeneousSubmodule k _ p else ⊥ :
      Submodule k (MvPolynomial (ColourVar c) k)) at hf
    change unitEquiv k hN hc f ∈ (if q = 0 then weightedHomogeneousSubmodule k _ p else ⊥ :
      Submodule k (MvPolynomial (Fin N) k))
    split_ifs at hf ⊢ with hq
    · have : SetLike.GradedMonoid
          (weightedHomogeneousSubmodule k (BimoduleComplex.twoWeight N)) :=
        WeightedHomogeneousSubmodule.gradedMonoid
      exact aeval_mem (fun i => cableVar_family k c hN i) hf
    · rw [Submodule.mem_bot] at hf ⊢
      rw [hf, map_zero]

variable {k}

include hc in
/-- With all colours one a homotopy equivalence after extension to all polynomials is one before. -/
theorem htpyEquiv_of_extended {ι : Type} {wl : ι → ℤ}
    {M M' : GradedBimoduleComplex k wl (colourWeight c)}
    (h : HtpyEquiv (M.tensor (blockRegular k c hN)) (M'.tensor (blockRegular k c hN))) :
    HtpyEquiv M M' := by
  have key : ∀ M : GradedBimoduleComplex k wl (colourWeight c),
      HtpyEquiv ((M.tensor (blockRegular k c hN)).restrictRight (cableVar k c hN)
        (cableVar_family k c hN)) M := fun M =>
    (HtpyEquiv.tensor_restrictRight M _ _ _).trans
      (((HtpyEquiv.refl M).tensor (htpyEquiv_restrictRight_blockRegular k hN hc)).trans
        (HtpyEquiv.rightUnit M))
  exact (key M).symm.trans ((h.restrictRight _ _).trans (key M'))

end Unit

section Braids

variable (K : Type) [Field K] {n : ℕ}

/-- Words of one braid have homotopy equivalent complexes, extended on the right to all
polynomials in the strands of the cable, for any positive colours. -/
theorem htpyEquiv_extended_of_mk_eq (c : Fin n → ℕ) (hc : ∀ s, 1 ≤ c s)
    {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    HtpyEquiv ((braidComplex K c w).tensor (blockRegular K (endColours w c)
        (sum_endColours c rfl w)))
      ((braidComplex K c w').tensor (blockRegular K (endColours w' c)
        (sum_endColours c rfl w'))) := by
  have h₁ := isCableModel K c hc rfl w
  have h₂ := isCableModel K c hc rfl w'
  unfold IsCableModel at h₁ h₂
  rw [cableBraid_eq_of_mk_eq c rfl (mk_flipLetters_eq_of_mk_eq h)] at h₁
  exact h₁.symm.trans h₂

/-- The colours at the end of a word on strands of one colour. -/
theorem endColours_const (w : List (Fin (n - 1) × Bool)) (a : ℕ) :
    endColours w (fun _ => a) = fun _ => a := by
  induction w with
  | nil => rfl
  | cons l w ih => exact ih

/-- Words of one braid, on strands of colour one, have homotopy equivalent complexes. -/
theorem htpyEquiv_braidComplex_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    HtpyEquiv (recolour (endColours_const w 1) (braidComplex K (fun _ => 1) w))
      (recolour (endColours_const w' 1) (braidComplex K (fun _ => 1) w')) := by
  have key : ∀ {c c' : Fin n → ℕ} (hc : c = fun _ => 1) (hc' : c' = fun _ => 1)
      (hN : ∑ a, c a = ∑ a : Fin n, 1) (hN' : ∑ a, c' a = ∑ a : Fin n, 1)
      (M : GradedBimoduleComplex K (colourWeight fun _ : Fin n => 1) (colourWeight c))
      (M' : GradedBimoduleComplex K (colourWeight fun _ : Fin n => 1) (colourWeight c')),
      HtpyEquiv (M.tensor (blockRegular K c hN)) (M'.tensor (blockRegular K c' hN')) →
        HtpyEquiv (recolour hc M) (recolour hc' M') := by
    rintro _ _ rfl rfl hN hN' M M' h
    exact htpyEquiv_of_extended hN (fun _ => rfl) h
  exact key _ _ _ _ _ _ (htpyEquiv_extended_of_mk_eq K (fun _ => 1) (fun _ => le_rfl) h)

/-- On strands of colour one the complex of a letter followed by its inverse is homotopy
equivalent to the ring. -/
theorem htpyEquiv_braidComplex_cancel (j : Fin (n - 1)) (e : Bool) :
    HtpyEquiv (braidComplex K (fun _ : Fin n => 1) [(j, e), (j, !e)])
      (regularGraded K (colourWeight fun _ : Fin n => 1)) :=
  htpyEquiv_braidComplex_of_mk_eq K (w := [(j, e), (j, !e)]) (w' := []) <| congrArg _ <| by
    rw [← FreeGroup.one_eq_mk]
    exact Quot.sound FreeGroup.Red.Step.cons_not

end Braids
end FurtherTheory.SingularSoergel
