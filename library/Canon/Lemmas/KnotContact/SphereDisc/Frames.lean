/-
The linearised equation of a disc of the symplectisation at its ends.
-/
import Canon.Lemmas.KnotContact.SphereDisc.Ends
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SameDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FreeRegular

/-!
# The linearised equation at the ends of a disc

The linearised operator of a disc of the symplectisation carries sections that decay at the ends to
admitted right-hand sides.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate
open Complex (I)

noncomputable section

namespace KnotContact.IsConicalDisc

variable {J : Phase → Phase →L[ℝ] Phase} {B : Phase → (Fin 3 → ℝ) →L[ℝ] Phase} {k : ℕ}
  {x : Fin k → ℝ} {u : ℂ → Phase} {a : Option (Fin k) → Phase} {ℓ : Option (Fin k) → ℝ}
  (h : IsConicalDisc J B x u a ℓ)

include h

/-- **Regular discs** of the symplectisation, with sections that move all ends. -/
theorem isRegular_iff_isFreelyRegular : ((conicalTarget J B).problem x u
    ((complexFrame J (a none)).inverse (0, (a none).2))).IsRegular ↔
      (conicalTarget J B).IsFreelyRegular x u :=
  h.hasEndSpeeds.isRegular_iff h.isDisc h.isComplex

/-- In the coordinates of the ends the term of order zero is bounded with all derivatives. -/
theorem isEndBounded_potential (e : Option (Fin k)) : IsEndBounded (endSign e) fun w =>
    conj (Complex.exp w) • (conicalTarget J B).potential u (endPoint x e w) := by
  have hT := h.isComplex
  have hσ : endSign e ≠ 0 := by rcases endSign_eq e with h | h <;> simp [h]
  obtain ⟨R, hR, hu⟩ := h.isDisc.exists_contDiffOn_exp (e.elim 0 x) hσ
  have hU := h.isCylinderMap e
  have h1 := FramedTarget.isExpDecaying_potential hT h.isInvariant hU
    (h.cylindrical.fderiv_flowCylinder (h.norm_start e) (ℓ e)) (endSign_eq e) hu (h.asymptotic e)
  refine h1.isEndBounded_of_sub (R := R) (endSign_eq e) (FramedTarget.contDiffOn_endTerm hT hU) ?_
  exact contDiff_conj_exp.contDiffOn.smul ((hT.contDiffOn_potential h.isDisc.contDiffOn
    h.isDisc.fibre_ne_zero).comp (contDiff_endPoint _ e).contDiffOn
      fun w hw => hR w hw.1 (le_of_lt hw.2))

/-- **Sections that decay at the ends** have admitted right-hand sides. -/
theorem dbarOperator_mem_discTargets {ξ : ℂ → Vec} (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf x))
    (hd : ∀ e, IsExpDecaying (endSign e) fun w => ξ (endPoint x e w)) :
    dbarOperator x ((conicalTarget J B).potential u) ξ ∈ discTargets x := by
  have hT := h.isComplex
  refine mem_discTargets_iff.2 ⟨fun z hz => if_neg hz, contDiffOn_dbarOperator
    (hT.contDiffOn_potential h.isDisc.contDiffOn h.isDisc.fibre_ne_zero) hξ, fun e => ?_⟩
  obtain ⟨R, hs⟩ := exists_contDiffOn_endPoint hξ e
  obtain ⟨R', hR'⟩ := exists_mapsTo_endPoint x e
  let L : Vec × (ℂ →L[ℝ] Vec) →L[ℝ] Vec :=
    (ContinuousLinearMap.apply ℝ Vec (1 : ℂ) + I • ContinuousLinearMap.apply ℝ Vec I).comp
      (.snd ℝ _ _)
  have hA := (isEndBounded_const (endSign e) L).add ((h.isEndBounded_potential e).clm_comp
    ((ContinuousLinearMap.compL ℝ (Vec × (ℂ →L[ℝ] Vec)) Vec Vec).flip (.fst ℝ _ _)))
  refine (hA.clm_apply (endSign_eq e) ((hd e).prodMk_fderivWithin hs) (R := R) ?_).congr
    (R := max R R') fun w hw hw' => ?_
  · exact fun w hw => ((contDiffWithinAt_of_end hs hw.1 hw.2).prodMk ((contDiffWithinAt_of_end hs
      hw.1 hw.2).fderivWithin_right uniqueDiffOn_endStrip (by simp) hw.1)).mono fun _ h => h.1
  · have hz := hR' ⟨hw, (le_max_right _ _).trans_lt hw'⟩
    have h1 (a : ℂ) : fderivWithin ℝ (fun w => ξ (endPoint x e w)) endStrip w a =
        fderivWithin ℝ ξ upperHalf (endPoint x e w) (Complex.exp w * a) :=
      fderivWithin_comp_exp hw ((contDiffWithinAt_of_end hs hw
        ((le_max_left _ _).trans_lt hw')).differentiableWithinAt (by simp)) a
    have h2 := apply_add_I_smul
      (fderivWithin ℝ ξ upperHalf (endPoint x e w)).toLinearMap (Complex.exp w)
    rw [dbarOperator, if_pos hz, smul_add]
    refine congrArg₂ (· + ·) (h2.symm.trans ?_) rfl
    exact congrArg₂ (fun a b => a + I • b) (h1 1).symm (h1 I).symm

/-- Linear maps that do not see the scale of covectors, applied to functions that decay. -/
theorem isExpDecaying_apply {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {A : Phase → F →L[ℝ] G}
    (hA : ContDiffOn ℝ ∞ A {y | y.2 ≠ 0})
    (hs : ∀ (c : ℝ) (y : Phase), 0 < c → y.2 ≠ 0 → A (scaleFibre c y) = A y)
    {e : Option (Fin k)} {f : ℂ → F} {R : ℝ} (hf : IsExpDecaying (endSign e) f)
    (hfs : ContDiffOn ℝ ∞ f {w ∈ endStrip | R ≤ endSign e * w.re}) :
    IsExpDecaying (endSign e) fun w => A (u (endPoint x e w)) (f w) :=
  (h.isEndBounded_comp hA hs e).clm_apply (endSign_eq e) hf
    (hfs.mono fun _ hw => ⟨hw.1, le_of_lt hw.2⟩)

end KnotContact.IsConicalDisc

end
