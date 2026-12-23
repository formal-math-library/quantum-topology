import Canon.Lemmas.FurtherTheory.Webster.CupCapAdjoint
import Canon.Lemmas.FloerLinks.Webster.Moves.ShiftPast
import Canon.Lemmas.KhovanovStudies.WebsterDiagramExamples.FundamentalUnknot
import Canon.Lemmas.FurtherNotions.Webster.TwoStepAdjunction

/-!
# The cap is the shifted right adjoint of the cup

For two ends labelled `1` the trace is an adjoint of the coevaluation on the other side too: the cup
is left adjoint to the cap with the shift `(2⟨μ, ρ⟩)[-2ρ^∨(μ)]`.

## Main results

* `FurtherNotions.Webster.nonempty_adjunction_isCup_isCap`
* `FurtherNotions.Webster.exists_rightAdjoint_of_isCap`
-/

universe u

open CategoryTheory Limits MulOpposite
open scoped TensorProduct

noncomputable section

namespace FurtherNotions.Webster

open KhovanovStudies.WebsterCapValue (TwoStep blockWord blockIdem)
open KhovanovStudies.WebsterDiagram (endsTwoStep EndsTop EndsBottom)
open FloerLinks.Webster FoamCat.Webster FurtherTheory.WebsterCups
open KLR KLR.CupCap QuantumGroup
open KLR.TensorProductAlgebra (flipHom flip_flip)

/-- A nonzero element at `e` of a simple module spans it and is killed by `a`. -/
theorem span_of_fixed {k A N : Type u} [Field k] [Ring A] [Algebra k A] (T : TwoStep k A)
    [AddCommGroup N] [Module A N] {p x : N} (hep : T.e • p = p) (hap : T.a • p = 0)
    (hspan : ∀ y : N, ∃ z : A, z • p = y) (hex : T.e • x = x) (hx : x ≠ 0) :
    T.a • x = 0 ∧ ∀ y : N, ∃ z : A, z • x = y := by
  obtain ⟨z, hz⟩ := hspan x
  obtain ⟨r, hr⟩ := T.exists_smul_e z
  have hx' : x = algebraMap k A r • p := by
    calc x = T.e • z • T.e • p := by rw [hep, hz, hex]
      _ = (T.e * z * T.e) • p := by rw [mul_smul, mul_smul]
      _ = algebraMap k A r • p := by rw [hr, Algebra.smul_def, mul_smul, hep]
  have hr0 : r ≠ 0 := fun h => hx (by rw [hx', h, map_zero, zero_smul])
  refine ⟨by rw [hx', ← mul_smul, ← Algebra.commutes, mul_smul, hap, smul_zero], fun y => ?_⟩
  obtain ⟨z', rfl⟩ := hspan y
  exact ⟨z' * algebraMap k A r⁻¹, by
    rw [hx', ← mul_smul, mul_assoc, ← map_mul, inv_mul_cancel₀ hr0, map_one, mul_one]⟩

section Flip

variable {I k : Type u} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (i : I)

/-- The idempotents of the positions have degree `0`. -/
theorem blockIdem_mem_grading (C : CartanDatum I) (D n : ℕ) : blockIdem Q i n ∈
    TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q fundamentalEnds
      ({i} : Multiset I) 0 :=
  TensorProductAlgebra.idem_mem_grading (form C D) (symmetrizer C D) Q fundamentalEnds
    (StendhalTriple.onePos fundamentalEnds i n)

/-- The reflection exchanges the crossings of the black strand with the second red one. -/
theorem flip_blockWord_left : TensorProductAlgebra.flip Q fundamentalEnds (blockWord Q i 0 2 1) =
    blockWord Q i 0 1 2 := by
  refine Eq.trans (congrArg _ ?_) (KhovanovStudies.WebsterDiagram.flip_mk_upAt Q i)
  refine congrArg (TensorProductAlgebra.mk Q fundamentalEnds) ?_
  rw [StendhalAlgebra.word, pow_zero, one_mul,
    StendhalAlgebra.path_eq_pathLeft Q fundamentalEnds i (show 1 ≤ 2 by norm_num)]
  show StendhalAlgebra.upAt Q fundamentalEnds i 1 * StendhalAlgebra.idemAt Q fundamentalEnds i 2 = _
  rw [StendhalAlgebra.upAt_mul_idemAt]

end Flip

/-- Half of the shift of a right adjoint of a derived tensor product can be moved to the left. -/
theorem nonempty_adjunction_half {I : Type u} {C : CartanDatum I} {k : Type u} [Field k]
    {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] {l l' : ℕ}
    {ls : Fin l → I → ℕ} {ν : Multiset I} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}
    (hres' : HasUpperResolutions C Q D ls' ν')
    {P : RightGradedModuleCat.GradedBimodule (grading C Q D ls' ν') (grading C Q D ls ν) ℤ}
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    {K' : ScaledDerivedCategory C Q D ls' ν' ⥤ ScaledDerivedCategory C Q D ls ν}
    (hK' : IsDerivedTensor P K') {c t : ℤ} (a : K ⊣ K' ⋙ shift C Q D ls ν (c + c) (t + t)) :
    Nonempty (K ⋙ shift C Q D ls' ν' c t ⊣ K' ⋙ shift C Q D ls ν c t) := by
  obtain ⟨γ⟩ := nonempty_shift_comp_derivedTensor_iso hres' hK' (-c) (-t)
  have a' := shiftAdjunction C Q D ls' ν' (-c) (-t)
  rw [neg_neg, neg_neg] at a'
  exact ⟨(a.comp a').ofNatIsoRight ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight γ _ ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft K'
      (derivedShiftAdd C Q D ls ν (-c) (-t) (c + c) (t + t) ≪≫ eqToIso (by
        rw [neg_add_cancel_left, neg_add_cancel_left])))⟩

section Cup

variable {I k : Type u} {C : CartanDatum I} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]

/-- Every module over a block without black strands is projective, and the block has resolutions. -/
theorem projective_and_hasUpperResolutions_zero {l : ℕ} (ls : Fin l → I → ℕ) :
    (∀ M : Mod C Q D ls 0, Projective M) ∧ HasUpperResolutions C Q D ls 0 := by
  have := (RingEquiv.ofBijective (algebraMap k _)
    (TensorProductAlgebra.algebraMap_zero_bijective Q ls)).isSemisimpleRing
  exact ⟨fun M => (projective_mod_iff C Q D ls 0 M).2
    (Module.projective_of_isSemisimpleRing _ _),
    hasUpperResolutions_of_hasFiniteGlobalDimension
      (hasFiniteGlobalDimension_of_isSemisimpleRing _)⟩

variable [DecidableEq I]

/-- On the block of the strand between the ends the derived tensor product of the cup is left
adjoint to that of the cap with the shift `(2d_i)[-2]`. -/
theorem nonempty_adjunction_derivedTensor_fundamental (i : I)
    {K : ScaledDerivedCategory C Q D (fundamentalEnds ∘ gapSkip (0 : Fin 1)) 0 ⥤
      ScaledDerivedCategory C Q D fundamentalEnds
        ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1))}
    {K' : ScaledDerivedCategory C Q D fundamentalEnds
        ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) ⥤
      ScaledDerivedCategory C Q D (fundamentalEnds ∘ gapSkip (0 : Fin 1)) 0}
    (hK : IsDerivedTensor (cupBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0) K)
    (hK' : IsDerivedTensor (capBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0) K') :
    Nonempty (K ⊣ K' ⋙ shift C Q D _ 0 (D * C.d i + D * C.d i) (-2)) := by
  obtain ⟨hproj, hres⟩ := projective_and_hasUpperResolutions_zero (C := C) (Q := Q) (D := D)
    (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))
  obtain ⟨p, hp, hep, hp0⟩ := exists_middle C D i Q
  obtain ⟨g, hspan, heg, hag⟩ := KhovanovStudies.WebsterDiagram.exists_coevaluation_generator C D Q i
  have hA := TensorProductAlgebra.algebraMap_zero_bijective Q
    (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))
  obtain ⟨hap, hspan'⟩ := span_of_fixed (mapTwoStep (endsTwoStep C Q i) (scalarTensorEquiv hA))
    heg hag hspan hep hp0
  let ν' : Multiset I := (0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)
  have hres' : HasUpperResolutions C Q D (fundamentalEnds (I := I)) ν' :=
    KhovanovStudies.WebsterCapValue.hasUpperResolutions_fundamentalEnds Q i
  let T := endsTwoStep C Q i
  have he : T.e ∈ grading C Q D fundamentalEnds ν' 0 := blockIdem_mem_grading Q i C D 1
  have hf : T.f ∈ grading C Q D fundamentalEnds ν' 0 := blockIdem_mem_grading Q i C D 2
  have ha : T.a ∈ grading C Q D fundamentalEnds ν' (D * C.d i) :=
    KhovanovStudies.WebsterDiagram.blockWord_right_mem_grading C D Q i
  have hb : T.b ∈ grading C Q D fundamentalEnds ν' (D * C.d i) :=
    KhovanovStudies.WebsterDiagram.blockWord_left_mem_grading C D Q i
  have hψb : unop (flipHom Q fundamentalEnds T.b) = T.a := flip_blockWord_left Q i
  have h := nonempty_adjunction_of_twoStep hA T he hf ha hb (TensorProductAlgebra.flip_idem Q _ _)
    (TensorProductAlgebra.flip_idem Q _ _)
    ((congrArg _ hψb.symm).trans (TensorProductAlgebra.flip_flip Q _ _)) hψb hp hp0 hep hap hspan'
    hproj hres
  exact h hres' hK hK'

/-- **The cup is left adjoint to the cap with the shift `(2⟨μ, ρ⟩)[-2ρ^∨(μ)]`**, here
`(d_i)[-1]`. -/
theorem nonempty_adjunction_isCup_isCap {i : I}
    {Φ : Cat C Q D (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) ⥤ Cat C Q D fundamentalEnds}
    (hΦ : IsCup C D Q [i] fundamentalEnds (0 : Fin 1) Φ)
    {Ψ : Cat C Q D (fundamentalEnds (I := I)) ⥤ Cat C Q D (fundamentalEnds ∘ gapSkip (0 : Fin 1))}
    (hΨ : IsCap C D Q [i] fundamentalEnds (0 : Fin 1) Ψ) :
    Nonempty (Φ ⊣ Ψ ⋙ shiftAll C Q D _ (D * C.d i) (-1)) := by
  have ha : (D * twoRho C [i] ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))) : ℤ) =
      (D * C.d i : ℤ) := by
    simp [twoRho, extremalSequence, fundamentalEnds]
  have ht : (-(twoRhoCheck C [i] ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))) : ℤ)) =
      -1 := by
    simp [twoRhoCheck, extremalSequence, fundamentalEnds]
  have h0 := hΦ.1 0
  rw [ha, ht] at h0
  obtain ⟨K, hK, ⟨e⟩⟩ := h0
  obtain ⟨K', hK', ⟨e'⟩⟩ := hΨ 0
  obtain ⟨a₀⟩ := nonempty_adjunction_derivedTensor_fundamental i hK hK'
  have hres' : HasUpperResolutions C Q D (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) :=
    KhovanovStudies.WebsterCapValue.hasUpperResolutions_fundamentalEnds Q i
  let ls₀ := fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)
  have a₁ : K ⊣ K' ⋙ shift C Q D ls₀ 0 (D * C.d i + D * C.d i) (-1 + -1) := a₀
  obtain ⟨a⟩ := nonempty_adjunction_half hres' hK' a₁
  have hzero : ∀ {ν : Multiset I}, ν ≠ 0 → ∀ X : ScaledDerivedCategory C Q D ls₀ ν, IsZero X :=
    fun hν X => haveI := TensorProductAlgebra.subsingleton_of_no_red Q ls₀ hν
      KhovanovStudies.WebsterBlocks.isZero_of_subsingleton_algebra C Q D ls₀ X
  refine ⟨adjunctionOfFactor a e (Functor.isoWhiskerRight e' (shift C Q D ls₀ 0 (D * C.d i) (-1)))
    (isZero_zeroObj C Q D _) (isZero_zeroObj C Q D _) (fun X μ hμ => ?_) fun X ν hν => hzero hν _⟩
  by_cases hle : capContent C [i] (fundamentalEnds (I := I)) (0 : Fin 1) ≤ μ
  · obtain ⟨ν, rfl⟩ : ∃ ν, μ = ν + capContent C [i] fundamentalEnds (0 : Fin 1) :=
      ⟨_, (tsub_add_cancel_of_le hle).symm⟩
    obtain ⟨L, hL, ⟨f⟩⟩ := hΦ.1 ν
    exact (isZero_shift C Q D _ _ _ _ (isZero_of_isDerivedTensor hL
      (hzero (fun h => hμ (h ▸ rfl)) (X ν)))).of_iso (f.app X)
  · exact hΦ.2 μ hle X

/-- The cap is `R(-d_i)[1]` for the right adjoint `R` of the cup. -/
theorem exists_rightAdjoint_of_isCap {i : I}
    {Φ : Cat C Q D (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) ⥤ Cat C Q D fundamentalEnds}
    (hΦ : IsCup C D Q [i] fundamentalEnds (0 : Fin 1) Φ)
    {Ψ : Cat C Q D (fundamentalEnds (I := I)) ⥤ Cat C Q D (fundamentalEnds ∘ gapSkip (0 : Fin 1))}
    (hΨ : IsCap C D Q [i] fundamentalEnds (0 : Fin 1) Ψ) :
    ∃ R, Nonempty (Φ ⊣ R) ∧ Nonempty (Ψ ≅ R ⋙ shiftAll C Q D _ (-(D * C.d i)) 1) :=
  ⟨_, nonempty_adjunction_isCup_isCap hΦ hΨ,
    ⟨(Functor.rightUnitor Ψ).symm ≪≫ Functor.isoWhiskerLeft Ψ ((shiftAllZero C Q D _).symm ≪≫
      eqToIso (by rw [add_neg_cancel, neg_add_cancel]) ≪≫
      (shiftAllAdd C Q D _ (D * C.d i) (-1) (-(D * C.d i)) 1).symm) ≪≫
      (Functor.associator _ _ _).symm⟩⟩

end Cup

end FurtherNotions.Webster
