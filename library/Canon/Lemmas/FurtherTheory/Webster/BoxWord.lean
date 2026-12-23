import Canon.Lemmas.FurtherTheory.Webster.BoxChange
import Canon.Lemmas.FurtherTheory.Webster.BoxIdempotent
import Canon.Lemmas.FurtherTheory.Webster.ExtremalRanks

/-!
# Cups and caps along all reduced words of the longest element

Webster fixes a reduced word of the longest element to write down the box of a cap. Two such words
give idempotents whose images between the red ends are conjugate, so the bimodules of the cap are
isomorphic, and the functors of cups and caps are the same.

## Main results

* `FurtherTheory.Webster.relationData_iff`: a property of the bimodules of a cap, up to isomorphism,
  does not depend on the word.
* `FurtherTheory.Webster.isCup_iff_of_isLongestWord`,
  `FurtherTheory.Webster.isCap_iff_of_isLongestWord`: nor do cups and caps.
-/

universe u v

open CategoryTheory Limits
open scoped TensorProduct

namespace FurtherTheory.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup KhovanovStudies.WebsterCupWord
open KLR.StendhalAlgebra.ofTensorKLR (segStart splitTriples mem_splitTriples segmentHom)
open KLRAlgebra (Seq lo hi)

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ}
  {j : Fin (l + 1)} {g : Multiset I}

variable (C Q lamPlus j) in
/-- The box is that of an idempotent of the divided powers of its word. -/
theorem exists_capBox_eq {w : List I} (hg : content C w (lamPlus j.castSucc) = g) :
    ∃ E : KLRAlgebra Q g, IsExtremalIdem C (lamPlus j.castSucc) w E ∧
      capBox C Q lamPlus j w = ⟨g, TensorProductAlgebra.flip Q _ (boxHom lamPlus j g Q E)⟩ := by
  obtain rfl : KLRAlgebra.divContent
      (extremalSequence C w fun i => (lamPlus j.castSucc i : ℤ)) = g :=
    (content_eq_divContent C w _).symm.trans hg
  exact ⟨_, ⟨KLRAlgebra.dividedSeqIdem_mul_self Q _, KLRAlgebra.dividedSeqIdem_mem_grading Q _ _,
    FloerLinks.Webster.hasSplitting_dividedSeqIdem C.pairing Q C.symm _⟩,
    capBox_eq_boxHom C Q lamPlus j w⟩

/-- Words that begin with more equal letters than the weight of the left red end vanish. -/
theorem boxHom_wordIdem_eq_zero (i : I) (L : List I) :
    boxHom lamPlus j g Q (KacMoody.wordIdem Q g
      (List.replicate (lamPlus j.castSucc i + 1) i ++ L)) = 0 := by
  by_cases h : ((List.replicate (lamPlus j.castSucc i + 1) i ++ L : List I) : Multiset I) = g
  · have hg : lamPlus j.castSucc i < Multiset.card g := by
      rw [← h, Multiset.coe_card, List.length_append, List.length_replicate]
      omega
    rw [KacMoody.wordIdem_of_eq h]
    refine (congrArg _ (betweenHom_idem _)).trans (idem_between_eq_zero _ i hg fun a ha => ?_)
    exact (List.getElem_append_left (by rw [List.length_replicate]; omega)).trans
      (List.getElem_replicate _)
  · rw [KacMoody.wordIdem_of_ne h, map_zero]

variable (hQ : IsParameterPolynomials C Q)
include hQ

/-- Only finitely many degrees of diagrams between the red ends are not zero. -/
theorem finite_degree_boxHom :
    {n | ∃ r ∈ KLRAlgebra.grading C.pairing Q g n, boxHom lamPlus j g Q r ≠ 0}.Finite := by
  have := TensorProductAlgebra.finite_of_parameters hQ (capPair lamPlus j) g
  have : IsNoetherian k (TensorProductAlgebra Q (capPair lamPlus j) g) :=
    @isNoetherian_of_isNoetherianRing_of_finite k _ _
      (instRingTensorProductAlgebra Q (capPair lamPlus j) g).toAddCommGroup
      (instAlgebraTensorProductAlgebra Q (capPair lamPlus j) g).toModule _ this
  have hind := (TensorProductAlgebra.isInternal_grading (lam := capPair lamPlus j) (ν := g)
    (CartanPairing.isHomogeneous_pairing C fun i j _ => hQ.isWeightedHomogeneous_pairing i j)
    (CartanPairing.pairing_self C)).submodule_iSupIndep
  refine (WellFoundedGT.finite_ne_bot_of_iSupIndep hind).subset fun n hn h0 => ?_
  obtain ⟨r, hr, hne⟩ := hn
  refine hne ?_
  have h : boxHom lamPlus j g Q r ∈ TensorProductAlgebra.grading C.pairing (fun i => C.d i) Q
      (capPair lamPlus j) g n :=
    TensorProductAlgebra.mk_mem_grading Q _ _ _ (StendhalAlgebra.blockHom_mem_grading Q _ _ _
      (CartanPairing.pairing_self C) _ hr)
  rwa [h0, Submodule.mem_bot] at h

omit hQ

variable [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] {w w' : List I}
  (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w')

variable (C D) in
/-- A property of the relations of a cap only depends on its bimodules up to isomorphism. -/
def IsIsoInvariant (P : RelationData Q lamPlus j → Prop) : Prop :=
  ∀ (g : Multiset I) (R R' : ∀ ν : Multiset I,
      Set (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + g))),
    (∀ σ ν, Nonempty (quotientBimodule C Q D (⟨g, R⟩ : RelationData Q lamPlus j) σ ν ≅
      quotientBimodule C Q D (⟨g, R'⟩ : RelationData Q lamPlus j) σ ν)) → P ⟨g, R⟩ → P ⟨g, R'⟩

include hw hw' in
/-- Such a property is the same for all reduced words of the longest element. -/
theorem relationData_iff {P : RelationData Q lamPlus j → Prop} (hP : IsIsoInvariant C D P) :
    P (relationData C Q D lamPlus j w) ↔ P (relationData C Q D lamPlus j w') := by
  let R : (Σ' g : Multiset I, TensorProductAlgebra Q (capPair lamPlus j) g) →
      RelationData Q lamPlus j :=
    fun B => ⟨B.1, relationSet C Q D lamPlus j B⟩
  have e : ∀ v : List I, relationData C Q D lamPlus j v = R (capBox C Q lamPlus j v) := fun v =>
    congrArg (PSigma.mk _) (funext (setOf_isCapRelation v))
  have key : ∀ {v v' : List I}, C.IsLongestWord v → C.IsLongestWord v' →
      P (relationData C Q D lamPlus j v) → P (relationData C Q D lamPlus j v') := by
    intro v v' hv hv' h
    obtain ⟨E, hE, h1⟩ := exists_capBox_eq C Q lamPlus j (w := v) rfl
    obtain ⟨E', hE', h2⟩ := exists_capBox_eq C Q lamPlus j (w := v')
      (content_eq_of_isLongestWord C hv' hv _)
    have := TensorProductAlgebra.finite_of_parameters (Fact.out : IsParameterPolynomials C Q)
      (capPair lamPlus j) (content C v (lamPlus j.castSucc))
    obtain ⟨r, hr, r', hr', hrr⟩ := exists_exchange_of_isExtremalIdem
      (Fact.out : IsParameterPolynomials C Q) (finite_degree_boxHom Fact.out)
      boxHom_wordIdem_eq_zero hv hv' hE hE'
    rw [e, h1] at h
    rw [e, h2]
    exact hP _ _ _ (fun σ ν => nonempty_quotientBimodule_iso_of_exchange hr hr' hrr σ ν) h
  exact ⟨key hw hw', key hw' hw⟩

include hw hw' in
/-- **A cup does not depend on the reduced word of the longest element.** -/
theorem isCup_iff_of_isLongestWord (Φ : Cat C Q D (lamPlus ∘ gapSkip j) ⥤ Cat C Q D lamPlus) :
    IsCup C D Q w lamPlus j Φ ↔ IsCup C D Q w' lamPlus j Φ := by
  let P : ℕ → ℕ → ℕ → RelationData Q lamPlus j → Prop := fun σ a t S =>
    (∀ ν : Multiset I, ∃ K : ScaledDerivedCategory C Q D (lamPlus ∘ gapSkip j) ν ⥤
        ScaledDerivedCategory C Q D lamPlus (ν + S.1),
      IsDerivedTensor (bimoduleOfLeft (TensorProductAlgebra.flipHom Q lamPlus)
          (unop_flipHom_mem C Q D) (quotientBimodule C Q D S (-(D * σ : ℤ)) ν)) K ∧
        Nonempty (Φ ⋙ Pi.eval _ (ν + S.1) ≅ Pi.eval _ ν ⋙ K ⋙
          shift C Q D lamPlus (ν + S.1) (D * a) (-(t : ℤ)))) ∧
    ∀ μ : Multiset I, ¬S.1 ≤ μ →
      ∀ X : Cat C Q D (lamPlus ∘ gapSkip j), IsZero ((Φ.obj X) μ)
  have e : ∀ v : List I, IsCup C D Q v lamPlus j Φ = P (boxShift C v (lamPlus j.castSucc))
      (KLR.CupCap.twoRho C v (lamPlus j.castSucc)) (twoRhoCheck C v (lamPlus j.castSucc))
      (relationData C Q D lamPlus j v) := fun _ => rfl
  rw [e, e, FloerLinks.Webster.boxShift_eq_of_isLongestWord C hw' hw, twoRho_eq_sum_content,
    twoRho_eq_sum_content, twoRhoCheck_eq_card_content, twoRhoCheck_eq_card_content,
    content_eq_of_isLongestWord C hw' hw]
  refine relationData_iff hw hw' fun g R R' hR hK => ⟨fun ν => ?_, hK.2⟩
  obtain ⟨K, hK, hK'⟩ := hK.1 ν
  obtain ⟨γ⟩ := hR (-(D * (boxShift C w (lamPlus j.castSucc)) : ℤ)) ν
  obtain ⟨γ'⟩ := nonempty_bimoduleOfLeft_iso (TensorProductAlgebra.flipHom Q lamPlus)
    (unop_flipHom_mem C Q D) γ
  exact ⟨K, isDerivedTensor_of_iso γ' hK, hK'⟩

include hw hw' in
/-- **A cap does not depend on the reduced word of the longest element.** -/
theorem isCap_iff_of_isLongestWord (Φ : Cat C Q D lamPlus ⥤ Cat C Q D (lamPlus ∘ gapSkip j)) :
    IsCap C D Q w lamPlus j Φ ↔ IsCap C D Q w' lamPlus j Φ := by
  let P : ℕ → RelationData Q lamPlus j → Prop := fun σ S =>
    ∀ ν : Multiset I, ∃ K : ScaledDerivedCategory C Q D lamPlus (ν + S.1) ⥤
        ScaledDerivedCategory C Q D (lamPlus ∘ gapSkip j) ν,
      IsDerivedTensor (bimoduleOfLeftSwap (TensorProductAlgebra.flipHom Q (lamPlus ∘ gapSkip j))
          (unop_flipHom_mem C Q D) (quotientBimodule C Q D S (-(D * σ : ℤ)) ν)) K ∧
        Nonempty (Φ ⋙ Pi.eval _ ν ≅ Pi.eval _ (ν + S.1) ⋙ K)
  have e : ∀ v : List I, IsCap C D Q v lamPlus j Φ = P (boxShift C v (lamPlus j.castSucc))
      (relationData C Q D lamPlus j v) := fun _ => rfl
  rw [e, e, FloerLinks.Webster.boxShift_eq_of_isLongestWord C hw' hw]
  refine relationData_iff hw hw' fun g R R' hR hK ν => ?_
  obtain ⟨K, hK, hK'⟩ := hK ν
  obtain ⟨γ⟩ := hR (-(D * (boxShift C w (lamPlus j.castSucc)) : ℤ)) ν
  obtain ⟨γ'⟩ := nonempty_bimoduleOfLeftSwap_iso
    (TensorProductAlgebra.flipHom Q (lamPlus ∘ gapSkip j)) (unop_flipHom_mem C Q D) γ
  exact ⟨K, isDerivedTensor_of_iso γ' hK, hK'⟩

end FurtherTheory.Webster
