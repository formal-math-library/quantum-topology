/-
Turns of coupled operators beside partners.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledRatios
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ExchangeStructure
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.RatioTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedLimits

/-!
# Turned limits beside partners

The numbers of limits beside partners are the ratio of coherent signs and complex ones.  A turn of
the limits which commutes with the complex structure and keeps the coherent signs changes all these
numbers by the same sign.

## Main results

* `FurtherProofs.InstantonKnot.CoupledEnd.termSum_comp_path`: turned limits of coupled operators.
* `FurtherProofs.InstantonKnot.exchange_comp_termSum`: turns which an exchange does not see.
* `FurtherProofs.InstantonKnot.ArePartnerPaths.turned`: turned limits have the same partners.
* `FurtherProofs.InstantonKnot.IsTurn.exists_forall_eq_mul_of_partner`: **one sign for all turned
  limits beside partners.**
-/

open ContinuousLinearMap MeasureTheory WithLp
open AffineMap (lineMap_apply_module')
open FloerAnalysis (fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Paths

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace ℝ H₂]

/-- Turned limits move to their complex linear parts. -/
theorem comp_linearTerm {J C g c β β' : H₁ →L[ℝ] H₁} (hJ : J ∘L J = -.id ℝ H₁)
    (hgJ : J ∘L g = g ∘L J) (hc : J ∘L c + C ∘L g = g ∘L C + c ∘L J) (hβ : g ∘L β = c + β' ∘L g)
    (z : unitInterval) : g ∘L linearTerm J C z β = c + linearTerm J C z β' ∘L g := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 (x : H₁) : J (J x) = -x := DFunLike.congr_fun hJ x
  have h2 (x : H₁) : g (J x) = J (g x) := (DFunLike.congr_fun hgJ x).symm
  have h3 (x : H₁) : g (β x) = c x + β' (g x) := DFunLike.congr_fun hβ x
  have h4 : J (J (c x) + C (g x)) = J (g (C x) + c (J x)) := congrArg J (DFunLike.congr_fun hc x)
  simp only [map_add, h1] at h4
  simp only [linearTerm, lineMap_apply_module', conjugateTerm, add_apply, neg_apply, sub_apply,
    smul_apply, ContinuousLinearMap.comp_apply, map_add, map_sub, map_smul, map_neg, h2, h3]
  linear_combination (norm := module) (z / 2 : ℝ) • h4

/-- The identity is a turn. -/
theorem isTurn_id (R : PathOperator H₁) : IsTurn R (.const ℝ (.id ℝ H₁)) (.const ℝ 0) :=
  isTurn_const_iff.2 ⟨.id, .id ℝ H₁, 0, rfl, rfl, by simp, .id⟩

/-- Paths of turned limits beside partners. -/
theorem termSum_comp_besidePath {J C : WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)}
    {g₁ c₁ : H₁ →L[ℝ] H₁} {g₂ c₂ : H₂ →L[ℝ] H₂} {p p' : unitInterval → H₁ →L[ℝ] H₁}
    {q q' : unitInterval → H₂ →L[ℝ] H₂} (hJ : J ∘L J = -.id ℝ _)
    (hgJ : J ∘L termSum g₁ g₂ = termSum g₁ g₂ ∘L J)
    (hc : J ∘L termSum c₁ c₂ + C ∘L termSum g₁ g₂ = termSum g₁ g₂ ∘L C + termSum c₁ c₂ ∘L J)
    (hp : ∀ z, g₁ ∘L p z = c₁ + p' z ∘L g₁) (hq : ∀ z, g₂ ∘L q z = c₂ + q' z ∘L g₂)
    (z : unitInterval) : termSum g₁ g₂ ∘L besidePath J C p q z =
      termSum c₁ c₂ + besidePath J C p' q' z ∘L termSum g₁ g₂ :=
  comp_linearTerm hJ hgJ hc (termSum_comp_termSum (hp _) (hq _)) _

end Paths

section Coupled

universe u

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Turned limits of coupled operators.** -/
theorem CoupledEnd.termSum_comp_path {s t : CoupledEnd H₁ H₂} {g₁ c₁ : H₁ →L[ℝ] H₁}
    {g₂ c₂ : H₂ →L[ℝ] H₂} (h₁ : g₁ ∘L s.β₁ = c₁ + t.β₁ ∘L g₁)
    (h₂ : g₂ ∘L adjoint s.β₂ = c₂ + adjoint t.β₂ ∘L g₂) (hn : g₂ ∘L s.n = t.n ∘L g₁)
    (hn' : g₁ ∘L adjoint s.n' = adjoint t.n' ∘L g₂) (κ : ℝ) (z : unitInterval) :
    termSum g₁ g₂ ∘L s.path κ z = termSum c₁ c₂ + t.path κ z ∘L termSum g₁ g₂ := by
  have h1 : termSum g₁ g₂ ∘L coupling s.n s.n' = coupling t.n t.n' ∘L termSum g₁ g₂ := by
    refine ContinuousLinearMap.ext fun x => ofLp_injective 2 (Prod.ext ?_ ?_)
    · change g₁ (-adjoint s.n' x.snd) = -adjoint t.n' (g₂ x.snd)
      rw [map_neg]
      exact congrArg _ (DFunLike.congr_fun hn' x.snd)
    · exact DFunLike.congr_fun hn x.fst
  rw [path, path, ContinuousLinearMap.comp_add, termSum_comp_termSum h₁ h₂,
    ContinuousLinearMap.comp_smul, h1, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
    add_assoc]

end Coupled

section Exchange

variable {H₁ H₂ H₁' H₂' : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₁'] [InnerProductSpace ℝ H₁'] [CompleteSpace H₁']
  [NormedAddCommGroup H₂'] [InnerProductSpace ℝ H₂'] [CompleteSpace H₂']

/-- Turns of the first summand which an exchange does not see. -/
theorem exchange_comp_termSum {g K : H₁ →L[ℝ] H₁} {L : H₂ →L[ℝ] H₂} {A : H₁ →L[ℝ] H₁'}
    {B : H₂ →L[ℝ] H₂'} {K' : WithLp 2 (H₁' × H₂') →L[ℝ] WithLp 2 (H₁' × H₂')}
    (hK : K ∘L g = g ∘L K) (hA : A ∘L g = A) (hA' : g ∘L adjoint A = adjoint A) :
    exchange (blockTerm K 0 0 L) K' (blockTerm A 0 0 B) ∘L
        termSum (termSum g (.id ℝ H₂)) (.id ℝ (WithLp 2 (H₁' × H₂'))) =
      termSum (termSum g (.id ℝ H₂)) (.id ℝ (WithLp 2 (H₁' × H₂'))) ∘L
        exchange (blockTerm K 0 0 L) K' (blockTerm A 0 0 B) := by
  have h1 (x) : K (g x) = g (K x) := DFunLike.congr_fun hK x
  have h2 (x) : A (g x) = A x := DFunLike.congr_fun hA x
  have h3 (x) : g (adjoint A x) = adjoint A x := DFunLike.congr_fun hA' x
  rw [exchange, adjoint_blockTerm, map_zero, map_zero]
  refine ContinuousLinearMap.ext fun x =>
    ofLp_injective 2 (Prod.ext (ofLp_injective 2 (Prod.ext ?_ ?_)) ?_)
  · change K (g x.fst.fst) + 0 + -(adjoint A x.snd.fst + 0) =
      g (K x.fst.fst + 0 + -(adjoint A x.snd.fst + 0))
    rw [h1, add_zero, add_zero, add_zero, map_add, map_neg, h3]
  · rfl
  · refine congrArg (· + K' x.snd) (ofLp_injective 2 (Prod.ext ?_ rfl))
    exact congrArg (· + 0) (h2 _)

end Exchange

section Linear

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}
  {J C g c : H →L[ℝ] H} {p q : ℕ}

/-- Turned operators become complex linear together. -/
theorem IsTurn.isBelow_linearised (hg : IsTurn R (.const ℝ g) (.const ℝ c))
    (hR : Function.Injective R) (hJ : IsComplexFor R J C) (hgJ : J ∘L g = g ∘L J)
    {S S' : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
    (hS : (g.compLpL 2 volume).prodMap (.id ℝ _) ∘L S =
      S' ∘L (turnUnknowns R (.const ℝ g) (.const ℝ c)).prodMap (.id ℝ _)) {z : unitInterval}
    (h : IsBelow (linearised R J C z S)) : IsBelow (linearised R J C z S') := by
  obtain ⟨u, hu⟩ := hg.isInvertible_turnUnknowns
  obtain ⟨b, hb⟩ := hg.isInvertible_compLpL
  have hb' (f : SquarePaths H) : b f = g.compLpL 2 volume f := DFunLike.congr_fun hb f
  have hu' (f : SquarePaths H) : R (u f) = b (R f) :=
    ((congrArg R (DFunLike.congr_fun hu f)).trans (hg.apply_turnUnknowns f)).trans
      ((fibreMul_const g (R f)).trans (hb' _).symm)
  have hbJ (f : SquarePaths H) : J.compLpL 2 volume (b f) = b (J.compLpL 2 volume f) := by
    rw [hb', hb', compLpL_compLpL, compLpL_compLpL, hgJ]
  have huJ (f : SquarePaths H) : onUnknowns R J C (u f) = u (onUnknowns R J C f) := hR <| by
    rw [hu', hJ.apply_onUnknowns, hJ.apply_onUnknowns, hu', hbJ]
  have hS' (x : SquarePaths H × (Fin p → ℝ)) : S' (u x.1, x.2) = (b (S x).1, (S x).2) := by
    have h1 := DFunLike.congr_fun hS x
    rw [← hb, ← hu] at h1
    exact h1.symm
  have h1 : linearised R J C z S' = (b.prodCongr (.refl ℝ (Fin q → ℝ))).toContinuousLinearMap ∘L
      linearised R J C z S ∘L (u.symm.prodCongr (.refl ℝ (Fin p → ℝ))).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun ⟨x, v⟩ => ?_
    obtain ⟨f, rfl⟩ := u.surjective x
    have h2 : (u.symm (u f), v) = (f, v) := by rw [u.symm_apply_apply]
    have h3 : linearised R J C z S' (u f, v) = (b (linearised R J C z S (f, v)).1,
        (linearised R J C z S (f, v)).2) := by
      change S' (u f, v) - (z / 2 : ℝ) • (S' (u f, v) + (J.compLpL 2 volume).prodMap (pairI q)
        (S' (onUnknowns R J C (u f), pairI p v))) = _
      rw [huJ, hS' (f, v), hS' (onUnknowns R J C f, pairI p v)]
      refine Prod.ext ?_ rfl
      change b (S (f, v)).1 - (z / 2 : ℝ) • (b (S (f, v)).1 + J.compLpL 2 volume (b _)) =
        b ((S (f, v)).1 - (z / 2 : ℝ) • ((S (f, v)).1 + J.compLpL 2 volume _))
      rw [hbJ, map_sub, map_smul, map_add]
      rfl
    exact h3.trans (congrArg (b.prodCongr (.refl ℝ (Fin q → ℝ))) (congrArg _ h2.symm))
  rw [h1]
  exact h.comp_comp _ _

private theorem comp_withoutBorder {β β' : H →L[ℝ] H} (hg : IsTurn R (.const ℝ g) (.const ℝ c))
    (hβ : g ∘L β = c + β' ∘L g) : (g.compLpL 2 volume).prodMap (.id ℝ (Fin 0 → ℝ)) ∘L
        withoutBorder (greenOperator R (.const ℝ β)) =
      withoutBorder (greenOperator R (.const ℝ β')) ∘L
        (turnUnknowns R (.const ℝ g) (.const ℝ c)).prodMap (.id ℝ _) := by
  refine ContinuousLinearMap.ext fun x => Prod.ext ?_ (Subsingleton.elim _ _)
  exact (fibreMul_const g _).symm.trans (DFunLike.congr_fun
    (hg.comp_greenOperator (b := .const ℝ β') (b' := .const ℝ β) fun _ => hβ) x.1)

end Linear

section Ratios

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {R : PathOperator H} {R' : PathOperator H'}
  {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}

/-- **Turned limits** have the same partners. -/
theorem ArePartnerPaths.turned {g c : H →L[ℝ] H} {p p' : unitInterval → H →L[ℝ] H}
    {q : unitInterval → H' →L[ℝ] H'} (h : ArePartnerPaths R R' J C p q)
    (hg : IsTurn R (.const ℝ g) (.const ℝ c)) (hR : Function.Injective (greenSum R R'))
    (hJ : IsComplexFor (greenSum R R') J C)
    (hgJ : J ∘L termSum g (.id ℝ H') = termSum g (.id ℝ H') ∘L J)
    (hp : ∀ z, g ∘L p z = c + p' z ∘L g) : ArePartnerPaths R R' J C p' q where
  continuous_fst := by
    obtain ⟨e, he⟩ := hg.isInvertible
    have h1 : p' = fun z => (g ∘L p z - c) ∘L e.symm.toContinuousLinearMap := funext fun z => by
      rw [hp, add_sub_cancel_left, ← he]
      exact ContinuousLinearMap.ext fun x => congrArg (p' z) (e.apply_symm_apply x).symm
    rw [h1]
    exact ((continuous_const.clm_comp h.continuous_fst).sub continuous_const).clm_comp
      continuous_const
  continuous_snd := h.continuous_snd
  isInvertible_fst z := by
    have h1 := hg.comp_greenOperator (b := .const ℝ (p' z)) (b' := .const ℝ (p z)) fun _ => hp z
    have h2 := hg.isInvertible_fibreMul.comp (h.isInvertible_fst z)
    rw [h1] at h2
    obtain ⟨u, hu⟩ := hg.isInvertible_turnUnknowns
    rw [← hu] at h2
    convert h2.comp (f := u.symm.toContinuousLinearMap) ⟨u.symm, rfl⟩ using 1
    exact ContinuousLinearMap.ext fun x => congrArg _ (u.apply_symm_apply x).symm
  isInvertible_snd := h.isInvertible_snd
  isLinearBeside z := by
    have h1 := h.isLinearBeside z
    rw [greenTogether_withoutBorder] at h1 ⊢
    refine (hg.sum (isTurn_id R')).isBelow_linearised hR hJ hgJ
      (comp_withoutBorder (hg.sum (isTurn_id R')) (termSum_comp_termSum (hp 1) (by simp))) h1

variable [CompleteSpace H] [CompleteSpace H'] {σ : ℝ} {𝓛 𝓜 : Type*}
  {p : 𝓛 → unitInterval → H →L[ℝ] H} {q : 𝓜 → unitInterval → H' →L[ℝ] H'}

/-- **One sign for all turned limits beside partners.** -/
theorem IsTurn.exists_forall_eq_mul_of_partner {g c : H →L[ℝ] H}
    (hg : IsTurn R (.const ℝ g) (.const ℝ c)) (hR : Function.Injective (greenSum R R'))
    (hRd : DenseRange (greenSum R R')) (hJ : IsComplexFor (greenSum R R') J C)
    (hgJ : J ∘L termSum g (.id ℝ H') = termSum g (.id ℝ H') ∘L J) {ι : Type*} {x x' : ι → 𝓛}
    {i : ι → 𝓜} (hx : ∀ a, ArePartnerPaths R R' J C (p (x a)) (q (i a)))
    (hp : ∀ a z, g ∘L p (x a) z = c + p (x' a) z ∘L g)
    {τ : 𝓛 × 𝓜 → 𝓛 × 𝓜 → BorderFunction (SquarePaths (WithLp 2 (H × H')))
      (SquarePaths (WithLp 2 (H × H')))}
    (hτ : ∀ {a b} {m n : ℕ} {T T' : SquarePaths (WithLp 2 (H × H')) × (Fin m → ℝ) →L[ℝ]
        SquarePaths (WithLp 2 (H × H')) × (Fin n → ℝ)},
      corner T ∈ greenHull σ (greenSum R R') (termSum (p (x a) 0) (q (i a) 0))
        (termSum (p (x b) 0) (q (i b) 0)) → T.IsInvertible →
      ((termSum g (.id ℝ H')).compLpL 2 volume).prodMap (.id ℝ _) ∘L T =
        T' ∘L (turnUnknowns (greenSum R R') (.const ℝ (termSum g (.id ℝ H')))
          (.const ℝ (termSum c 0))).prodMap (.id ℝ _) →
      τ (x' a, i a) (x' b, i b) T' = τ (x a, i a) (x b, i b) T) {E : 𝓛 → 𝓜 → ℤ}
    (hE : ∀ s j, E s j * E s j = 1)
    (h : ∀ {s t i j}, ArePartnerPaths R R' J C (p s) (q i) → ArePartnerPaths R R' J C (p t) (q j) →
      IsPathRatio σ (greenSum R R') J C (besidePath J C (p s) (q i)) (besidePath J C (p t) (q j))
        (τ (s, i) (t, j)) (E s i * E t j)) :
    ∃ χ : ℤ, χ * χ = 1 ∧ ∀ a, E (x' a) (i a) = χ * E (x a) (i a) := by
  have h1 := hg.sum (isTurn_id R')
  refine h1.exists_forall_eq_mul hR hJ hgJ (fun a => ?_)
    (fun a => termSum_comp_besidePath hJ.comp_self hgJ (hJ.comp_add_eq hR hRd h1 hgJ) (hp a)
      fun z => by simp) (fun {a b k l T T'} hT => ?_) (fun a => hE (x a) (i a))
    (fun a => hE (x' a) (i a)) (fun a b => h (hx a) (hx b)) fun a b =>
      h ((hx a).turned hg hR hJ hgJ (hp a)) ((hx b).turned hg hR hJ hgJ (hp b))
  · rw [besidePath_one]
    exact hJ.conjugateTerm_linearTerm _
  · rw [besidePath_zero, besidePath_zero] at hT
    exact hτ hT

end Ratios

end FurtherProofs.InstantonKnot
