/-
Slides over cups from single steps and the ends of a row.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.SlideZigzag

/-!
# Slides over cups from their products

A pair of neighbours moves one place by two crossings. If the product of the bimodules of a cup
and of such a step is that of the moved cup, and the cup at an end of the row has no higher `Tor`
with the permutations that keep the order of its pair, then no cup has higher `Tor` with a
permutation that moves its pair away from that end: it is the cup at the end times a permutation
along which the inversions add up.

## Main definitions

* `FloerLinks.Webster.MovesGap`: a permutation that moves a pair of neighbours only.
* `FloerLinks.Webster.HasSlideSteps`: the products of the single steps.
* `FloerLinks.Webster.HasEndAcyclicity`: the vanishing at the two ends.

## Main results

* `FloerLinks.Webster.isSlidingCup_of_steps`: the slides over cups.
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup KLR.WStendhalDiagram

variable {I : Type u} {l : ℕ}

/-- When no pair that `σ` exchanges is exchanged again by `τ`, the inversions add up. -/
theorem inversions_mul_of_forall {σ τ : Equiv.Perm (Fin l)}
    (h : ∀ x y, x < y → σ y < σ x → τ (σ y) < τ (σ x)) :
    inversions (τ * σ) = inversions σ + inversions τ := by
  classical
  set A := Finset.univ.filter fun p : Fin l × Fin l => p.1 < p.2 ∧ σ p.2 < σ p.1
  set B := Finset.univ.filter fun p : Fin l × Fin l =>
    σ p.1 < σ p.2 ∧ τ (σ p.2) < τ (σ p.1)
  have hB : B.card = inversions τ := by
    rw [inversions]
    exact Finset.card_equiv (Equiv.prodCongr σ σ) fun p => by simp [B]
  have hd : Disjoint A B := Finset.disjoint_left.2 fun p hA hB => by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    exact lt_asymm hA.2 hB.1
  have hu : (Finset.univ.filter fun p : Fin l × Fin l =>
      p.1 < p.2 ∧ τ (σ p.2) < τ (σ p.1)) = A ∪ B := by
    ext p
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hp, hp'⟩
      rcases lt_or_gt_of_ne (σ.injective.ne hp.ne) with hs | hs
      · exact .inr ⟨hs, hp'⟩
      · exact .inl ⟨hp, hs⟩
    · rintro (⟨hp, hp'⟩ | ⟨hp, hp'⟩)
      · exact ⟨hp, h _ _ hp hp'⟩
      · rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
        · exact ⟨hlt, hp'⟩
        · exact absurd hp (by rw [heq]; exact lt_irrefl _)
        · exact absurd hp' (lt_asymm (h _ _ hgt hp))
  rw [← hB]
  show (Finset.univ.filter fun p : Fin l × Fin l =>
    p.1 < p.2 ∧ τ (σ p.2) < τ (σ p.1)).card = A.card + B.card
  rw [hu, Finset.card_union_of_disjoint hd]

variable {j j' j'' : Fin (l + 1)} {σ τ : Equiv.Perm (Fin (l + 2))}

/-- A place is one of the pair or another one. -/
theorem eq_or_exists_gapSkip (j : Fin (l + 1)) (x : Fin (l + 2)) :
    x = j.castSucc ∨ x = j.succ ∨ ∃ a, x = gapSkip j a := by
  have hj := j.isLt
  have hx := x.isLt
  rcases lt_trichotomy (x : ℕ) j with h | h | h
  · exact .inr (.inr ⟨⟨x, by omega⟩, Fin.ext (by rw [gapSkip_val]; simp [h])⟩)
  · exact .inl (Fin.ext h)
  · by_cases h' : (x : ℕ) = j + 1
    · exact .inr (.inl (Fin.ext h'))
    · refine .inr (.inr ⟨⟨x - 2, by omega⟩, Fin.ext ?_⟩)
      rw [gapSkip_val]
      simp only
      rw [if_neg (by omega)]
      omega

/-- The permutation takes the pair at `j` to the pair at `j'` and keeps the order of the other
places. -/
structure MovesGap (σ : Equiv.Perm (Fin (l + 2))) (j j' : Fin (l + 1)) : Prop where
  first : σ j.castSucc = j'.castSucc
  second : σ j.succ = j'.succ
  rest : ∀ a, σ (gapSkip j a) = gapSkip j' a

/-- Moves compose. -/
theorem MovesGap.mul (h : MovesGap σ j j') (h' : MovesGap τ j' j'') : MovesGap (τ * σ) j j'' :=
  ⟨by rw [Equiv.Perm.mul_apply, h.first, h'.first], by rw [Equiv.Perm.mul_apply, h.second,
    h'.second], fun a => by rw [Equiv.Perm.mul_apply, h.rest, h'.rest]⟩

/-- The rows besides the pair agree. -/
theorem MovesGap.comp_gapSkip {β : Type*} (h : MovesGap σ j j') (f : Fin (l + 2) → β) :
    f ∘ gapSkip j = (f ∘ ⇑σ⁻¹) ∘ gapSkip j' :=
  funext fun a => congrArg f (Equiv.Perm.eq_inv_iff_eq.2 (h.rest a))

/-- The first entries of the pair agree. -/
theorem MovesGap.comp_castSucc {β : Type*} (h : MovesGap σ j j') (f : Fin (l + 2) → β) :
    f j.castSucc = (f ∘ ⇑σ⁻¹) j'.castSucc :=
  congrArg f (Equiv.Perm.eq_inv_iff_eq.2 h.first)

/-- Moves in one direction add their inversions. -/
theorem MovesGap.inversions_mul (h : MovesGap σ j j') (h' : MovesGap τ j' j'')
    (hm : (j : ℕ) ≤ j' ∧ (j' : ℕ) ≤ j'' ∨ (j'' : ℕ) ≤ j' ∧ (j' : ℕ) ≤ j) :
    inversions (τ * σ) = inversions σ + inversions τ := by
  refine inversions_mul_of_forall fun x y => ?_
  rcases eq_or_exists_gapSkip j x with rfl | rfl | ⟨a, rfl⟩ <;>
    rcases eq_or_exists_gapSkip j y with rfl | rfl | ⟨b, rfl⟩ <;>
    simp only [h.first, h.second, h.rest, h'.first, h'.second, h'.rest, Fin.lt_def,
      Fin.val_castSucc, Fin.val_succ, gapSkip_val] <;>
    intro hxy hs <;>
    first
      | omega
      | (split_ifs at * <;> omega)

/-- Two crossings move a pair one place. -/
theorem movesGap_crossingPerm {i₁ i₂ : Fin (l + 2 - 1)}
    (h : (i₁ : ℕ) = j + 1 ∧ (i₂ : ℕ) = j ∧ (j' : ℕ) = j + 1 ∨
      (i₁ : ℕ) + 1 = j ∧ (i₂ : ℕ) = j ∧ (j' : ℕ) + 1 = j) :
    MovesGap (crossingPerm i₂ * crossingPerm i₁) j j' := by
  constructor
  iterate 2
    refine Fin.ext ?_
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff, KLRAlgebra.lo_val,
      KLRAlgebra.hi_val, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at * <;> omega
  intro a
  refine Fin.ext ?_
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff, KLRAlgebra.lo_val,
    KLRAlgebra.hi_val, gapSkip_val]
  split_ifs <;> simp [KLRAlgebra.lo_val, KLRAlgebra.hi_val, gapSkip_val] at * <;>
    first
      | omega
      | (split_ifs at * <;> omega)

section Product

open RightGradedModuleCat RightGradedModuleCat.GradedBimodule

universe u' w'

variable {R : Type w'} [CommRing R] {A B E F : Type u'} [Ring A] [Algebra R A] [Ring B]
  [Algebra R B] [Ring E] [Algebra R E] [Ring F] [Algebra R F]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ]
  {ℰ : ℤ → Submodule R E} [GradedAlgebra ℰ] {ℱ : ℤ → Submodule R F}

attribute [local instance] tensorLeftModule tensorRightModule

/-- If `X ≅ G ⊗ H`, `H ⊗ K ≅ L` and the pairs `G, H`, `H, K` and `G, L` have no higher `Tor`,
then neither has `X, K`. -/
theorem isTorAcyclic_of_prodBimodule {G : GradedBimodule 𝒜 ℬ ℤ} {H : GradedBimodule ℬ ℰ ℤ}
    {K : GradedBimodule ℰ ℱ ℤ} {X : GradedBimodule 𝒜 ℰ ℤ} {L : GradedBimodule ℬ ℱ ℤ}
    (eX : prodBimodule G H ≅ X) (eL : prodBimodule H K ≅ L)
    (hGH : IsTorAcyclic B G.carrier H.carrier) (hHK : IsTorAcyclic E H.carrier K.carrier)
    (hGL : IsTorAcyclic B G.carrier L.carrier) : IsTorAcyclic E X.carrier K.carrier := by
  let fX : (prodBimodule G H).carrier ≃ₗ[Eᵐᵒᵖ] X.carrier :=
    { toFun := eX.hom.1
      map_add' := eX.hom.1.map_add
      map_smul' := eX.hom.2.2.1
      invFun := eX.inv.1
      left_inv := fun x => DFunLike.congr_fun (congrArg Subtype.val eX.hom_inv_id) x
      right_inv := fun x => DFunLike.congr_fun (congrArg Subtype.val eX.inv_hom_id) x }
  let fL : (prodBimodule H K).carrier ≃ₗ[B] L.carrier :=
    { toFun := eL.hom.1
      map_add' := eL.hom.1.map_add
      map_smul' := eL.hom.2.1
      invFun := eL.inv.1
      left_inv := fun x => DFunLike.congr_fun (congrArg Subtype.val eL.hom_inv_id) x
      right_inv := fun x => DFunLike.congr_fun (congrArg Subtype.val eL.inv_hom_id) x }
  exact fun n => (IsTorAcyclic.tensor hHK hGH (fun m => (hGL m).congr_right fL.symm)
    n).congr_left fX

end Product

variable [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (w : List I) (D : ℕ)
  [NeZero D]

/-- The products of the cups and the single steps are the moved cups. -/
def HasSlideSteps : Prop :=
  ∀ {l : ℕ} (lam : Fin (l + 2) → I → ℕ) (j j' : Fin (l + 1)) (i₁ i₂ : Fin (l + 2 - 1)),
    ((i₁ : ℕ) = j + 1 ∧ (i₂ : ℕ) = j ∧ (j' : ℕ) = j + 1 ∨
      (i₁ : ℕ) + 1 = j ∧ (i₂ : ℕ) = j ∧ (j' : ℕ) + 1 = j) →
    lam j.succ = dualWeight C w (lam j.castSucc) →
    ∀ (e : lam ∘ gapSkip j = (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) ∘ gapSkip j')
      (hμ : lam j.castSucc = (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) j'.castSucc)
      (ν : Multiset I),
      Nonempty (prodBimodule (cupBimodule C Q D w lam j ν)
          (braidingGradedBimodule C D Q lam (crossingPerm i₂ * crossingPerm i₁)
            (ν + capContent C w lam j)) ≅
        castBimodule e.symm rfl rfl (congrArg (fun μ => ν + content C w μ) hμ.symm)
          (cupBimodule C Q D w (lam ∘ ⇑(crossingPerm i₂ * crossingPerm i₁)⁻¹) j' ν))

/-- The cup at an end of a row has no higher `Tor` with a permutation that keeps the order of its
pair. -/
def HasEndAcyclicity : Prop :=
  ∀ {l : ℕ} (lam : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) (π : Equiv.Perm (Fin (l + 2))),
    ((j : ℕ) = 0 ∨ (j : ℕ) = l) → π j.castSucc < π j.succ →
    lam j.succ = dualWeight C w (lam j.castSucc) → ∀ ν : Multiset I,
      IsTorAcyclic (TensorProductAlgebra Q lam (ν + capContent C w lam j))
        (cupBimodule C Q D w lam j ν).carrier
        (braidingGradedBimodule C D Q lam π (ν + capContent C w lam j)).carrier

variable {C Q w D}

/-- What is the product of `G` with `B_σ` has no higher `Tor` with `B_τ`, if `G` has none with
`B_σ` and with `B_(τσ)`. -/
theorem isTorAcyclic_of_step (hprod : HasReducedProducts k Q) {n : ℕ} {lam : Fin (l + 2) → I → ℕ}
    {σ τ : Equiv.Perm (Fin (l + 2))} (hlen : inversions (τ * σ) = inversions σ + inversions τ)
    {Λ₀ Λ₁ : Fin n → I → ℕ} {ν N₁ N₂ : Multiset I} (e : Λ₁ = Λ₀) (hν : N₂ = N₁)
    {G : RightGradedModuleCat.GradedBimodule (grading C Q D Λ₀ ν) (grading C Q D lam N₁) ℤ}
    {X : RightGradedModuleCat.GradedBimodule (grading C Q D Λ₁ ν)
      (grading C Q D (lam ∘ ⇑σ⁻¹) N₂) ℤ}
    (eX : prodBimodule G (braidingGradedBimodule C D Q lam σ N₁) ≅
      castBimodule e rfl rfl hν X)
    (h₁ : IsTorAcyclic (TensorProductAlgebra Q lam N₁) G.carrier
      (braidingGradedBimodule C D Q lam σ N₁).carrier)
    (h₂ : IsTorAcyclic (TensorProductAlgebra Q lam N₁) G.carrier
      (braidingGradedBimodule C D Q lam (τ * σ) N₁).carrier) :
    IsTorAcyclic (TensorProductAlgebra Q (lam ∘ ⇑σ⁻¹) N₂) X.carrier
      (braidingGradedBimodule C D Q (lam ∘ ⇑σ⁻¹) τ N₂).carrier := by
  subst e hν
  exact isTorAcyclic_of_prodBimodule eX (braidingProductIso hlen hprod) h₁
    (hprod lam N₂ σ τ hlen).1 h₂

variable (hprod : HasReducedProducts k Q) (hstep : HasSlideSteps C Q w D)
  (hend : HasEndAcyclicity C Q w D)

include hprod hstep hend

/-- A cup has no higher `Tor` with a permutation that moves its pair away from an end. -/
theorem isTorAcyclic_cup_movesGap {j₀ : Fin (l + 1)} (h₀ : (j₀ : ℕ) = 0 ∨ (j₀ : ℕ) = l) (d : ℕ) :
    ∀ {lam : Fin (l + 2) → I → ℕ} {j j' : Fin (l + 1)} {τ : Equiv.Perm (Fin (l + 2))},
      ((j₀ : ℕ) + d = j ∧ (j : ℕ) ≤ j' ∨ (j : ℕ) + d = j₀ ∧ (j' : ℕ) ≤ j) →
      MovesGap τ j j' → lam j.succ = dualWeight C w (lam j.castSucc) → ∀ ν : Multiset I,
      IsTorAcyclic (TensorProductAlgebra Q lam (ν + capContent C w lam j))
        (cupBimodule C Q D w lam j ν).carrier
        (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam j)).carrier := by
  induction d with
  | zero =>
    intro lam j j' τ hd hτ hlab ν
    obtain rfl : j = j₀ := Fin.ext (by omega)
    exact hend lam j τ h₀ (by rw [hτ.first, hτ.second]; exact Fin.castSucc_lt_succ) hlab ν
  | succ d ih =>
    intro lam j j' τ hd hτ hlab ν
    have hj := j.isLt
    have hj₀ := j₀.isLt
    -- the place before `j` on the way from the end
    obtain ⟨p, i₁, i₂, hp, hpd⟩ : ∃ (p : Fin (l + 1)) (i₁ i₂ : Fin (l + 2 - 1)),
        ((i₁ : ℕ) = p + 1 ∧ (i₂ : ℕ) = p ∧ (j : ℕ) = p + 1 ∨
          (i₁ : ℕ) + 1 = p ∧ (i₂ : ℕ) = p ∧ (j : ℕ) + 1 = p) ∧
        ((j₀ : ℕ) + d = p ∧ (p : ℕ) ≤ j ∧ (j : ℕ) ≤ j' ∨
          (p : ℕ) + d = j₀ ∧ (j : ℕ) ≤ p ∧ (j' : ℕ) ≤ j) := by
      rcases hd with ⟨hd, hle⟩ | ⟨hd, hle⟩
      · exact ⟨⟨j - 1, by omega⟩, ⟨j, by omega⟩, ⟨j - 1, by omega⟩,
          .inl ⟨by simp; omega, rfl, by simp; omega⟩, .inl ⟨by simp; omega, by simp, hle⟩⟩
      · exact ⟨⟨j + 1, by omega⟩, ⟨j, by omega⟩, ⟨j + 1, by omega⟩,
          .inr ⟨rfl, rfl, rfl⟩, .inr ⟨by simp; omega, by simp, hle⟩⟩
    set σ := crossingPerm i₂ * crossingPerm i₁
    have hσ : MovesGap σ p j := movesGap_crossingPerm hp
    obtain ⟨lam, rfl⟩ : ∃ lam', lam = lam' ∘ ⇑σ⁻¹ :=
      ⟨lam ∘ ⇑σ, funext fun x => congrArg lam (Equiv.apply_symm_apply σ x).symm⟩
    have hlab₀ : lam p.succ = dualWeight C w (lam p.castSucc) := by
      rw [Function.comp_apply, Function.comp_apply, ← Equiv.Perm.eq_inv_iff_eq.2 hσ.first,
        ← Equiv.Perm.eq_inv_iff_eq.2 hσ.second] at hlab
      exact hlab
    obtain ⟨eX⟩ := hstep lam p j i₁ i₂ hp hlab₀ (hσ.comp_gapSkip lam) (hσ.comp_castSucc lam) ν
    refine isTorAcyclic_of_step hprod (hσ.inversions_mul hτ (by omega)) _ _ eX
      (ih (by omega) hσ hlab₀ ν) (ih (by omega) (hσ.mul hτ) hlab₀ ν)

/-- **Slides over cups**, from the single steps and the two ends. -/
theorem isSlidingCup_of_steps {lam : Fin (l + 2) → I → ℕ} {j j' : Fin (l + 1)}
    {i₁ i₂ : Fin (l + 2 - 1)}
    (h : (i₁ : ℕ) = j + 1 ∧ (i₂ : ℕ) = j ∧ (j' : ℕ) = j + 1 ∨
      (i₁ : ℕ) + 1 = j ∧ (i₂ : ℕ) = j ∧ (j' : ℕ) + 1 = j)
    (hlab : lam j.succ = dualWeight C w (lam j.castSucc)) :
    IsSlidingCup C Q w D lam j j' (crossingPerm i₂ * crossingPerm i₁) := by
  refine fun e hμ ν => ⟨?_, hstep lam j j' i₁ i₂ h hlab e hμ ν⟩
  rcases h with h | h
  · exact isTorAcyclic_cup_movesGap hprod hstep hend (j₀ := 0) (.inl rfl) j
      (.inl ⟨by simp, by omega⟩) (movesGap_crossingPerm (.inl h)) hlab ν
  · exact isTorAcyclic_cup_movesGap hprod hstep hend (j₀ := Fin.last l) (.inr rfl) (l - j)
      (.inr ⟨by have := j.isLt; simp; omega, by omega⟩) (movesGap_crossingPerm (.inr h)) hlab ν

end FloerLinks.Webster

end
