/-
Projectivity of the cups from the first place, by slides.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.ExchangeBimodules
import Canon.Lemmas.FloerLinks.Webster.Moves.SlideFrames
import Canon.Lemmas.FloerLinks.Webster.Moves.StripPeel

/-!
# Projectivity of the cups from the first place

Where the products of cups and single steps are the moved cups and reduced products of crossed red
strands compose, a cup at any place is the cup at the first place times the strands that move its
pair there. So it is projective at the top once these products are.

## Main definitions

* `FloerLinks.Webster.HasFrontProjective`: the products at the first place are projective.

## Main results

* `FloerLinks.Webster.projective_prodBimodule_of_isos`: projectivity along associativity.
* `FloerLinks.Webster.hasCupProjective_of_front`: every cup is projective at the top.
-/

universe u v

open CategoryTheory MulOpposite

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup KLR.WStendhalDiagram

section Product

open RightGradedModuleCat RightGradedModuleCat.GradedBimodule BalancedTensorProduct

universe u' w'

variable {R : Type w'} [CommRing R] {A B E F : Type u'} [Ring A] [Algebra R A] [Ring B]
  [Algebra R B] [Ring E] [Algebra R E] [Ring F] [Algebra R F]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ]
  {ℰ : ℤ → Submodule R E} [GradedAlgebra ℰ] {ℱ : ℤ → Submodule R F}

attribute [local instance] tensorLeftModule tensorRightModule

omit [GradedAlgebra ℬ] [GradedAlgebra ℰ] in
/-- Projectivity on the left passes along an isomorphism of bimodules. -/
theorem projective_of_bimoduleIso {G G' : GradedBimodule 𝒜 ℬ ℤ} (e : G ≅ G')
    [Module.Projective A G.carrier] : Module.Projective A G'.carrier :=
  Module.Projective.of_equiv
    ({ toFun := e.hom.1
       map_add' := e.hom.1.map_add
       map_smul' := e.hom.2.1
       invFun := e.inv.1
       left_inv := fun x => DFunLike.congr_fun (congrArg Subtype.val e.hom_inv_id) x
       right_inv := fun x => DFunLike.congr_fun (congrArg Subtype.val e.inv_hom_id) x } :
      G.carrier ≃ₗ[A] G'.carrier)

/-- If `X ≅ G ⊗ H` and `H ⊗ K ≅ L`, then `X ⊗ K` is projective on the left once `G ⊗ L` is. -/
theorem projective_prodBimodule_of_isos {G : GradedBimodule 𝒜 ℬ ℤ} {H : GradedBimodule ℬ ℰ ℤ}
    {K : GradedBimodule ℰ ℱ ℤ} {X : GradedBimodule 𝒜 ℰ ℤ} {L : GradedBimodule ℬ ℱ ℤ}
    (eX : prodBimodule G H ≅ X) (eL : prodBimodule H K ≅ L)
    (h : Module.Projective A (prodBimodule G L).carrier) :
    Module.Projective A (prodBimodule X K).carrier := by
  have := h
  let fX : (prodBimodule G H).carrier ≃ₗ[Eᵐᵒᵖ] X.carrier :=
    { toFun := eX.hom.1
      map_add' := eX.hom.1.map_add
      map_smul' := eX.hom.2.2.1
      invFun := eX.inv.1
      left_inv := fun x => DFunLike.congr_fun (congrArg Subtype.val eX.hom_inv_id) x
      right_inv := fun x => DFunLike.congr_fun (congrArg Subtype.val eX.inv_hom_id) x }
  let fL : BalancedTensorProduct E H.carrier K.carrier ≃ₗ[B] L.carrier :=
    { toFun := eL.hom.1
      map_add' := eL.hom.1.map_add
      map_smul' := eL.hom.2.1
      invFun := eL.inv.1
      left_inv := fun x => DFunLike.congr_fun (congrArg Subtype.val eL.hom_inv_id) x
      right_inv := fun x => DFunLike.congr_fun (congrArg Subtype.val eL.inv_hom_id) x }
  let a₁ : (prodBimodule (prodBimodule G H) K).carrier ≃+ (prodBimodule X K).carrier :=
    AddEquiv.ofBijective _ (map_equiv_id_bijective (N := K.carrier) fX)
  let a₂ : (prodBimodule (prodBimodule G H) K).carrier ≃+ (prodBimodule G L).carrier :=
    (tensorAssoc B E G.carrier H.carrier K.carrier).trans
      (AddEquiv.ofBijective _ (map_id_equiv_bijective (M := G.carrier) fL))
  have h₁ : ∀ (a : A) z, a₁ (a • z) = a • a₁ z := fun a z => DFunLike.congr_fun (addHom_ext
    (φ := a₁.toAddMonoidHom.comp
      (DistribSMul.toAddMonoidHom (prodBimodule (prodBimodule G H) K).carrier a))
    (ψ := (DistribSMul.toAddMonoidHom (prodBimodule X K).carrier a).comp a₁.toAddMonoidHom)
    fun x y => congrArg (fun x => tmulHom E X.carrier K.carrier x y) (eX.hom.2.1 a x)) z
  have h₂ : ∀ (a : A) z, a₂ (a • z) = a • a₂ z := fun a z => DFunLike.congr_fun (addHom_ext
    (φ := a₂.toAddMonoidHom.comp
      (DistribSMul.toAddMonoidHom (prodBimodule (prodBimodule G H) K).carrier a))
    (ψ := (DistribSMul.toAddMonoidHom (prodBimodule G L).carrier a).comp a₂.toAddMonoidHom)
    fun x y => DFunLike.congr_fun (addHom_ext
      (φ := (a₂.toAddMonoidHom.comp
        (DistribSMul.toAddMonoidHom (prodBimodule (prodBimodule G H) K).carrier a)).comp
        ((tmulHom E _ K.carrier).flip y))
      (ψ := ((DistribSMul.toAddMonoidHom (prodBimodule G L).carrier a).comp
        a₂.toAddMonoidHom).comp ((tmulHom E _ K.carrier).flip y))
      fun g h => rfl) x) z
  exact Module.Projective.of_equiv
    ({ a₂.symm.trans a₁ with
      map_smul' := fun a z => by
        obtain ⟨y, rfl⟩ := a₂.surjective z
        change a₁ (a₂.symm (a • a₂ y)) = a • a₁ (a₂.symm (a₂ y))
        rw [← h₂, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, h₁] } :
      (prodBimodule G L).carrier ≃ₗ[A] (prodBimodule X K).carrier)

end Product

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (w : List I) (D : ℕ)
  [NeZero D]

/-- The cup at the first place times a permutation that moves its pair only is projective at the
top. -/
def HasFrontProjective : Prop :=
  ∀ {l : ℕ} (lam : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) (π : Equiv.Perm (Fin (l + 2))),
    MovesGap π 0 j → lam (Fin.succ 0) = dualWeight C w (lam (Fin.castSucc 0)) →
    ∀ ν : Multiset I,
      Module.Projective (TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1))) ν)
        (prodBimodule (cupBimodule C Q D w lam 0 ν)
          (braidingGradedBimodule C D Q lam π (ν + capContent C w lam 0))).carrier

variable {C Q w D}

/-- What is `G` times `B_σ` gives, times `B_τ`, a product that is projective at the top where `G`
times `B_(τσ)` is. -/
theorem projective_of_step (hprod : HasReducedProducts k Q) {l n : ℕ}
    {lam : Fin (l + 2) → I → ℕ} {σ τ : Equiv.Perm (Fin (l + 2))}
    (hlen : inversions (τ * σ) = inversions σ + inversions τ)
    {Λ₀ Λ₁ : Fin n → I → ℕ} {ν N₁ N₂ : Multiset I} (e : Λ₁ = Λ₀) (hν : N₂ = N₁)
    {G : RightGradedModuleCat.GradedBimodule (grading C Q D Λ₀ ν) (grading C Q D lam N₁) ℤ}
    {X : RightGradedModuleCat.GradedBimodule (grading C Q D Λ₁ ν)
      (grading C Q D (lam ∘ ⇑σ⁻¹) N₂) ℤ}
    (eX : prodBimodule G (braidingGradedBimodule C D Q lam σ N₁) ≅
      castBimodule e rfl rfl hν X)
    (h : Module.Projective (TensorProductAlgebra Q Λ₀ ν)
      (prodBimodule G (braidingGradedBimodule C D Q lam (τ * σ) N₁)).carrier) :
    Module.Projective (TensorProductAlgebra Q Λ₁ ν)
      (prodBimodule X (braidingGradedBimodule C D Q (lam ∘ ⇑σ⁻¹) τ N₂)).carrier := by
  subst e hν
  exact projective_prodBimodule_of_isos eX (braidingProductIso hlen hprod) h

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] [NeZero D] in
/-- Projectivity at the top passes to a bimodule read for equal rows and blocks. -/
theorem projective_of_castBimodule {n n' : ℕ} {Λ₀ Λ₁ : Fin n → I → ℕ} {ls : Fin n' → I → ℕ}
    {ν N₁ N₂ : Multiset I} {e : Λ₁ = Λ₀} {hν : N₂ = N₁}
    {G : RightGradedModuleCat.GradedBimodule (grading C Q D Λ₀ ν) (grading C Q D ls N₁) ℤ}
    {X : RightGradedModuleCat.GradedBimodule (grading C Q D Λ₁ ν) (grading C Q D ls N₂) ℤ}
    (eX : G ≅ castBimodule e rfl rfl hν X)
    [Module.Projective (TensorProductAlgebra Q Λ₀ ν) G.carrier] :
    Module.Projective (TensorProductAlgebra Q Λ₁ ν) X.carrier := by
  subst e hν
  exact projective_of_bimoduleIso eX

variable (hprod : HasReducedProducts k Q) (hstep : HasSlideSteps C Q w D)
  (hfront : HasFrontProjective C Q w D)

include hprod hstep hfront

/-- A cup times a permutation that moves its pair further to the right is projective at the
top. -/
theorem projective_cup_movesGap {l : ℕ} (d : ℕ) :
    ∀ {lam : Fin (l + 2) → I → ℕ} {j j' : Fin (l + 1)} {τ : Equiv.Perm (Fin (l + 2))},
      (j : ℕ) = d → (j : ℕ) ≤ j' → MovesGap τ j j' →
      lam j.succ = dualWeight C w (lam j.castSucc) → ∀ ν : Multiset I,
      Module.Projective (TensorProductAlgebra Q (lam ∘ gapSkip j) ν)
        (prodBimodule (cupBimodule C Q D w lam j ν)
          (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam j))).carrier := by
  induction d with
  | zero =>
    intro lam j j' τ hd _ hτ hlab ν
    obtain rfl : j = 0 := Fin.ext hd
    exact hfront lam j' τ hτ hlab ν
  | succ d ih =>
    intro lam j j' τ hd hle hτ hlab ν
    have hj := j.isLt
    let p : Fin (l + 1) := ⟨d, by omega⟩
    let i₁ : Fin (l + 2 - 1) := ⟨d + 1, by omega⟩
    let i₂ : Fin (l + 2 - 1) := ⟨d, by omega⟩
    have hp : (i₁ : ℕ) = p + 1 ∧ (i₂ : ℕ) = p ∧ (j : ℕ) = p + 1 := ⟨rfl, rfl, hd⟩
    set σ := crossingPerm i₂ * crossingPerm i₁
    have hσ : MovesGap σ p j := movesGap_crossingPerm (.inl hp)
    obtain ⟨lam, rfl⟩ : ∃ lam', lam = lam' ∘ ⇑σ⁻¹ :=
      ⟨lam ∘ ⇑σ, funext fun x => congrArg lam (Equiv.apply_symm_apply σ x).symm⟩
    have hlab₀ : lam p.succ = dualWeight C w (lam p.castSucc) := by
      rw [Function.comp_apply, Function.comp_apply, ← Equiv.Perm.eq_inv_iff_eq.2 hσ.first,
        ← Equiv.Perm.eq_inv_iff_eq.2 hσ.second] at hlab
      exact hlab
    obtain ⟨eX⟩ := hstep lam p j i₁ i₂ (.inl hp) hlab₀ (hσ.comp_gapSkip lam)
      (hσ.comp_castSucc lam) ν
    exact projective_of_step hprod
      (hσ.inversions_mul hτ (.inl ⟨by have := hp.2.2; omega, hle⟩)) _ _ eX
      (ih rfl (by have := hp.2.2; simp only [p] at this ⊢; omega) (hσ.mul hτ) hlab₀ ν)

/-- **Every cup is projective at the top**, from the first place by slides. -/
theorem hasCupProjective_of_front
    (hzero : ∀ {l : ℕ} (lam : Fin (l + 2) → I → ℕ) (ν : Multiset I),
      lam (Fin.succ 0) = dualWeight C w (lam (Fin.castSucc 0)) →
      Module.Projective (TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1))) ν)
        (cupBimodule C Q D w lam 0 ν).carrier) :
    HasCupProjective C Q D w := by
  intro l lamPlus j ν hlab
  obtain hj | hj := Nat.eq_zero_or_pos (j : ℕ)
  · obtain rfl : j = 0 := Fin.ext hj
    exact hzero lamPlus ν hlab
  have hjl := j.isLt
  let p : Fin (l + 1) := ⟨j - 1, by omega⟩
  let i₁ : Fin (l + 2 - 1) := ⟨j, by omega⟩
  let i₂ : Fin (l + 2 - 1) := ⟨j - 1, by omega⟩
  have hp : (i₁ : ℕ) = p + 1 ∧ (i₂ : ℕ) = p ∧ (j : ℕ) = p + 1 :=
    ⟨by simp [i₁, p]; omega, rfl, by simp [p]; omega⟩
  set σ := crossingPerm i₂ * crossingPerm i₁
  have hσ : MovesGap σ p j := movesGap_crossingPerm (.inl hp)
  obtain ⟨lam, rfl⟩ : ∃ lam', lamPlus = lam' ∘ ⇑σ⁻¹ :=
    ⟨lamPlus ∘ ⇑σ, funext fun x => congrArg lamPlus (Equiv.apply_symm_apply σ x).symm⟩
  have hlab₀ : lam p.succ = dualWeight C w (lam p.castSucc) := by
    rw [Function.comp_apply, Function.comp_apply, ← Equiv.Perm.eq_inv_iff_eq.2 hσ.first,
      ← Equiv.Perm.eq_inv_iff_eq.2 hσ.second] at hlab
    exact hlab
  obtain ⟨eX⟩ := hstep lam p j i₁ i₂ (.inl hp) hlab₀ (hσ.comp_gapSkip lam)
    (hσ.comp_castSucc lam) ν
  have := projective_cup_movesGap hprod hstep hfront (p : ℕ) rfl
    (show (p : ℕ) ≤ (j : ℕ) by simp [p]) hσ hlab₀ ν
  exact projective_of_castBimodule eX

end FloerLinks.Webster

end
