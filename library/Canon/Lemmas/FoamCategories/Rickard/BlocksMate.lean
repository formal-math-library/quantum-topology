/-
The mate of the cup between two thick strands.
-/
import Canon.Lemmas.FoamCategories.Rickard.CapAbsorb
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The mate of the cup between two thick strands

Let `T` and `X` be the crossings and the staircases of two blocks of strands, so that `T ; X` is the
idempotent of the blocks and `T ; X ; T = T`.  For an adjunction between words of blocks whose mates
carry `T` to `± T`:

* `FoamCat.wordLong_comp_mate_comp_wordStair`, `FoamCat.mate_comp_wordStair_comp_wordLong`: by `T`
  the image of the idempotent of the left adjoint word is isomorphic to that of the mate of the
  idempotent of the right adjoint word.
* `FoamCat.wordLong_comp_mate_cup`: through these isomorphisms the mate of the cup between two thick
  strands is the cap.
-/

universe u v w w₁ v₁ u₁

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

section Idempotents

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)]
  {k : Type w} [CommRing k] [∀ a b : B, Linear k (a ⟶ b)] {a b : B}

section One

variable {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r) {T X : l ⟶ l} {T' X' : r ⟶ r} {s : k}
  (hs : s * s = 1) (hT : conjugateEquiv adj adj T = s • T') (hl : T ≫ X ≫ T = T)
  (hr : T' ≫ X' ≫ T' = T')

include hT hr

/-- A 2-morphism `T` with the mate `± T'` absorbs the mate of an idempotent `T' ; X'`. -/
theorem comp_mate_idem : T ≫ (conjugateEquiv adj adj).symm (T' ≫ X') = T := by
  apply (conjugateEquiv adj adj).injective
  rw [← conjugateEquiv_comp adj adj adj, Equiv.apply_symm_apply, hT, Linear.comp_smul,
    Category.assoc, hr]

omit hr

include hs hl

/-- The mate of an idempotent `T' ; X'` absorbs `X ; T`. -/
theorem mate_idem_comp : (conjugateEquiv adj adj).symm (T' ≫ X') ≫ X ≫ T =
    (conjugateEquiv adj adj).symm (T' ≫ X') := by
  have h := congrArg (conjugateEquiv adj adj) hl
  rw [← conjugateEquiv_comp adj adj adj, ← conjugateEquiv_comp adj adj adj, hT, Linear.comp_smul,
    Linear.smul_comp, Linear.smul_comp, smul_smul, hs, one_smul] at h
  apply (conjugateEquiv adj adj).injective
  rw [← conjugateEquiv_comp adj adj adj, ← conjugateEquiv_comp adj adj adj,
    Equiv.apply_symm_apply, ← Category.assoc _ T', hT, Linear.smul_comp, Linear.smul_comp, h,
    smul_smul, hs, one_smul]

end One

/-- The mate of a 2-morphism cut down by idempotents `T' ; X'`, seen through the `T`. -/
theorem comp_mate_sandwich {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    {T₁ X₁ : l₁ ⟶ l₁} {T₁' X₁' : r₁ ⟶ r₁} {T₂ X₂ : l₂ ⟶ l₂} {T₂' X₂' : r₂ ⟶ r₂} {s₁ s₂ : k}
    (hT₁ : conjugateEquiv adj₁ adj₁ T₁ = s₁ • T₁') (hT₂ : conjugateEquiv adj₂ adj₂ T₂ = s₂ • T₂')
    (hl₁ : T₁ ≫ X₁ ≫ T₁ = T₁) (hl₂ : T₂ ≫ X₂ ≫ T₂ = T₂) (hr₁ : T₁' ≫ X₁' ≫ T₁' = T₁')
    (hr₂ : T₂' ≫ X₂' ≫ T₂' = T₂') {K : l₂ ⟶ l₁} {K' : r₁ ⟶ r₂}
    (hK : conjugateEquiv adj₁ adj₂ K = K') (habs : T₂ ≫ K ≫ X₁ ≫ T₁ = T₂ ≫ K) :
    T₂ ≫ (conjugateEquiv adj₁ adj₂).symm ((T₁' ≫ X₁') ≫ K' ≫ T₂' ≫ X₂') =
      ((T₂ ≫ X₂) ≫ (T₂ ≫ K ≫ X₁) ≫ T₁ ≫ X₁) ≫ T₁ := by
  rw [← conjugateEquiv_symm_comp adj₁ adj₁ adj₂, ← conjugateEquiv_symm_comp adj₁ adj₂ adj₂,
    ← hK, Equiv.symm_apply_apply, Category.assoc, ← Category.assoc T₂,
    comp_mate_idem adj₂ hT₂ hr₂]
  have h1 := comp_mate_idem adj₁ hT₁ hr₁
  calc T₂ ≫ K ≫ (conjugateEquiv adj₁ adj₁).symm (T₁' ≫ X₁')
      = (T₂ ≫ K ≫ X₁ ≫ T₁) ≫ (conjugateEquiv adj₁ adj₁).symm (T₁' ≫ X₁') := by
        rw [habs, Category.assoc]
    _ = T₂ ≫ K ≫ X₁ ≫ T₁ := by simp only [Category.assoc, h1]
    _ = _ := by simp only [Category.assoc, hl₁, reassoc_of% hl₂]

end Idempotents

section Words

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- The crossings, the staircases and the crossings of the blocks are the crossings. -/
theorem seqOf_long_comp_stair_comp_long (hQ0 : ∀ i, Q i i = 0) (w : List (ℤˣ × I × ℕ))
    (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu)
    (hmL : seqOf (KacMoody.signedLong k α) lam w [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam (plainWord w) (plainWord w))
    (hmS : seqOf (stairDots k α) lam w [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam (plainWord w) (plainWord w)) :
    let f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c)) ⟶ PresentedBicategory.mk mu :=
      divHom w lam mu hw
    cell f f _ hmL ≫ cell f f _ hmS ≫ cell f f _ hmL = cell f f _ hmL := by
  intro f
  have hf : f.1 = [] ++ plainWord w := (List.nil_append _).symm
  have hL := isBlockFamily_signedLong (k := k) (α := α)
  have hS := isBlockFamily_stairDots (k := k) (α := α)
  have : HasCoreRel α Q (relU α h Q c) := ⟨fun _ _ _ => Set.subset_union_left⟩
  have h1 : toEnd f (seqOf (KacMoody.signedLong k α) lam w []) *
      (toEnd f (seqOf (stairDots k α) lam w []) *
        toEnd f (seqOf (KacMoody.signedLong k α) lam w [])) =
      toEnd f (seqOf (KacMoody.signedLong k α) lam w []) := by
    have e1 := hS.toEnd_seqOf_mul hL f w [] hf
    have e2 := hL.toEnd_seqOf_mul (hL.mul hS) f w [] hf
    refine (congrArg (_ * ·) e1).trans (e2.trans ?_)
    refine ((hL.mul hS).mul hL).toEnd_seqOf_congr hL f (fun ε i m u v hf' => ?_) w [] hf
    have h2 := long_absorb f (ε := ε) (i := i) (u := u) (v := v) (s := 0) (m := m) (t := 0)
      (hQ0 i) (by simpa using hf')
    simp only [List.replicate_zero, List.append_nil, List.nil_append, Nat.zero_add,
      Nat.add_zero] at h2
    rw [toEnd_mul f ((hL.mul hS).mem_of_eq f ε i m u v hf') (hL.mem_of_eq f ε i m u v hf'),
      toEnd_mul f (hL.mem_of_eq f ε i m u v hf') (hS.mem_of_eq f ε i m u v hf'), ← mul_assoc]
    exact h2
  rw [toEnd_of_mem f hmL, toEnd_of_mem f hmS] at h1
  exact (Category.assoc _ _ _).symm.trans h1

variable [Fact (IsBubbleCompatible α h Q c)] {lam mu : X} (hQ0 : ∀ i, Q i i = 0)

include hQ0

/-- The crossings, the staircases and the crossings of the blocks are the crossings. -/
theorem wordLong_comp_wordStair_comp_wordLong (w : List (ℤˣ × I × ℕ))
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    wordLong (k := k) (h := h) (Q := Q) (c := c) w hw ≫ wordStair w hw ≫ wordLong w hw =
      wordLong w hw :=
  seqOf_long_comp_stair_comp_long hQ0 w lam mu hw _ _

variable {w w' : List (ℤˣ × I × ℕ)} (hw : lam + QuantumGroup.Udot.wtDiv α w = mu)
  (hw' : mu + QuantumGroup.Udot.wtDiv α w' = lam)
  (adj : U.word k α h Q c w' mu lam hw' ⊣ U.word k α h Q c w lam mu hw) {s : k} (hs : s * s = 1)
  (hT : conjugateEquiv adj adj (wordLong w' hw') =
    s • (wordLong w hw : U.word k α h Q c w lam mu hw ⟶ U.word k α h Q c w lam mu hw))

include hT

/-- The crossings, the mate of the idempotent of the adjoint word and the staircases compose to the
idempotent. -/
theorem wordLong_comp_mate_comp_wordStair :
    wordLong w' hw' ≫ (conjugateEquiv adj adj).symm (U.divIdem k α h Q c w lam mu hw) ≫
      wordStair w' hw' = U.divIdem k α h Q c w' mu lam hw' := by
  rw [← wordLong_comp_wordStair hQ0 w hw, ← wordLong_comp_wordStair hQ0 w' hw', ← Category.assoc]
  exact congrArg (· ≫ _)
    (comp_mate_idem adj hT (wordLong_comp_wordStair_comp_wordLong hQ0 w hw))

include hs

/-- The mate of the idempotent of the adjoint word absorbs the staircases and the crossings. -/
theorem mate_comp_wordStair_comp_wordLong :
    ((conjugateEquiv adj adj).symm (U.divIdem k α h Q c w lam mu hw) ≫ wordStair w' hw') ≫
      wordLong w' hw' = (conjugateEquiv adj adj).symm (U.divIdem k α h Q c w lam mu hw) := by
  rw [← wordLong_comp_wordStair hQ0 w hw, Category.assoc]
  exact mate_idem_comp adj hs hT (wordLong_comp_wordStair_comp_wordLong hQ0 w' hw')

omit hT hs in
/-- The crossings of the longer blocks followed by the mate of the cup between two blocks are the
cap followed by the crossings of the shorter blocks. -/
theorem wordLong_comp_mate_cup {ε : ℤˣ} {i : I} {a b : ℕ}
    {hP : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i a b) = mu}
    {hP' : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i (a + 1) (b + 1)) = mu}
    {hL : mu + QuantumGroup.Udot.wtDiv α (twoBlock ε i b a) = lam}
    {hL' : mu + QuantumGroup.Udot.wtDiv α (twoBlock ε i (b + 1) (a + 1)) = lam}
    (adj : U.word k α h Q c _ mu lam hL ⊣ U.word k α h Q c _ lam mu hP)
    (adj' : U.word k α h Q c _ mu lam hL' ⊣ U.word k α h Q c _ lam mu hP') {s s' : k}
    (hT : conjugateEquiv adj adj (wordLong _ hL) =
      s • (wordLong _ hP : U.word k α h Q c _ lam mu hP ⟶ U.word k α h Q c _ lam mu hP))
    (hT' : conjugateEquiv adj' adj' (wordLong _ hL') =
      s' • (wordLong _ hP' : U.word k α h Q c _ lam mu hP' ⟶ U.word k α h Q c _ lam mu hP'))
    (hK : conjugateEquiv adj adj' (midCap hL' hL) = midCup hP hP') :
    wordLong _ hL' ≫ (conjugateEquiv adj adj').symm
        (U.divIdem k α h Q c _ lam mu hP ≫ midCup hP hP' ≫ U.divIdem k α h Q c _ lam mu hP') =
      (U.divIdem k α h Q c _ mu lam hL' ≫ (wordLong _ hL' ≫ midCap hL' hL ≫ wordStair _ hL) ≫
        U.divIdem k α h Q c _ mu lam hL) ≫ wordLong _ hL := by
  simp only [← wordLong_comp_wordStair hQ0]
  exact comp_mate_sandwich adj adj' hT hT' (wordLong_comp_wordStair_comp_wordLong hQ0 _ hL)
    (wordLong_comp_wordStair_comp_wordLong hQ0 _ hL')
    (wordLong_comp_wordStair_comp_wordLong hQ0 _ hP)
    (wordLong_comp_wordStair_comp_wordLong hQ0 _ hP') hK
    (wordLong_midCap_absorb hQ0 hL' hL)

end Words

end FoamCat

end
