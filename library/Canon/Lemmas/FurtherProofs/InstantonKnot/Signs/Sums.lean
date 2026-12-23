/-
Signs of direct sums of operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexPairs.Core

/-!
# Signs of direct sums

The linearised Seiberg-Witten equations are the direct sum of an operator on forms and one on
spinors, up to terms of order zero.  If the signs of the summands multiply when operators are glued,
then so do those of the sums, as soon as the second summands have even index.

## Main definitions

* `FurtherProofs.InstantonKnot.Pieces.beside P Q`: two ways of cutting, side by side.
* `FurtherProofs.InstantonKnot.IsSum`: the signs of direct sums are products.
* `FurtherProofs.InstantonKnot.HasGluedSigns`: the signs of operators which are glued, also over
  manifolds which change.

## Main results

* `FurtherProofs.InstantonKnot.IsOperatorClass.exists_isSum`: signs of direct sums exist.
* `FurtherProofs.InstantonKnot.OrientsMoving.isSum`: the same for operators which move.
* `FurtherProofs.InstantonKnot.HasGluedSigns.beside`: the signs of direct sums which are glued.
* `FurtherProofs.InstantonKnot.IsGlueing.multiplies_beside`: **the signs of direct sums multiply**
  when operators are glued.
-/

open Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

section Order

variable {E₁ F₁ E₂ F₂ E₃ F₃ E₄ F₄ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
  [NormedAddCommGroup F₄] [NormedSpace ℝ F₄] {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ m n : ℕ}
  {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)} {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)}
  {S₃ : E₃ × (Fin p₃ → ℝ) →L[ℝ] F₃ × (Fin q₃ → ℝ)}
  {S : (E₂ × E₃) × (Fin m → ℝ) →L[ℝ] (F₂ × F₃) × (Fin n → ℝ)}
  {S₄ : E₄ × (Fin p₄ → ℝ) →L[ℝ] F₄ × (Fin q₄ → ℝ)}

variable (E₁ E₂ E₃ E₄) in
/-- Four factors in two pairs. -/
private def inPairs : (E₁ × (E₂ × E₃) × E₄) ≃L[ℝ] (E₁ × E₂) × E₃ × E₄ :=
  ((ContinuousLinearEquiv.refl ℝ E₁).prodCongr (.prodAssoc ℝ E₂ E₃ E₄)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ E₁ E₂ (E₃ × E₄)).symm

variable (S₁ S S₄) in
/-- The operator `S` on the two factors in the middle. -/
private def between : ((E₁ × E₂) × E₃ × E₄) × (Fin (p₁ + (m + p₄)) → ℝ) →L[ℝ]
    ((F₁ × F₂) × F₃ × F₄) × (Fin (q₁ + (n + q₄)) → ℝ) :=
  carried (inPairs E₁ E₂ E₃ E₄) (inPairs F₁ F₂ F₃ F₄) (together (E₂ := (E₂ × E₃) × E₄)
    (F₂ := (F₂ × F₃) × F₄) S₁ (together (E₁ := E₂ × E₃) (F₁ := F₂ × F₃) S S₄))

private theorem padded_between (x : (E₁ × E₂) × E₃ × E₄) (a : Fin p₁ → ℝ) (b : Fin m → ℝ)
    (d : Fin p₄ → ℝ) (y : Tail) :
    padded (E := (E₁ × E₂) × E₃ × E₄) (F := (F₁ × F₂) × F₃ × F₄) (between S₁ S S₄)
      (x, Tail.cons p₁ (a, Tail.cons m (b, Tail.cons p₄ (d, y)))) =
        ((((S₁ (x.1.1, a)).1, (S ((x.1.2, x.2.1), b)).1.1), (S ((x.1.2, x.2.1), b)).1.2,
          (S₄ (x.2.2, d)).1), Tail.cons q₁ ((S₁ (x.1.1, a)).2, Tail.cons n
            ((S ((x.1.2, x.2.1), b)).2, Tail.cons q₄ ((S₄ (x.2.2, d)).2, y)))) := by
  have h := padded_together_apply (E₂ := (E₂ × E₃) × E₄) (F₂ := (F₂ × F₃) × F₄) (S := S₁)
    (S' := together (E₁ := E₂ × E₃) (F₁ := F₂ × F₃) S S₄) (x.1.1, (x.1.2, x.2.1), x.2.2) a
    (append m p₄ (b, d)) y
  rw [together_apply] at h
  simp only [Tail.cons_append] at h
  exact congrArg (Prod.map (inPairs F₁ F₂ F₃ F₄) id) h

private theorem isInvertible_between (h₁ : S₁.IsInvertible) (h : S.IsInvertible)
    (h₄ : S₄.IsInvertible) : (between S₁ S S₄).IsInvertible :=
  isInvertible_carried (E := E₁ × (E₂ × E₃) × E₄) (F := F₁ × (F₂ × F₃) × F₄)
    (isInvertible_together (E₂ := (E₂ × E₃) × E₄) (F₂ := (F₂ × F₃) × F₄) h₁
      (isInvertible_together (E₁ := E₂ × E₃) (F₁ := F₂ × F₃) h h₄))

private theorem corner_between : corner (E := (E₁ × E₂) × E₃ × E₄) (F := (F₁ × F₂) × F₃ × F₄)
    (between S₁ (swapped S₂ S₃) S₄) =
      ((corner S₁).prodMap (corner S₂)).prodMap ((corner S₃).prodMap (corner S₄)) := by
  rw [between, corner_carried, corner_together, corner_together, corner_swapped]
  rfl

variable [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]
  [CompleteSpace E₃] [CompleteSpace F₃] [CompleteSpace E₄] [CompleteSpace F₄]

/-- **Another order** of four operators side by side. -/
private theorem sign_between (h₁ : S₁.IsInvertible) (h₂ : S₂.IsInvertible) (h₃ : S₃.IsInvertible)
    (h₄ : S₄.IsInvertible) :
    sign (E := (E₁ × E₂) × E₃ × E₄) (F := (F₁ × F₂) × F₃ × F₄)
      (together (E₁ := E₁ × E₂) (F₁ := F₁ × F₂) (E₂ := E₃ × E₄) (F₂ := F₃ × F₄) (together S₁ S₂)
        (together S₃ S₄)) (between S₁ (swapped S₂ S₃) S₄) = (-1) ^ (p₂ * p₃ + q₂ * q₃) := by
  have h0 : padded (E := (E₁ × E₂) × E₃ × E₄) (F := (F₁ × F₂) × F₃ × F₄)
      (together (E₁ := E₁ × E₂) (F₁ := F₁ × F₂) (E₂ := E₃ × E₄) (F₂ := F₃ × F₄) (together S₁ S₂)
        (together S₃ S₄)) = padded (E := (E₁ × E₂) × E₃ × E₄) (F := (F₁ × F₂) × F₃ × F₄)
          (between S₁ (together S₂ S₃) S₄) := by
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
    obtain ⟨⟨a, y⟩, rfl⟩ := (Tail.cons p₁).surjective y
    obtain ⟨⟨b, y⟩, rfl⟩ := (Tail.cons p₂).surjective y
    obtain ⟨⟨c, y⟩, rfl⟩ := (Tail.cons p₃).surjective y
    obtain ⟨⟨d, y⟩, rfl⟩ := (Tail.cons p₄).surjective y
    have h1 := padded_together_apply (E₁ := E₁ × E₂) (F₁ := F₁ × F₂) (E₂ := E₃ × E₄) (F₂ := F₃ × F₄)
      (S := together S₁ S₂) (S' := together S₃ S₄) x (append p₁ p₂ (a, b)) (append p₃ p₄ (c, d)) y
    have h2 := padded_between (S₁ := S₁) (S := together S₂ S₃) (S₄ := S₄) x a (append p₂ p₃ (b, c))
      d y
    rw [together_apply] at h2
    rw [together_apply, together_apply] at h1
    simp only [Tail.cons_append] at h1 h2
    exact h1.trans h2.symm
  have i := isInvertible_together h₂ h₃
  have i' := isInvertible_swapped h₂ h₃
  have hc : corner (E := E₂ × E₃) (F := F₂ × F₃) (swapped S₂ S₃) -
      corner (E := E₂ × E₃) (F := F₂ × F₃) (together S₂ S₃) ∈ approximable (E₂ × E₃) (F₂ × F₃) := by
    rw [corner_swapped, corner_together, sub_self]
    exact zero_mem _
  have hc₄ : corner S₄ - corner S₄ ∈ approximable E₄ F₄ := by
    rw [sub_self]
    exact zero_mem _
  have hc' : corner (E := (E₂ × E₃) × E₄) (F := (F₂ × F₃) × F₄)
      (together (E₁ := E₂ × E₃) (F₁ := F₂ × F₃) (swapped S₂ S₃) S₄) -
        corner (E := (E₂ × E₃) × E₄) (F := (F₂ × F₃) × F₄)
          (together (E₁ := E₂ × E₃) (F₁ := F₂ × F₃) (together S₂ S₃) S₄) ∈
            approximable ((E₂ × E₃) × E₄) ((F₂ × F₃) × F₄) := by
    rw [corner_together, corner_together]
    exact prodMap_mem_approximable hc hc₄
  have hS := isInvertible_together (E₁ := E₂ × E₃) (F₁ := F₂ × F₃) i h₄
  have hS' := isInvertible_together (E₁ := E₂ × E₃) (F₁ := F₂ × F₃) i' h₄
  have hc'' : corner (E := E₁ × (E₂ × E₃) × E₄) (F := F₁ × (F₂ × F₃) × F₄)
      (together (E₂ := (E₂ × E₃) × E₄) (F₂ := (F₂ × F₃) × F₄) S₁
        (together (E₁ := E₂ × E₃) (F₁ := F₂ × F₃) (swapped S₂ S₃) S₄)) -
      corner (E := E₁ × (E₂ × E₃) × E₄) (F := F₁ × (F₂ × F₃) × F₄)
        (together (E₂ := (E₂ × E₃) × E₄) (F₂ := (F₂ × F₃) × F₄) S₁
          (together (E₁ := E₂ × E₃) (F₁ := F₂ × F₃) (together S₂ S₃) S₄)) ∈
            approximable (E₁ × (E₂ × E₃) × E₄) (F₁ × (F₂ × F₃) × F₄) := by
    rw [corner_together, corner_together, corner_together, corner_together, corner_swapped,
      corner_together, sub_self]
    exact zero_mem _
  refine (congrArg (relSign · _) h0).trans ((sign_comp_prodMap (E := E₁ × (E₂ × E₃) × E₄)
    (F := F₁ × (F₂ × F₃) × F₄) (isInvertible_together (E₂ := (E₂ × E₃) × E₄)
      (F₂ := (F₂ × F₃) × F₄) h₁ hS) (isInvertible_together (E₂ := (E₂ × E₃) × E₄)
      (F₂ := (F₂ × F₃) × F₄) h₁ hS') hc'' ⟨_, rfl⟩ ⟨_, rfl⟩).trans ?_)
  rw [sign_together_left (E₂ := (E₂ × E₃) × E₄) (F₂ := (F₂ × F₃) × F₄) h₁ hS hS' hc',
    sign_together (E₁ := E₂ × E₃) (F₁ := F₂ × F₃) i i' h₄ h₄ hc hc₄, sign_self, mul_one,
    sign_comm i i' hc, sign_swapped_together h₂ h₃,
    Even.neg_one_pow ⟨(p₂ + p₃) * (p₄ + q₄), by ring⟩, one_mul]

end Order

section Sum

variable {E₁ F₁ E₂ F₂ E₁' F₁' E₂' F₂' E₁'' F₁'' E₂'' F₂'' : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup E₁']
  [NormedSpace ℝ E₁'] [NormedAddCommGroup F₁'] [NormedSpace ℝ F₁'] [NormedAddCommGroup E₂']
  [NormedSpace ℝ E₂'] [NormedAddCommGroup F₂'] [NormedSpace ℝ F₂'] [NormedAddCommGroup E₁'']
  [NormedSpace ℝ E₁''] [NormedAddCommGroup F₁''] [NormedSpace ℝ F₁''] [NormedAddCommGroup E₂'']
  [NormedSpace ℝ E₂''] [NormedAddCommGroup F₂''] [NormedSpace ℝ F₂'']

namespace Pieces

/-- Two ways of cutting, side by side. -/
def beside (P : Pieces E₁ F₁ (E₁' × E₁'') (F₁' × F₁''))
    (Q : Pieces E₂ F₂ (E₂' × E₂'') (F₂' × F₂'')) :
    Pieces (E₁ × E₂) (F₁ × F₂) ((E₁' × E₂') × E₁'' × E₂'') ((F₁' × F₂') × F₁'' × F₂'') where
  cut := (ContinuousLinearEquiv.prodProdProdComm ℝ E₁' E₁'' E₂' E₂'').toContinuousLinearMap ∘L
    P.cut.prodMap Q.cut
  cutF := (ContinuousLinearEquiv.prodProdProdComm ℝ F₁' F₁'' F₂' F₂'').toContinuousLinearMap ∘L
    P.cutF.prodMap Q.cutF
  glue := P.glue.prodMap Q.glue ∘L
    (ContinuousLinearEquiv.prodProdProdComm ℝ E₁' E₂' E₁'' E₂'').toContinuousLinearMap
  glueF := P.glueF.prodMap Q.glueF ∘L
    (ContinuousLinearEquiv.prodProdProdComm ℝ F₁' F₂' F₁'' F₂'').toContinuousLinearMap
  glue_cut u := Prod.ext (P.glue_cut u.1) (Q.glue_cut u.2)
  glueF_cutF w := Prod.ext (P.glueF_cutF w.1) (Q.glueF_cutF w.2)

variable {P : Pieces E₁ F₁ (E₁' × E₁'') (F₁' × F₁'')} {Q : Pieces E₂ F₂ (E₂' × E₂'') (F₂' × F₂'')}
  {T₁ : E₁ →L[ℝ] F₁} {T₂ : E₂ →L[ℝ] F₂} {A₁ : E₁' →L[ℝ] F₁'} {B₁ : E₁'' →L[ℝ] F₁''}
  {A₂ : E₂' →L[ℝ] F₂'} {B₂ : E₂'' →L[ℝ] F₂''} {ε : ℝ}

/-- Direct sums split. -/
theorem IsSplit.beside (h₁ : P.IsSplit T₁ (A₁.prodMap B₁) ε) (h₂ : Q.IsSplit T₂ (A₂.prodMap B₂) ε)
    (hε : 0 ≤ ε) :
    (P.beside Q).IsSplit (T₁.prodMap T₂) ((A₁.prodMap A₂).prodMap (B₁.prodMap B₂)) ε where
  comm_cut u := by
    have e1 := norm_prod_le_iff.1 ((h₁.comm_cut u.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le u) hε))
    have e2 := norm_prod_le_iff.1 ((h₂.comm_cut u.2).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le u) hε))
    exact max_le (max_le e1.1 e2.1) (max_le e1.2 e2.2)
  comm_glue v := by
    have e1 : ‖(v.1.1, v.2.1)‖ ≤ ‖v‖ := max_le_max (norm_fst_le v.1) (norm_fst_le v.2)
    have e2 : ‖(v.1.2, v.2.2)‖ ≤ ‖v‖ := max_le_max (norm_snd_le v.1) (norm_snd_le v.2)
    exact max_le ((h₁.comm_glue _).trans (mul_le_mul_of_nonneg_left e1 hε))
      ((h₂.comm_glue _).trans (mul_le_mul_of_nonneg_left e2 hε))

end Pieces

variable {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ} {S₁ : E₁' × (Fin p₁ → ℝ) →L[ℝ] F₁' × (Fin q₁ → ℝ)}
  {S₂ : E₂' × (Fin p₂ → ℝ) →L[ℝ] F₂' × (Fin q₂ → ℝ)}
  {S₃ : E₁'' × (Fin p₃ → ℝ) →L[ℝ] F₁'' × (Fin q₃ → ℝ)}
  {S₄ : E₂'' × (Fin p₄ → ℝ) →L[ℝ] F₂'' × (Fin q₄ → ℝ)}

/-- The direct sum of two glued operators is glued. -/
private theorem padded_together_glued (P : Pieces E₁ F₁ (E₁' × E₁'') (F₁' × F₁''))
    (Q : Pieces E₂ F₂ (E₂' × E₂'') (F₂' × F₂'')) (T₁ : E₁ →L[ℝ] F₁) (T₂ : E₂ →L[ℝ] F₂) :
    padded (E := E₁ × E₂) (F := F₁ × F₂) (together (P.glued T₁ (together S₁ S₃))
      (Q.glued T₂ (together S₂ S₄))) =
        padded ((P.beside Q).glued (T₁.prodMap T₂) (between S₁ (swapped S₂ S₃) S₄)) := by
  refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
  obtain ⟨⟨a, y⟩, rfl⟩ := (Tail.cons p₁).surjective y
  obtain ⟨⟨c, y⟩, rfl⟩ := (Tail.cons p₃).surjective y
  obtain ⟨⟨b, y⟩, rfl⟩ := (Tail.cons p₂).surjective y
  obtain ⟨⟨d, y⟩, rfl⟩ := (Tail.cons p₄).surjective y
  have h0 (z : E₂' × E₁'') : swapped S₂ S₃ (z, append p₃ p₂ (c, b)) =
      (((S₂ (z.1, b)).1, (S₃ (z.2, c)).1), append q₃ q₂ ((S₃ (z.2, c)).2, (S₂ (z.1, b)).2)) :=
    congrArg (fun c : (F₁'' × F₂') × (Fin (q₃ + q₂) → ℝ) => (c.1.swap, c.2))
      (together_apply (S₁ := S₃) (S₂ := S₂) z.swap c b)
  have h1 := padded_together_apply (S := P.glued T₁ (together S₁ S₃))
    (S' := Q.glued T₂ (together S₂ S₄)) x (append p₁ p₃ (a, c)) (append p₂ p₄ (b, d)) y
  have h2 (z) := padded_between (S₁ := S₁) (S := swapped S₂ S₃) (S₄ := S₄) z a
    (append p₃ p₂ (c, b)) d y
  simp only [Pieces.glued_apply, together_apply, h0, Tail.cons_append] at h1 h2
  rw [h1, Pieces.padded_glued, Pieces.glued_apply, h2, h2]
  rfl

variable [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]

/-- The direct sums of operators in `𝒟₁` and in `𝒟₂` belong to `𝒟`, and their signs are products. -/
structure IsSum (𝒟₁ : Set (E₁ →L[ℝ] F₁)) (σ₁ : BorderFunction E₁ F₁) (𝒟₂ : Set (E₂ →L[ℝ] F₂))
    (σ₂ : BorderFunction E₂ F₂) (𝒟 : Set (E₁ × E₂ →L[ℝ] F₁ × F₂))
    (σ : BorderFunction (E₁ × E₂) (F₁ × F₂)) : Prop where
  orients : Orients 𝒟 σ
  prodMap_mem {T₁ : E₁ →L[ℝ] F₁} {T₂ : E₂ →L[ℝ] F₂} : T₁ ∈ 𝒟₁ → T₂ ∈ 𝒟₂ → T₁.prodMap T₂ ∈ 𝒟
  together_eq {p₁ q₁ p₂ q₂ : ℕ} {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
    {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} : corner S₁ ∈ 𝒟₁ → corner S₂ ∈ 𝒟₂ →
      S₁.IsInvertible → S₂.IsInvertible → σ (together S₁ S₂) = σ₁ S₁ * σ₂ S₂

namespace IsSum

variable {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {σ₁ : BorderFunction E₁ F₁} {𝒟₂ : Set (E₂ →L[ℝ] F₂)}
  {σ₂ : BorderFunction E₂ F₂} {𝒟 : Set (E₁ × E₂ →L[ℝ] F₁ × F₂)}
  {σ : BorderFunction (E₁ × E₂) (F₁ × F₂)} {p₁ q₁ p₂ q₂ : ℕ}
  {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)} {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)}

omit [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂] in
theorem corner_mem (h : IsSum 𝒟₁ σ₁ 𝒟₂ σ₂ 𝒟 σ) (h₁ : corner S₁ ∈ 𝒟₁) (h₂ : corner S₂ ∈ 𝒟₂) :
    corner (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂) ∈ 𝒟 := by
  rw [corner_together]
  exact h.prodMap_mem h₁ h₂

omit [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂] in
/-- Only the signs of the operators in `𝒟` matter. -/
theorem of_isMultiple {τ : BorderFunction (E₁ × E₂) (F₁ × F₂)} (h : IsSum 𝒟₁ σ₁ 𝒟₂ σ₂ 𝒟 σ)
    (hτ : IsMultiple 1 𝒟 σ τ) : IsSum 𝒟₁ σ₁ 𝒟₂ σ₂ 𝒟 τ where
  orients := h.orients.of_isMultiple hτ (one_mul 1)
  prodMap_mem := h.prodMap_mem
  together_eq h₁ h₂ i₁ i₂ := by
    rw [hτ _ (h.corner_mem h₁ h₂) (isInvertible_together i₁ i₂), one_mul, h.together_eq h₁ h₂ i₁ i₂]

/-- One pair of operators is enough. -/
private theorem of_pair (hσ : Orients 𝒟 σ) (hσ₁ : Orients 𝒟₁ σ₁) (hσ₂ : Orients 𝒟₂ σ₂)
    (h𝒟₁ : IsOperatorClass 𝒟₁) (h𝒟₂ : IsOperatorClass 𝒟₂)
    (h : ∀ {T₁ T₂}, T₁ ∈ 𝒟₁ → T₂ ∈ 𝒟₂ → T₁.prodMap T₂ ∈ 𝒟) (e : HasParity 𝒟₂ 0)
    (hS₁ : corner S₁ ∈ 𝒟₁) (hS₂ : corner S₂ ∈ 𝒟₂) (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible)
    (hs : σ (together S₁ S₂) = σ₁ S₁ * σ₂ S₂) : IsSum 𝒟₁ σ₁ 𝒟₂ σ₂ 𝒟 σ where
  orients := hσ
  prodMap_mem := h
  together_eq hR₁ hR₂ j₁ j₂ := by
    rw [hσ.eq_mul_sign (by rw [corner_together]; exact h hS₁ hS₂)
      (by rw [corner_together]; exact h hR₁ hR₂) (isInvertible_together i₁ i₂)
      (isInvertible_together j₁ j₂), hs, sign_together i₁ j₁ i₂ j₂ (h𝒟₁.sub_mem hS₁ hR₁)
        (h𝒟₂.sub_mem hS₂ hR₂),
      ((ZMod.natCast_eq_zero_iff_even.1 (e hS₂ i₂)).mul_left _).neg_one_pow,
      hσ₁.eq_mul_sign hS₁ hR₁ i₁ j₁, hσ₂.eq_mul_sign hS₂ hR₂ i₂ j₂]
    ring

end IsSum

omit [CompleteSpace E₁] [CompleteSpace F₁] in
private theorem moved_apply {Z : Type*} (D : Z → E₁ →L[ℝ] F₁) (z z' : Z)
    (S : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)) (x : E₁ × (Fin p₁ → ℝ)) :
    moved D z z' S x = S x + (D z' x.1 - D z x.1, 0) := by
  simp [moved, withCorner]

omit [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂] in
private theorem moved_together {Z : Type*} (D₁ : Z → E₁ →L[ℝ] F₁) (D₂ : Z → E₂ →L[ℝ] F₂) (z z' : Z)
    (S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ))
    (S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)) :
    moved (fun z => (D₁ z).prodMap (D₂ z)) z z' (together S₁ S₂) =
      together (moved D₁ z z' S₁) (moved D₂ z z' S₂) := by
  refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := (append p₁ p₂).surjective y
  rw [moved_apply, together_apply, together_apply, moved_apply, moved_apply]
  exact Prod.ext rfl (by simp)

/-- **Signs of direct sums exist.** -/
theorem IsOperatorClass.exists_isSum {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {σ₁ : BorderFunction E₁ F₁}
    {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ₂ : BorderFunction E₂ F₂} {𝒟 : Set (E₁ × E₂ →L[ℝ] F₁ × F₂)}
    (h : IsOperatorClass 𝒟) (h₁ : IsOperatorClass 𝒟₁) (h₂ : IsOperatorClass 𝒟₂)
    (hσ₁ : Orients 𝒟₁ σ₁) (hσ₂ : Orients 𝒟₂ σ₂)
    (h𝒟 : ∀ {T₁ T₂}, T₁ ∈ 𝒟₁ → T₂ ∈ 𝒟₂ → T₁.prodMap T₂ ∈ 𝒟) (e : HasParity 𝒟₂ 0) :
    ∃ σ, IsSum 𝒟₁ σ₁ 𝒟₂ σ₂ 𝒟 σ := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := h₁.exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := h₂.exists_isInvertible
  obtain ⟨σ, hσ, hs⟩ := h.exists_orients (by rw [corner_together]; exact h𝒟 hS₁ hS₂)
    (isInvertible_together i₁ i₂) (s := σ₁ S₁ * σ₂ S₂) (by
      rw [mul_mul_mul_comm, hσ₁.mul_self hS₁ i₁, hσ₂.mul_self hS₂ i₂, one_mul])
  exact ⟨σ, .of_pair hσ hσ₁ hσ₂ h₁ h₂ h𝒟 e hS₁ hS₂ i₁ i₂ hs⟩

/-- The signs of direct sums which move with a parameter are products for all parameters if they are
products for one. -/
theorem OrientsMoving.isSum {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {D₁ : Z → E₁ →L[ℝ] F₁} {D₂ : Z → E₂ →L[ℝ] F₂} {𝒟₁ : Z → Set (E₁ →L[ℝ] F₁)}
    {𝒟₂ : Z → Set (E₂ →L[ℝ] F₂)} {𝒟 : Z → Set (E₁ × E₂ →L[ℝ] F₁ × F₂)}
    {σ₁ : Z → BorderFunction E₁ F₁} {σ₂ : Z → BorderFunction E₂ F₂}
    {σ : Z → BorderFunction (E₁ × E₂) (F₁ × F₂)} (h₁ : OrientsMoving D₁ 𝒟₁ σ₁)
    (h₂ : OrientsMoving D₂ 𝒟₂ σ₂) (h : OrientsMoving (fun z => (D₁ z).prodMap (D₂ z)) 𝒟 σ)
    (h𝒟 : ∀ z {T₁ T₂}, T₁ ∈ 𝒟₁ z → T₂ ∈ 𝒟₂ z → T₁.prodMap T₂ ∈ 𝒟 z)
    (e : ∀ z, HasParity (𝒟₂ z) 0) {z₀ : Z}
    (h₀ : IsSum (𝒟₁ z₀) (σ₁ z₀) (𝒟₂ z₀) (σ₂ z₀) (𝒟 z₀) (σ z₀)) (z : Z) :
    IsSum (𝒟₁ z) (σ₁ z) (𝒟₂ z) (σ₂ z) (𝒟 z) (σ z) := by
  refine (IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun z =>
    IsSum (𝒟₁ z) (σ₁ z) (𝒟₂ z) (σ₂ z) (𝒟 z) (σ z))
      ((IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_) z₀ z).mp h₀
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := (h₁.isOperatorClass z).exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := (h₂.isOperatorClass z).exists_isInvertible
  have key (z) {p₁ q₁ p₂ q₂ : ℕ} {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
      {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} (hS₁ : corner S₁ ∈ 𝒟₁ z)
      (hS₂ : corner S₂ ∈ 𝒟₂ z) (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible)
      (hs : σ z (together S₁ S₂) = σ₁ z S₁ * σ₂ z S₂) :=
    IsSum.of_pair (h.orients z) (h₁.orients z) (h₂.orients z) (h₁.isOperatorClass z)
      (h₂.isOperatorClass z) (h𝒟 z) (e z) hS₁ hS₂ i₁ i₂ hs
  have hS : corner (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂) ∈ 𝒟 z := by
    rw [corner_together]
    exact h𝒟 z hS₁ hS₂
  filter_upwards [(tendsto_moved h₁.continuous z S₁).eventually i₁.eventually_nhds,
    (tendsto_moved h₂.continuous z S₂).eventually i₂.eventually_nhds, h₁.eventually_eq hS₁ i₁,
    h₂.eventually_eq hS₂ i₂, h.eventually_eq hS (isInvertible_together i₁ i₂)]
    with z' j₁ j₂ e₁ e₂ e'
  rw [moved_together] at e'
  have m₁ := h₁.corner_moved_mem hS₁ z'
  have m₂ := h₂.corner_moved_mem hS₂ z'
  refine propext ⟨fun h4 => key z hS₁ hS₂ i₁ i₂ ?_, fun h4 => key z' m₁ m₂ j₁ j₂ ?_⟩
  · rw [← e', ← e₁, ← e₂, h4.together_eq m₁ m₂ j₁ j₂]
  · rw [e', e₁, e₂, h4.together_eq hS₁ hS₂ i₁ i₂]

section Glued

variable {ι : Type*} {l : Filter ι} {E₁ F₁ E₂ F₂ : ι → Type*} [∀ i, NormedAddCommGroup (E₁ i)]
  [∀ i, NormedSpace ℝ (E₁ i)] [∀ i, NormedAddCommGroup (F₁ i)] [∀ i, NormedSpace ℝ (F₁ i)]
  [∀ i, NormedAddCommGroup (E₂ i)] [∀ i, NormedSpace ℝ (E₂ i)] [∀ i, NormedAddCommGroup (F₂ i)]
  [∀ i, NormedSpace ℝ (F₂ i)] {P : ∀ i, Pieces (E₁ i) (F₁ i) (E₁' × E₁'') (F₁' × F₁'')}
  {Q : ∀ i, Pieces (E₂ i) (F₂ i) (E₂' × E₂'') (F₂' × F₂'')} [∀ i, CompleteSpace (E₁ i)]
  [∀ i, CompleteSpace (F₁ i)] [∀ i, CompleteSpace (E₂ i)] [∀ i, CompleteSpace (F₂ i)]
  [CompleteSpace E₁'] [CompleteSpace F₁'] [CompleteSpace E₂'] [CompleteSpace F₂']
  [CompleteSpace E₁''] [CompleteSpace F₁''] [CompleteSpace E₂''] [CompleteSpace F₂'']

/-- The sign of a glued operator, relative to the direct sum of two glued operators. -/
private theorem exists_sign_beside (h : IsExhausting l fun i => (P i).beside (Q i))
    (h₁ : S₁.IsInvertible) (h₂ : S₂.IsInvertible) (h₃ : S₃.IsInvertible) (h₄ : S₄.IsInvertible) :
    ∃ ε > 0, ∀ᶠ i in l, ∀ T T₁ T₂, ((P i).beside (Q i)).IsSplit T
      (((corner S₁).prodMap (corner S₂)).prodMap ((corner S₃).prodMap (corner S₄))) ε →
      ((P i).beside (Q i)).IsSplit (T₁.prodMap T₂)
        (((corner S₁).prodMap (corner S₂)).prodMap ((corner S₃).prodMap (corner S₄))) ε →
      T - T₁.prodMap T₂ ∈ approximable (E₁ i × E₂ i) (F₁ i × F₂ i) →
        (((P i).beside (Q i)).glued T (together (E₁ := E₁' × E₂') (F₁ := F₁' × F₂')
          (E₂ := E₁'' × E₂'') (F₂ := F₁'' × F₂'') (together S₁ S₂) (together S₃ S₄))).IsInvertible ∧
        sign (E := E₁ i × E₂ i) (F := F₁ i × F₂ i) (together ((P i).glued T₁ (together S₁ S₃))
          ((Q i).glued T₂ (together S₂ S₄))) (((P i).beside (Q i)).glued T
            (together (E₁ := E₁' × E₂') (F₁ := F₁' × F₂') (E₂ := E₁'' × E₂'') (F₂ := F₁'' × F₂'')
              (together S₁ S₂) (together S₃ S₄))) = (-1) ^ (p₂ * p₃ + q₂ * q₃) := by
  have iX := isInvertible_together (E₁ := E₁' × E₂') (F₁ := F₁' × F₂') (E₂ := E₁'' × E₂'')
    (F₂ := F₁'' × F₂'') (isInvertible_together h₁ h₂) (isInvertible_together h₃ h₄)
  have iY := isInvertible_between h₁ (isInvertible_swapped h₂ h₃) h₄
  have cX := (corner_together (E₁ := E₁' × E₂') (F₁ := F₁' × F₂') (E₂ := E₁'' × E₂'')
    (F₂ := F₁'' × F₂'') (S₁ := together S₁ S₂) (S₂ := together S₃ S₄)).trans
      (congrArg₂ ContinuousLinearMap.prodMap corner_together corner_together)
  have cY := corner_between (S₁ := S₁) (S₂ := S₂) (S₃ := S₃) (S₄ := S₄)
  have hXY := sign_between h₁ h₂ h₃ h₄
  have hY := fun i => padded_together_glued (S₁ := S₁) (S₂ := S₂) (S₃ := S₃) (S₄ := S₄) (P i) (Q i)
  generalize together (E₁ := E₁' × E₂') (F₁ := F₁' × F₂') (E₂ := E₁'' × E₂'')
    (F₂ := F₁'' × F₂'') (together S₁ S₂) (together S₃ S₄) = X at *
  generalize between S₁ (swapped S₂ S₃) S₄ = Y at *
  have hc : corner Y - corner X ∈ approximable _ _ := by
    rw [cX, cY, sub_self]
    exact zero_mem _
  have hc' : corner X - corner Y ∈ approximable _ _ := by
    rw [cX, cY, sub_self]
    exact zero_mem _
  obtain ⟨ε₁, hε₁, f₁⟩ := h.exists_sign_glued_eq iY iX hc'
  obtain ⟨ε₂, hε₂, f₂⟩ := h.exists_isInvertible_glued iX
  rw [cX] at f₁ f₂
  rw [cY] at f₁
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  filter_upwards [f₁, f₂] with i f₁ f₂ T T₁ T₂ hT hT' hTT
  refine ⟨f₂ T (hT.mono (min_le_right _ _)), ?_⟩
  refine (congrArg (relSign · _) (hY i T₁ T₂)).trans ?_
  exact (f₁ _ T (hT'.mono (min_le_left _ _)) (hT.mono (min_le_left _ _)) hTT).trans
    ((sign_comm iY iX hc').trans hXY)

omit [∀ i, CompleteSpace (E₁ i)] [∀ i, CompleteSpace (F₁ i)] [∀ i, CompleteSpace (E₂ i)]
  [∀ i, CompleteSpace (F₂ i)] [CompleteSpace E₁'] [CompleteSpace F₁'] [CompleteSpace E₂']
  [CompleteSpace F₂'] [CompleteSpace E₁''] [CompleteSpace F₁''] [CompleteSpace E₂'']
  [CompleteSpace F₂''] in
/-- The places of both cuts move away. -/
theorem IsExhausting.beside (hP : IsExhausting l P) (hQ : IsExhausting l Q) :
    IsExhausting l fun i => (P i).beside (Q i) where
  exists_isBoundedBy := by
    obtain ⟨c, hc1, -, hc⟩ := hP.exists_one_le 1
    obtain ⟨d, hd1, hcd, hd⟩ := hQ.exists_one_le c
    have hd0 : 0 ≤ d := zero_le_one.trans hd1
    refine ⟨d, ?_⟩
    filter_upwards [hc, hd] with i hc hd
    replace hc := hc.mono hcd
    refine ⟨fun u => ?_, fun w => ?_, fun v => ?_, fun w => ?_⟩
    · have h1 := norm_prod_le_iff.1 ((hc.norm_cut u.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le u) hd0))
      have h2 := norm_prod_le_iff.1 ((hd.norm_cut u.2).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le u) hd0))
      exact max_le (max_le h1.1 h2.1) (max_le h1.2 h2.2)
    · have h1 := norm_prod_le_iff.1 ((hc.norm_cutF w.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le w) hd0))
      have h2 := norm_prod_le_iff.1 ((hd.norm_cutF w.2).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le w) hd0))
      exact max_le (max_le h1.1 h2.1) (max_le h1.2 h2.2)
    · exact max_le ((hc.norm_glue _).trans (mul_le_mul_of_nonneg_left
        (max_le_max (norm_fst_le v.1) (norm_fst_le v.2)) hd0)) ((hd.norm_glue _).trans
          (mul_le_mul_of_nonneg_left (max_le_max (norm_snd_le v.1) (norm_snd_le v.2)) hd0))
    · exact max_le ((hc.norm_glueF _).trans (mul_le_mul_of_nonneg_left
        (max_le_max (norm_fst_le w.1) (norm_fst_le w.2)) hd0)) ((hd.norm_glueF _).trans
          (mul_le_mul_of_nonneg_left (max_le_max (norm_snd_le w.1) (norm_snd_le w.2)) hd0))
  tendsto_glueF w := by
    have h1 := (hP.tendsto_glueF (w.1.1, w.2.1)).prodMk_nhds (hQ.tendsto_glueF (w.1.2, w.2.2))
    exact ((ContinuousLinearEquiv.prodProdProdComm ℝ F₁' F₁'' F₂' F₂'').continuous.tendsto
      _).comp h1
  tendsto_comp φ := by
    let e := (ContinuousLinearEquiv.prodProdProdComm ℝ E₁' E₁'' E₂' E₂'').toContinuousLinearMap
    let e' := (ContinuousLinearEquiv.prodProdProdComm ℝ E₁' E₂' E₁'' E₂'').toContinuousLinearMap
    have h1 := (((ContinuousLinearMap.compL ℝ _ _ ℝ).flip (.fst ℝ _ _ ∘L e')).continuous.tendsto
      _).comp (hP.tendsto_comp (φ ∘L e ∘L .inl ℝ _ _))
    have h2 := (((ContinuousLinearMap.compL ℝ _ _ ℝ).flip (.snd ℝ _ _ ∘L e')).continuous.tendsto
      _).comp (hQ.tendsto_comp (φ ∘L e ∘L .inr ℝ _ _))
    have h3 (v : (E₁' × E₁'') × E₂' × E₂'') : φ (e (v.1, 0)) + φ (e (0, v.2)) = φ (e v) := by
      rw [← map_add, ← map_add]
      exact congrArg (fun v => φ (e v)) (Prod.ext (add_zero v.1) (zero_add v.2))
    have h4 : Tendsto (fun i => φ ∘L ((P i).beside (Q i)).cut ∘L ((P i).beside (Q i)).glue) l _ :=
      (h1.add h2).congr fun i => ContinuousLinearMap.ext fun v =>
        h3 ((P i).cut ((P i).glue (e' v).1), (Q i).cut ((Q i).glue (e' v).2))
    rwa [show _ + _ = φ from ContinuousLinearMap.ext fun v => h3 (e' v)] at h4

/-- In the end all operators in `𝒟 i` which are glued from `S₁` and `S₂` have the sign `s i`, and
there are such operators. -/
structure HasGluedSigns {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] (l : Filter ι)
    (P : ∀ i, Pieces (E i) (F i) (E₁' × E₁'') (F₁' × F₁'')) (𝒟 : ∀ i, Set (E i →L[ℝ] F i))
    (σ : ∀ i, BorderFunction (E i) (F i)) (S₁ : E₁' × (Fin p₁ → ℝ) →L[ℝ] F₁' × (Fin q₁ → ℝ))
    (S₂ : E₁'' × (Fin p₂ → ℝ) →L[ℝ] F₁'' × (Fin q₂ → ℝ)) (s : ι → ℤ) : Prop where
  exists_eq : ∃ ε > 0, ∀ᶠ i in l, ∀ T ∈ 𝒟 i,
    (P i).IsSplit T ((corner S₁).prodMap (corner S₂)) ε → σ i ((P i).glued T (together S₁ S₂)) = s i
  exists_isSplit {ε : ℝ} : 0 < ε →
    ∀ᶠ i in l, ∃ T ∈ 𝒟 i, (P i).IsSplit T ((corner S₁).prodMap (corner S₂)) ε

variable {𝒟₁ : ∀ i, Set (E₁ i →L[ℝ] F₁ i)} {σ₁ : ∀ i, BorderFunction (E₁ i) (F₁ i)}
  {𝒟₂ : ∀ i, Set (E₂ i →L[ℝ] F₂ i)} {σ₂ : ∀ i, BorderFunction (E₂ i) (F₂ i)}
  {𝒟 : ∀ i, Set (E₁ i × E₂ i →L[ℝ] F₁ i × F₂ i)}
  {σ : ∀ i, BorderFunction (E₁ i × E₂ i) (F₁ i × F₂ i)} {s₁ s₂ : ι → ℤ}

/-- **The signs of direct sums which are glued** are products if the second summands have even
index. -/
theorem HasGluedSigns.beside (h₁ : HasGluedSigns l P 𝒟₁ σ₁ S₁ S₃ fun i =>
      (-1) ^ (p₁ * (p₃ + q₃)) * s₁ i)
    (h₂ : HasGluedSigns l Q 𝒟₂ σ₂ S₂ S₄ fun i => (-1) ^ (p₂ * (p₄ + q₄)) * s₂ i)
    (hP : IsExhausting l P) (hQ : IsExhausting l Q) (h : ∀ i, IsOperatorClass (𝒟 i))
    (hσ : ∀ i, IsSum (𝒟₁ i) (σ₁ i) (𝒟₂ i) (σ₂ i) (𝒟 i) (σ i)) (i₁ : S₁.IsInvertible)
    (i₂ : S₂.IsInvertible) (i₃ : S₃.IsInvertible) (i₄ : S₄.IsInvertible) (e₂ : Even (p₂ + q₂))
    (e₄ : Even (p₄ + q₄)) :
    HasGluedSigns l (fun i => (P i).beside (Q i)) 𝒟 σ (together S₁ S₂) (together S₃ S₄)
      fun i => (-1) ^ ((p₁ + p₂) * (p₃ + p₄ + (q₃ + q₄))) * (s₁ i * s₂ i) := by
  obtain ⟨ε₁, hε₁, f₁⟩ := exists_sign_beside (hP.beside hQ) i₁ i₂ i₃ i₄
  obtain ⟨ε₂, hε₂, f₂⟩ := h₁.exists_eq
  obtain ⟨ε₃, hε₃, f₃⟩ := h₂.exists_eq
  obtain ⟨ε₄, hε₄, f₄⟩ := hP.exists_isInvertible_glued (isInvertible_together i₁ i₃)
  obtain ⟨ε₅, hε₅, f₅⟩ := hQ.exists_isInvertible_glued (isInvertible_together i₂ i₄)
  obtain ⟨a, ha⟩ := e₂
  obtain ⟨b, hb⟩ := e₄
  have h0 : (-1 : ℤ) ^ (p₁ * (p₃ + q₃)) * (-1) ^ (p₂ * (p₄ + q₄)) * (-1) ^ (p₂ * p₃ + q₂ * q₃) =
      (-1) ^ ((p₁ + p₂) * (p₃ + p₄ + (q₃ + q₄))) := by
    rw [← pow_add, ← pow_add]
    have h3 : p₁ * (p₃ + q₃) + p₂ * (p₄ + q₄) + (p₂ * p₃ + q₂ * q₃) + 2 * (p₂ * q₃ + b * p₁) =
        (p₁ + p₂) * (p₃ + p₄ + (q₃ + q₄)) + 2 * (a * q₃) := by
      linear_combination q₃ * ha - p₁ * hb
    simpa [pow_add, pow_mul] using congrArg ((-1 : ℤ) ^ ·) h3
  rw [corner_together] at f₄ f₅
  refine ⟨⟨ε₁, hε₁, ?_⟩, fun {ε} hε => ?_⟩
  · rw [corner_together, corner_together]
    filter_upwards [f₁, f₂, f₃, f₄, f₅, h₁.exists_isSplit (lt_min hε₁ (lt_min hε₂ hε₄)),
      h₂.exists_isSplit (lt_min hε₁ (lt_min hε₃ hε₅))] with i f₁ f₂ f₃ f₄ f₅ ⟨T₁, hT₁, k₁⟩
        ⟨T₂, hT₂, k₂⟩ T hT hTs
    obtain ⟨j₁, j₂⟩ := f₁ T T₁ T₂ hTs
      ((k₁.mono (min_le_left _ _)).beside (k₂.mono (min_le_left _ _)) hε₁.le)
        ((h i).sub_mem ((hσ i).prodMap_mem hT₁ hT₂) hT)
    have g₁ := f₄ T₁ (k₁.mono ((min_le_right _ _).trans (min_le_right _ _)))
    have g₂ := f₅ T₂ (k₂.mono ((min_le_right _ _).trans (min_le_right _ _)))
    have c₁ : corner ((P i).glued T₁ (together S₁ S₃)) ∈ 𝒟₁ i := by rwa [Pieces.corner_glued]
    have c₂ : corner ((Q i).glued T₂ (together S₂ S₄)) ∈ 𝒟₂ i := by rwa [Pieces.corner_glued]
    refine ((hσ i).orients.eq_mul_sign ((hσ i).corner_mem c₁ c₂) (by rwa [Pieces.corner_glued])
      (isInvertible_together g₁ g₂) j₁).trans ?_
    rw [j₂, (hσ i).together_eq c₁ c₂ g₁ g₂,
      f₂ T₁ hT₁ (k₁.mono ((min_le_right _ _).trans (min_le_left _ _))),
      f₃ T₂ hT₂ (k₂.mono ((min_le_right _ _).trans (min_le_left _ _))), ← h0]
    ring
  · rw [corner_together, corner_together]
    filter_upwards [h₁.exists_isSplit hε, h₂.exists_isSplit hε] with i ⟨T₁, hT₁, k₁⟩ ⟨T₂, hT₂, k₂⟩
    exact ⟨_, (hσ i).prodMap_mem hT₁ hT₂, k₁.beside k₂ hε.le⟩

end Glued

variable {ι : Type*} {l : Filter ι} {P : ι → Pieces E₁ F₁ (E₁' × E₁'') (F₁' × F₁'')}
  {Q : ι → Pieces E₂ F₂ (E₂' × E₂'') (F₂' × F₂'')}
  {𝒟₁ : Set (E₁ →L[ℝ] F₁)}
  {𝒟₁' : Set (E₁' →L[ℝ] F₁')} {𝒟₁'' : Set (E₁'' →L[ℝ] F₁'')} {𝒟₂ : Set (E₂ →L[ℝ] F₂)}
  {𝒟₂' : Set (E₂' →L[ℝ] F₂')} {𝒟₂'' : Set (E₂'' →L[ℝ] F₂'')} {𝒟 : Set (E₁ × E₂ →L[ℝ] F₁ × F₂)}
  {𝒟' : Set (E₁' × E₂' →L[ℝ] F₁' × F₂')} {𝒟'' : Set (E₁'' × E₂'' →L[ℝ] F₁'' × F₂'')}
  {σ₁ : BorderFunction E₁ F₁} {σ₁' : BorderFunction E₁' F₁'} {σ₁'' : BorderFunction E₁'' F₁''}
  {σ₂ : BorderFunction E₂ F₂} {σ₂' : BorderFunction E₂' F₂'} {σ₂'' : BorderFunction E₂'' F₂''}
  {σ : BorderFunction (E₁ × E₂) (F₁ × F₂)} {σ' : BorderFunction (E₁' × E₂') (F₁' × F₂')}
  {σ'' : BorderFunction (E₁'' × E₂'') (F₁'' × F₂'')} {χ₁ χ₂ : ℤ}

omit [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂] in
/-- Signs which multiply are the signs of glued operators. -/
private theorem IsGlueing.hasGluedSigns (h : IsGlueing l P 𝒟₁ 𝒟₁' 𝒟₁'')
    (hσ : Multiplies l P χ₁ 𝒟₁ σ₁ 𝒟₁' σ₁' 𝒟₁'' σ₁'') (hS₁ : corner S₁ ∈ 𝒟₁')
    (hS₃ : corner S₃ ∈ 𝒟₁'') (i₁ : S₁.IsInvertible) (i₃ : S₃.IsInvertible) :
    HasGluedSigns l P (fun _ => 𝒟₁) (fun _ => σ₁) S₁ S₃
      fun _ => (-1) ^ (p₁ * (p₃ + q₃)) * (χ₁ * (σ₁' S₁ * σ₁'' S₃)) :=
  ⟨hσ S₁ S₃ hS₁ hS₃ i₁ i₃, h.exists_isSplit hS₁ hS₃⟩

variable [CompleteSpace E₁'] [CompleteSpace F₁'] [CompleteSpace E₂'] [CompleteSpace F₂']
  [CompleteSpace E₁''] [CompleteSpace F₁''] [CompleteSpace E₂''] [CompleteSpace F₂'']

/-- **The signs of direct sums multiply** if those of the summands do and the second summands have
even index. -/
theorem IsGlueing.multiplies_beside (h : IsGlueing l (fun i => (P i).beside (Q i)) 𝒟 𝒟' 𝒟'')
    (h₁ : IsGlueing l P 𝒟₁ 𝒟₁' 𝒟₁'') (h₂ : IsGlueing l Q 𝒟₂ 𝒟₂' 𝒟₂'')
    (hσ : IsSum 𝒟₁ σ₁ 𝒟₂ σ₂ 𝒟 σ) (hσ' : IsSum 𝒟₁' σ₁' 𝒟₂' σ₂' 𝒟' σ')
    (hσ'' : IsSum 𝒟₁'' σ₁'' 𝒟₂'' σ₂'' 𝒟'' σ'') (m₁ : Multiplies l P χ₁ 𝒟₁ σ₁ 𝒟₁' σ₁' 𝒟₁'' σ₁'')
    (m₂ : Multiplies l Q χ₂ 𝒟₂ σ₂ 𝒟₂' σ₂' 𝒟₂'' σ₂'') (e' : HasParity 𝒟₂' 0)
    (e'' : HasParity 𝒟₂'' 0) :
    Multiplies l (fun i => (P i).beside (Q i)) (χ₁ * χ₂) 𝒟 σ 𝒟' σ' 𝒟'' σ'' := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := h₁.first.exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := h₂.first.exists_isInvertible
  obtain ⟨p₃, q₃, S₃, hS₃, i₃⟩ := h₁.second.exists_isInvertible
  obtain ⟨p₄, q₄, S₄, hS₄, i₄⟩ := h₂.second.exists_isInvertible
  refine h.multiplies_of_pair hσ.orients hσ'.orients hσ''.orients (hσ'.corner_mem hS₁ hS₂)
    (hσ''.corner_mem hS₃ hS₄) (isInvertible_together i₁ i₂) (isInvertible_together i₃ i₄) ?_
  rw [hσ'.together_eq hS₁ hS₂ i₁ i₂, hσ''.together_eq hS₃ hS₄ i₃ i₄, mul_mul_mul_comm (σ₁' S₁),
    mul_mul_mul_comm χ₁]
  exact ((h₁.hasGluedSigns m₁ hS₁ hS₃ i₁ i₃).beside (h₂.hasGluedSigns m₂ hS₂ hS₄ i₂ i₄)
    h₁.isExhausting h₂.isExhausting (fun _ => h.whole) (fun _ => hσ) i₁ i₂ i₃ i₄
      (ZMod.natCast_eq_zero_iff_even.1 (e' hS₂ i₂))
        (ZMod.natCast_eq_zero_iff_even.1 (e'' hS₄ i₄))).exists_eq

end Sum

end FurtherProofs.InstantonKnot
