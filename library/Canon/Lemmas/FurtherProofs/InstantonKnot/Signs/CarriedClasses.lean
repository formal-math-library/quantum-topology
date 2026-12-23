/-
Isomorphisms carry classes of operators and their signs along.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ClassSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn

/-!
# Classes of operators and isomorphisms

Isomorphisms of the unknowns and of the values carry a class of operators to another one, with its
signs.  If they respect cutting and glueing, then signs which multiply are carried to such signs.

## Main definitions

* `FurtherProofs.InstantonKnot.Pieces.IsCarried P Q a b a' b'`: the isomorphisms respect cutting
  and glueing.
* `FurtherProofs.InstantonKnot.carriedClass a b 𝒟`: the class `𝒟`, carried over.
* `FurtherProofs.InstantonKnot.BorderFunction.carried σ a b`: the signs `σ`, carried over.

## Main result

* `FurtherProofs.InstantonKnot.Multiplies.carried`: **signs which multiply** are carried to such
  signs.
-/

open Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F E' F' G H G' H' U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G'] [NormedSpace ℝ G']
  [NormedAddCommGroup H'] [NormedSpace ℝ H'] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H} {a' : E' ≃L[ℝ] G'}
  {b' : F' ≃L[ℝ] H'}

namespace Pieces

/-- The isomorphisms `a` and `b` of the elements and `a'` and `b'` of their pieces respect cutting
and glueing. -/
structure IsCarried (P : Pieces E F E' F') (Q : Pieces G H G' H') (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H)
    (a' : E' ≃L[ℝ] G') (b' : F' ≃L[ℝ] H') : Prop where
  cut (u : E) : Q.cut (a u) = a' (P.cut u)
  cutF (w : F) : Q.cutF (b w) = b' (P.cutF w)
  glue (v : E') : Q.glue (a' v) = a (P.glue v)
  glueF (v : F') : Q.glueF (b' v) = b (P.glueF v)

variable {P : Pieces E F E' F'} {Q : Pieces G H G' H'} {T : E →L[ℝ] F} {S : E' →L[ℝ] F'} {c ε : ℝ}

theorem IsCarried.symm (h : P.IsCarried Q a b a' b') : Q.IsCarried P a.symm b.symm a'.symm b'.symm
    where
  cut u := by rw [a'.eq_symm_apply, ← h.cut, a.apply_symm_apply]
  cutF w := by rw [b'.eq_symm_apply, ← h.cutF, b.apply_symm_apply]
  glue v := by rw [a.eq_symm_apply, ← h.glue, a'.apply_symm_apply]
  glueF v := by rw [b.eq_symm_apply, ← h.glueF, b'.apply_symm_apply]

theorem IsCarried.glued_eq (h : P.IsCarried Q a b a' b') (T : E →L[ℝ] F)
    (S : E' × U →L[ℝ] F' × W) :
    Q.glued (b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap) (carried a' b' S) =
      carried a b (P.glued T S) := by
  refine ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_
  · change b (T (a.symm x.1)) + Q.glueF (b' (S (a'.symm 0, x.2)).1) =
      b (T (a.symm x.1) + P.glueF (S (0, x.2)).1)
    rw [map_zero, h.glueF, map_add]
  · change (S (a'.symm (Q.cut x.1), x.2)).2 = (S (P.cut (a.symm x.1), x.2)).2
    rw [h.symm.cut]

/-- Operators which split are carried to such operators. -/
theorem IsSplit.carried (hT : P.IsSplit T S ε) (h : P.IsCarried Q a b a' b') (hε : 0 ≤ ε)
    (h1 : ‖b'.toContinuousLinearMap‖ * ‖a.symm.toContinuousLinearMap‖ ≤ c)
    (h2 : ‖b.toContinuousLinearMap‖ * ‖a'.symm.toContinuousLinearMap‖ ≤ c) :
    Q.IsSplit (b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap)
      (b'.toContinuousLinearMap ∘L S ∘L a'.symm.toContinuousLinearMap) (c * ε) where
  comm_cut u := by
    have h3 : b' (S (a'.symm (Q.cut u))) - Q.cutF (b (T (a.symm u))) =
        b' (S (P.cut (a.symm u)) - P.cutF (T (a.symm u))) := by
      rw [map_sub, h.cutF, h.symm.cut]
    refine (congrArg norm h3).trans_le ((b'.toContinuousLinearMap.le_opNorm _).trans ?_)
    refine (mul_le_mul_of_nonneg_left ((hT.comm_cut _).trans (mul_le_mul_of_nonneg_left
      (a.symm.toContinuousLinearMap.le_opNorm u) hε)) (norm_nonneg _)).trans ?_
    refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hε)
      (norm_nonneg u))
    ring
  comm_glue v := by
    have h3 : b (T (a.symm (Q.glue v))) - Q.glueF (b' (S (a'.symm v))) =
        b (T (P.glue (a'.symm v)) - P.glueF (S (a'.symm v))) := by
      rw [map_sub, h.glueF, h.symm.glue]
    refine (congrArg norm h3).trans_le ((b.toContinuousLinearMap.le_opNorm _).trans ?_)
    refine (mul_le_mul_of_nonneg_left ((hT.comm_glue _).trans (mul_le_mul_of_nonneg_left
      (a'.symm.toContinuousLinearMap.le_opNorm v) hε)) (norm_nonneg _)).trans ?_
    refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hε)
      (norm_nonneg v))
    ring

end Pieces

/-- The class `𝒟` of operators, carried over by isomorphisms. -/
def carriedClass (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H) (𝒟 : Set (E →L[ℝ] F)) : Set (G →L[ℝ] H) :=
  {T | b.symm.toContinuousLinearMap ∘L T ∘L a.toContinuousLinearMap ∈ 𝒟}

/-- The signs `σ`, carried over by isomorphisms. -/
def BorderFunction.carried (σ : BorderFunction E F) (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H) :
    BorderFunction G H := ⟨fun S => σ (InstantonKnot.carried a.symm b.symm S)⟩

variable {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F}

theorem corner_carried_symm_mem {S : G × U →L[ℝ] H × W} (hS : corner S ∈ carriedClass a b 𝒟) :
    corner (carried a.symm b.symm S) ∈ 𝒟 := by
  rw [corner_carried]
  exact hS

theorem Orients.carried [CompleteSpace G] [CompleteSpace H] (h : Orients 𝒟 σ)
    (h𝒟 : IsOperatorClass 𝒟) : Orients (carriedClass a b 𝒟) (σ.carried a b) where
  mul_eq_sign {p q p' q' S S'} hS hS' i i' := by
    have h1 := comp_mem_approximable b.toContinuousLinearMap (mem_approximable_comp
      (h𝒟.sub_mem hS hS') a.symm.toContinuousLinearMap)
    have h2 : b.toContinuousLinearMap ∘L (b.symm.toContinuousLinearMap ∘L corner S' ∘L
        a.toContinuousLinearMap - b.symm.toContinuousLinearMap ∘L corner S ∘L
          a.toContinuousLinearMap) ∘L a.symm.toContinuousLinearMap = corner S' - corner S := by
      ext x
      simp
    rw [h2] at h1
    exact (h.mul_eq_sign (corner_carried_symm_mem hS) (corner_carried_symm_mem hS')
      (isInvertible_carried i) (isInvertible_carried i')).trans
        (sign_comp_prodMap i i' h1 ⟨a, rfl⟩ ⟨b.symm, rfl⟩)

/-- Operators side by side are carried to such operators. -/
theorem carried_together {E₁ F₁ E₂ F₂ G₁ H₁ G₂ H₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup G₁]
    [NormedSpace ℝ G₁] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup G₂]
    [NormedSpace ℝ G₂] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] (a₁ : E₁ ≃L[ℝ] G₁)
    (b₁ : F₁ ≃L[ℝ] H₁) (a₂ : E₂ ≃L[ℝ] G₂) (b₂ : F₂ ≃L[ℝ] H₂) {p₁ q₁ p₂ q₂ : ℕ}
    (S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ))
    (S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)) :
    together (carried a₁ b₁ S₁) (carried a₂ b₂ S₂) =
      carried (a₁.prodCongr a₂) (b₁.prodCongr b₂) (together S₁ S₂) := by
  refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
  obtain ⟨⟨c, d⟩, rfl⟩ := (append p₁ p₂).surjective y
  rw [together_apply]
  exact (congrArg (Prod.map (b₁.prodCongr b₂) id)
    (together_apply (S₁ := S₁) (S₂ := S₂) (a₁.symm x.1, a₂.symm x.2) c d)).symm

variable {E₁ F₁ E₂ F₂ G₁ H₁ G₂ H₂ ι : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
  [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] {a₁ : E₁ ≃L[ℝ] G₁} {b₁ : F₁ ≃L[ℝ] H₁}
  {a₂ : E₂ ≃L[ℝ] G₂} {b₂ : F₂ ≃L[ℝ] H₂} {l : Filter ι} {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)}
  {Q : ι → Pieces G H (G₁ × G₂) (H₁ × H₂)} {χ : ℤ} {𝒟₁ : Set (E₁ →L[ℝ] F₁)}
  {σ₁ : BorderFunction E₁ F₁} {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ₂ : BorderFunction E₂ F₂}

/-- **Signs which multiply** are carried to such signs. -/
theorem Multiplies.carried (h : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂)
    (hP : ∀ᶠ i in l, (P i).IsCarried (Q i) a b (a₁.prodCongr a₂) (b₁.prodCongr b₂)) :
    Multiplies l Q χ (carriedClass a b 𝒟) (σ.carried a b) (carriedClass a₁ b₁ 𝒟₁)
      (σ₁.carried a₁ b₁) (carriedClass a₂ b₂ 𝒟₂) (σ₂.carried a₂ b₂) := by
  intro p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨ε, hε, h1⟩ := h _ _ (corner_carried_symm_mem hS₁) (corner_carried_symm_mem hS₂)
    (isInvertible_carried i₁) (isInvertible_carried i₂)
  obtain ⟨c, hc⟩ : ∃ c, c = max 1 (max (‖(b₁.prodCongr b₂).symm.toContinuousLinearMap‖ *
    ‖a.symm.symm.toContinuousLinearMap‖) (‖b.symm.toContinuousLinearMap‖ *
      ‖(a₁.prodCongr a₂).symm.symm.toContinuousLinearMap‖)) := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := hc ▸ le_max_left _ _
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  refine ⟨ε / c, div_pos hε hc0, ?_⟩
  filter_upwards [h1, hP] with i h1 hP T hT hTs
  have h2 := hTs.carried hP.symm (div_pos hε hc0).le
    (hc ▸ (le_max_left _ _).trans (le_max_right _ _))
    (hc ▸ (le_max_right _ _).trans (le_max_right _ _))
  rw [mul_div_cancel₀ _ hc0.ne'] at h2
  have h3 := h1 _ hT (by
    rw [corner_carried, corner_carried]
    exact h2)
  refine Eq.trans (congrArg (fun S => σ S) ?_) h3
  rw [carried_together]
  exact (hP.symm.glued_eq T (together S₁ S₂)).symm

end FurtherProofs.InstantonKnot
