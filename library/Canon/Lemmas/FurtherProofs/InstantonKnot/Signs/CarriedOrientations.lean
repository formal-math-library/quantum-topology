/-
Glued orientations which are carried over by isomorphisms of sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SameSigns

/-!
# Glued orientations and isomorphisms

Isomorphisms of the unknowns and of the values carry the operators of one family, with their signs,
to operators of another one.  If they respect the places where manifolds are cut, the orientations
of the first family are compatible with glueing if those of the second one are.  The isomorphisms
over the whole may change with the length of the neck: they are bounded, since they are put together
from those over the halves.

## Main definition

* `FurtherProofs.InstantonKnot.Orientation.IsCarried`: operators and their signs are carried over.

## Main result

* `FurtherProofs.InstantonKnot.Orientation.IsGlued.of_isCarried`: **glued orientations**.
-/

open Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

section Bounds

variable {E F E' F' G H G' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G'] [NormedSpace ℝ G']
  [NormedAddCommGroup H'] [NormedSpace ℝ H'] {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H} {a' : E' ≃L[ℝ] G'}
  {b' : F' ≃L[ℝ] H'} {P : Pieces E F E' F'} {Q : Pieces G H G' H'} {c d : ℝ}

/-- Isomorphisms which respect the cuts are bounded by those of the pieces. -/
theorem Pieces.IsCarried.norm_le (h : P.IsCarried Q a b a' b') (hP : P.IsBoundedBy c)
    (hQ : Q.IsBoundedBy d) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ‖b.toContinuousLinearMap‖ ≤ d * (‖b'.toContinuousLinearMap‖ * c) ∧
      ‖a.symm.toContinuousLinearMap‖ ≤ c * (‖a'.symm.toContinuousLinearMap‖ * d) := by
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_⟩
  · have h1 : b w = Q.glueF (b' (P.cutF w)) := by rw [h.glueF, P.glueF_cutF]
    refine (congrArg norm h1).trans_le ((hQ.norm_glueF _).trans ?_)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((b'.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hP.norm_cutF w) (norm_nonneg _))) hd
  · have h1 : a.symm w = P.glue (a'.symm (Q.cut w)) := by rw [h.symm.glue, Q.glue_cut]
    refine (congrArg norm h1).trans_le ((hP.norm_glue _).trans ?_)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((a'.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hQ.norm_cut w) (norm_nonneg _))) hc

end Bounds

namespace Orientation

section

variable {E F Z E' F' Z' E'' F'' Z'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace Z']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  [TopologicalSpace Z''] {D : Z → E →L[ℝ] F} {D' : Z' → E' →L[ℝ] F'} {D'' : Z'' → E'' →L[ℝ] F''}
  {o : Orientation D} {o' : Orientation D'} {o'' : Orientation D''} {a : E ≃L[ℝ] E'}
  {b : F ≃L[ℝ] F'} {a' : E' ≃L[ℝ] E''} {b' : F' ≃L[ℝ] F''}

/-- The isomorphisms `a` and `b` carry each operator of the first family to one of the second
family, and its signs. -/
def IsCarried (o : Orientation D) (o' : Orientation D') (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') : Prop :=
  ∀ z, ∃ z', (∀ x, D' z' (a x) = b (D z x)) ∧
    ∀ ⦃p q : ℕ⦄ ⦃S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)⦄, corner S = D z → S.IsInvertible →
      o.sign z S = o'.sign z' (carried a b S)

theorem isCarried_refl (o : Orientation D) : o.IsCarried o (.refl ℝ E) (.refl ℝ F) := fun z =>
  ⟨z, fun _ => rfl, fun _ _ _ _ _ => congrArg (o.sign z) (by ext x <;> simp [carried])⟩

theorem IsCarried.trans (h : o.IsCarried o' a b) (h' : o'.IsCarried o'' a' b') :
    o.IsCarried o'' (a.trans a') (b.trans b') := fun z => by
  obtain ⟨z', h1, h2⟩ := h z
  obtain ⟨z'', h3, h4⟩ := h' z'
  refine ⟨z'', fun x => (h3 _).trans (congrArg b' (h1 x)), fun p q S hS hi => ?_⟩
  exact (h2 hS hi).trans (h4 (corner_carried_eq h1 hS) (isInvertible_carried hi))

/-- The signs of operators which are the same in another family. -/
theorem IsCarried.of_sameAt {Z₁ : Type*} [TopologicalSpace Z₁] {D₁ : Z₁ → E →L[ℝ] F}
    {o₁ : Orientation D₁} (h : o.IsCarried o' a b) (h₁ : ∀ z₁, ∃ z, o₁.SameAt z₁ o z) :
    o₁.IsCarried o' a b := fun z₁ => by
  obtain ⟨z, h1, h2⟩ := h₁ z₁
  obtain ⟨z', h3, h4⟩ := h z
  exact ⟨z', fun x => h1 ▸ h3 x, fun p q S hS hi => (h2 hS hi).trans (h4 (hS.trans h1) hi)⟩

end

variable {ι : Type*} {l : Filter ι} {E F Z E' F' Z' : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, TopologicalSpace (Z i)] [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, NormedSpace ℝ (F' i)] [∀ i, TopologicalSpace (Z' i)]
  {D : ∀ i, Z i → E i →L[ℝ] F i} {D' : ∀ i, Z' i → E' i →L[ℝ] F' i}
  {E₁ F₁ Z₁ E₂ F₂ Z₂ E₁' F₁' Z₁' E₂' F₂' Z₂' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [TopologicalSpace Z₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [TopologicalSpace Z₂]
  [NormedAddCommGroup E₁'] [NormedSpace ℝ E₁'] [NormedAddCommGroup F₁'] [NormedSpace ℝ F₁']
  [TopologicalSpace Z₁'] [NormedAddCommGroup E₂'] [NormedSpace ℝ E₂'] [NormedAddCommGroup F₂']
  [NormedSpace ℝ F₂'] [TopologicalSpace Z₂'] {D₁ : Z₁ → E₁ →L[ℝ] F₁} {D₂ : Z₂ → E₂ →L[ℝ] F₂}
  {D₁' : Z₁' → E₁' →L[ℝ] F₁'} {D₂' : Z₂' → E₂' →L[ℝ] F₂'} {o : ∀ i, Orientation (D i)}
  {o' : ∀ i, Orientation (D' i)} {o₁ : Orientation D₁} {o₂ : Orientation D₂}
  {o₁' : Orientation D₁'} {o₂' : Orientation D₂'}
  {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)}
  {P' : ∀ i, Pieces (E' i) (F' i) (E₁' × E₂') (F₁' × F₂')} {χ : ι → ℤ} {a₁ : E₁ ≃L[ℝ] E₁'}
  {b₁ : F₁ ≃L[ℝ] F₁'} {a₂ : E₂ ≃L[ℝ] E₂'} {b₂ : F₂ ≃L[ℝ] F₂'}

/-- **Glued orientations** are so if they are carried to glued orientations, and the places where
the manifolds are cut, too. -/
theorem IsGlued.of_isCarried [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]
    (h : IsGlued l P' (fun i _ _ => χ i) o' o₁' o₂') (hP : IsExhausting l P)
    (hP' : IsExhausting l P') (h₁ : o₁.IsCarried o₁' a₁ b₁) (h₂ : o₂.IsCarried o₂' a₂ b₂)
    (h₀ : ∀ᶠ i in l, ∃ (a : E i ≃L[ℝ] E' i) (b : F i ≃L[ℝ] F' i),
      (P i).IsCarried (P' i) a b (a₁.prodCongr a₂) (b₁.prodCongr b₂) ∧ (o i).IsCarried (o' i) a b) :
    IsGlued l P (fun i _ _ => χ i) o o₁ o₂ := by
  intro z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨z₁', h3, h4⟩ := h₁ z₁
  obtain ⟨z₂', h5, h6⟩ := h₂ z₂
  obtain ⟨ε, hε, h7⟩ := h z₁' z₂' p₁ q₁ p₂ q₂ (carried a₁ b₁ S₁) (carried a₂ b₂ S₂)
    (corner_carried_eq h3 hS₁) (corner_carried_eq h5 hS₂) (isInvertible_carried i₁)
    (isInvertible_carried i₂)
  obtain ⟨ε', hε', h8⟩ := hP.exists_isInvertible_glued (isInvertible_together i₁ i₂)
  rw [corner_together, hS₁, hS₂] at h8
  obtain ⟨c, hc, -, h9⟩ := hP.exists_one_le 1
  obtain ⟨d, hd, -, h10⟩ := hP'.exists_one_le 1
  have hc0 := zero_le_one.trans hc
  have hd0 := zero_le_one.trans hd
  set m := ‖(b₁.prodCongr b₂).toContinuousLinearMap‖
  set n := ‖(a₁.prodCongr a₂).symm.toContinuousLinearMap‖
  have hC : 0 < c * d * (m * n) + 1 := by positivity
  refine ⟨min (ε / (c * d * (m * n) + 1)) ε', lt_min (div_pos hε hC) hε', ?_⟩
  filter_upwards [h7, h8, h9, h10, h₀] with i h7 h8 h9 h10 ⟨a, b, h11, h12⟩ z hz
  obtain ⟨z', h13, h14⟩ := h12 z
  obtain ⟨h15, h16⟩ := h11.norm_le h9 h10 hc0 hd0
  have h17 := (hz.mono (min_le_left _ _)).carried h11 (div_pos hε hC).le
    (c := c * d * (m * n) + 1)
    ((mul_le_mul_of_nonneg_left h16 (norm_nonneg _)).trans (by
      show m * (c * (n * d)) ≤ _
      linarith [show m * (c * (n * d)) = c * d * (m * n) by ring]))
    ((mul_le_mul_of_nonneg_right h15 (norm_nonneg _)).trans (by
      show d * (m * c) * n ≤ _
      linarith [show d * (m * c) * n = c * d * (m * n) by ring]))
  have h18 : b.toContinuousLinearMap ∘L D i z ∘L a.symm.toContinuousLinearMap = D' i z' :=
    ContinuousLinearMap.ext fun x => (h13 _).symm.trans (congrArg (D' i z') (a.apply_symm_apply x))
  have h19 : (b₁.prodCongr b₂).toContinuousLinearMap ∘L ((D₁ z₁).prodMap (D₂ z₂)) ∘L
      (a₁.prodCongr a₂).symm.toContinuousLinearMap = (D₁' z₁').prodMap (D₂' z₂') :=
    ContinuousLinearMap.ext fun x => Prod.ext ((h3 _).symm.trans
      (congrArg (D₁' z₁') (a₁.apply_symm_apply x.1))) ((h5 _).symm.trans
        (congrArg (D₂' z₂') (a₂.apply_symm_apply x.2)))
  rw [mul_div_cancel₀ _ hC.ne', h18, h19] at h17
  rw [h14 Pieces.corner_glued (h8 _ (hz.mono (min_le_right _ _))), ← h11.glued_eq, h18,
    ← carried_together, h7 z' h17, h4 hS₁ i₁, h6 hS₂ i₂]

end Orientation

end FurtherProofs.InstantonKnot
