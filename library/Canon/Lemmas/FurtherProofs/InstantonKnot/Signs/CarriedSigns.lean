/-
Orientations which are carried back along isomorphisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Coherent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TwoCuts

/-!
# Orientations which are carried back

Isomorphisms of the unknowns and of the values carry one family of operators to another one.  Then
orientations of the second family are carried back to the first one.  If the isomorphisms respect
the places where manifolds are cut, orientations which come from glueing do so afterwards.

## Main definitions

* `FurtherProofs.InstantonKnot.Orientation.pullback`: the orientation which is carried back.
* `FurtherProofs.InstantonKnot.Orientation.IsPullback`: the same as a property.

## Main result

* `FurtherProofs.InstantonKnot.Orientation.IsGlued.of_isPullback`: **orientations which come from
  glueing**.
-/

open Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {a : E ≃L[ℝ] E'} {b : F ≃L[ℝ] F'}

/-! ### Orientations -/

namespace Orientation

variable {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z'] {D : Z → E →L[ℝ] F}
  {D' : Z' → E' →L[ℝ] F'}

/-- The orientation `o` is `o'`, carried back by isomorphisms of the unknowns and of the values. -/
structure IsPullback (o : Orientation D) (o' : Orientation D') (e : Z → Z') (a : E ≃L[ℝ] E')
    (b : F ≃L[ℝ] F') : Prop where
  apply_eq (z : Z) (x : E) : D' (e z) (a x) = b (D z x)
  sign_eq {z : Z} {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} : corner S = D z →
    S.IsInvertible → o.sign z S = o'.sign (e z) (carried a b S)

theorem isPullback_refl (o : Orientation D) : o.IsPullback o id (.refl ℝ E) (.refl ℝ F) where
  apply_eq _ _ := rfl
  sign_eq {z _ _ S} _ _ := congrArg (o.sign z) (by ext x <;> simp [carried])

variable [CompleteSpace E] [CompleteSpace F]

/-- **The orientation which is carried back** by isomorphisms of the unknowns and of the values. -/
def pullback (o : Orientation D') {e : Z → Z'} (he : Continuous e)
    (h : ∀ z x, D' (e z) (a x) = b (D z x)) : Orientation D where
  sign z _ _ S := o.sign (e z) (carried a b S)
  sign_eq_one_or hS hSi := o.sign_eq_one_or (corner_carried_eq (h _) hS) (isInvertible_carried hSi)
  sign_eq_mul_relSign {z _ _ _ _ S S'} hS hS' hSi hSi' := by
    have h1 : corner S' - corner S ∈ PropertyP.approximable E F := by
      rw [hS, hS', sub_self]
      exact zero_mem _
    rw [o.sign_eq_mul_relSign (corner_carried_eq (h z) hS) (corner_carried_eq (h z) hS')
      (isInvertible_carried hSi) (isInvertible_carried hSi')]
    congr 2
    exact sign_comp_prodMap hSi hSi' h1 ⟨a.symm, rfl⟩ ⟨b, rfl⟩
  eventually_sign_eq {z p q S} hS hSi := by
    have h1 : Continuous fun y : Z × (E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) =>
        (e y.1, carried a b y.2) :=
      (he.comp continuous_fst).prodMk
        (continuous_const.clm_comp (continuous_snd.clm_comp continuous_const))
    exact (h1.continuousAt.eventually (o.eventually_sign_eq (corner_carried_eq (h z) hS)
      (isInvertible_carried hSi))).mono fun y hy hy' => hy (corner_carried_eq (h y.1) hy')

theorem isPullback_pullback (o : Orientation D') {e : Z → Z'} (he : Continuous e)
    (h : ∀ z x, D' (e z) (a x) = b (D z x)) : (o.pullback he h).IsPullback o e a b :=
  ⟨h, fun _ _ => rfl⟩

end Orientation

/-! ### Cutting and glueing -/

variable {E₁ F₁ E₂ F₂ E₁' F₁' E₂' F₂' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup E₁'] [NormedSpace ℝ E₁']
  [NormedAddCommGroup F₁'] [NormedSpace ℝ F₁'] [NormedAddCommGroup E₂'] [NormedSpace ℝ E₂']
  [NormedAddCommGroup F₂'] [NormedSpace ℝ F₂'] {a₁ : E₁ ≃L[ℝ] E₁'} {b₁ : F₁ ≃L[ℝ] F₁'}
  {a₂ : E₂ ≃L[ℝ] E₂'} {b₂ : F₂ ≃L[ℝ] F₂'}

/-- The pieces in the other order. -/
theorem Pieces.IsCarried.swap {P : Pieces E F (E₁ × E₂) (F₁ × F₂)}
    {P' : Pieces E' F' (E₁' × E₂') (F₁' × F₂')}
    (h : P.IsCarried P' a b (a₁.prodCongr a₂) (b₁.prodCongr b₂)) :
    P.swap.IsCarried P'.swap a b (a₂.prodCongr a₁) (b₂.prodCongr b₁) where
  cut u := congrArg Prod.swap (h.cut u)
  cutF w := congrArg Prod.swap (h.cutF w)
  glue v := h.glue v.swap
  glueF w := h.glueF w.swap

/-- **Orientations which come from glueing** do so after they are carried back. -/
theorem Orientation.IsGlued.of_isPullback {ι Z Z' Z₁ Z₁' Z₂ Z₂' : Type*} [TopologicalSpace Z]
    [TopologicalSpace Z'] [TopologicalSpace Z₁] [TopologicalSpace Z₁'] [TopologicalSpace Z₂]
    [TopologicalSpace Z₂'] {D : Z → E →L[ℝ] F} {D' : Z' → E' →L[ℝ] F'} {D₁ : Z₁ → E₁ →L[ℝ] F₁}
    {D₁' : Z₁' → E₁' →L[ℝ] F₁'} {D₂ : Z₂ → E₂ →L[ℝ] F₂} {D₂' : Z₂' → E₂' →L[ℝ] F₂'}
    {o : Orientation D} {o' : Orientation D'} {o₁ : Orientation D₁} {o₁' : Orientation D₁'}
    {o₂ : Orientation D₂} {o₂' : Orientation D₂'} {l : Filter ι}
    {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {P' : ι → Pieces E' F' (E₁' × E₂') (F₁' × F₂')}
    {χ : ι → ℤ} (h : IsGlued l P' (fun i _ _ => χ i) (fun _ => o') o₁' o₂')
    (hP : ∀ᶠ i in l, (P i).IsCarried (P' i) a b (a₁.prodCongr a₂) (b₁.prodCongr b₂)) {e : Z → Z'}
    (he : ∀ z x, D' (e z) (a x) = b (D z x)) (ho : ∀ (z : Z) {p q : ℕ}
      (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)), o.sign z S = o'.sign (e z) (carried a b S))
    {e₁ : Z₁ → Z₁'} {e₂ : Z₂ → Z₂'} (ho₁ : o₁.IsPullback o₁' e₁ a₁ b₁)
    (ho₂ : o₂.IsPullback o₂' e₂ a₂ b₂) :
    IsGlued l P (fun i _ _ => χ i) (fun _ => o) o₁ o₂ := by
  intro z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ hi₁ hi₂
  obtain ⟨ε, hε, h1⟩ := h (e₁ z₁) (e₂ z₂) p₁ q₁ p₂ q₂ (carried a₁ b₁ S₁) (carried a₂ b₂ S₂)
    (corner_carried_eq (ho₁.apply_eq z₁) hS₁) (corner_carried_eq (ho₂.apply_eq z₂) hS₂)
    (isInvertible_carried hi₁) (isInvertible_carried hi₂)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, 0 < C ∧ ‖(b₁.prodCongr b₂).toContinuousLinearMap‖ *
      ‖a.symm.toContinuousLinearMap‖ ≤ C ∧ ‖b.toContinuousLinearMap‖ *
        ‖(a₁.prodCongr a₂).symm.toContinuousLinearMap‖ ≤ C :=
    ⟨max 1 (max _ _), by positivity, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨ε / C, div_pos hε hC.1, ?_⟩
  filter_upwards [hP, h1] with i hP h1 z hz
  have h2 := hz.carried hP (div_pos hε hC.1).le hC.2.1 hC.2.2
  have h3 : b.toContinuousLinearMap ∘L D z ∘L a.symm.toContinuousLinearMap = D' (e z) :=
    ContinuousLinearMap.ext fun x => (he z _).symm.trans
      (congrArg (D' (e z)) (a.apply_symm_apply x))
  have h4 : (b₁.prodCongr b₂).toContinuousLinearMap ∘L ((D₁ z₁).prodMap (D₂ z₂)) ∘L
      (a₁.prodCongr a₂).symm.toContinuousLinearMap = (D₁' (e₁ z₁)).prodMap (D₂' (e₂ z₂)) :=
    ContinuousLinearMap.ext fun x => Prod.ext ((ho₁.apply_eq z₁ _).symm.trans
      (congrArg (D₁' (e₁ z₁)) (a₁.apply_symm_apply x.1))) ((ho₂.apply_eq z₂ _).symm.trans
        (congrArg (D₂' (e₂ z₂)) (a₂.apply_symm_apply x.2)))
  rw [mul_div_cancel₀ _ hC.1.ne', h3, h4] at h2
  rw [ho, ← hP.glued_eq, h3, ← carried_together, h1 (e z) h2, ho₁.sign_eq hS₁ hi₁,
    ho₂.sign_eq hS₂ hi₂]

end FurtherProofs.InstantonKnot
