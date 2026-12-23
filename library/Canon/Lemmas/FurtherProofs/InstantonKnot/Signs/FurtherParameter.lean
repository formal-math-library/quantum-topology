/-
The signs of linearised problems with one more parameter and one more condition.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Fields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Together
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn

/-!
# One more parameter

A problem which does not depend on a further parameter `t` becomes regular by a further condition on
`t`.  Its sign is that of the problem without `t`, up to the sign of the derivative of the condition
and a constant.

## Main definition

* `FurtherProofs.InstantonKnot.withParameter L c`: the operator `L` with the further parameter `t`
  and the condition `c t = 0`.
* `FurtherProofs.InstantonKnot.lastSign V`: the sign of the chosen basis of `V × ℝ`.

## Main results

* `FurtherProofs.InstantonKnot.isInvertible_withParameter_iff`: when it is an isomorphism.
* `FurtherProofs.InstantonKnot.Orientation.signOf_withParameter`: its sign.
-/

open Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E F Λ Φ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {L : Λ × E →L[ℝ] F × Φ} {c : ℝ}

/-- The operator `L` with the further parameter `t` and the condition `c t = 0`. -/
def withParameter (L : Λ × E →L[ℝ] F × Φ) (c : ℝ) : (Λ × ℝ) × E →L[ℝ] F × Φ × ℝ :=
  withCondition (L ∘L (ContinuousLinearMap.fst ℝ Λ ℝ).prodMap (.id ℝ E))
    (c • .snd ℝ Λ ℝ ∘L .fst ℝ (Λ × ℝ) E)

theorem withParameter_apply (x : (Λ × ℝ) × E) : withParameter L c x =
    ((L (x.1.1, x.2)).1, (L (x.1.1, x.2)).2, c * x.1.2) := rfl

theorem isInvertible_withParameter_iff (hc : c ≠ 0) :
    (withParameter L c).IsInvertible ↔ L.IsInvertible := by
  refine ⟨fun ⟨e, he⟩ => ?_, fun ⟨e, he⟩ => ?_⟩
  · have h1 (x : (Λ × ℝ) × E) : e x = withParameter L c x := DFunLike.congr_fun he x
    refine ⟨.equivOfInverse L ((ContinuousLinearMap.fst ℝ Λ ℝ).prodMap (.id ℝ E) ∘L
      (e.symm : F × Φ × ℝ →L[ℝ] (Λ × ℝ) × E) ∘L
        (ContinuousLinearMap.id ℝ F).prodMap (.inl ℝ Φ ℝ)) (fun x => ?_) fun y => ?_, rfl⟩
    · have h2 := h1 ((x.1, 0), x.2)
      rw [withParameter_apply, mul_zero] at h2
      exact congrArg (fun q : (Λ × ℝ) × E => (q.1.1, q.2)) (e.symm_apply_eq.2 h2.symm)
    · have h2 := (h1 (e.symm (y.1, y.2, 0))).symm.trans (e.apply_symm_apply _)
      exact congrArg (fun q : F × Φ × ℝ => (q.1, q.2.1)) h2
  · have h1 (x : Λ × E) : L x = e x := (DFunLike.congr_fun he x).symm
    refine ⟨.equivOfInverse (withParameter L c) ((((ContinuousLinearMap.fst ℝ Λ E).prodMap
      (c⁻¹ • .id ℝ ℝ)).prod (.snd ℝ Λ E ∘L .fst ℝ (Λ × E) ℝ)) ∘L
        (e.symm : F × Φ →L[ℝ] Λ × E).prodMap (.id ℝ ℝ) ∘L
          ((ContinuousLinearEquiv.prodAssoc ℝ F Φ ℝ).symm : F × Φ × ℝ →L[ℝ] (F × Φ) × ℝ))
            (fun x => ?_) fun y => ?_, rfl⟩
    · have h2 : e.symm (L (x.1.1, x.2)) = (x.1.1, x.2) := e.symm_apply_eq.2 (h1 _)
      exact congrArg₂ (fun (q : Λ × E) (t : ℝ) => ((q.1, t), q.2)) h2
        (inv_mul_cancel_left₀ hc x.1.2)
    · have h2 : L (e.symm (y.1, y.2.1)) = (y.1, y.2.1) := (h1 _).trans (e.apply_symm_apply _)
      exact congrArg₂ (fun (q : F × Φ) (t : ℝ) => (q.1, q.2, t)) h2
        (mul_inv_cancel_left₀ hc y.2.2)

/-- The last number of a sequence. -/
private def snoc (n : ℕ) : ((Fin n → ℝ) × ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  ((ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)).prodCongr
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm).trans (append n 1)

private theorem snoc_apply {n : ℕ} (a : Fin n → ℝ) (t : ℝ) : snoc n (a, t) = Fin.snoc a t :=
  Fin.append_right_eq_snoc a _

/-- The coordinates of a vector and a number against those of the pair. -/
private def change {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p n : ℕ} (h : n = p + 1)
    (e : V ≃L[ℝ] (Fin p → ℝ)) (e' : (V × ℝ) ≃L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  e'.symm.trans ((e.prodCongr (.refl ℝ ℝ)).trans (h ▸ snoc p))

/-- The sign of the determinant. -/
private def detSign {n : ℕ} (α : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) : ℤ :=
  SignType.sign (LinearMap.det α.toLinearMap)

private theorem detSign_eq {n : ℕ} (α : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
    detSign α = 1 ∨ detSign α = -1 := by
  have h : LinearMap.det α.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' α.toLinearEquiv).ne_zero
  rcases h.lt_or_gt with h | h
  · exact .inr ((congrArg _ (sign_neg h)).trans SignType.coe_neg_one)
  · exact .inl ((congrArg _ (sign_pos h)).trans SignType.coe_one)

private theorem detSign_symm {n : ℕ} (α : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
    detSign α.symm = detSign α := by
  have h := congrArg SignType.sign (LinearEquiv.det_mul_det_symm α.toLinearEquiv)
  rw [sign_mul, sign_one] at h
  have h1 (s t : SignType) (h : s * t = 1) : (t : ℤ) = s := by decide +revert
  exact h1 _ _ h

/-- The sign of a problem with one more parameter, in coordinates. -/
private theorem sign_eq {p q n m : ℕ} (hn : n = p + 1) (hm : m = q + 1)
    (e : Λ ≃L[ℝ] (Fin p → ℝ)) (d : Φ ≃L[ℝ] (Fin q → ℝ)) (e' : (Λ × ℝ) ≃L[ℝ] (Fin n → ℝ))
    (d' : (Φ × ℝ) ≃L[ℝ] (Fin m → ℝ)) {Z : Type*} [TopologicalSpace Z] {D : Z → E →L[ℝ] F}
    (o : Orientation D) {z : Z} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
    {S' : E × (Fin n → ℝ) →L[ℝ] F × (Fin m → ℝ)}
    (h : ∀ x l, S (x, e l) = ((L (l, x)).1, d (L (l, x)).2))
    (h' : ∀ x l t, S' (x, e' (l, t)) = ((L (l, x)).1, d' ((L (l, x)).2, c * t)))
    (hS : corner S = D z) (hSi : S.IsInvertible) (hc : c ≠ 0) : o.sign z S' =
      detSign (change hn e e') * detSign (change hm d d') * SignType.sign c * o.sign z S := by
  subst hn hm
  let α := change rfl e e'
  let β := (change rfl d d').symm
  let γ : (Fin (q + 1) → ℝ) ≃L[ℝ] (Fin (q + 1) → ℝ) :=
    (snoc q).symm.trans (((ContinuousLinearEquiv.refl ℝ (Fin q → ℝ)).prodCongr
      (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))).trans (snoc q))
  let S₁ : E × (Fin (p + 1) → ℝ) →L[ℝ] F × (Fin (q + 1) → ℝ) :=
    ((ContinuousLinearEquiv.refl ℝ F).prodCongr (snoc q) : F × (Fin q → ℝ) × ℝ →L[ℝ] _) ∘L
      (ContinuousLinearEquiv.prodAssoc ℝ F (Fin q → ℝ) ℝ : _ →L[ℝ] _) ∘L S.prodMap (.id ℝ ℝ) ∘L
      ((ContinuousLinearEquiv.prodAssoc ℝ E (Fin p → ℝ) ℝ).symm : _ →L[ℝ] _) ∘L
      ((ContinuousLinearEquiv.refl ℝ E).prodCongr (snoc p).symm : _ →L[ℝ] E × (Fin p → ℝ) × ℝ)
  have h1 (x : E) (a : Fin p → ℝ) (t : ℝ) :
      S₁ (x, snoc p (a, t)) = ((S (x, a)).1, snoc q ((S (x, a)).2, t)) :=
    congrArg (fun y : (Fin p → ℝ) × ℝ => ((S (x, y.1)).1, snoc q ((S (x, y.1)).2, y.2)))
      ((snoc p).symm_apply_apply (a, t))
  have h2 : S₁.IsInvertible := .comp ⟨_, rfl⟩ (.comp ⟨_, rfl⟩ (.comp (hSi.prodMap ⟨.refl ℝ ℝ, rfl⟩)
    (.comp ⟨_, rfl⟩ ⟨_, rfl⟩)))
  have h3 : corner S₁ = corner S := ContinuousLinearMap.ext fun x => by
    have h4 := h1 x 0 0
    rw [Prod.mk_zero_zero, map_zero] at h4
    exact congrArg Prod.fst h4
  have h5 : S' = onSecond F (γ.trans β) ∘L S₁ ∘L onSecond E α := by
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
    obtain ⟨⟨l, t⟩, rfl⟩ := e'.surjective y
    have h6 : α (e' (l, t)) = snoc p (e l, t) :=
      congrArg (fun y : Λ × ℝ => snoc p (e y.1, y.2)) (e'.symm_apply_apply (l, t))
    have h7 (b : Fin q → ℝ) (t : ℝ) : γ (snoc q (b, t)) = snoc q (b, c * t) :=
      congrArg (fun y : (Fin q → ℝ) × ℝ => snoc q (y.1, c * y.2)) ((snoc q).symm_apply_apply (b, t))
    have h8 (b : Fin q → ℝ) (t : ℝ) : β (snoc q (b, t)) = d' (d.symm b, t) :=
      congrArg (fun y : (Fin q → ℝ) × ℝ => d' (d.symm y.1, y.2)) ((snoc q).symm_apply_apply (b, t))
    show _ = ((S₁ (x, α (e' (l, t)))).1, β (γ (S₁ (x, α (e' (l, t)))).2))
    rw [h', h6, h1, h7, h8, h, d.symm_apply_apply]
  have h6 : LinearMap.det (γ.trans β).toLinearMap = LinearMap.det β.toLinearMap * c := by
    refine (LinearMap.det_comp _ _).trans (congrArg _ ?_)
    refine (LinearMap.det_conj (LinearMap.prodMap .id (c • .id)) (snoc q).toLinearEquiv).trans ?_
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_ring]
    exact mul_one c
  rw [h5, o.sign_onSecond (h3.trans hS) h2, h6, ← detSign_symm (change _ d d'),
    o.sign_eq_mul_relSign hS (h3.trans hS) hSi h2, padded_eq (S := S) (S₁ := S₁) fun x a t => by
      rw [← snoc_apply, h1, snoc_apply], PropertyP.relSign_self, sign_mul]
  push_cast
  show _ = detSign α * detSign β * _ * _
  unfold detSign
  ring

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem finrank_prod_real : finrank ℝ (V × ℝ) = finrank ℝ V + 1 := by
  rw [finrank_prod, finrank_self]

/-- The sign of the chosen basis of `V × ℝ` against that of `V` and the last coordinate. -/
def lastSign : ℤ :=
  detSign (change (finrank_prod_real V) (finBasis ℝ V).equivFunL (finBasis ℝ (V × ℝ)).equivFunL)

theorem lastSign_eq : lastSign V = 1 ∨ lastSign V = -1 := detSign_eq _

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ]

/-- **The sign of a problem with one more parameter.**  It is the sign of the problem without the
parameter, up to the sign of `c` and the signs of the chosen bases. -/
theorem Orientation.signOf_withParameter {Z : Type*} [TopologicalSpace Z] {D : Z → E →L[ℝ] F}
    (o : Orientation D) {z : Z} (hz : .fst ℝ F Φ ∘L L ∘L .inr ℝ Λ E = D z) (hL : L.IsInvertible)
    (hc : c ≠ 0) : o.signOf (Λ := Λ × ℝ) (Φ := Φ × ℝ) z (withParameter L c) =
      lastSign Λ * lastSign Φ * SignType.sign c * o.signOf z L := by
  refine sign_eq (finrank_prod_real Λ) (finrank_prod_real Φ) (finBasis ℝ Λ).equivFunL
    (finBasis ℝ Φ).equivFunL (finBasis ℝ (Λ × ℝ)).equivFunL (finBasis ℝ (Φ × ℝ)).equivFunL o
      (L := L) (S := bordered L) (S' := bordered (withParameter L c)) (fun x l => ?_)
        (fun x l t => ?_) ((corner_bordered L).trans hz) (isInvertible_bordered hL) hc
  · exact congrArg (fun l => ((L (l, x)).1, (finBasis ℝ Φ).equivFunL (L (l, x)).2))
      ((finBasis ℝ Λ).equivFunL.symm_apply_apply l)
  · exact congrArg (fun l : Λ × ℝ => ((L (l.1, x)).1, (finBasis ℝ (Φ × ℝ)).equivFunL
      ((L (l.1, x)).2, c * l.2))) ((finBasis ℝ (Λ × ℝ)).equivFunL.symm_apply_apply (l, t))

variable (E F Λ Φ) in
/-- The sign depends on the spaces of the parameters and of the conditions alone. -/
theorem exists_signOf_withParameter : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
    ∀ {Z : Type*} [TopologicalSpace Z] {D : Z → E →L[ℝ] F} (o : Orientation D) {z : Z}
      {L : Λ × E →L[ℝ] F × Φ} {c : ℝ}, .fst ℝ F Φ ∘L L ∘L .inr ℝ Λ E = D z → L.IsInvertible →
        c ≠ 0 → o.signOf (Λ := Λ × ℝ) (Φ := Φ × ℝ) z (withParameter L c) =
          s * SignType.sign c * o.signOf z L := by
  refine ⟨lastSign Λ * lastSign Φ, ?_, fun o _ _ _ => o.signOf_withParameter⟩
  rcases lastSign_eq Λ with h | h <;> rcases lastSign_eq Φ with h' | h' <;> simp [h, h']

end FurtherProofs.InstantonKnot
