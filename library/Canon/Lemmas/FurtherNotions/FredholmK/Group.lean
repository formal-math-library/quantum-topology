import Canon.FurtherNotions.TwistedFredholm

/-!
# The group of Fredholm families

The relations of the group of Fredholm families on twisted graded Hilbert bundles, and their
consequences: families with a compact difference have one class.

## Main results

* `FurtherNotions.FredholmK.lift`: homomorphisms on the group from invariants of families.
* `FurtherNotions.FredholmK.mk_eq_of_isCompactOperator_sub`: families with a compact difference have one
  class.
-/

noncomputable section

open KTheory
open scoped InnerProductSpace

namespace FurtherNotions

variable {τ : EquivariantTwist}

/-- A family is determined by its operators. -/
lemma TwistedHilbertBundle.OddFredholm.ext {H : TwistedHilbertBundle τ} {F F' : H.OddFredholm}
    (h : ∀ x, F.toFun x = F'.toFun x) : F = F' := by
  cases F
  cases F'
  congr
  exact ContinuousMap.ext h

namespace FredholmK

/-- Homotopic families have one class. -/
lemma mk_eq_of_homotopic {P Q : TwistedFredholm τ} (h : P.Homotopic Q) : mk P = mk Q :=
  eq_of_sub_eq_zero ((QuotientAddGroup.eq_zero_iff _).2
    (AddSubgroup.subset_closure (Or.inl (Or.inl ⟨P, Q, h, rfl⟩))))

/-- The class of a direct sum. -/
lemma mk_eq_add {P Q R : TwistedFredholm τ} (h : P.IsDirectSum Q R) : mk P = mk Q + mk R := by
  rw [← sub_eq_zero, ← sub_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2
    (AddSubgroup.subset_closure (Or.inl (Or.inr ⟨P, Q, R, h, rfl⟩)))

/-- A family of involutions has class zero. -/
lemma mk_eq_zero {P : TwistedFredholm τ}
    (h : ∀ x, P.operator.toFun x * P.operator.toFun x = 1) : mk P = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Or.inr ⟨P, h, rfl⟩))

variable {G : Type*} [AddCommGroup G]

/-- The homomorphism of an additive homotopy invariant that vanishes on families of involutions. -/
def lift (f : TwistedFredholm τ → G) (h₁ : ∀ P Q, P.Homotopic Q → f P = f Q)
    (h₂ : ∀ P Q R, P.IsDirectSum Q R → f P = f Q + f R)
    (h₃ : ∀ P, (∀ x, P.operator.toFun x * P.operator.toFun x = 1) → f P = 0) : FredholmK τ →+ G :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) ((AddSubgroup.closure_le _).2 (by
    rintro _ ((⟨P, Q, h, rfl⟩ | ⟨P, Q, R, h, rfl⟩) | ⟨P, h, rfl⟩)
    · simp [h₁ P Q h]
    · simp [h₂ P Q R h]
    · simp [h₃ P h]))

lemma lift_mk (f : TwistedFredholm τ → G) (h₁ : ∀ P Q, P.Homotopic Q → f P = f Q)
    (h₂ : ∀ P Q R, P.IsDirectSum Q R → f P = f Q + f R)
    (h₃ : ∀ P, (∀ x, P.operator.toFun x * P.operator.toFun x = 1) → f P = 0)
    (P : TwistedFredholm τ) : lift f h₁ h₂ h₃ (mk P) = f P :=
  FreeAbelianGroup.lift_apply_of f P

/-- Homomorphisms that agree on the classes of families are equal. -/
lemma hom_ext {f g : FredholmK τ →+ G} (h : ∀ P, f (mk P) = g (mk P)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h)

end FredholmK

/-- A decomposition of a twisted graded Hilbert bundle into two others, given by the projections. -/
structure TwistedHilbertBundle.Splitting (H H₁ H₂ : TwistedHilbertBundle τ) where
  /-- The projection to the first summand. -/
  fst : C(τ.space, H.fiber →L[ℂ] H₁.fiber)
  /-- The projection to the second summand. -/
  snd : C(τ.space, H.fiber →L[ℂ] H₂.fiber)
  /-- Together they are isometric. -/
  norm_sq : ∀ x v, ‖fst x v‖ ^ 2 + ‖snd x v‖ ^ 2 = ‖v‖ ^ 2
  /-- Together they are surjective. -/
  surjective : ∀ x v₁ v₂, ∃ v, fst x v = v₁ ∧ snd x v = v₂
  /-- The first is equivariant. -/
  fst_op : ∀ e x v, fst (τ.act (τ.extension.ext.rightHom e) x) (H.op e x v) = H₁.op e x (fst x v)
  /-- The second is equivariant. -/
  snd_op : ∀ e x v, snd (τ.act (τ.extension.ext.rightHom e) x) (H.op e x v) = H₂.op e x (snd x v)
  /-- The first carries the gradation along. -/
  fst_grading : ∀ x v, fst x (H.grading x v) = H₁.grading x (fst x v)
  /-- The second carries the gradation along. -/
  snd_grading : ∀ x v, snd x (H.grading x v) = H₂.grading x (snd x v)

/-- A splitting that carries the operators along is a direct sum of families. -/
lemma TwistedHilbertBundle.Splitting.isDirectSum {P Q R : TwistedFredholm τ}
    (S : P.bundle.Splitting Q.bundle R.bundle)
    (h₁ : ∀ x v, S.fst x (P.operator.toFun x v) = Q.operator.toFun x (S.fst x v))
    (h₂ : ∀ x v, S.snd x (P.operator.toFun x v) = R.operator.toFun x (S.snd x v)) :
    P.IsDirectSum Q R := by
  have hw (v : Q.bundle.fiber) (w : R.bundle.fiber) :
      (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm (v, w) = WithLp.toLp 2 (v, w) := rfl
  refine ⟨⟨fun x => (WithLp.prodContinuousLinearEquiv 2 ℂ Q.bundle.fiber
    R.bundle.fiber).symm.toContinuousLinearMap.comp ((S.fst x).prod (S.snd x)),
    continuous_const.clm_comp ((ContinuousLinearMap.prodₗᵢ ℂ (𝕜 := ℂ)).continuous.comp
      (S.fst.continuous.prodMk S.snd.continuous))⟩, fun x => ⟨?_, ?_⟩,
    fun e x v => ?_, fun x v => ?_, fun x v => ?_⟩
  · intro w
    obtain ⟨v, h₁, h₂⟩ := S.surjective x w.fst w.snd
    exact ⟨v, by simp [h₁, h₂, hw]; rfl⟩
  · intro v
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, WithLp.prod_norm_sq_eq_of_L2]
    exact S.norm_sq x v
  · simp [hw, S.fst_op, S.snd_op]
  · simp [hw, S.fst_grading, S.snd_grading]
  · simp [hw, h₁, h₂]

variable (τ) in
/-- The bundle with fibre zero. -/
def TwistedHilbertBundle.trivial : TwistedHilbertBundle τ where
  fiber := EuclideanSpace ℂ Empty
  op _ := ContinuousMap.const _ 0
  op_mul _ _ _ _ := Subsingleton.elim _ _
  op_inl _ _ _ := Subsingleton.elim _ _
  op_lift _ _ _ := Subsingleton.elim _ _
  inner_op e _ v w := by simp [Subsingleton.elim v 0]
  grading := ContinuousMap.const _ 0
  isSelfAdjoint_grading _ := .zero _
  grading_grading _ _ := Subsingleton.elim _ _
  op_grading _ _ _ := Subsingleton.elim _ _

instance : Subsingleton (TwistedHilbertBundle.trivial τ).fiber :=
  inferInstanceAs (Subsingleton (EuclideanSpace ℂ Empty))

/-- A unitary equivalence is a decomposition with zero. -/
def TwistedHilbertBundle.Splitting.ofEquiv {H H' : TwistedHilbertBundle τ}
    (f : C(τ.space, H.fiber →L[ℂ] H'.fiber))
    (h : ∀ x, Function.Surjective (f x) ∧ ∀ v, ‖f x v‖ = ‖v‖)
    (hop : ∀ e x v, f (τ.act (τ.extension.ext.rightHom e) x) (H.op e x v) = H'.op e x (f x v))
    (hg : ∀ x v, f x (H.grading x v) = H'.grading x (f x v)) : H.Splitting H' (.trivial τ) where
  fst := f
  snd := ContinuousMap.const _ 0
  norm_sq x v := by simp [(h x).2]
  surjective x v₁ v₂ := by
    obtain ⟨v, hv⟩ := (h x).1 v₁
    exact ⟨v, hv, Subsingleton.elim _ _⟩
  fst_op := hop
  snd_op _ _ _ := Subsingleton.elim _ _
  fst_grading := hg
  snd_grading _ _ := Subsingleton.elim _ _

namespace FredholmK

/-- **Families with a compact difference have one class.** -/
lemma mk_eq_of_isCompactOperator_sub {H : TwistedHilbertBundle τ} (F F' : H.OddFredholm)
    (h : ∀ x, IsCompactOperator (F'.toFun x - F.toFun x : H.fiber →L[ℂ] H.fiber)) :
    mk ⟨H, F⟩ = mk ⟨H, F'⟩ := by
  let G (t : unitInterval) : H.OddFredholm :=
    { toFun := F.toFun + (t : ℝ) • (F'.toFun - F.toFun)
      isSelfAdjoint := fun x => (F.isSelfAdjoint x).add
        (.smul (.all (t : ℝ)) ((F'.isSelfAdjoint x).sub (F.isSelfAdjoint x)))
      odd := fun x v => by
        simp [F.odd, F'.odd]
        module
      isCompactOperator := fun x => by
        have e : (F.toFun + (t : ℝ) • (F'.toFun - F.toFun)) x *
            (F.toFun + (t : ℝ) • (F'.toFun - F.toFun)) x - 1 = F.toFun x * F.toFun x - 1 +
              (t : ℝ) • (F.toFun x * (F'.toFun x - F.toFun x) +
                (F'.toFun x - F.toFun x) * (F.toFun x + (t : ℝ) • (F'.toFun x - F.toFun x))) := by
          simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
            add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm]
          abel
        rw [e]
        exact (F.isCompactOperator x).add ((((h x).clm_comp _).add ((h x).comp_clm _)).smul _)
      op_toFun := fun e x v => by
        simp [F.op_toFun, F'.op_toFun]
        module }
  have hF : G 0 = F := TwistedHilbertBundle.OddFredholm.ext fun x => by simp [G]
  have hF' : G 1 = F' := TwistedHilbertBundle.OddFredholm.ext fun x => by simp [G]
  refine mk_eq_of_homotopic ⟨H, G, ?_, by rw [hF], by rw [hF']⟩
  show Continuous fun p : unitInterval × τ.space =>
    F.toFun p.2 + (p.1 : ℝ) • (F'.toFun p.2 - F.toFun p.2)
  fun_prop

end FredholmK

end FurtherNotions

end
