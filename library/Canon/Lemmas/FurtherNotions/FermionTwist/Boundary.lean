import Canon.Lemmas.FurtherNotions.FermionTwist.Arcs
import Canon.Lemmas.FurtherNotions.FermionTwist.Pairing

/-!
# Boundary values of spinors

## Main definitions

* `FurtherNotions.incomingValue`, `FurtherNotions.outgoingValue`: the boundary values of spinors.

## Main results

* `FurtherNotions.exists_boundary_iff`: the boundary values of spinors are a Lagrangian subspace.
-/

open TopologicalSpace Set Filter Topology Supermanifold

noncomputable section

namespace FurtherNotions

variable {S S' : Supermanifold.{0}} {f : Supermanifold.Hom S' S} {Y₀ Y₁ Y₂ : LineObject S}
  {Y₀' Y₁' : LineObject S'}

/-- The spinors on the core of a bordism over a parameter. -/
abbrev BordismSpinors (B : LineBordism Y₀ Y₁) (s : S.space) : Type :=
  Spinors B.family B.core s

theorem _root_.Supermanifold.LineBordism.isIsometricGerm_incoming (B : LineBordism Y₀ Y₁) :
    LineFamily.IsIsometricGerm (.id S) Y₀.toLineFamily B.family B.incoming :=
  ⟨_, rfl, B.isIsometry_source⟩

theorem _root_.Supermanifold.LineBordism.isIsometricGerm_outgoing (B : LineBordism Y₀ Y₁) :
    LineFamily.IsIsometricGerm (.id S) Y₁.toLineFamily B.family B.outgoing :=
  ⟨_, rfl, B.isIsometry_target⟩

/-- The values of spinors on the incoming object. -/
def incomingValue (B : LineBordism Y₀ Y₁) (s : S.space) :
    BordismSpinors B s →ₗ[ℝ] ObjectSpinors Y₀ s :=
  pullSpinors B.isIsometricGerm_incoming s

/-- The values of spinors on the outgoing object. -/
def outgoingValue (B : LineBordism Y₀ Y₁) (s : S.space) :
    BordismSpinors B s →ₗ[ℝ] ObjectSpinors Y₁ s :=
  pullSpinors B.isIsometricGerm_outgoing s

/-- A function on the ends of a bordism consists of the values of a spinor if and only if it is
orthogonal to all these. -/
theorem exists_end_value_iff (B : LineBordism Y₀ Y₁) (s : S.space) (v : End B s → ℝ) :
    (∃ h : BordismSpinors B s, ∀ e : End B s, h.1 e.point = v e) ↔
      ∀ h : BordismSpinors B s, ∑ e : End B s, e.sign • (v e * h.1 e.point) = 0 := by
  obtain ⟨σ, hσ, hs, hc, hu⟩ := exists_opposite_end B s
  choose u hu hu' using hu
  constructor
  · rintro ⟨k, hk⟩ h
    have hl : IsLocallyConstant fun x => k.1 x * h.1 x :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
        filter_upwards [k.2 x, h.2 x] with y h₁ h₂
        rw [h₁, h₂, smul_mul_smul_comm, Int.units_mul_self, one_smul]
    have e := Equiv.sum_comp (Function.Involutive.toPerm σ hσ)
      fun e => e.sign • (v e * h.1 e.point)
    have he (e : End B s) : (σ e).sign • (v (σ e) * h.1 (σ e).point) =
        -(e.sign • (v e * h.1 e.point)) := by
      rw [hs, ← hk, ← hk, Units.neg_smul]
      exact congrArg (fun x => -(e.sign • x)) (hl.apply_eq_of_isPreconnected
        isPreconnected_connectedComponent (hc e) mem_connectedComponent)
    have e' := (Finset.sum_congr rfl fun e _ => (he e).symm).trans e
    rw [Finset.sum_neg_distrib] at e'
    exact self_eq_neg.1 e'.symm
  · intro h
    have hne (e : End B s) : e ≠ σ e := fun he =>
      units_ne_neg_self e.sign ((congrArg End.sign he).trans (hs e))
    have hsq (e x) (hx : (u e).1 x ≠ 0) : (u e).1 x * (u e).1 x = 1 := by
      rcases hu e x with h | h | h
      · exact (hx h).elim
      · rw [h, one_mul]
      · rw [h, neg_one_mul, neg_neg]
    have key (e : End B s) : v (σ e) * (u e).1 (σ e).point = v e * (u e).1 e.point := by
      have he := h (u e)
      rw [Fintype.sum_eq_add e (σ e) (hne e), hs, Units.neg_smul, ← sub_eq_add_neg, ← smul_sub,
        smul_eq_zero_iff_eq, sub_eq_zero] at he
      · exact he.symm
      · intro e' he'
        rw [not_ne_iff.1 (mt (hu' e e').1 (not_or.2 he')), mul_zero, smul_zero]
    refine ⟨∑ e, (2⁻¹ * (v e * (u e).1 e.point)) • u e, fun e => ?_⟩
    have hk := key (σ e)
    rw [hσ] at hk
    have h₁ := hsq e e.point ((hu' e e).2 (.inl rfl))
    have h₂ := hsq (σ e) e.point ((hu' (σ e) e).2 (.inr (hσ e).symm))
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [Fintype.sum_eq_add e (σ e) (hne e)]
    · rw [← hk]
      linear_combination (2⁻¹ * v e) * h₁ + (2⁻¹ * v e) * h₂
    · intro e' he'
      refine mul_eq_zero_of_right _ (not_ne_iff.1 (mt (hu' e' e).1 ?_))
      rintro (rfl | rfl)
      exacts [he'.1 rfl, he'.2 (hσ e').symm]

/-- The boundary values of spinors are a Lagrangian subspace. -/
theorem exists_boundary_iff (B : LineBordism Y₀ Y₁) (s : S.space) (v₁ : ObjectSpinors Y₁ s)
    (v₀ : ObjectSpinors Y₀ s) : (∃ h, outgoingValue B s h = v₁ ∧ incomingValue B s h = v₀) ↔
      ∀ h, pairing Y₁ s v₁ (outgoingValue B s h) = pairing Y₀ s v₀ (incomingValue B s h) := by
  let v : End B s → ℝ := Sum.elim (fun y => germSign B.incoming y.1 • v₀.1 y)
    fun y => germSign B.outgoing y.1 • v₁.1 y
  have hv (σ : ℤˣ) (a b : ℝ) : σ • a = b ↔ a = σ • b := by
    rw [smul_eq_iff_eq_inv_smul, Int.units_inv_eq_self]
  refine Iff.trans (exists_congr fun h => ?_) ((exists_end_value_iff B s v).trans
    (forall_congr' fun h => ?_))
  · exact (and_comm.trans (and_congr
      (Subtype.ext_iff.trans (funext_iff.trans (forall_congr' fun y => hv _ _ _)))
      (Subtype.ext_iff.trans (funext_iff.trans (forall_congr' fun y => hv _ _ _))))).trans
        Sum.forall.symm
  · have e₀ : ∑ y, End.sign (B := B) (.inl y) • (v (.inl y) * h.1 (End.point (.inl y))) =
        -pairing Y₀ s v₀ (incomingValue B s h) :=
      (Finset.sum_congr rfl fun y _ => (Units.neg_smul _ _).trans (congrArg (fun x =>
        -(sideSign Y₀ y.1 • x)) ((smul_mul_assoc _ _ _).trans (mul_smul_comm _ _ _).symm))).trans
          (Finset.sum_neg_distrib _)
    have e₁ : ∑ y, End.sign (B := B) (.inr y) • (v (.inr y) * h.1 (End.point (.inr y))) =
        pairing Y₁ s v₁ (outgoingValue B s h) :=
      Finset.sum_congr rfl fun y _ => congrArg (sideSign Y₁ y.1 • ·)
        ((smul_mul_assoc _ _ _).trans (mul_smul_comm _ _ _).symm)
    rw [Fintype.sum_sum_type, e₀, e₁, neg_add_eq_zero, eq_comm]

/-- The pullback of spinors along a map of bordisms. -/
abbrev pullBordism {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁} (φ : LineBordism.Map f B' B)
    (t : S'.space) : BordismSpinors B (f t) →ₗ[ℝ] BordismSpinors B' t :=
  pullSpinors φ.isIsometric t

theorem bijective_pullBordism {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}
    {φ : LineBordism.Map f B' B} (h : φ.IsFibrewise) (t : S'.space) :
    Function.Bijective (pullBordism φ t) :=
  SignSystem.bijective_pull _ _ (h.2.2 t)

/-- Spinors on two bordisms that agree on the common object are restrictions of a unique spinor on
the glued bordism. -/
theorem existsUnique_glued {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂}
    {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core} (g : LineBordism.IsGluing g₁ g₂)
    (s : S.space) {h₂ : BordismSpinors B₂ s} {h₁ : BordismSpinors B₁ s}
    (h : incomingValue B₂ s h₂ = outgoingValue B₁ s h₁) : ∃! h : BordismSpinors B s,
      pullSpinors g.1.2 s h = h₂ ∧ pullSpinors g.1.1 s h = h₁ := by
  refine SignSystem.existsUnique_pull_of_bijective _ _ _ _ (fun _ _ h => h) g.2.2 h₁ h₂ ?_
  rintro ⟨x, hxs⟩ hx
  obtain ⟨z, rfl⟩ := not_not.1 hx
  have hz : Y₁.proj z.1 = s := (B₁.proj_outgoing z).symm.trans hxs
  have h : germSign B₂.incoming z • h₂.1 ⟨B₂.incoming.toFun z, (B₂.proj_incoming z).trans hz⟩ =
      germSign B₁.outgoing z • h₁.1 ⟨B₁.outgoing.toFun z, hxs⟩ :=
    congrFun (congrArg Subtype.val h) ⟨z, hz⟩
  have e := units_swap ((germSign_comp g.1.1 B₁.isIsometricGerm_outgoing z).symm.trans
    ((congrArg (germSign · z) g.2.1.2.2).trans (germSign_comp g.1.2 B₂.isIsometricGerm_incoming z)))
  refine ⟨⟨_, (B₂.proj_incoming z).trans hz⟩, (Germ.toFun_comp g₂ B₂.incoming z).symm.trans
    ((congrArg (Germ.toFun · z) g.2.1.2.2.symm).trans (Germ.toFun_comp g₁ B₁.outgoing z)), ?_⟩
  refine smul_left_cancel (germSign g₁ (B₁.outgoing.toFun z)) ?_
  rw [smul_smul, e, mul_smul, h, smul_smul, smul_smul, Int.units_mul_self, Int.units_mul_self]

/-- Spinors on two bordisms are restrictions of a unique spinor on the disjoint union. -/
theorem existsUnique_union {Z₀ Z₁ W₀ W₁ : LineObject S} {B : LineBordism Y₀ Y₁}
    {C : LineBordism Z₀ Z₁} {D : LineBordism W₀ W₁} {φ : LineBordism.Map (.id S) B D}
    {ψ : LineBordism.Map (.id S) C D} (w : φ.IsUnion ψ) (s : S.space) (a : BordismSpinors B s)
    (b : BordismSpinors C s) :
    ∃! h : BordismSpinors D s, pullBordism φ s h = a ∧ pullBordism ψ s h = b :=
  SignSystem.existsUnique_pull_of_union _ _ _ _ (fun _ _ h => h) w.2.2 b a

end FurtherNotions

end
