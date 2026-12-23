/-
Twisted representations whose restriction to the closed surface factors through a group.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.SumGenerators
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.Exists
import Canon.Lemmas.Hyperbolic.Turnover.Traceless

/-!
# Twisted representations that come from the closed surface

When the first generators of a twisted representation satisfy the relation of the closed surface,
the matrices at the last pair of generators anticommute.  All such pairs are conjugate, so that the
representation is conjugate to that of a tuple of the explicit chart.
-/

open Set FarTopology.SkeinFloer
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.LagrangianFloer

/-- All anticommuting pairs in `SL₂(ℂ)` are conjugate. -/
theorem exists_conj_of_commutator_eq_neg_one {P Q P' Q' : SL(2, ℂ)} (h : P * Q * P⁻¹ * Q⁻¹ = -1)
    (h' : P' * Q' * P'⁻¹ * Q'⁻¹ = -1) : ∃ K : SL(2, ℂ), K * P * K⁻¹ = P' ∧ K * Q * K⁻¹ = Q' := by
  have key : ∀ {P Q : SL(2, ℂ)}, P * Q * P⁻¹ * Q⁻¹ = -1 → P.1.trace = 0 ∧ Q.1.trace = 0 ∧
      Hyperbolic.Turnover.dot P.1 P.1 = 1 ∧ Hyperbolic.Turnover.dot Q.1 Q.1 = 1 ∧
      Hyperbolic.Turnover.dot P.1 Q.1 = 0 := by
    intro P Q h
    have h1 : P * Q = -1 * (Q * P) := by rw [← h]; group
    have h2 : ∀ {A B : SL(2, ℂ)}, A * B = -1 * (B * A) → A.1.trace = 0 := fun {A B} hAB => by
      have h3 : A = -(B * A * B⁻¹) := by
        rw [← neg_one_mul, ← mul_assoc, ← hAB, mul_inv_cancel_right]
      have h4 := congrArg (fun X : SL(2, ℂ) => X.1.trace) h3
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg,
        Matrix.SpecialLinearGroup.coe_mul] at h4
      rw [Matrix.trace_mul_comm, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, one_mul] at h4
      exact self_eq_neg.1 h4
    have h3 : ∀ {A : SL(2, ℂ)}, A.1.trace = 0 → Hyperbolic.Turnover.dot A.1 A.1 = 1 := by
      intro A hA
      have := A.2
      rw [Matrix.det_fin_two, Hyperbolic.Turnover.apply_one_one hA] at this
      rw [Hyperbolic.Turnover.dot_eq hA hA]
      linear_combination this
    have hP := h2 h1
    have hQ : Q.1.trace = 0 := h2 (B := P) (by rw [h1, neg_one_mul, neg_one_mul, neg_neg])
    refine ⟨hP, hQ, h3 hP, h3 hQ, ?_⟩
    have h4 := congrArg (fun X : SL(2, ℂ) => X.1.trace) h1
    simp only [neg_one_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm Q.1] at h4
    rw [Hyperbolic.Turnover.dot, self_eq_neg.1 h4, neg_zero, zero_div]
  obtain ⟨a1, a2, a3, a4, a5⟩ := key h
  obtain ⟨b1, b2, b3, b4, b5⟩ := key h'
  obtain ⟨K, h1, h2⟩ := Hyperbolic.Turnover.exists_conj_pair a1 a2 b1 b2 (b3.trans a3.symm)
    (b4.trans a4.symm) (b5.trans a5.symm) (by rw [a3, a4, a5]; norm_num)
  exact ⟨K, mul_inv_eq_of_eq_mul (Subtype.ext h1), mul_inv_eq_of_eq_mul (Subtype.ext h2)⟩

universe u

variable {π ϖ : Type u} [Group π] [Group ϖ] {g : ℕ}
  {e : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) ≃* π}

/-- There is a twisted representation with given matrices. -/
theorem exists_matrices_eq {n : ℕ} (e : FreeGroup (Fin n ⊕ Fin n) ≃* π) {y : SurfaceTuple n}
    (hy : y ∈ twistedRepresentations n) : ∃ ρ : TwistedRep e, ρ.matrices = y := by
  refine ⟨⟨(tupleRep hy.1).comp e.symm.toMonoidHom, Subtype.ext (Eq.trans ?_
    ((commutatorProduct_tupleArray (specialAt hy.1)).symm.trans hy.2))⟩, funext fun s => ?_⟩
  · simp
  · show (tupleRep hy.1 (e.symm (e (.of s)))).1 = y s
    rw [e.symm_apply_apply, FreeGroup.lift_apply_of]
    rfl

/-- The matrices determine a twisted representation. -/
theorem matrices_injective {n : ℕ} {e : FreeGroup (Fin n ⊕ Fin n) ≃* π} :
    Function.Injective (TwistedRep.matrices : TwistedRep e → SurfaceTuple n) := fun ρ ρ' h => by
  have h1 : ρ.1.comp e.toMonoidHom = ρ'.1.comp e.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun s => Subtype.ext (congrFun h s)
  exact Subtype.ext ((MonoidHom.cancel_right e.surjective).1 h1)

/-- The tuples which factor through a group satisfy the relation of the surface. -/
theorem commutatorProduct_of_mem
    {ι : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) →* ϖ}
    {x : SurfaceTuple g} (hx : x ∈ factoringTuples ι) : commutatorProduct x = 1 := by
  obtain ⟨-, ρ, hρ⟩ := hx
  obtain rfl : x = tupleArray fun s => ρ (ι (.of s)) := funext hρ
  have h : (ρ.comp ι).comp (PresentedGroup.mk _) = FreeGroup.lift fun s => ρ (ι (.of s)) :=
    FreeGroup.ext_hom _ _ fun s => by simp [PresentedGroup.of]
  rw [commutatorProduct_tupleArray, ← h, MonoidHom.comp_apply,
    PresentedGroup.one_of_mem (mem_singleton _), map_one]
  rfl

/-- A twisted representation whose values at the first generators come from a group is conjugate to
that of a tuple which comes from the group. -/
theorem exists_factoringTuple
    (ι : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) →* ϖ)
    {ρ : TwistedRep e} {σ : ϖ →* SL(2, ℂ)}
    (h : ∀ s, ρ.1 (e (.of (s.map Fin.castSucc Fin.castSucc))) = σ (ι (.of s))) :
    ∃ x ∈ factoringTuples ι, ∀ ρ' : TwistedRep e, ρ'.matrices = stabilise x →
      ∃ K : SL(2, ℂ), ∀ γ, ρ'.1 γ = K * ρ.1 γ * K⁻¹ := by
  have h1 : (ρ.1.comp e.toMonoidHom).comp (FreeGroup.map (Sum.map Fin.castSucc Fin.castSucc)) =
      (σ.comp ι).comp (PresentedGroup.mk _) :=
    FreeGroup.ext_hom _ _ fun s => by
      simp only [MonoidHom.comp_apply, FreeGroup.map.of]
      exact h s
  have h2 := (congrArg (fun w => ρ.1 (e w)) (TorusSum.surfaceRelator_succ_eq g)).symm.trans ρ.2
  have h3 := DFunLike.congr_fun h1 (Surface.surfaceRelator g)
  simp only [MonoidHom.comp_apply, PresentedGroup.one_of_mem (mem_singleton _), map_one] at h3
  simp only [map_mul, map_inv] at h2
  rw [show
    ρ.1 (e (FreeGroup.map (Sum.map Fin.castSucc Fin.castSucc) (Surface.surfaceRelator g))) = 1
    from h3, one_mul] at h2
  -- the last pair is conjugate to that of the chart
  let P : SL(2, ℂ) := ⟨sliceFst 1, det_sliceFst one_mem_sliceDomain⟩
  let Q : SL(2, ℂ) := ⟨sliceSnd 1, det_sliceSnd one_mem_sliceDomain⟩
  have hPQ : P * Q * P⁻¹ * Q⁻¹ = -1 := by
    have h4 : (P * (Q * (P⁻¹ * Q⁻¹))).1 = torusTarget 1 := by
      simpa [commutatorLetters] using prod_commutatorLetters_slice Matrix.det_one
        one_mem_sliceDomain
    rw [mul_assoc, mul_assoc]
    exact Subtype.ext (h4.trans (by simp [torusTarget]))
  obtain ⟨K, hP, hQ⟩ := exists_conj_of_commutator_eq_neg_one h2 hPQ
  let x : SurfaceTuple g := tupleArray fun s => K * σ (ι (.of s)) * K⁻¹
  have hx : x ∈ factoringTuples ι := by
    rw [factoringTuples_eq_range]
    exact ⟨(MulAut.conj K).toMonoidHom.comp σ, rfl⟩
  refine ⟨x, hx, fun ρ' hρ' => ⟨K, TwistedRep.conjugation_matrices_eq_iff.1 (hρ' ▸ ?_)⟩⟩
  have hC := commutatorProduct_of_mem hx
  have hK : ∀ s, matrixAt (conjugation K ρ.matrices) s = (K * ρ.1 (e (.of s)) * K⁻¹).1 := by
    intro s
    rw [matrixAt_conjugation, conjAction_apply, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
    rfl
  refine funext fun s => Matrix.of.injective ((hK s).trans ?_)
  rcases s with i | i <;> refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [hP]
    simp [stabilise, hC, P]
  · rw [show ρ.1 (e (.of (.inl i.castSucc))) = σ (ι (.of (.inl i))) from h (.inl i)]
    simp only [stabilise, Sum.elim_inl, Fin.snoc_castSucc]
    rfl
  · rw [hQ]
    simp [stabilise, hC, Q]
  · rw [show ρ.1 (e (.of (.inr i.castSucc))) = σ (ι (.of (.inr i))) from h (.inr i)]
    simp only [stabilise, Sum.elim_inr, Fin.snoc_castSucc]
    rfl

/-- The first matrices of a completed tuple are those of the tuple. -/
theorem stabilise_castSucc (x : SurfaceTuple g) (s : Fin g ⊕ Fin g) :
    stabilise x (s.map Fin.castSucc Fin.castSucc) = x s := by
  rcases s with s | s <;> simp [stabilise]

/-- **The classes of the tuples which come from a group** are those of the representations whose
values at the first generators come from it. -/
theorem mem_image_factoringTuples_iff {M N : Type} {c : TwistedRep e → M}
    (hc : ∀ ρ ρ', c ρ = c ρ' ↔ ∃ A : SL(2, ℂ), ∀ γ, ρ'.1 γ = A * ρ.1 γ * A⁻¹)
    (ι : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) →* ϖ)
    {m : N → SurfaceTuple g} (hm : range m = twistedNeighbourhood g) {r : N → TwistedRep e}
    (hr : ∀ x, (r x).matrices = stabilise (m x)) (ρ : TwistedRep e) :
    c ρ ∈ (c ∘ r) '' (m ⁻¹' factoringTuples ι) ↔ ∃ σ : ϖ →* SL(2, ℂ), ∀ s : Fin g ⊕ Fin g,
      ρ.1 (e (.of (s.map Fin.castSucc Fin.castSucc))) = σ (ι (.of s)) := by
  constructor
  · rintro ⟨x, ⟨-, σ, hσ⟩, hx⟩
    obtain ⟨A, hA⟩ := (hc _ _).1 hx
    refine ⟨(MulAut.conj A).toMonoidHom.comp σ, fun s => ?_⟩
    have h : (r x).1 (e (.of (s.map Fin.castSucc Fin.castSucc))) = σ (ι (.of s)) :=
      Subtype.ext ((congrArg Matrix.of ((congrFun (hr x) (s.map Fin.castSucc Fin.castSucc)).trans
        (stabilise_castSucc (m x) s))).trans (hσ s))
    rw [hA, h]
    rfl
  · rintro ⟨σ, hσ⟩
    obtain ⟨x, hx, hconj⟩ := exists_factoringTuple ι hσ
    obtain ⟨y, rfl⟩ : x ∈ range m := hm ▸ hx.1
    exact ⟨y, hx, ((hc _ _).2 (hconj (r y) (hr y))).symm⟩

end FurtherTheory.LagrangianFloer

end
