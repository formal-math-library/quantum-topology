/-
Quantities of framed problems that do not change under the rules of signs.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.RealFrames
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FarSections
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FrameHomotopy

/-!
# Invariants of framed problems

The quotient of two quantities that satisfy the rules of signs is constant in families of framed
problems, and neither a reversed equation nor a dual pair changes it.  Such an invariant does not
depend on the added equations.

## Main definitions

* `KnotContact.IsInvariant`: the invariants of framed problems with a given operator at the end.
* `KnotContact.EndOperator.problem`: the problems with the boundary condition of that operator.

## Main results

* `KnotContact.IsSignRule.isInvariant`: two rules of signs give an invariant.
* `KnotContact.IsInvariant.eq_of_forms`: invariants do not depend on the added equations.
-/

open FloerAnalysis.Orientation Module Set SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The form `0`. -/
theorem isContinuousForm_zero : IsContinuousForm fun _ _ => 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun _ _ => by simp⟩

/-- Sums of forms that depend continuously on a parameter. -/
theorem IsContinuousForm.add {q q' : ℝ → (ℂ → Vec) → ℝ} (hq : IsContinuousForm q)
    (hq' : IsContinuousForm q') : IsContinuousForm fun t ξ => q t ξ + q' t ξ := by
  obtain ⟨N, z, l, hz, h⟩ := hq
  obtain ⟨N', z', l', hz', h'⟩ := hq'
  refine ⟨N + N', Fin.addCases z z', Fin.addCases l l', fun k => ?_, fun t ξ => ?_⟩
  · induction k using Fin.addCases with
    | left k => simpa using hz k
    | right k => simpa using hz' k
  · simp [Fin.sum_univ_add, h, h']

/-- Multiples of forms that depend continuously on a parameter. -/
theorem IsContinuousForm.smul {q : ℝ → (ℂ → Vec) → ℝ} (hq : IsContinuousForm q) {c : ℝ → ℝ}
    (hc : Continuous c) : IsContinuousForm fun t ξ => c t * q t ξ := by
  obtain ⟨N, z, l, hz, h⟩ := hq
  exact ⟨N, z, fun k t => c t • l k t, fun k => ⟨(hz k).1, hc.smul (hz k).2.1, (hz k).2.2⟩,
    fun t ξ => by simp [h, Finset.mul_sum]⟩

/-- Finite sums of forms that depend continuously on a parameter. -/
theorem isContinuousForm_sum {n : ℕ} {q : Fin n → ℝ → (ℂ → Vec) → ℝ}
    (hq : ∀ i, IsContinuousForm (q i)) : IsContinuousForm fun t ξ => ∑ i, q i t ξ := by
  induction n with
  | zero => simpa using isContinuousForm_zero
  | succ n ih =>
    simp only [Fin.sum_univ_succ]
    exact (hq 0).add (ih fun i => hq i.succ)

/-- Quantities of comparable problems that are constant in families and that neither a reversed
equation nor a dual pair changes. -/
structure IsInvariant (top : EndOperator) (r : Vec) (ρ : EndProblem → ℤˣ) : Prop where
  family : ∀ Z : EndFamily top, (∀ t ∈ Icc (0 : ℝ) 1, (Z.at t).IsComparable top r) →
    ρ (Z.at 0) = ρ (Z.at 1)
  neg : ∀ (P : EndProblem) (i : Fin P.equations), P.IsComparable top r →
    ρ { P with form := Function.update P.form i fun ξ => -P.form i ξ } = ρ P
  addPair : ∀ (P : EndProblem) (η : Fin 2 → ℂ → Vec) (q : Fin 2 → (ℂ → Vec) → ℝ),
    P.IsComparable top r → (∀ j, η j ∈ discSections (Fin.elim0 : Fin 0 → ℝ) P.frame r) →
    (∃ R : ℝ, ∀ j, ∀ z ∈ upperHalf, R ≤ ‖z‖ → η j z = 0) →
    (∀ i, q i ∈ discForms (Fin.elim0 : Fin 0 → ℝ)) → (∀ i j, P.form i (η j) = 0) →
    (∀ i j, q i (η j) = if i = j then 1 else 0) → ρ (P.addPair η q) = ρ P

variable {top : EndOperator} {r : Vec}

/-- Two rules of signs give an invariant. -/
theorem IsSignRule.isInvariant {s s' : EndProblem → ℤˣ} (hs : IsSignRule top r s)
    (hs' : IsSignRule top r s') : IsInvariant top r fun P => s P * s' P where
  family Z hZ := by rw [hs.family Z hZ, hs'.family Z hZ]
  neg P i hP := by rw [hs.neg P i hP, hs'.neg P i hP, neg_mul_neg]
  addPair P η q h1 h2 h3 h4 h5 h6 := by
    rw [hs.addPair P η q h1 h2 h3 h4 h5 h6, hs'.addPair P η q h1 h2 h3 h4 h5 h6]

/-- The problem with the boundary condition of the operator `top`, the term of order zero `B` and
the added unknowns and equations `ψ` and `q`. -/
def EndOperator.problem (top : EndOperator) (B : ℂ → Vec →L[ℝ] Vec) {m n : ℕ} (ψ : Fin m → ℂ → Vec)
    (q : Fin n → (ℂ → Vec) → ℝ) : EndProblem :=
  ⟨top.frame, B, m, ψ, n, q⟩

variable {m n : ℕ} {ρ : EndProblem → ℤˣ}

/-- Framed problems with the boundary condition of `top` are comparable. -/
theorem isComparable_problem (htop : top.IsFramed r) {B : ℂ → Vec →L[ℝ] Vec}
    {ψ : Fin m → ℂ → Vec} {q : Fin n → (ℂ → Vec) → ℝ} (hB : B ∈ top.potentials)
    (hψ : ∀ j, ψ j ∈ vanishingFar) (hf : (top.problem B ψ q).IsFramed r) :
    (top.problem B ψ q).IsComparable top r where
  isOver := ⟨htop.1, htop.2.1, hB.1, hB.2.imp fun _ h => ⟨fun _ _ => rfl, h⟩⟩
  isFramed := hf
  exists_gauge := ⟨fun _ => .id ℂ Vec, contDiffOn_const, fun _ _ => Function.bijective_id,
    ⟨0, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩
  image_far := exists_radius hψ

/-- Invariants are constant along paths of framed problems with the boundary condition of `top`. -/
theorem IsInvariant.eq_of_path (hρ : IsInvariant top r ρ) (htop : top.IsFramed r)
    {B : ℝ → ℂ → Vec →L[ℝ] Vec} {ψ : ℝ → Fin m → ℂ → Vec} {q : ℝ → Fin n → (ℂ → Vec) → ℝ} {R₀ : ℝ}
    (hB : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => B x.1 x.2) (univ ×ˢ upperHalf))
    (hψ : ∀ j, ContinuousOn (fun x : ℝ × ℂ => ψ x.1 j x.2) (univ ×ˢ upperHalf))
    (hq : ∀ i, IsContinuousForm fun t => q t i)
    (hBfar : ∀ t, ∀ z ∈ upperHalf, R₀ ≤ ‖z‖ → B t z = top.potential z)
    (hψfar : ∀ t j, ∀ z ∈ upperHalf, R₀ ≤ ‖z‖ → ψ t j z = 0)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, (top.problem (B t) (ψ t) (q t)).IsFramed r) :
    ρ (top.problem (B 0) (ψ 0) (q 0)) = ρ (top.problem (B 1) (ψ 1) (q 1)) := by
  let Z : EndFamily top :=
    { unknowns := m
      equations := n
      frame := fun _ => top.frame
      potential := B
      image := ψ
      form := q
      radius := R₀
      contDiff_frame := htop.1.comp contDiff_snd
      totallyReal := fun _ => htop.2.1
      contDiffOn_potential := hB
      continuousOn_image := hψ
      isContinuousForm := hq
      frame_far := fun _ _ _ => rfl
      potential_far := hBfar
      image_far := hψfar }
  exact hρ.family Z fun t ht => isComparable_problem htop
    ⟨(Z.isOver t).3, R₀, hBfar t⟩ (fun j => ⟨R₀, hψfar t j⟩) (hf t ht)

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {B : ℂ → Vec →L[ℝ] Vec}
  {ψ : Fin m → ℂ → Vec} {q : Fin n → (ℂ → Vec) → ℝ}

/-- The forms of the half plane. -/
def formSpace : Submodule ℝ ((ℂ → Vec) → ℝ) :=
  Submodule.span ℝ {q | ∃ z ∈ puncturedHalf (Fin.elim0 : Fin 0 → ℝ), ∃ ℓ : Vec →L[ℝ] ℝ,
    q = fun ξ : ℂ → Vec => ℓ (ξ z)}

omit [CompleteSpace W] [CompleteSpace E] in
/-- Framed problems in terms of the spaces of sections. -/
theorem EndRealisation.isFramed_iff (R : EndRealisation top r W E) :
    (top.problem B ψ q).IsFramed r ↔
      Border.IsFraming (⟨m, n, ψ, fun ξ i => q i ξ, 0⟩ : Border (ℂ → Vec) (ℂ → Vec))
        (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B) R.source R.target formSpace := by
  rw [R.coe_source, R.coe_target]
  rfl

omit [CompleteSpace W] [CompleteSpace E] in
/-- **Forms.**  An invariant of a problem does not depend on the added equations. -/
theorem IsInvariant.eq_of_forms (hρ : IsInvariant top r ρ) (R : EndRealisation top r W E)
    (htop : top.IsFramed r) (hB : B ∈ top.potentials) (hψ : ∀ j, ψ j ∈ vanishingFar) {n' : ℕ}
    {q' : Fin n' → (ℂ → Vec) → ℝ} (hf : (top.problem B ψ q).IsFramed r)
    (hf' : (top.problem B ψ q').IsFramed r) :
    ρ (top.problem B ψ q) = ρ (top.problem B ψ q') := by
  have hD := (R.realises B hB).isLinearMap
  have hQ0 : ∀ q ∈ formSpace, IsLinearMap ℝ q := fun q => isLinearMap_of_mem_discForms
  have hn : n + m = n' + m := (R.isFramed_iff.1 hf).index_eq hD (R.isFramed_iff.1 hf')
  obtain rfl : n = n' := by omega
  obtain ⟨ρ₁, hρ₁⟩ := hB.2
  obtain ⟨ρ₂, hρ₂⟩ := exists_radius hψ
  have hψc : ∀ j, ContinuousOn (ψ j) upperHalf := fun j =>
    (puncturedHalf_elim0 ▸ (hf.1 j).2.1).continuousOn
  have path {q : ℝ → Fin n → (ℂ → Vec) → ℝ} (hq : ∀ i, IsContinuousForm fun t => q t i)
      (hf : ∀ t ∈ Icc (0 : ℝ) 1, (top.problem B ψ (q t)).IsFramed r) :
      ρ (top.problem B ψ (q 0)) = ρ (top.problem B ψ (q 1)) :=
    hρ.eq_of_path htop (B := fun _ => B) (ψ := fun _ => ψ) (R₀ := max ρ₁ ρ₂)
      (hB.1.comp contDiff_snd.contDiffOn fun _ h => h.2)
      (fun j => (hψc j).comp continuousOn_snd fun _ h => h.2) hq
      (fun _ z hz h => hρ₁ z hz ((le_max_left _ _).trans h))
      (fun _ j z hz h => hρ₂ j z hz ((le_max_right _ _).trans h)) hf
  have hmem {q : Fin n → (ℂ → Vec) → ℝ} (hq : ∀ i, q i ∈ formSpace)
      (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
      (fun ξ => A.mulVec (fun i => q i ξ) i) ∈ formSpace := by
    have h : (fun ξ => A.mulVec (fun i => q i ξ) i) = ∑ j, A i j • q j := by
      funext ξ
      simp [Matrix.mulVec, dotProduct]
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hq j)
  have pos {q : Fin n → (ℂ → Vec) → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
      (hf : (top.problem B ψ q).IsFramed r) (hA : 0 < A.det)
      (hAq : ∀ ξ ∈ preimageSpan hD ψ, (fun i => q' i ξ) = A.mulVec fun i => q i ξ) :
      ρ (top.problem B ψ q) = ρ (top.problem B ψ q') := by
    obtain ⟨γ, hγ, hγ0, hγ1, hγd⟩ := exists_smoothPath_of_det_pos hA
    have h1 := path (q := fun t i ξ => (γ t).mulVec (fun i => q i ξ) i)
      (fun i => isContinuousForm_sum fun j =>
        (isContinuousForm_const (hf.2.1 j)).smul (hγ i j).continuous)
      fun t _ => R.isFramed_iff.2 (isFraming_of_mulVec hD hQ0 (hmem hf.2.1 _)
        (R.isFramed_iff.1 hf) (hγd t) fun ξ _ => rfl)
    have h2 := path (q := fun t i ξ => (1 - t) * A.mulVec (fun i => q i ξ) i + t * q' i ξ)
      (fun i => ((isContinuousForm_const (hmem hf.2.1 A i)).smul (by fun_prop)).add
        ((isContinuousForm_const (hf'.2.1 i)).smul continuous_id))
      fun t _ => R.isFramed_iff.2 (isFraming_of_mulVec hD hQ0 (fun i => ?_)
        (R.isFramed_iff.1 hf) hA.ne' fun ξ hξ => funext fun i => ?_)
    · simp only [hγ0, hγ1, Matrix.one_mulVec] at h1
      simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at h2
      exact h1.trans h2
    · exact Submodule.add_mem _ (Submodule.smul_mem _ (1 - t) (hmem hf.2.1 A i))
        (Submodule.smul_mem _ t (hf'.2.1 i))
    · have h : q' i ξ = A.mulVec (fun i => q i ξ) i := congrFun (hAq ξ hξ) i
      rw [h]
      ring
  obtain ⟨A, hA, hAq⟩ := exists_mulVec hD hQ0 (R.isFramed_iff.1 hf) (R.isFramed_iff.1 hf')
  rcases hA.lt_or_gt with h | h
  swap
  · exact pos hf h hAq
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Matrix.det_isEmpty] at h
    linarith
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
  have hP := isComparable_problem htop hB hψ hf
  rw [← hρ.neg _ i₀ hP]
  let F : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (Function.update 1 i₀ (-1))
  have hF : F.det = -1 := by
    rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i₀)]
    simp
  have hFF : F * F = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    by_cases hi : i = i₀ <;> simp [hi]
  refine pos (A := A * F) (hP.neg i₀).isFramed (by rw [Matrix.det_mul, hF]; linarith)
    fun ξ hξ => ?_
  have h1 : (fun i => Function.update q i₀ (fun ξ => -q i₀ ξ) i ξ) = F.mulVec fun i => q i ξ := by
    funext i
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i = i₀ <;> simp [hi]
  refine (hAq ξ hξ).trans ?_
  refine Eq.trans ?_ (congrArg (A * F).mulVec h1).symm
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hFF, Matrix.mul_one]

end KnotContact

end
