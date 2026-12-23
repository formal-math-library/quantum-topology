/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Hyperbolic.AnnulusDegeneration
import Canon.Lemmas.FurtherNotions.WeilPetersson.DeckSpan
import Canon.Lemmas.Teichmuller.Penner.LengthTrace
import Canon.Lemmas.Teichmuller.Penner.MirrorMetric

/-!
# Deformations of the deck group of a hyperbolic surface

Let `p : ℍ → S` be the universal covering of a hyperbolic surface.  Another metric on `S` gives each
deck transformation of `p` a second matrix, and the metric is known from these matrices: the
Teichmüller space is a space of deformations of the deck group.  The matrices are determined up to
signs and up to the frame of the second metric.

* `FurtherNotions.Fricke.IsDeformation p x ρ`: the map `ρ` from deck transformations to matrices is a
  deformation to the metric `x`.
* `FurtherNotions.Fricke.exists_isDeformation`: every metric is reached.
* `FurtherNotions.Fricke.IsDeformation.two_cosh_lengthFunction`: traces are lengths of closed curves.
* `FurtherNotions.Fricke.IsDeformation.exists_frame`: a normal frame.
* `FurtherNotions.Fricke.recover_eq`: a matrix is recovered from four traces.
* `FurtherNotions.Fricke.two_lt_abs_trace`: on a closed surface no deck transformation is parabolic.
-/

open UpperHalfPlane Topology Set Teichmuller FurtherNotions.WeilPetersson
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.Fricke

variable {S : Type*} [TopologicalSpace S] {p p' : ℍ → S}

/-! ### Deck transformations -/

/-- On a compact surface two different points of the plane over one point are not near each other,
with a bound that holds everywhere. -/
theorem exists_pos_forall_eq [CompactSpace S] {Δ : Subgroup SL(2, ℝ)} (hp : IsUniformization Δ p) :
    ∃ r > 0, ∀ z w : ℍ, dist z w < r → p z = p w → z = w := by
  have h : ∀ z : ℍ, ∃ r > 0, InjOn p (Metric.ball z (2 * r)) := fun z => by
    obtain ⟨U, hU, hzU, hinj⟩ := hp.2.2.1.isLocallyInjective z
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z hzU
    exact ⟨r / 2, half_pos hr, hinj.mono (by rwa [mul_div_cancel₀ _ two_ne_zero])⟩
  choose r hr hinj using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z => p '' Metric.ball z (r z))
    (fun z => hp.2.2.1.isOpenMap _ Metric.isOpen_ball) fun s _ => by
      obtain ⟨z, rfl⟩ := hp.2.1.surjective s
      exact mem_iUnion.2 ⟨z, z, Metric.mem_ball_self (hr z), rfl⟩
  obtain ⟨ε, hε, hεr⟩ : ∃ ε > 0, ∀ z ∈ t, ε ≤ r z := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨z, hz, hmin⟩ := t.exists_min_image r hne
      exact ⟨r z, hr z, hmin⟩
  refine ⟨ε, hε, fun z w hzw he => ?_⟩
  obtain ⟨y, hy, x, hx, hxz⟩ := mem_iUnion₂.1 (ht (mem_univ (p z)))
  obtain ⟨g, hg, rfl⟩ := (hp.2.2.2 z x).1 hxz.symm
  have h1 : dist (g • z) y < r y := hx
  have h2 : dist (g • w) y < 2 * r y := by
    have h3 := dist_triangle (g • w) (g • z) y
    rw [dist_smul, dist_comm w z] at h3
    linarith [hεr y hy]
  refine MulAction.injective g (hinj y (by rw [Metric.mem_ball]; linarith [hr y]) h2 ?_)
  rw [hp.apply_smul hg, hp.apply_smul hg, he]

/-- **A closed hyperbolic surface has no parabolic deck transformations.** -/
theorem two_lt_abs_trace [CompactSpace S] (hp : IsFiniteAreaUniformization p) {M : SL(2, ℝ)}
    (hM : M ∈ deckGroup p) : M = 1 ∨ M = -1 ∨ 2 < |M 0 0 + M 1 1| := by
  obtain ⟨⟨Δ, hΔ⟩, -⟩ := hp
  by_contra! h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨r, hr, hinj⟩ := exists_pos_forall_eq hΔ
  have h4 : sInf (range fun z : ℍ => dist z (M • z)) < r := by
    rw [sInf_range_dist_smul, max_eq_left (by linarith), Real.arcosh_zero, mul_zero]
    exact hr
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_csInf_lt (range_nonempty _) h4
  rcases sl2_eq_one_or_neg_one_of_isLocalHomeomorph p hΔ.2.2.1 M hM z
    (hinj z _ hz (hM z).symm).symm with h5 | h5
  · exact h1 h5
  · exact h2 h5

/-- Two matrices with the same action are equal up to sign. -/
theorem eq_or_eq_neg_of_smul {A B : SL(2, ℝ)} (h : ∀ z : ℍ, A • z = B • z) : A = B ∨ A = -B := by
  have h1 : ∀ z : ℍ, (B⁻¹ * A) • z = z := fun z => by rw [mul_smul, h, inv_smul_smul]
  rcases sl2_eq_one_or_neg_one_of_isLocalHomeomorph id (Homeomorph.refl ℍ).isLocalHomeomorph
    (B⁻¹ * A) h1 I (h1 I) with h2 | h2
  · exact .inl (inv_mul_eq_one.1 h2).symm
  · exact .inr (by rw [inv_mul_eq_iff_eq_mul] at h2; rw [h2, mul_neg, mul_one])

/-- The trace of the opposite matrix. -/
theorem trace_neg (A : SL(2, ℝ)) : (-A) 0 0 + (-A) 1 1 = -(A 0 0 + A 1 1) := by
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Matrix.neg_apply, neg_add]

/-- The identity of traces that determines the sign of the trace of a product. -/
theorem trace_mul_add (A B : SL(2, ℝ)) : ((A * B) 0 0 + (A * B) 1 1) +
    ((A⁻¹ * B) 0 0 + (A⁻¹ * B) 1 1) = (A 0 0 + A 1 1) * (B 0 0 + B 1 1) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv]
  simp only [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- A number known up to sign is determined by a sum that is nearly right. -/
theorem eq_of_abs_eq {u u' v v' m : ℝ} (h : u' + v' = m) (hu : |u'| = |u|) (hv : |v'| = |v|)
    (hm : |m - u - v| < 1) (h2u : 2 ≤ |u|) (h2m : 2 ≤ |m|) : u' = u := by
  rcases abs_eq_abs.1 hu with h1 | h1
  · exact h1
  · exfalso
    rcases abs_eq_abs.1 hv with h3 | h3
    · have : m - u - v = -(2 * u) := by linarith
      rw [this, abs_neg, abs_mul, abs_two] at hm
      linarith
    · have : m - u - v = 2 * m := by linarith
      rw [this, abs_mul, abs_two] at hm
      linarith

/-! ### Deformations of the deck group -/

/-- A projection composed with a Möbius map uniformises with finite area. -/
theorem comp_smul (hp : IsFiniteAreaUniformization p) (h : SL(2, ℝ)) :
    IsFiniteAreaUniformization (p ∘ IsometryEquiv.constSMul h) := by
  obtain ⟨⟨Δ, hΔ⟩, D, hD, hv⟩ := id hp
  refine ⟨⟨_, Hyperbolic.AnnulusDegeneration.isUniformization_comp_smul hΔ h⟩,
    (fun z : ℍ => h⁻¹ • z) '' D, ?_, ?_⟩
  · rw [Set.image_image, ← hD]
    exact Set.image_congr fun z _ => congrArg p (smul_inv_smul h z)
  · change MeasureTheory.volume _ < ⊤
    rw [Set.image_smul, MeasureTheory.measure_smul]
    exact hv

/-- It gives the same point of the Teichmüller space. -/
theorem mk_comp_smul (hp : IsFiniteAreaUniformization p) (h : SL(2, ℝ)) :
    FiniteAreaSpace.mk _ (comp_smul hp h) = FiniteAreaSpace.mk p hp :=
  Quot.sound ⟨Homeomorph.refl S, IsometryEquiv.constSMul h, isotopicB_refl, rfl⟩

/-- The map `ρ` is a deformation of the deck group of `p` to the metric `x`: over the surface there
is a homeomorphism of the plane, from the projection `p` to one of the class `x`, that carries each
deck transformation `M` to `ρ M`. -/
def IsDeformation (p : ℍ → S) (x : FiniteAreaSpace S) (ρ : deckGroup p → SL(2, ℝ)) : Prop :=
  ∃ (p' : ℍ → S) (hp' : IsFiniteAreaUniformization p') (φ : ℍ ≃ₜ ℍ),
    FiniteAreaSpace.mk p' hp' = x ∧ (∀ z, p' (φ z) = p z) ∧
      ∀ (M : deckGroup p) (z : ℍ), φ (M • z) = ρ M • φ z

/-- The group of `p` itself is the trivial deformation. -/
theorem isDeformation_coe (hp : IsFiniteAreaUniformization p) :
    IsDeformation p (FiniteAreaSpace.mk p hp) (↑) :=
  ⟨p, hp, Homeomorph.refl ℍ, rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- **Every point of the Teichmüller space is a deformation of the group of `p`.** -/
theorem exists_isDeformation (hp : IsFiniteAreaUniformization p) (x : FiniteAreaSpace S) :
    ∃ ρ, IsDeformation p x ρ := by
  induction x using Quot.ind with | mk p' =>
  obtain ⟨p', hp'⟩ := p'
  obtain ⟨⟨Δ, hΔ⟩, -⟩ := hp
  obtain ⟨⟨Δ', hΔ'⟩, -⟩ := id hp'
  have hcov := isCoveringMap_of_orbits Δ' p' hΔ'.2.1 hΔ'.2.2.1 hΔ'.2.2.2
  obtain ⟨w, hw⟩ := hΔ'.2.1.surjective (p I)
  obtain ⟨φ, hφ, -⟩ := IsCoveringMap.exists_homeomorph_of_simplyConnected
    (isCoveringMap_of_orbits Δ p hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2) hcov I w hw.symm
  replace hφ : ∀ z, p' (φ z) = p z := congrFun hφ
  have h : ∀ M : deckGroup p, ∃ A : SL(2, ℝ), ∀ z, φ (M • z) = A • φ z := fun M => by
    obtain ⟨A, hA, hAI⟩ := (hΔ'.2.2.2 (φ I) (φ (M • I))).1
      ((hφ _).trans ((M.2 I).symm.trans (hφ _).symm))
    refine ⟨A, congrFun (hcov.eq_of_comp_eq (φ.continuous.comp (continuous_const_smul M.1))
      ((continuous_const_smul A).comp φ.continuous) (funext fun z => ?_) I hAI.symm)⟩
    exact (hφ _).trans ((M.2 z).trans ((hφ z).symm.trans (hΔ'.apply_smul hA _).symm))
  choose ρ hρ using h
  exact ⟨ρ, p', hp', φ, rfl, hφ, hρ⟩

namespace IsDeformation

variable {x : FiniteAreaSpace S} {ρ : deckGroup p → SL(2, ℝ)}

omit [TopologicalSpace S] in
/-- The matrices of a deformation are deck transformations of the other metric. -/
theorem mem_deckGroup {φ : ℍ ≃ₜ ℍ} (hφ : ∀ z, p' (φ z) = p z)
    (hρ : ∀ (M : deckGroup p) (z : ℍ), φ (M • z) = ρ M • φ z) (M : deckGroup p) :
    ρ M ∈ deckGroup p' := fun z => by
  obtain ⟨w, rfl⟩ := φ.surjective z
  rw [← hρ, hφ, hφ]
  exact M.2 w

/-- These matrices are not elliptic. -/
theorem two_le_abs_trace (hρ : IsDeformation p x ρ) (M : deckGroup p) :
    2 ≤ |(ρ M) 0 0 + (ρ M) 1 1| := by
  obtain ⟨p', ⟨⟨Δ', hΔ'⟩, -⟩, φ, -, hφ, hρ⟩ := hρ
  nlinarith [four_le_sq_trace hΔ'.2.2.1 (mem_deckGroup hφ hρ M), sq_abs ((ρ M) 0 0 + (ρ M) 1 1),
    abs_nonneg ((ρ M) 0 0 + (ρ M) 1 1)]

/-- **Lengths and traces.**  The length of a closed curve, for each metric, from the matrix of the
deck transformation along it. -/
theorem two_cosh_lengthFunction [T2Space S] (hρ : IsDeformation p x ρ) {c : C(Circle, S)}
    {l : C(ℝ, ℍ)} (hl : ∀ s : ℝ, p (l s) = c (Circle.exp (2 * Real.pi * s))) {M : deckGroup p}
    (hM : M • l 0 = l 1) :
    2 * Real.cosh (FiniteAreaSpace.lengthFunction c x / 2) = |(ρ M) 0 0 + (ρ M) 1 1| := by
  have h2 := hρ.two_le_abs_trace M
  obtain ⟨p', hp', φ, rfl, hφ, hρ⟩ := hρ
  obtain ⟨⟨Δ', hΔ'⟩, -⟩ := id hp'
  rw [FiniteAreaSpace.lengthFunction_mk (isUniformization_deckGroup hΔ') hp' (c := c)
    (l := ⟨fun s => φ (l s), by fun_prop⟩) (fun s => (hφ _).trans (hl s))
    (mem_deckGroup hφ hρ M) (by simp only [ContinuousMap.coe_mk]; rw [← hρ, hM]),
    mul_div_cancel_left₀ _ two_ne_zero, Real.cosh_arcosh (le_max_left _ _),
    max_eq_right (by linarith), mul_div_cancel₀ _ two_ne_zero]

/-- The frame of the other metric may be changed by a matrix. -/
theorem conj (hρ : IsDeformation p x ρ) (h : SL(2, ℝ)) :
    IsDeformation p x fun M => h * ρ M * h⁻¹ := by
  obtain ⟨p', hp', φ, hx, hφ, hM⟩ := hρ
  refine ⟨_, comp_smul hp' h⁻¹, φ.trans (Homeomorph.smul h), (mk_comp_smul hp' h⁻¹).trans hx,
    fun z => ?_, fun M z => ?_⟩
  · rw [← hφ]
    exact congrArg p' (inv_smul_smul h (φ z))
  · change h • φ (M • z) = (h * ρ M * h⁻¹) • h • φ z
    rw [hM, mul_smul, mul_smul, inv_smul_smul]

/-- The other metric may be read in the other orientation. -/
theorem mirror (hρ : IsDeformation p x ρ) : IsDeformation p x fun M => mirrorConj (ρ M) := by
  obtain ⟨p', hp', φ, hx, hφ, hM⟩ := hρ
  refine ⟨_, hp'.comp_mirror, φ.trans mirrorHomeomorph, ?_, fun z => ?_, fun M z => ?_⟩
  · exact (FiniteAreaSpace.mk_comp_mirror hp').trans hx
  · rw [← hφ]
    exact congrArg p' (mirror_mirror (φ z))
  · change Teichmuller.mirror (φ (M • z)) = mirrorConj (ρ M) • Teichmuller.mirror (φ z)
    rw [hM, mirror_smul]

/-- Where the traces are nearly right a deformation respects a product. -/
theorem map_mul (hρ : IsDeformation p x ρ) {N N' : deckGroup p}
    (h : |((ρ N) 0 0 + (ρ N) 1 1) * ((ρ N') 0 0 + (ρ N') 1 1) -
      ((ρ (N * N')) 0 0 + (ρ (N * N')) 1 1) - ((ρ (N⁻¹ * N')) 0 0 + (ρ (N⁻¹ * N')) 1 1)| < 1) :
    ρ (N * N') = ρ N * ρ N' := by
  have h2 := hρ.two_le_abs_trace
  obtain ⟨p', hp', φ, -, hφ, hM⟩ := hρ
  have h3 : ρ (N * N') = ρ N * ρ N' ∨ ρ (N * N') = -(ρ N * ρ N') :=
    eq_or_eq_neg_of_smul fun z => by
      obtain ⟨w, rfl⟩ := φ.surjective z
      rw [← hM, mul_smul, mul_smul, ← hM, hM N]
  have h4 : (ρ N)⁻¹ * ρ N' = ρ (N⁻¹ * N') ∨ (ρ N)⁻¹ * ρ N' = -ρ (N⁻¹ * N') :=
    eq_or_eq_neg_of_smul fun z => by
      obtain ⟨w, rfl⟩ := φ.surjective z
      rw [← hM, mul_smul, mul_smul, ← hM, inv_smul_eq_iff, ← hM N, smul_inv_smul]
  refine h3.resolve_right fun h5 => ?_
  have h6 := eq_of_abs_eq (trace_mul_add (ρ N) (ρ N'))
    (u := (ρ (N * N')) 0 0 + (ρ (N * N')) 1 1) (v := (ρ (N⁻¹ * N')) 0 0 + (ρ (N⁻¹ * N')) 1 1)
    (by rw [h5, trace_neg, abs_neg])
    (by rcases h4 with h4 | h4 <;> rw [h4]; rw [trace_neg, abs_neg]) h (h2 _)
    (by rw [abs_mul]; nlinarith [h2 N, h2 N'])
  have h7 := h2 (N * N')
  rw [h5, trace_neg] at h6 h7
  rw [show (ρ N * ρ N') 0 0 + (ρ N * ρ N') 1 1 = 0 by linarith, neg_zero, abs_zero] at h7
  linarith

/-- The signs of the matrices may be chosen, and with them those of the traces. -/
theorem exists_trace_eq (hρ : IsDeformation p x ρ) {t : deckGroup p → ℝ}
    (ht : ∀ M, |(ρ M) 0 0 + (ρ M) 1 1| = |t M|) :
    ∃ ρ', IsDeformation p x ρ' ∧ ∀ M, (ρ' M) 0 0 + (ρ' M) 1 1 = t M := by
  have h1 : ∀ M, ∃ A : SL(2, ℝ), (∀ z : ℍ, A • z = ρ M • z) ∧ A 0 0 + A 1 1 = t M := fun M => by
    rcases abs_eq_abs.1 (ht M) with h | h
    · exact ⟨ρ M, fun _ => rfl, h⟩
    · exact ⟨-ρ M, neg_smul_eq _, by rw [trace_neg, h, neg_neg]⟩
  choose ρ' h2 h3 using h1
  obtain ⟨p', hp', φ, hy, hφ, h⟩ := hρ
  exact ⟨ρ', ⟨p', hp', φ, hy, hφ, fun M z => (h M z).trans (h2 M _).symm⟩, h3⟩

end IsDeformation

/-! ### Matrices from traces -/

/-- The upper left entry of `N` from the traces `s` of `N` and `t` of `diag (a, a⁻¹) * N`. -/
def corner (a s t : ℝ) : ℝ := (t - a⁻¹ * s) / (a - a⁻¹)

/-- The denominator of `corner` does not vanish. -/
theorem sub_inv_ne_zero {a : ℝ} (ha : 1 < a) : a - a⁻¹ ≠ 0 :=
  (sub_pos.2 ((inv_lt_one_of_one_lt₀ ha).trans ha)).ne'

/-- The trace of a product with a diagonal matrix. -/
theorem trace_slDilation_mul {a : ℝ} (ha : a ≠ 0) (N : SL(2, ℝ)) :
    (slDilation a ha * N) 0 0 + (slDilation a ha * N) 1 1 = a * N 0 0 + a⁻¹ * N 1 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [slDilation, Matrix.mul_apply, Fin.sum_univ_two]

/-- The upper left entry. -/
theorem corner_eq {a : ℝ} (ha : 1 < a) {D : SL(2, ℝ)} (hD : D = slDilation a (by positivity))
    (N : SL(2, ℝ)) : corner a (N 0 0 + N 1 1) ((D * N) 0 0 + (D * N) 1 1) = N 0 0 := by
  rw [hD, trace_slDilation_mul, corner, div_eq_iff (sub_inv_ne_zero ha)]
  ring

/-- The matrix `N` with the traces `s₀`, `s₁`, `s₂`, `s₃` of `N`, `D * N`, `B * N` and
`D * (B * N)`, where `D = diag (a, a⁻¹)` and `B` has the diagonal entries `α`, `δ` and the upper
right entry `b`. -/
def recover (a α δ b s₀ s₁ s₂ s₃ : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![corner a s₀ s₁, (s₂ - corner a s₂ s₃ - δ * (s₀ - corner a s₀ s₁)) / ((α * δ - 1) / b)],
    ![(corner a s₂ s₃ - α * corner a s₀ s₁) / b, s₀ - corner a s₀ s₁]]

/-- **A matrix is recovered from four traces.** -/
theorem recover_eq {a : ℝ} (ha : 1 < a) {D B : SL(2, ℝ)} (hD : D = slDilation a (by positivity))
    (hb : B 0 1 ≠ 0) (hB : B 0 0 * B 1 1 ≠ 1) (N : SL(2, ℝ)) :
    recover a (B 0 0) (B 1 1) (B 0 1) (N 0 0 + N 1 1) ((D * N) 0 0 + (D * N) 1 1)
      ((B * N) 0 0 + (B * N) 1 1) ((D * (B * N)) 0 0 + (D * (B * N)) 1 1) = fun i j => N i j := by
  have hdet := sl2_det B
  have h2 : (B 0 0 * B 1 1 - 1) / B 0 1 = B 1 0 := by
    rw [div_eq_iff hb]
    linarith
  have hc : B 1 0 ≠ 0 := h2 ▸ div_ne_zero (sub_ne_zero.2 hB) hb
  rw [recover, corner_eq ha hD, corner_eq ha hD, h2, Matrix.SpecialLinearGroup.coe_mul]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp
  · field_simp

/-- Conjugation keeps the trace. -/
theorem trace_conj (h M : SL(2, ℝ)) :
    (h * M * h⁻¹) 0 0 + (h * M * h⁻¹) 1 1 = M 0 0 + M 1 1 := by
  rw [← Matrix.trace_fin_two, ← Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_mul]

/-- A matrix of trace `a + a⁻¹` in the frame of its eigenvectors. -/
theorem exists_conj_eq {A : SL(2, ℝ)} {a : ℝ} (ha : 1 < a) (hA : A 0 0 + A 1 1 = a + a⁻¹) :
    ∃ h : SL(2, ℝ), h * A * h⁻¹ = slDilation a (by positivity) := by
  have ha0 : 0 < a := by positivity
  have hai : 0 < a⁻¹ := by positivity
  have hmul : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0.ne'
  have h4 : 4 < (A 0 0 + A 1 1) ^ 2 := by
    rw [hA]
    nlinarith [sq_pos_of_ne_zero (sub_inv_ne_zero ha)]
  obtain ⟨h, b, hb, hb1, rfl⟩ := exists_conj_slDilation A h4
  have htr : b + b⁻¹ = a + a⁻¹ := by
    rw [← hA, trace_conj]
    rfl
  have hroot : (b - a) * (b - a⁻¹) = 0 := by
    field_simp at htr ⊢
    linear_combination htr
  rcases mul_eq_zero.1 hroot with h1 | h1
  · obtain rfl := sub_eq_zero.1 h1
    exact ⟨h⁻¹, by group⟩
  · obtain rfl := sub_eq_zero.1 h1
    refine ⟨slHalfTurn * h⁻¹, ?_⟩
    have : slHalfTurn * h⁻¹ * (h * slDilation a⁻¹ hb * h⁻¹) * (slHalfTurn * h⁻¹)⁻¹ =
        slHalfTurn * slDilation a⁻¹ hb * slHalfTurn⁻¹ := by group
    rw [this, mul_inv_eq_iff_eq_mul]
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [slHalfTurn, slDilation, Matrix.mul_apply, Fin.sum_univ_two]

/-- **A normal frame.**  The frame of the other metric may be chosen so that the matrix of `D` is
diagonal and the matrix of `B` has a given upper right entry. -/
theorem IsDeformation.exists_frame {x : FiniteAreaSpace S} {ρ : deckGroup p → SL(2, ℝ)}
    (hρ : IsDeformation p x ρ) {D B : deckGroup p} {a b : ℝ} (ha : 1 < a)
    (hD : (ρ D) 0 0 + (ρ D) 1 1 = a + a⁻¹) (hb : b ≠ 0)
    (hB : corner a ((ρ B) 0 0 + (ρ B) 1 1) ((ρ D * ρ B) 0 0 + (ρ D * ρ B) 1 1) *
      ((ρ B) 0 0 + (ρ B) 1 1 -
        corner a ((ρ B) 0 0 + (ρ B) 1 1) ((ρ D * ρ B) 0 0 + (ρ D * ρ B) 1 1)) ≠ 1) :
    ∃ ρ', IsDeformation p x ρ' ∧ (∀ M, (ρ' M) 0 0 + (ρ' M) 1 1 = (ρ M) 0 0 + (ρ M) 1 1) ∧
      ρ' D = slDilation a (by positivity) ∧ (ρ' B) 0 1 = b := by
  have ha0 : 0 < a := by positivity
  obtain ⟨h, hh⟩ := exists_conj_eq ha hD
  set B' := h * ρ B * h⁻¹ with hB'
  have hDB : (ρ D * ρ B) 0 0 + (ρ D * ρ B) 1 1 =
      (slDilation a ha0.ne' * B') 0 0 + (slDilation a ha0.ne' * B') 1 1 := by
    rw [← trace_conj h, ← hh, hB']
    group
  rw [hDB, ← trace_conj h (ρ B), ← hB', corner_eq ha rfl, add_sub_cancel_left] at hB
  have hβ : B' 0 1 ≠ 0 := fun h0 => hB (by have := sl2_det B'; rw [h0] at this; linarith)
  set s := √|B' 0 1 / b| with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (abs_pos.2 (div_ne_zero hβ hb))
  have hs2 : s ^ 2 = |B' 0 1 / b| := Real.sq_sqrt (abs_nonneg _)
  set d : SL(2, ℝ) := slDilation s⁻¹ (inv_ne_zero hs0.ne') with hd
  have hdD : d * slDilation a ha0.ne' * d⁻¹ = slDilation a ha0.ne' := by
    rw [mul_inv_eq_iff_eq_mul]
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [d, slDilation, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hdB : (d * B' * d⁻¹) 0 1 = B' 0 1 / s ^ 2 := by
    obtain ⟨X, hX⟩ : ∃ X, X = d * B' * d⁻¹ := ⟨_, rfl⟩
    have h1 := congrArg (fun M : SL(2, ℝ) => M 0 1) (eq_mul_inv_iff_mul_eq.1 hX)
    simp only [Matrix.SpecialLinearGroup.coe_mul] at h1
    simp [d, slDilation, Matrix.mul_apply, Fin.sum_univ_two] at h1
    rw [← hX, eq_div_iff (by positivity)]
    field_simp at h1
    linear_combination h1
  have hρ' := (hρ.conj h).conj d
  have ht : ∀ M, (d * (h * ρ M * h⁻¹) * d⁻¹) 0 0 + (d * (h * ρ M * h⁻¹) * d⁻¹) 1 1 =
      (ρ M) 0 0 + (ρ M) 1 1 := fun M => by rw [trace_conj, trace_conj]
  rcases (div_ne_zero hβ hb).lt_or_gt with hneg | hpos
  · refine ⟨_, hρ'.mirror, fun M => ?_, ?_, ?_⟩
    · rw [← ht M]
      simp [mirrorConj]
    · rw [hh, hdD]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mirrorConj, slDilation]
    · change -(d * B' * d⁻¹) 0 1 = b
      rw [hdB, hs2, abs_of_neg hneg]
      field_simp
  · refine ⟨_, hρ', ht, by rw [hh, hdD], ?_⟩
    rw [hdB, hs2, abs_of_pos hpos]
    field_simp

end FurtherNotions.Fricke
