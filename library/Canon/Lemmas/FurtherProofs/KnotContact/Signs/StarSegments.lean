/-
Two stars with the same pieces are joined by stars.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Spaces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignCalculus
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarCalculus
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Scale

/-!
# Segments of stars

Two stars with the same centre, the same pieces and the same places are joined by a segment of
stars.  So they have the same sign when all these stars are framed.

## Main results

* `KnotContact.DiscProblem.IsStar.segment`
* `KnotContact.DiscProblem.IsStar.hasSign_of_isStar`

Role: lemma.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

private theorem norm_between_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u v w : V}
    {a d η : ℝ} (hd : 0 ≤ d) (ha : a ∈ Icc (0 : ℝ) 1) (hu : d * ‖u - w‖ ≤ η)
    (hv : d * ‖v - w‖ ≤ η) : d * ‖(1 - a) • u + a • v - w‖ ≤ η := by
  have h1 : (1 - a) • u + a • v - w = (1 - a) • (u - w) + a • (v - w) := by module
  have h2 := norm_add_le ((1 - a) • (u - w)) (a • (v - w))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ha.2), Real.norm_of_nonneg ha.1] at h2
  rw [h1]
  have h3 := mul_le_mul_of_nonneg_left h2 hd
  nlinarith [ha.1, ha.2, mul_le_mul_of_nonneg_left hu (sub_nonneg.2 ha.2),
    mul_le_mul_of_nonneg_left hv ha.1]

namespace DiscProblem

variable {P : DiscProblem} {top : EndOperator} {C : Fin P.arity → EndOperator} {n m l : ℕ}
  {Q : Fin n → (ℂ → Vec) → ℝ} {X : Finset ℂ} {Z : Fin P.arity → EndProblem}
  {y lam ρ : Fin P.arity → ℝ} {Λ η : ℝ} {F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
  {B B' : ℂ → Vec →L[ℝ] Vec} {ψ ψ' : Fin m → ℂ → Vec} {q q' : Fin l → (ℂ → Vec) → ℝ}
  {eU eU' : Fin P.unknowns ⊕ₗ (Σₗ i, Fin (Z i).unknowns) ≃o Fin m}
  {eQ eQ' : Fin n ⊕ₗ (Σₗ i, Fin (Z i).equations) ≃o Fin l}

/-- **Segments** between stars with the same pieces at the same places consist of stars. -/
theorem IsStar.segment (hX : X.Nonempty) (h : P.IsStar X Q Z y lam ρ Λ η ⟨F, B, m, ψ, l, q⟩ eU eQ)
    (h' : P.IsStar X Q Z y lam ρ Λ η ⟨F', B', m, ψ', l, q'⟩ eU' eQ') (hF : Differentiable ℝ F)
    (hF' : Differentiable ℝ F') {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    P.IsStar X Q Z y lam ρ Λ η ⟨fun s => (1 - a) • F s + a • F' s,
      fun z => (1 - a) • B z + a • B' z, m, fun j z => (1 - a) • ψ j z + a • ψ' j z, l, q⟩
      eU eQ := by
  obtain rfl : eU' = eU := Subsingleton.elim _ _
  have hone {V : Type} [AddCommGroup V] [Module ℝ V] {u v w : V} (hu : u = w) (hv : v = w) :
      (1 - a) • u + a • v = w := by
    rw [hu, hv, Convex.combo_self (sub_add_cancel 1 a)]
  refine ⟨h.lam_pos, h.inner, h.outer, ⟨fun s hs => ?_, fun s hs => ?_, fun z hz =>
      norm_between_le (ScaledHalfPlane.scale_pos hX hz.2).le ha (h.isClose.potential z hz)
        (h'.isClose.potential z hz)⟩,
    fun i s hs => hone (h.frame_eq i s hs) (h'.frame_eq i s hs),
    fun i z hz hs => hone (h.potential_eq i z hz hs) (h'.potential_eq i z hz hs), fun j z => ?_,
    fun j z hz => hone (h.image_eq_zero j z hz) (h'.image_eq_zero j z hz),
    fun i k z => hone (h.image_eq i k z) (h'.image_eq i k z), h.form_eq, h.form_eq_piece⟩
  · have := norm_between_le zero_le_one ha ((one_mul _).trans_le (h.isClose.frame s hs))
      ((one_mul _).trans_le (h'.isClose.frame s hs))
    rwa [one_mul] at this
  · have h1 : HasDerivAt (fun s => (1 - a) • F s + a • F' s)
        ((1 - a) • deriv F s + a • deriv F' s) s :=
      ((hF s).hasDerivAt.fun_const_smul _).fun_add ((hF' s).hasDerivAt.fun_const_smul _)
    rw [h1.deriv]
    exact norm_between_le (ScaledHalfPlane.scale_pos hX hs.2).le ha (h.isClose.deriv s hs)
      (h'.isClose.deriv s hs)
  · have := norm_between_le zero_le_one ha ((one_mul _).trans_le (h.norm_image_sub_le j z))
      ((one_mul _).trans_le (h'.norm_image_sub_le j z))
    rwa [one_mul] at this

/-- **Stars with the same pieces** at the same places have the same sign. -/
theorem IsStar.hasSign_of_isStar {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r : Fin P.arity → Vec} {A : ℝ} {σ : ℤˣ} (𝓡 : EndRealisation top P.radial W E)
    (htop : top.IsFramed P.radial) (hends : P.HasEnds top C) (hQ : P.IsFramedBy Q)
    (hX : P.IsMarkedBy X) (hA : IsTameFrame X A P.frame) (hη : 4 * A * η < 1) (hΛ : 0 ≤ Λ)
    (hZ : ∀ i, (Z i).IsComparable (C i) (r i))
    (hframed : ∀ (R : EndProblem) (eU) (eQ), R.IsOver top →
      (∀ j, R.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
        P.IsStar X Q Z y lam ρ Λ η R eU eQ → R.IsFramed P.radial)
    {R R' : EndProblem} {eU : Fin P.unknowns ⊕ₗ (Σₗ i, Fin (Z i).unknowns) ≃o Fin R.unknowns}
    {eQ : Fin n ⊕ₗ (Σₗ i, Fin (Z i).equations) ≃o Fin R.equations}
    {eU' : Fin P.unknowns ⊕ₗ (Σₗ i, Fin (Z i).unknowns) ≃o Fin R'.unknowns}
    {eQ' : Fin n ⊕ₗ (Σₗ i, Fin (Z i).equations) ≃o Fin R'.equations}
    (hR : R.IsOver top) (hR' : R'.IsOver top)
    (hi : ∀ j, R.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ))
    (hi' : ∀ j, R'.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ))
    (h : P.IsStar X Q Z y lam ρ Λ η R eU eQ) (h' : P.IsStar X Q Z y lam ρ Λ η R' eU' eQ')
    (hs : R.HasSign top P.radial σ) : R'.HasSign top P.radial σ := by
  obtain ⟨F, B, m, ψ, l, q⟩ := R
  obtain ⟨F', B', m', ψ', l', q'⟩ := R'
  obtain rfl : m = m' := Fin.equiv_iff_eq.1 ⟨eU.symm.toEquiv.trans eU'.toEquiv⟩
  obtain rfl : l = l' := Fin.equiv_iff_eq.1 ⟨eQ.symm.toEquiv.trans eQ'.toEquiv⟩
  obtain rfl : eU' = eU := Subsingleton.elim _ _
  obtain rfl : eQ' = eQ := Subsingleton.elim _ _
  obtain rfl : q' = q := by
    funext i ξ
    obtain ⟨i | ⟨i, k⟩, rfl⟩ := eQ'.surjective i
    · exact (h'.form_eq i ξ).trans (h.form_eq i ξ).symm
    · exact (h'.form_eq_piece i k ξ).trans (h.form_eq_piece i k ξ).symm
  have ha (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hseg (t : ℝ) := h.segment hX.1.1 h' (hR.contDiff_frame.differentiable (by simp))
    (hR'.contDiff_frame.differentiable (by simp)) (ha t)
  obtain ⟨c, hc⟩ := h.exists_image_far hends fun i => (hZ i).image_far
  obtain ⟨c', hc'⟩ := h'.exists_image_far hends fun i => (hZ i).image_far
  obtain ⟨c₁, hc₁⟩ := hR.eq_top
  obtain ⟨c₂, hc₂⟩ := hR'.eq_top
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hone {V : Type} [AddCommGroup V] [Module ℝ V] {u v w : V} {a : ℝ} (hu : u = w) (hv : v = w) :
      (1 - a) • u + a • v = w := by
    rw [hu, hv, Convex.combo_self (sub_add_cancel 1 a)]
  have hend {V : Type} [AddCommGroup V] [Module ℝ V] (t) (ht : Real.smoothTransition t = 1)
      (u v : V) : (1 - Real.smoothTransition t) • u + Real.smoothTransition t • v = v := by
    rw [ht, sub_self, zero_smul, one_smul, zero_add]
  have hstart {V : Type} [AddCommGroup V] [Module ℝ V] (t) (ht : Real.smoothTransition t = 0)
      (u v : V) : (1 - Real.smoothTransition t) • u + Real.smoothTransition t • v = u := by
    rw [ht, sub_zero, zero_smul, one_smul, add_zero]
  have hcont {ψ : ℂ → Vec} (hψ : ψ ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) :
      ContinuousOn (fun x : ℝ × ℂ => ψ x.2) (univ ×ˢ upperHalf) :=
    (puncturedHalf_elim0 ▸ hψ.2.1).continuousOn.comp continuousOn_snd fun _ h => h.2
  have hFs : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      (1 - Real.smoothTransition x.1) • F x.2 + Real.smoothTransition x.1 • F' x.2 :=
    ((contDiff_const.sub (hst.comp contDiff_fst)).smul (hR.contDiff_frame.comp contDiff_snd)).add
      ((hst.comp contDiff_fst).smul (hR'.contDiff_frame.comp contDiff_snd))
  have hBs : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ =>
      (1 - Real.smoothTransition x.1) • B x.2 + Real.smoothTransition x.1 • B' x.2)
        (univ ×ˢ upperHalf) :=
    ((contDiff_const.sub (hst.comp contDiff_fst)).contDiffOn.smul
      (hR.contDiffOn_potential.comp contDiff_snd.contDiffOn fun _ h => h.2)).add
        ((hst.comp contDiff_fst).contDiffOn.smul
          (hR'.contDiffOn_potential.comp contDiff_snd.contDiffOn fun _ h => h.2))
  have key := EndProblem.HasSign.of_family 𝓡 htop (σ := σ)
    (F := fun t s => (1 - Real.smoothTransition t) • F s + Real.smoothTransition t • F' s)
    (B := fun t z => (1 - Real.smoothTransition t) • B z + Real.smoothTransition t • B' z)
    (ψ := fun t j z => (1 - Real.smoothTransition t) • ψ j z + Real.smoothTransition t • ψ' j z)
    (q := fun _ => q') (ρ := max (max c c') (max c₁ c₂))
    hFs hBs
    (fun j => ((continuous_const.sub (hst.continuous.comp continuous_fst)).continuousOn.smul
      (hcont (hi j))).add ((hst.continuous.comp continuous_fst).continuousOn.smul (hcont (hi' j))))
    (fun t j z hz hzc => hone (hc j z hz ((le_max_left _ _).trans ((le_max_left _ _).trans hzc)))
      (hc' j z hz ((le_max_right _ _).trans ((le_max_left _ _).trans hzc))))
    (fun i => isContinuousForm_const (h.form_mem hQ.2.1 (fun i => (hZ i).isFramed.2.1) i))
    (fun t => ⟨fun s hs => hone
      (hc₁.1 s ((le_max_left _ _).trans ((le_max_right _ _).trans hs)))
      (hc₂.1 s ((le_max_right _ _).trans ((le_max_right _ _).trans hs))), fun z hz hs => hone
      (hc₁.2 z hz ((le_max_left _ _).trans ((le_max_right _ _).trans hs)))
      (hc₂.2 z hz ((le_max_right _ _).trans ((le_max_right _ _).trans hs)))⟩)
    (fun t s => (hseg t).totallyReal hX hA hη hΛ (fun i => (hZ i).isOver.totallyReal) s)
    (fun t _ => hframed _ _ _ ⟨?_, ?_, ?_, ?_⟩ (fun j => ?_) (hseg t)) ?_
  · have e1 : (fun s => (1 - Real.smoothTransition 1) • F s +
      Real.smoothTransition 1 • F' s) = F' :=
      funext fun s => hend 1 Real.smoothTransition.one (F s) (F' s)
    have e2 : (fun z => (1 - Real.smoothTransition 1) • B z +
      Real.smoothTransition 1 • B' z) = B' :=
      funext fun z => hend 1 Real.smoothTransition.one (B z) (B' z)
    have e3 : (fun j z => (1 - Real.smoothTransition 1) • ψ j z +
      Real.smoothTransition 1 • ψ' j z) = ψ' :=
      funext₂ fun j z => hend 1 Real.smoothTransition.one (ψ j z) (ψ' j z)
    rwa [e1, e2, e3] at key
  · exact hFs.comp (f := fun s : ℝ => (t, s)) (contDiff_const.prodMk contDiff_id)
  · exact (hseg t).totallyReal hX hA hη hΛ fun i => (hZ i).isOver.totallyReal
  · exact hBs.comp (f := fun z : ℂ => (t, z)) (contDiff_const.prodMk contDiff_id).contDiffOn
      fun z hz => ⟨mem_univ _, hz⟩
  · exact ⟨max c₁ c₂, fun s hs => hone (hc₁.1 s ((le_max_left _ _).trans hs))
      (hc₂.1 s ((le_max_right _ _).trans hs)), fun z hz hs =>
        hone (hc₁.2 z hz ((le_max_left _ _).trans hs)) (hc₂.2 z hz ((le_max_right _ _).trans hs))⟩
  · exact (discTargetSpace (Fin.elim0 : Fin 0 → ℝ)).add_mem
      (Submodule.smul_mem _ (1 - Real.smoothTransition t) (hi j))
      (Submodule.smul_mem _ (Real.smoothTransition t) (hi' j))
  · have e1 : (fun s => (1 - Real.smoothTransition 0) • F s + Real.smoothTransition 0 • F' s) = F :=
      funext fun s => hstart 0 Real.smoothTransition.zero (F s) (F' s)
    have e2 : (fun z => (1 - Real.smoothTransition 0) • B z + Real.smoothTransition 0 • B' z) = B :=
      funext fun z => hstart 0 Real.smoothTransition.zero (B z) (B' z)
    have e3 : (fun j z => (1 - Real.smoothTransition 0) • ψ j z +
      Real.smoothTransition 0 • ψ' j z) = ψ :=
      funext₂ fun j z => hstart 0 Real.smoothTransition.zero (ψ j z) (ψ' j z)
    rwa [e1, e2, e3]

end DiscProblem

end KnotContact

end
