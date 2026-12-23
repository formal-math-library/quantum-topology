/-
The signs of closed stars.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedGauges
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PointedFraming
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PointedSign

/-!
# The signs of closed stars

A closed star is joined to the one that is cut off far out by stars, all of which are framed.  So it
has the same sign, which is that of its piece up to a constant.

## Main results

* `KnotContact.EndProblem.HasSign.hasClosedSign`: the cut-off is removed.
* `KnotContact.EndOperator.IsNeck.exists_hasGluedSign`: the signs of closed stars.
-/

open Set Filter Topology SingularInstanton
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- A star with another term of order zero, which differs only where it is that of the centre. -/
theorem DiscProblem.IsStar.congr_potential {P : DiscProblem} {X : Finset ℂ} {n m l : ℕ}
    {Q : Fin n → (ℂ → Vec) → ℝ} {Z : Fin P.arity → EndProblem} {y lam ρ : Fin P.arity → ℝ}
    {Λ η : ℝ} {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B B' : ℂ → Vec →L[ℝ] Vec} {ψ : Fin m → ℂ → Vec}
    {q : Fin l → (ℂ → Vec) → ℝ} {eU : Fin P.unknowns ⊕ₗ (Σₗ i, Fin (Z i).unknowns) ≃o Fin m}
    {eQ : Fin n ⊕ₗ (Σₗ i, Fin (Z i).equations) ≃o Fin l}
    (h : P.IsStar X Q Z y lam ρ Λ η ⟨F, B, m, ψ, l, q⟩ eU eQ) (hη : 0 ≤ η)
    (hB : ∀ z ∈ upperHalf, B' z = B z ∨
      B' z = P.potential z ∧ ∀ i, Real.exp Λ * ρ i < ‖z - P.puncture i‖) :
    P.IsStar X Q Z y lam ρ Λ η ⟨F, B', m, ψ, l, q⟩ eU eQ := by
  refine ⟨h.lam_pos, h.inner, h.outer, ⟨h.isClose.frame, h.isClose.deriv, fun z hz => ?_⟩,
    h.frame_eq, fun i z hz hzs => ?_, h.norm_image_sub_le, h.image_eq_zero, h.image_eq, h.form_eq,
    h.form_eq_piece⟩
  · rcases hB z hz.1.2 with h1 | h1
    · exact (congrArg (fun A => ScaledHalfPlane.scale X z * ‖A - P.potential z‖) h1).trans_le
        (h.isClose.potential z hz)
    · refine le_of_eq_of_le ?_ hη
      change ScaledHalfPlane.scale X z * ‖B' z - P.potential z‖ = 0
      rw [h1.1, sub_self, norm_zero, mul_zero]
  · rcases hB z hz with h1 | h1
    · exact h1.trans (h.potential_eq i z hz hzs)
    · exact absurd hzs (h1.2 i).not_ge

/-- Stars that differ in their terms of order zero are joined by stars. -/
theorem DiscProblem.IsStar.segment_potential {P : DiscProblem} {X : Finset ℂ} {n m l : ℕ}
    {Q : Fin n → (ℂ → Vec) → ℝ} {Z : Fin P.arity → EndProblem} {y lam ρ : Fin P.arity → ℝ}
    {Λ η : ℝ} {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B B' : ℂ → Vec →L[ℝ] Vec} {ψ : Fin m → ℂ → Vec}
    {q : Fin l → (ℂ → Vec) → ℝ} {eU : Fin P.unknowns ⊕ₗ (Σₗ i, Fin (Z i).unknowns) ≃o Fin m}
    {eQ : Fin n ⊕ₗ (Σₗ i, Fin (Z i).equations) ≃o Fin l} (hX : X.Nonempty)
    (h : P.IsStar X Q Z y lam ρ Λ η ⟨F, B, m, ψ, l, q⟩ eU eQ)
    (h' : P.IsStar X Q Z y lam ρ Λ η ⟨F, B', m, ψ, l, q⟩ eU eQ) (hF : Differentiable ℝ F) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) :
    P.IsStar X Q Z y lam ρ Λ η ⟨F, fun z => (1 - a) • B z + a • B' z, m, ψ, l, q⟩ eU eQ := by
  have h1 := h.segment hX h' hF hF ha
  have hone {V : Type} [AddCommGroup V] [Module ℝ V] (u : V) : (1 - a) • u + a • u = u :=
    Convex.combo_self (sub_add_cancel 1 a) u
  have e1 : (fun s => (1 - a) • F s + a • F s) = F := funext fun s => hone (F s)
  have e2 : (fun j z => (1 - a) • ψ j z + a • ψ j z) = ψ := funext₂ fun j z => hone (ψ j z)
  rwa [e1, e2] at h1

namespace EndProblem

variable {E : EndProblem} {ρ T δ A M : ℝ} {n : ℕ} {σ : ℤˣ}

/-- The term of order zero before it is cut off. -/
theorem potential_pointed_of_le (E : EndProblem) (hT : 0 < T) {z : ℂ} (hz : ‖z‖ ≤ T) :
    (E.pointed ρ T).potential z = gaugePotential (pointFrame ρ) E.potential z := by
  refine gaugePotential_congr_term (pointFrame ρ)
    (B := fun z => Real.smoothTransition (2 - ‖z‖ / T) • E.potential z) ?_
  have : ‖z‖ / T ≤ 1 := (div_le_one hT).2 hz
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]

/-- **The cut-off is removed** when the problems on the way are pieces in the frame of a boundary
point. -/
theorem HasSign.hasClosedSign (h : (E.pointed (2 * ρ) T).HasSign (pointOperator (2 * ρ))
      (Pi.single 0 1) σ) (hρ : 1 ≤ 2 * ρ) (hT : 0 < T)
    (hF : ∀ s : ℝ, 2 * ρ ≤ |s| → ∀ v, E.frame s v = fun i => (v i : ℂ))
    (hB : E.potential ∈ closedPotentials)
    (hi : ∀ j, E.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) ∧
      ∀ z, E.image j z ≠ 0 → z ∈ upperHalf ∧ ‖z‖ ≤ 2 * ρ)
    (hq : ∀ j, ∃ f : ℂ →₀ (Vec →L[ℝ] ℝ), (∀ z ∈ f.support, z ∈ upperHalf ∧ ‖z‖ ≤ 2 * ρ) ∧
      ∀ ξ, E.form j ξ = f.sum fun z ℓ => ℓ (ξ z)) (hE : E.equations = E.unknowns + 3) (hδ : 0 < δ)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ({ E with
      potential := gaugePotential (pointFrame (2 * ρ)) fun z => (1 - t) •
        Real.smoothTransition (2 - ‖z‖ / T) • E.potential z + t • E.potential z } :
          EndProblem).IsPiece n A M δ) : E.HasClosedSign σ := by
  obtain ⟨Φ, hΦ⟩ := h.1
  obtain ⟨Ψ, hΨ, hΨ1⟩ := hΦ.exists_isClosedGauge (by linarith) hF
  have h0 := h.hasClosedSign_cutOff hρ hT hF hB.1 hi hq hΨ hΨ1
  obtain ⟨Ψ', hΨ'⟩ := hΨ.exists_isClosedFrame
  have hq' (i) : E.form i ∈ discForms (Fin.elim0 : Fin 0 → ℝ) := by
    obtain ⟨f, hf, hq⟩ := hq i
    rw [show E.form i = ∑ z ∈ f.support, fun ξ : ℂ → Vec => f z (ξ z) from funext fun ξ => by
      rw [hq, Finsupp.sum, Finset.sum_apply]]
    exact Submodule.sum_mem _ fun z hz => Submodule.subset_span
      ⟨z, puncturedHalf_elim0 ▸ (hf z hz).1, f z, rfl⟩
  set b := E.potential
  set b' : ℂ → Vec →L[ℝ] Vec := fun z => Real.smoothTransition (2 - ‖z‖ / T) • b z
  have hb' : b' ∈ closedPotentials := mem_closedPotentials_of_far (R := 2 * T)
    (contDiffOn_cutOff hT hB.1) fun z _ hz => by
      have h1 : 2 - ‖z‖ / T ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hT]
        exact hz
      simp only [b', Real.smoothTransition.zero_of_nonpos h1]
      exact zero_smul ℝ (b z)
  have hfam := isClosedFamily_between (hΨ'.gaugePotential_mem hb') (hΨ'.gaugePotential_mem hB)
  have e1 (t : ℝ) : gaugePotential Ψ (fun z => (1 - t) • b' z + t • b z) =
      fun z => (1 - t) • gaugePotential Ψ b' z + t • gaugePotential Ψ b z :=
    funext fun z => gaugePotential_segment Ψ b' b t z
  have hfr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ClosedFrames (E.gaugedBorder Ψ)
      fun z => (1 - t) • gaugePotential Ψ b' z + t • gaugePotential Ψ b z := by
    rw [← e1]
    refine closedFrames_of_isPiece hδ (hp t ht) hρ hF hi hq hE hΨ ?_
    rw [e1]
    exact hfam.mem t ht
  have hS {V : Type} [AddCommGroup V] [Module ℝ V] (u v : V) :
      (1 - (0 : ℝ)) • u + (0 : ℝ) • v = u ∧ (1 - (1 : ℝ)) • u + (1 : ℝ) • v = v :=
    ⟨by module, by module⟩
  have hψ (j) : (fun z => (Ψ z).inverse (E.image j z)) ∈ closedTargets :=
    (hfr 0 (by simp)).1 j
  have hψC (j) : ∃ C : ℝ, ∀ z ∈ upperHalf, (1 + ‖z‖ ^ 2) * ‖(Ψ z).inverse (E.image j z)‖ ≤ C := by
    obtain ⟨-, hs, g, hg, hgf⟩ := hψ j
    exact exists_norm_le_of_form hs.continuousOn hg.continuousOn hgf
  choose C hC using hψC
  have key := HasClosedSign.of_family (s := σ) hfam (ψ := fun _ j z => (Ψ z).inverse (E.image j z))
    (q := fun _ i ξ => E.form i fun z => Ψ z (ξ z)) (M := fun _ => 0) (C := ∑ j, |C j|)
    (fun j => (hψ j).2.1.continuousOn.comp continuousOn_snd fun x hx => hx.2)
    (fun _ _ j z hz => (hC j z hz).trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j))))
    (fun i => isContinuousForm_const (gauge_mem_discForms Ψ (hq' i))) continuousOn_const hfr ?_
  · refine .of_isClosedGauge hB (fun j z hz => ?_) hq' hΨ ?_
    · exact not_imp_comm.1 ((hi j).2 z) fun h => hz h.1
    · exact key.congr fun z _ => (hS _ _).2.symm
  · exact h0.congr fun z _ => (hS _ _).1

/-- Closed stars for weaker bounds. -/
theorem IsClosedStar.mono {Z : EndProblem} {C' : EndOperator} {lam ρ Λ Λ' η η' : ℝ}
    {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec} (h : Z.IsClosedStar C' lam ρ Λ η F B)
    (hΛ : Λ' ≤ Λ) (hη : η ≤ η') : Z.IsClosedStar C' lam ρ Λ' η' F B := by
  have hlam := h.lam_pos
  have hρ : 0 < ρ := (mul_pos (Real.exp_pos Λ) hlam).trans_le h.inner
  have hle := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hΛ) hρ.le
  exact ⟨hlam, (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hΛ) hlam.le).trans h.inner,
    hle.trans h.outer, h.contDiff_frame, h.contDiffOn_potential,
    fun s hs => h.frame_eq s (hs.trans hle), fun z hz hs => h.potential_eq z hz (hs.trans hle),
    h.isClose.mono (fun z hz => (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (neg_le_neg hΛ)) hρ.le).trans_lt hz) hη, h.frame_far, h.potential_far⟩

end EndProblem

namespace EndOperator.IsNeck

variable {C C' : EndOperator} {r : Vec} {R ρ : ℝ} {Θ : ℂ → Vec →L[ℂ] Vec}

/-- **The signs of closed stars** are those of their pieces, up to a constant. -/
theorem exists_hasGluedSign (h : C.IsNeck C' r R ρ Θ) : ∃ κ, C.HasGluedSign C' r R κ := by
  have hρ := h.one_lt
  have hX := isMarkedBy_turned (C' := C') (r := r) (R := R) (ρ := ρ) (Θ := Θ)
  obtain ⟨κ, δ₁, hδ₁, h₁⟩ := h.exists_pointed_hasSign
  obtain ⟨δ₂, hδ₂, h₂⟩ := DiscProblem.exists_isPiece_of_contDiff h.hasIndex h.hasEnds h.isFramedBy
    hX ⟨(pointOperator (2 * ρ)).toProblem, h.isCap_top.isFramed.1, h.isCap_top.isFramed.2.1,
      h.isCap_top.isFramed.2.2.1, 0, fun _ _ => rfl, fun _ _ _ => rfl⟩
  refine ⟨κ * (-1) ^ (C.index * C'.index), min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ N A M => ?_⟩
  obtain ⟨Λ₁, η₁, N₁, hη₁, h₁⟩ := h₁ δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ N A M
  obtain ⟨Λ₂, η₂, N', A', M', hη₂, h₂⟩ := h₂ δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ N A M
  obtain ⟨N₀, hN₀⟩ := h.isFarFrame.exists_isStar h.one_lt h.hasEnds (lt_min hη₁ hη₂)
  set Λ := max (max Λ₁ Λ₂) (Real.log (|A| + 1))
  have hΛ₁ : Λ₁ ≤ Λ := (le_max_left _ _).trans (le_max_left _ _)
  have hΛ₂ : Λ₂ ≤ Λ := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨Λ, min η₁ η₂, lt_min hη₁ hη₂, fun φ Z σ lam ρ' F B hφ hφN hZ hZe hZs hZi hZp hcl hs => ?_⟩
  have hρ' : 0 < ρ' := (mul_pos (Real.exp_pos Λ) hs.lam_pos).trans_le hs.inner
  set T := max (max N₀ N₁) 2
  have hT : 2 ≤ T := le_max_right _ _
  have hst := hN₀ T ((le_max_left _ _).trans (le_max_left _ _)) hs hφN
  have hsign := h₁ φ Z σ lam ρ' F B hφ (hφN.mono (min_le_left _ _)) hZ hZe hZs hZi hZp
    (hcl.mono (fun z hz => ?_) (min_le_left _ _)) (hs.mono hΛ₁ (min_le_left _ _)) T
    ((le_max_right _ _).trans (le_max_left _ _))
  swap
  · have h2 : Real.exp (-Λ₁) * ρ' ≤ lam * ‖z‖ := hz
    refine le_trans ?_ h2
    gcongr
  have hA : A * lam ≤ ρ := by
    have h2 : |A| + 1 ≤ Real.exp Λ := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      exact le_max_right _ _
    have hlam := hs.lam_pos
    calc A * lam ≤ Real.exp Λ * lam := by
          gcongr
          linarith [le_abs_self A]
      _ ≤ 1 * ρ' := (one_mul ρ').symm ▸ hs.inner
      _ ≤ Real.exp Λ * ρ' := by
        gcongr
        linarith [abs_nonneg A]
      _ ≤ ρ := hs.outer.trans h.one_lt.le
  obtain ⟨f, hf, hq⟩ := h.exists_form
  obtain ⟨hi, hq⟩ := hZp.neckStar (F := F) (B := B) hZi hs.lam_pos hA hφ
    (fun z hz => (hφN z).2 (h.image_neck_eq_zero hz))
    (fun j z hz => ⟨(hf j z hz).1, (hf j z hz).2.2⟩) hq
  have hC' := h.isCap_turned.isFramed.2.2.1
  obtain ⟨hEs, hEr, hEB⟩ := hs.reframed (φ := φ) h.isFarFrame (by linarith) hC'
  set E := (Z.neckStar C' φ lam F B).reframed Θ
  set P := C'.turned r R ρ Θ
  -- the star without the cut-off
  have hst' : P.IsStar {0} (fun j ξ => C'.forms j fun z => ξ (invert z)) (fun _ => Z)
      (fun _ => 0) (fun _ => lam) (fun _ => ρ') Λ (min η₁ η₂) { E with
        potential := gaugePotential (pointFrame (2 * ρ)) E.potential } (pairOrder 1 Z.unknowns)
      (pairOrder C'.index Z.equations) := by
    refine DiscProblem.IsStar.congr_potential (B := (E.pointed (2 * ρ) T).potential) hst
      (lt_min hη₁ hη₂).le fun z hz => ?_
    rcases le_total ‖z‖ T with h1 | h1
    · exact .inl (E.potential_pointed_of_le (by linarith) h1).symm
    · refine .inr ⟨gaugePotential_congr_term (pointFrame (2 * ρ)) (gaugePotential_congr_term Θ
        (hs.potential_far z hz (by linarith))), fun i => ?_⟩
      have h2 : ‖z - P.puncture i‖ = ‖z‖ := congrArg norm (sub_zero z)
      rw [h2]
      exact hs.outer.trans_lt (by linarith)
  have hZq : Z.equations = Z.unknowns + C.index :=
    (h.isCap.exists_isGauge_iff hZ.isOver hZ.isFramed).1 hZ.exists_gauge
  have hE : E.equations = E.unknowns + 3 := by
    change C'.index + Z.equations = 1 + Z.unknowns + 3
    linarith [h.index_add]
  have hsign' : E.HasClosedSign (κ * σ) := by
    refine hsign.hasClosedSign (n := N') (A := A') (M := M') (by linarith) (by linarith) hEr hEB
      (fun j => ⟨(hi j).1, fun z hz => ⟨((hi j).2 z hz).1, ((hi j).2 z hz).2.trans (by linarith)⟩⟩)
      (fun j => (hq j).imp fun f hf => ⟨fun z hz => ⟨(hf.1 z hz).1,
        (hf.1 z hz).2.trans (by linarith)⟩, hf.2⟩) hE hδ.1 fun t ht => ?_
    have h3 := (DiscProblem.IsStar.segment_potential (B := (E.pointed (2 * ρ) T).potential) hX.1.1
      hst hst' (hEs.differentiable (by simp)) ht).mono hΛ₂ (min_le_right _ _)
    refine h₂ (fun _ => Z) _ _ _ _ _ _ (fun _ => ⟨hZ.isOver, hZp⟩) hEs ?_ (fun j => (hi j).1)
      (h3.congr_potential hη₂.le fun z _ => .inl (gaugePotential_segment _ _ _ t z))
    exact contDiffOn_gauged (contDiff_pointFrame (by linarith)).contDiffOn
      (fun z _ => bijective_pointFrame z) (((contDiffOn_cutOff (by linarith) hEB.1).const_smul
        (1 - t)).add (hEB.1.const_smul t))
  have key := (EndProblem.hasClosedSign_neckStar_iff (hs.mem_closedPotentials hC')).1
    (hsign'.of_reframed h.isFarFrame (fun j => (hi j).2) hq)
  rwa [hZq, add_mul, ← add_assoc, pow_add, (hZe.add (hZe.mul_right _)).neg_one_pow, one_mul,
    ← mul_assoc, mul_comm _ κ] at key

end EndOperator.IsNeck

end KnotContact

end
