/-
A disc is regular if its linearised equation is onto on the sections that move all ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FreeSections
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.MotionFields
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SolutionSpace
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SymmetrySolutions

/-!
# Regularity without a fixed end

The official problem of a disc moves the finite punctures, not infinity.  An automorphism of the
domain moves infinity, and its velocity solves the linearised equation; so nothing is gained if
infinity moves, too.

## Main results

* `KnotContact.FramedTarget.HasEndSpeeds.sub_mem_sections`: sections that move all ends.
* `KnotContact.FramedTarget.HasEndSpeeds.isRegular_iff`
-/

open Set Filter Topology
open scoped ContDiff
open Complex (I)
open Bornology (cobounded)

noncomputable section

namespace KnotContact

variable {k : ℕ} {x : Fin k → ℝ} {T : FramedTarget} {u top : ℂ → Phase} {L : Set Phase}
  {ends : Fin k → ℂ → Phase} {r : Vec} {κ : Option (Fin k) → ℝ}

/-- The smooth functions that decay exponentially at the end `σ` of the strip. -/
def decayingSpace (σ : ℝ) : Submodule ℝ (ℂ → Vec) where
  carrier := {f | IsExpDecaying σ f ∧ ∃ R, ContDiffOn ℝ ∞ f {w ∈ endStrip | R ≤ σ * w.re}}
  zero_mem' := ⟨isExpDecaying_zero σ, 0, contDiffOn_const⟩
  add_mem' := fun ⟨hf, R, hR⟩ ⟨hg, R', hR'⟩ => ⟨hf.add hg hR hR', max R R',
    (hR.mono fun _ hw => ⟨hw.1, (le_max_left _ _).trans hw.2⟩).add
      (hR'.mono fun _ hw => ⟨hw.1, (le_max_right _ _).trans hw.2⟩)⟩
  smul_mem' := fun c _ ⟨hf, R, hR⟩ => ⟨hf.const_smul hR c, R, hR.const_smul c⟩

theorem exists_contDiffOn_endPoint {ξ : ℂ → Vec} (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf x))
    (e : Option (Fin k)) : ∃ R, ContDiffOn ℝ ∞ (fun w => ξ (endPoint x e w))
      {w ∈ endStrip | R ≤ endSign e * w.re} := by
  obtain ⟨R, hR⟩ := exists_mapsTo_endPoint x e
  exact ⟨R + 1, hξ.comp (contDiff_const.add Complex.contDiff_exp).contDiffOn fun w hw =>
    hR ⟨hw.1, (lt_add_one R).trans_le hw.2⟩⟩

/-- Bounded sections times small functions. -/
theorem IsEndBounded.smul_isExpDecaying {σ R : ℝ} {E : ℂ → Vec} {c : ℂ → ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hE : IsEndBounded σ E) (hc : IsExpDecaying σ c) (hcs : ContDiffOn ℝ ∞ c (stripTail σ R)) :
    IsExpDecaying σ fun w => c w • E w :=
  (hE.clm_comp (ContinuousLinearMap.lsmul ℝ ℂ).flip).clm_apply hσ hc hcs

/-- The velocity along a vector field of the domain. -/
theorem IsDisc.field_fderivWithin (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex)
    (c : ℂ → ℂ) : (T.field x u fun z => fderivWithin ℝ u upperHalf z (c z)) =
      fun z => c z • T.translationField x u z := by
  ext1 z
  rw [FramedTarget.translationField, FramedTarget.field, FramedTarget.field]
  split_ifs with hz
  · exact hT.inverse_frame_mul (hu.fibre_ne_zero z hz) (hu.holomorphic z hz) _
  · rw [smul_zero]

namespace FramedTarget

/-- Smooth velocities that are tangent to the boundary. -/
theorem field_mem_boundarySections (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex)
    {V : ℂ → Phase} (hV : ContDiffOn ℝ ∞ V (puncturedHalf x))
    (hb : ∀ s : ℝ, (∀ i, s ≠ x i) → V s ∈ range (T.boundary (u s))) :
    T.field x u V ∈ T.boundarySections x u := by
  refine ⟨fun z hz => if_neg hz, hT.contDiffOn_field hu.contDiffOn hu.fibre_ne_zero hV,
    fun s hs => ?_⟩
  obtain ⟨e, he⟩ := hb s hs
  have hs' : (s : ℂ) ∈ puncturedHalf x := ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩
  exact ⟨e, (congrArg (T.frame (u s)).inverse he).trans (if_pos hs').symm⟩

namespace HasEndSpeeds

variable (h : T.HasEndSpeeds x u r κ) (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex)

include h hu hT

theorem endVariation_mem (j : Fin (k * 2)) :
    T.endVariation x u j ∈ T.boundarySections x u := by
  obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [endVariation_eq]
  have h1 := (Gluing.contDiff_bump (a := x i)
    (cutoffRadius_pos hu.strictMono.injective)).contDiffOn (s := puncturedHalf x)
  refine field_mem_boundarySections hu hT (h1.smul ?_) fun s hs =>
    (T.boundary (u s)).range.smul_mem _ ?_
  · split_ifs
    exacts [contDiffOn_const.prodMk hu.contDiffOn.snd,
      (contDiffOn_fderivWithin hu.contDiffOn).clm_apply contDiffOn_const]
  · split_ifs
    exacts [h.radial_mem s hs, h.deriv_mem s hs]

end HasEndSpeeds

variable (T u) in
/-- Combinations of the variations at the punctures. -/
def endCombination (x : Fin k → ℝ) (a b : Fin k → ℝ) : ℂ → Vec :=
  ∑ j : Fin (k * 2), (if (j.modNat : ℕ) = 0 then a j.divNat else b j.divNat) • T.endVariation x u j

theorem sum_eq_endCombination (v : Fin (k * 2) → ℝ) : ∑ j, v j • T.endVariation x u j =
    T.endCombination u x (fun i => v (finProdFinEquiv (i, 0))) fun i =>
      v (finProdFinEquiv (i, 1)) := by
  refine Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_
  have hj : finProdFinEquiv (j.divNat, j.modNat) = j := finProdFinEquiv.apply_symm_apply j
  split_ifs with hm
  · rw [← show j.modNat = 0 from Fin.ext hm]
    exact congrArg v hj.symm
  · rw [← show j.modNat = 1 by omega]
    exact congrArg v hj.symm

theorem exists_endCombination_eq (hx : Function.Injective x) (a b : Fin k → ℝ) (i : Fin k) :
    ∃ R, ∀ w : ℂ, R < -1 * w.re → T.endCombination u x a b (x i + Complex.exp w) =
      a i • T.radialField x u (x i + Complex.exp w) +
        b i • T.translationField x u (x i + Complex.exp w) := by
  refine exists_forall_exp (p := fun z => T.endCombination u x a b z = a i • T.radialField x u z +
    b i • T.translationField x u z) ?_
  filter_upwards [Metric.closedBall_mem_nhds (x i : ℂ) (cutoffRadius_pos hx)] with z hz
  rw [endCombination, ← sum_endVariation hx a b (mem_closedBall_iff_norm.1 hz)]
  simp only [Finset.sum_apply, Pi.smul_apply]

theorem exists_endCombination_eq_zero (hx : Function.Injective x) (a b : Fin k → ℝ) :
    ∃ R, ∀ w : ℂ, R < 1 * w.re → T.endCombination u x a b (Complex.exp w) = 0 := by
  refine exists_forall_exp_top (p := fun z => T.endCombination u x a b z = 0) ?_
  filter_upwards [eventually_all.2 fun j : Fin k =>
    tendsto_norm_cobounded_atTop.eventually_ge_atTop (|x j| + 2 * cutoffRadius x)] with z hz
  simp only [endCombination, Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [endVariation_eq_zero hx, smul_zero]
  have h2 := norm_sub_norm_le z (x j.divNat : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  linarith [hz j.divNat]

end FramedTarget

namespace FramedTarget.HasEndSpeeds

variable (h : T.HasEndSpeeds x u r κ) (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex)

include h hu hT

/-- Dilations about a puncture. -/
theorem dilation_mem_decayingSpace (i : Fin k) :
    (fun w => Complex.exp w • T.translationField x u (x i + Complex.exp w) -
      κ (some i) • T.radialField x u (x i + Complex.exp w)) ∈ decayingSpace (-1) := by
  obtain ⟨R, hR⟩ := exists_contDiffOn_end (hu.contDiffOn_translationField hT) i
  obtain ⟨R', hR'⟩ := exists_contDiffOn_end (hu.contDiffOn_radialField hT) i
  refine ⟨?_, max R R', ((Complex.contDiff_exp.contDiffOn.smul hR).mono fun _ hw =>
    ⟨hw.1, (le_max_left _ _).trans hw.2⟩).sub ((hR'.const_smul _).mono fun _ hw =>
      ⟨hw.1, (le_max_right _ _).trans hw.2⟩)⟩
  have h1 := h.decay i
  rw [hu.field_fderivWithin hT] at h1
  simpa using h1

/-- Dilations near infinity. -/
theorem dilation_mem_decayingSpace_top :
    (fun w => Complex.exp w • T.translationField x u (Complex.exp w) - κ none • r) ∈
      decayingSpace 1 := by
  obtain ⟨R, hR⟩ := exists_contDiffOn_top (hu.contDiffOn_translationField hT)
  refine ⟨?_, R, (Complex.contDiff_exp.contDiffOn.smul hR).sub contDiffOn_const⟩
  have h1 := h.decay_top
  rw [scalingField, hu.field_fderivWithin hT] at h1
  exact h1

/-- Translations near infinity. -/
theorem translation_mem_decayingSpace_top :
    (fun w => T.translationField x u (Complex.exp w)) ∈ decayingSpace 1 := by
  obtain ⟨h1, R, hR⟩ := h.dilation_mem_decayingSpace_top hu hT
  have h2 := (h1.isEndBounded (.inl rfl) (hR.mono fun w hw => ⟨hw.1, le_of_lt hw.2⟩)).add
    (isEndBounded_const 1 (κ none • r))
  have h3 : ContDiff ℝ ∞ fun w : ℂ => Complex.exp (-(1 : ℝ) * w) :=
    Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  refine ⟨(h2.smul_isExpDecaying (.inl rfl) (isExpDecaying_cexp (.inl rfl))
    (h3.contDiffOn (s := stripTail 1 0))).congr (R := 0) fun w _ _ => ?_,
    exists_contDiffOn_top (hu.contDiffOn_translationField hT)⟩
  rw [sub_add_cancel, smul_smul, ← Complex.exp_add]
  simp

/-- Velocities of the third kind at a puncture. -/
theorem sq_mem_decayingSpace (i : Fin k) :
    (fun w => Complex.exp w ^ 2 • T.translationField x u (x i + Complex.exp w)) ∈
      decayingSpace (-1) := by
  obtain ⟨h1, R, hR⟩ := h.dilation_mem_decayingSpace hu hT i
  have h2 := (h1.isEndBounded (.inr rfl) (hR.mono fun w hw => ⟨hw.1, le_of_lt hw.2⟩)).add
    ((h.isEndBounded i).clm_comp (κ (some i) • .id ℝ Vec))
  have h3 : ContDiff ℝ ∞ fun w : ℂ => Complex.exp (-(-1 : ℝ) * w) :=
    Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  obtain ⟨R', hR'⟩ := exists_contDiffOn_end (hu.contDiffOn_translationField hT) i
  refine ⟨(h2.smul_isExpDecaying (.inr rfl) (isExpDecaying_cexp (.inr rfl))
    (h3.contDiffOn (s := stripTail (-1) 0))).congr (R := 0) fun w _ _ => ?_,
    R', (Complex.contDiff_exp.pow 2).contDiffOn.smul hR'⟩
  simp [sq, mul_smul]

/-- **Sections that move all ends** are admitted up to the velocity of an automorphism that moves
infinity and the variations at the punctures. -/
theorem sub_mem_sections {η : ℂ → Vec} (hη : η ∈ T.boundarySections x u)
    {a b c : Option (Fin k) → ℝ} (hc : ∀ e, IsExpDecaying (endSign e) fun w => η (endPoint x e w) -
      automorphismField (a e) (b e) (c e) (endPoint x e w) •
        T.translationField x u (endPoint x e w)) :
    η - c none • (fun z => z ^ 2 • T.translationField x u z) -
      T.endCombination u x (fun i => (b (some i) + 2 * (c (some i) - c none) * x i) * κ (some i))
        (fun i => a (some i) + b (some i) * x i + (c (some i) - c none) * x i ^ 2) ∈
      (T.problem x u r).sections := by
  have hx := hu.strictMono.injective
  have hv := h.endVariation_mem hu hT
  have hDs := hu.contDiffOn_translationField hT
  have hηc : ∀ e, (fun w => η (endPoint x e w) - automorphismField (a e) (b e) (c e)
      (endPoint x e w) • T.translationField x u (endPoint x e w)) ∈ decayingSpace (endSign e) :=
    fun e => ⟨hc e, exists_contDiffOn_endPoint (hη.2.1.sub
      ((contDiff_automorphismField (a e) (b e) (c e)).contDiffOn.smul hDs)) e⟩
  have hZ : (fun z => z ^ 2 • T.translationField x u z) ∈ T.boundarySections x u :=
    hu.field_fderivWithin hT (· ^ 2) ▸ field_mem_boundarySections hu hT
      ((contDiffOn_fderivWithin hu.contDiffOn).clm_apply (contDiff_id.pow 2).contDiffOn)
        fun s hs => h.fderivWithin_mem hs (by rw [← Complex.ofReal_pow, Complex.ofReal_im])
  let γ : Fin k → ℝ := fun i => c (some i) - c none
  let β : Fin k → ℝ := fun i => b (some i) + 2 * γ i * x i
  let α : Fin k → ℝ := fun i => a (some i) + b (some i) * x i + γ i * x i ^ 2
  let V := T.endCombination u x (fun i => β i * κ (some i)) α
  have hV : V ∈ T.boundarySections x u :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hv j)
  obtain ⟨h0, h1, h2⟩ := sub_mem (sub_mem hη (Submodule.smul_mem _ (c none) hZ)) hV
  refine ⟨h0, h1, h2, fun (i : Fin k) => ?_, b none * κ none, ?_⟩
  · obtain ⟨R, hR⟩ : ∃ R, ∀ w : ℂ, R < -1 * w.re → V (x i + Complex.exp w) = _ :=
      exists_endCombination_eq hx _ α i
    refine (add_mem (add_mem (hηc (some i)) (Submodule.smul_mem _ (β i)
      (h.dilation_mem_decayingSpace hu hT i))) (Submodule.smul_mem _ (γ i)
        (h.sq_mem_decayingSpace hu hT i))).1.congr (R := R) fun w _ hw => ?_
    have h6 : endPoint x (some i) w = x i + Complex.exp w := rfl
    change η (x i + Complex.exp w) - c none • ((x i + Complex.exp w) ^ 2 •
      T.translationField x u (x i + Complex.exp w)) - V (x i + Complex.exp w) = _
    rw [hR w hw]
    ext l
    simp [automorphismField, h6, α, β, γ]
    ring
  · obtain ⟨R, hR⟩ : ∃ R, ∀ w : ℂ, R < 1 * w.re → V (Complex.exp w) = 0 :=
      exists_endCombination_eq_zero hx _ α
    refine (add_mem (add_mem (hηc none) (Submodule.smul_mem _ (a none)
      (h.translation_mem_decayingSpace_top hu hT))) (Submodule.smul_mem _ (b none)
        (h.dilation_mem_decayingSpace_top hu hT))).1.congr (R := R) fun w _ hw => ?_
    change η (Complex.exp w) - c none • (Complex.exp w ^ 2 •
      T.translationField x u (Complex.exp w)) - V (Complex.exp w) - (b none * κ none) • r = _
    rw [hR w hw]
    ext l
    simp [automorphismField, endPoint_none]
    ring

/-- **A disc is regular** if its linearised equation is onto on the sections that move all ends. -/
theorem isRegular_iff : (T.problem x u r).IsRegular ↔ T.IsFreelyRegular x u := by
  have hx := hu.strictMono.injective
  have hv := h.endVariation_mem hu hT
  have hDs := hu.contDiffOn_translationField hT
  refine ⟨fun hreg f hf => ?_, fun hreg f hf => ?_⟩
  · obtain ⟨ξ, ⟨h0, h1, h2, h3, a, h4⟩, v, hξ⟩ := hreg f hf
    have hξm : ξ ∈ T.boundarySections x u := ⟨h0, h1, h2⟩
    have hV := T.sum_eq_endCombination (u := u) (x := x) v
    set a' : Fin k → ℝ := fun i => v (finProdFinEquiv (i, 0))
    set b' : Fin k → ℝ := fun i => v (finProdFinEquiv (i, 1))
    refine ⟨ξ + T.endCombination u x a' b', ⟨add_mem hξm
      (hV ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hv j)), fun e => ?_⟩, ?_⟩
    · cases e with
      | none =>
        have hξ₀ : (fun w => ξ (Complex.exp w) - a • r) ∈ decayingSpace 1 := by
          obtain ⟨R, hR⟩ := exists_contDiffOn_top hξm.2.1
          exact ⟨h4, R, hR.sub contDiffOn_const⟩
        obtain ⟨R, hR⟩ := exists_endCombination_eq_zero (T := T) (u := u) hx a' b'
        have h5 : (κ none : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.ne_zero none)
        refine ⟨0, a / κ none, 0, (sub_mem hξ₀ (Submodule.smul_mem _ (a / κ none)
          (h.dilation_mem_decayingSpace_top hu hT))).1.congr (R := R) fun w _ hw => ?_⟩
        rw [endPoint_none, Pi.add_apply, hR w hw]
        ext l
        simp [automorphismField]
        field_simp
        ring
      | some i =>
        have hξ₀ : (fun w => ξ (x i + Complex.exp w)) ∈ decayingSpace (-1) :=
          ⟨h3 i, exists_contDiffOn_end hξm.2.1 i⟩
        obtain ⟨R, hR⟩ := exists_endCombination_eq (T := T) (u := u) hx a' b' i
        have h5 : (κ (some i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.ne_zero (some i))
        refine ⟨b' i - a' i / κ (some i) * x i, a' i / κ (some i), 0,
          (sub_mem hξ₀ (Submodule.smul_mem _ (a' i / κ (some i))
            (h.dilation_mem_decayingSpace hu hT i))).1.congr (R := R) fun w _ hw => ?_⟩
        have h6 : endPoint x (some i) w = x i + Complex.exp w := rfl
        rw [h6, Pi.add_apply, hR w hw]
        ext l
        simp [automorphismField]
        field_simp
        ring
    · rw [dbarOperator_add hξm.2.1 (hV ▸ (dbarOperator_sum (B := T.potential u)
        (fun j => (hv j).2.1) v).1), ← hV, (dbarOperator_sum (fun j => (hv j).2.1) v).2]
      exact hξ
  · obtain ⟨η, ⟨hη, hηe⟩, hηf⟩ := hreg f hf
    choose a b c hc using hηe
    let Z : ℂ → Vec := fun z => z ^ 2 • T.translationField x u z
    have hZD : (T.field x u fun z => fderivWithin ℝ u upperHalf z (z ^ 2)) = Z :=
      hu.field_fderivWithin hT _
    have hZs : ContDiffOn ℝ ∞ Z (puncturedHalf x) := (contDiff_id.pow 2).contDiffOn.smul hDs
    have hZ₀ : dbarOperator x (T.potential u) Z = 0 := funext fun z =>
      (Classical.em (z ∈ puncturedHalf x)).elim
        (fun hz => hZD ▸ hu.dbarOperator_velocity hT hz (hasDerivAt_pow 2 z)) fun hz => if_neg hz
    let β : Fin k → ℝ := fun i => b (some i) + 2 * (c (some i) - c none) * x i
    let α : Fin k → ℝ := fun i => a (some i) + b (some i) * x i + (c (some i) - c none) * x i ^ 2
    have hVs := dbarOperator_sum (B := T.potential u) (s := Finset.univ) (fun j => (hv j).2.1)
      fun j => if (j.modNat : ℕ) = 0 then β j.divNat * κ (some j.divNat) else α j.divNat
    have hs := h.sub_mem_sections hu hT hη hc
    refine ⟨_, hs, fun j => if (j.modNat : ℕ) = 0 then β j.divNat * κ (some j.divNat) else
      α j.divNat, ?_⟩
    have h3 := dbarOperator_add (B := T.potential u) hs.2.1 hVs.1
    have hZc : ContDiffOn ℝ ∞ (c none • Z) (puncturedHalf x) := hZs.const_smul (c none)
    have h4 := dbarOperator_add (B := T.potential u) (ξ := η - c none • Z) (hη.2.1.sub hZc) hZc
    have h5 : η - c none • Z - T.endCombination u x (fun i => β i * κ (some i)) α +
        ∑ j : Fin (k * 2), (if (j.modNat : ℕ) = 0 then β j.divNat * κ (some j.divNat) else
          α j.divNat) • T.endVariation x u j = η - c none • Z := sub_add_cancel _ _
    rw [h5] at h3
    rw [sub_add_cancel, hηf, dbarOperator_smul hZs, hZ₀, smul_zero, add_zero] at h4
    rw [h4]
    exact (h3.trans (congrArg _ hVs.2)).symm

end FramedTarget.HasEndSpeeds

end KnotContact

end
