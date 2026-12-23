/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ConjugationContinuity
import Canon.Lemmas.KTheory.UnitaryLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Strongly continuous families of unitary operators and their phases

Families of unitary operators that are continuous at each vector are closed under products and
adjoints, act continuously on frames, and two of them that differ by phases differ by a
continuous phase.  Conversely a continuous family of frames lifts to such a family near each
point.

## Main results

* `KTheory.IsStrongOn`: strong continuity on a set, with products and adjoints.
* `KTheory.phase`: the scalar unitary operator of a point of the circle.
* `KTheory.continuousOn_phase`: the phase between two families is continuous.
* `KTheory.Frame.exists_lift_near`: local lifts of families of frames.
-/

open Filter InnerProductSpace
open scoped Topology

noncomputable section

namespace KTheory

variable {X X' H : Type*} [TopologicalSpace X] [TopologicalSpace X'] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A family of unitary operators is continuous at each vector on the set `s`. -/
def IsStrongOn (u : X → unitary (H →L[ℂ] H)) (s : Set X) : Prop :=
  ∀ v : H, ContinuousOn (fun x => (u x : H →L[ℂ] H) v) s

/-- Strong continuity on a smaller set. -/
theorem IsStrongOn.mono {u : X → unitary (H →L[ℂ] H)} {s t : Set X} (h : IsStrongOn u s)
    (ht : t ⊆ s) : IsStrongOn u t :=
  fun v => (h v).mono ht

/-- A family that agrees with a strongly continuous one is strongly continuous. -/
theorem IsStrongOn.congr {u u' : X → unitary (H →L[ℂ] H)} {s : Set X} (h : IsStrongOn u s)
    (he : ∀ x ∈ s, u' x = u x) : IsStrongOn u' s :=
  fun v => (h v).congr fun x hx => by rw [he x hx]

/-- Strong continuity of a composite. -/
theorem IsStrongOn.comp {u : X → unitary (H →L[ℂ] H)} {s : Set X} (h : IsStrongOn u s)
    {g : X' → X} {t : Set X'} (hg : ContinuousOn g t) (hm : Set.MapsTo g t s) :
    IsStrongOn (fun x => u (g x)) t :=
  fun v => (h v).comp hg hm

/-- A constant family is strongly continuous. -/
theorem isStrongOn_const (w : unitary (H →L[ℂ] H)) (s : Set X) :
    IsStrongOn (fun _ => w) s :=
  fun _ => continuousOn_const

/-- A strongly continuous family applied to a continuous family of vectors. -/
theorem IsStrongOn.continuousOn_apply {u : X → unitary (H →L[ℂ] H)} {s : Set X}
    (h : IsStrongOn u s) {g : X → H} (hg : ContinuousOn g s) :
    ContinuousOn (fun x => (u x : H →L[ℂ] H) (g x)) s := by
  refine fun x₀ hx₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h₁ := tendsto_iff_norm_sub_tendsto_zero.1 (h (g x₀) x₀ hx₀)
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.1 (hg x₀ hx₀)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) (by simpa using h₂.add h₁)
  rw [← sub_add_sub_cancel ((u x : H →L[ℂ] H) (g x)) ((u x : H →L[ℂ] H) (g x₀)), ← map_sub]
  exact (norm_add_le _ _).trans (add_le_add (Unitary.norm_map (u x) _).le le_rfl)

/-- Products of strongly continuous families are strongly continuous. -/
theorem IsStrongOn.mul {u w : X → unitary (H →L[ℂ] H)} {s : Set X} (hu : IsStrongOn u s)
    (hw : IsStrongOn w s) : IsStrongOn (fun x => u x * w x) s :=
  fun v => hu.continuousOn_apply (hw v)

/-- The adjoints of a strongly continuous family are strongly continuous. -/
theorem IsStrongOn.star {u : X → unitary (H →L[ℂ] H)} {s : Set X} (hu : IsStrongOn u s) :
    IsStrongOn (fun x => Star.star (u x)) s :=
  fun v x hx => tendsto_star_apply (fun y => hu y x hx) v

/-- The scalar unitary operator of a point of the circle of length one. -/
def phase (θ : UnitAddCircle) : unitary (H →L[ℂ] H) :=
  ⟨(AddCircle.toCircle θ : ℂ) • 1, Unitary.mem_iff.2 ⟨by
    rw [star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def,
      ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul], by
    rw [star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def,
      ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]⟩⟩

/-- The operator of a phase. -/
theorem coe_phase (θ : UnitAddCircle) :
    ((phase θ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = (AddCircle.toCircle θ : ℂ) • 1 := rfl

/-- Every point of the circle is the image of one of the circle of length one. -/
theorem exists_toCircle_eq {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ θ : UnitAddCircle, (AddCircle.toCircle θ : ℂ) = z := by
  let c : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
  exact ⟨(AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm c, congrArg Subtype.val
    (((AddCircle.homeomorphCircle_apply one_ne_zero _).symm.trans
      ((AddCircle.homeomorphCircle (T := 1) one_ne_zero).apply_symm_apply c)))⟩

/-- Phases act by scalar multiplication. -/
theorem coe_phase_mul (θ : UnitAddCircle) (u : unitary (H →L[ℂ] H)) :
    ((phase θ * u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
      (AddCircle.toCircle θ : ℂ) • (u : H →L[ℂ] H) := by
  rw [Submonoid.coe_mul, coe_phase, smul_mul_assoc, one_mul]

/-- Phases multiply as the circle adds. -/
theorem phase_add (θ θ' : UnitAddCircle) :
    phase (H := H) (θ + θ') = phase θ * phase θ' :=
  Subtype.ext (by simp [coe_phase, AddCircle.toCircle_add, Circle.coe_mul, smul_smul, mul_comm])

/-- The phase of zero is one. -/
@[simp]
theorem phase_zero : phase (H := H) 0 = 1 :=
  Subtype.ext (by simp [coe_phase])

/-- Phases are central. -/
theorem mul_phase (u : unitary (H →L[ℂ] H)) (θ : UnitAddCircle) :
    u * phase θ = phase θ * u :=
  Subtype.ext (by simp [coe_phase])

/-- Phases pass through products. -/
theorem mul_phase_mul (u w : unitary (H →L[ℂ] H)) (θ : UnitAddCircle) :
    u * (phase θ * w) = phase θ * (u * w) := by
  rw [← mul_assoc, mul_phase, mul_assoc]

/-- A strongly continuous family times a continuous phase. -/
theorem IsStrongOn.phase_mul {u : X → unitary (H →L[ℂ] H)} {s : Set X} (hu : IsStrongOn u s)
    {θ : X → UnitAddCircle} (hθ : ContinuousOn θ s) :
    IsStrongOn (fun x => phase (θ x) * u x) s := fun v => by
  simp only [coe_phase_mul, smul_apply]
  exact ((continuous_subtype_val.comp AddCircle.continuous_toCircle).comp_continuousOn hθ).smul
    (hu v)

/-- A scalar multiple of a unitary operator that is unitary is a phase times it. -/
theorem exists_phase_mul_eq [Nontrivial H] {u w : unitary (H →L[ℂ] H)} {z : ℂ}
    (h : (u : H →L[ℂ] H) = z • (w : H →L[ℂ] H)) :
    ∃ θ, u = phase θ * w := by
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  have hz : ‖z‖ = 1 := by
    simpa [norm_smul, Unitary.norm_map, he] using (congrArg (fun T => ‖T e‖) h).symm
  obtain ⟨θ, hθ⟩ := exists_toCircle_eq hz
  exact ⟨θ, Subtype.ext (by rw [coe_phase_mul, h, hθ])⟩

/-- The circle coordinate of a phase. -/
theorem inner_phase_mul_apply (θ : UnitAddCircle) (u : unitary (H →L[ℂ] H)) {e : H}
    (he : ‖e‖ = 1) :
    inner ℂ ((u : H →L[ℂ] H) e) (((phase θ * u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) e) =
      (AddCircle.toCircle θ : ℂ) := by
  rw [coe_phase_mul, smul_apply, inner_smul_right,
    inner_self_eq_one_of_norm_eq_one (by rw [Unitary.norm_map, he]), mul_one]

/-- Phases are determined by what they multiply. -/
theorem phase_mul_inj [Nontrivial H] {θ θ' : UnitAddCircle} {u : unitary (H →L[ℂ] H)}
    (h : phase θ * u = phase θ' * u) : θ = θ' := by
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  have h' := inner_phase_mul_apply θ u he
  rw [h, inner_phase_mul_apply θ' u he] at h'
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext h').symm

omit [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H] in
/-- A function with values in the circle of length one is continuous when its complex values
are. -/
theorem continuousOn_of_toCircle {θ : X → UnitAddCircle} {s : Set X}
    (h : ContinuousOn (fun x => (AddCircle.toCircle (θ x) : ℂ)) s) : ContinuousOn θ s := by
  have hi : Topology.IsInducing ((↑) : Circle → ℂ) := ⟨rfl⟩
  have hc : ContinuousOn (fun x => AddCircle.homeomorphCircle one_ne_zero (θ x)) s :=
    hi.continuousOn_iff.2 (h.congr fun x _ => by
      change ((AddCircle.homeomorphCircle one_ne_zero (θ x) : Circle) : ℂ) = _
      rw [AddCircle.homeomorphCircle_apply])
  exact ((AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp_continuousOn hc).congr
    fun x _ => ((AddCircle.homeomorphCircle one_ne_zero).symm_apply_apply _).symm

/-- **The phase between two strongly continuous families is continuous.** -/
theorem continuousOn_phase [Nontrivial H] {u w : X → unitary (H →L[ℂ] H)} {s : Set X}
    (hu : IsStrongOn u s) (hw : IsStrongOn w s) {θ : X → UnitAddCircle}
    (h : ∀ x ∈ s, u x = phase (θ x) * w x) : ContinuousOn θ s := by
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  refine continuousOn_of_toCircle (((hw e).inner (𝕜 := ℂ) (hu e)).congr fun x hx => ?_)
  simp only [h x hx, inner_phase_mul_apply _ _ he]

namespace Frame

/-- Frames moved by operators that differ by a phase are equal. -/
theorem act_phase_mul (ψ : Frame H) (θ : UnitAddCircle) (u : unitary (H →L[ℂ] H)) :
    ψ.act (phase θ * u) = ψ.act u :=
  Subtype.ext (funext fun T => star_mul_mul_eq_of_eq_smul (coe_phase_mul θ u) (ψ.1 T))

/-- Composition with conjugations by operators that differ by a phase is the same. -/
theorem conj_phase_mul (ψ : Frame H) (θ : UnitAddCircle) (u : unitary (H →L[ℂ] H)) :
    ψ.conj (phase θ * u) = ψ.conj u :=
  Subtype.ext (funext fun T => congrArg ψ.1 (star_mul_mul_eq_of_eq_smul (coe_phase_mul θ u) T))

/-- Two unitary operators that move the identity frame alike differ by a phase. -/
theorem exists_phase_of_act_eq [Nontrivial H] {ψ : Frame H} {u w : unitary (H →L[ℂ] H)}
    (h : ψ.act u = ψ.act w) : ∃ θ, u = phase θ * w := by
  obtain ⟨z, hz⟩ := (act_eq_self_iff ψ (u * star w)).1
    (by rw [← act_mul, h, act_mul, Unitary.mul_star_self, act_one])
  refine exists_phase_mul_eq (z := z) ?_
  have := congrArg (· * (w : H →L[ℂ] H)) hz
  simpa [mul_assoc, Unitary.star_mul_self_of_mem w.2, smul_mul_assoc] using this

/-- A strongly continuous family moves a continuous family of frames continuously. -/
theorem continuousOn_act_of_strong {u : X → unitary (H →L[ℂ] H)} {s : Set X}
    (hu : IsStrongOn u s) {g : X → Frame H} (hg : ContinuousOn g s) :
    ContinuousOn (fun x => (g x).act (u x)) s := by
  rw [continuousOn_iff_continuous_domRestrict] at hg ⊢
  refine continuous_iff_apply.2 fun K hK => continuous_iff_continuousAt.2 fun y₀ => ?_
  have hs : ∀ v, Continuous fun y : s => Star.star (u y : H →L[ℂ] H) v := fun v =>
    (hu.star v).comp_continuous continuous_subtype_val fun y => y.2
  set K₀ : H →L[ℂ] H := (g y₀).1 K with hK₀
  have hc : IsCompactOperator K₀ := (g y₀).isCompactOperator hK
  have h₁ := tendsto_iff_norm_sub_tendsto_zero.1
    (((continuous_apply hK).comp hg).tendsto y₀)
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.1
    ((continuous_star_mul_mul (U := fun y : s => u y) hs hc).tendsto y₀)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_)
    (by simpa using h₁.add h₂))
  change ‖star (u y : H →L[ℂ] H) * (g y).1 K * u y - star (u y₀ : H →L[ℂ] H) * K₀ * u y₀‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (star (u y : H →L[ℂ] H) * K₀ * u y) _).trans
    (add_le_add (le_of_eq ?_) le_rfl)
  rw [← sub_mul, ← mul_sub, CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star,
    CStarRing.norm_coe_unitary_mul]

/-- **A continuous family of frames lifts near each point to a strongly continuous family.** -/
theorem exists_lift_near [Nontrivial H] {f : X → Frame H} {s : Set X} (hs : IsOpen s)
    (hf : ContinuousOn f s) {x₀ : X} (hx₀ : x₀ ∈ s) :
    ∃ O : Set X, IsOpen O ∧ x₀ ∈ O ∧ O ⊆ s ∧ ∃ u : X → unitary (H →L[ℂ] H), IsStrongOn u O ∧
      ∀ x ∈ O, one.act (u x) = f x := by
  choose w hw using fun x => exists_act_eq (one : Frame H) (f x)
  have hval : ∀ x T, (f x).1 T = Star.star (w x : H →L[ℂ] H) * T * w x := fun x T => by
    rw [← hw x]
    rfl
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  set e' : H := Star.star (w x₀ : H →L[ℂ] H) e with he'
  let a : X → ℂ := fun x => inner ℂ e ((w x : H →L[ℂ] H) e')
  let P : X → H := fun x => (f x).1 (rankOne ℂ e e) e'
  have hP : ∀ x, P x = a x • Star.star (w x : H →L[ℂ] H) e := fun x => by
    change (f x).1 _ e' = _
    rw [hval, star_mul_rankOne_mul_apply]
  have hPn : ∀ x, ‖P x‖ = ‖a x‖ := fun x => by
    rw [hP, norm_smul, ← Unitary.norm_map (w x) (Star.star (w x : H →L[ℂ] H) e), apply_star_apply,
      he, mul_one]
  have hcont : ∀ T : H →L[ℂ] H, IsCompactOperator T → ∀ v, ContinuousOn (fun x => (f x).1 T v) s := fun T hT v =>
    ((ContinuousLinearMap.apply ℂ H v).continuous.comp (continuous_apply hT)).comp_continuousOn hf
  have hPc : ContinuousOn P s := hcont _ (isCompactOperator_rankOne_apply e e) e'
  have ha₀ : a x₀ ≠ 0 := by
    simp only [a, he', apply_star_apply, inner_self_eq_one_of_norm_eq_one he]
    exact one_ne_zero
  refine ⟨s ∩ P ⁻¹' {0}ᶜ, hPc.isOpen_inter_preimage hs isOpen_compl_singleton,
    ⟨hx₀, fun h0 => ha₀ (norm_eq_zero.1 (by rw [← hPn, h0, norm_zero]))⟩, Set.inter_subset_left, ?_⟩
  have hex : ∀ x, ∃ u, one.act u = f x ∧ (P x ≠ 0 →
      ∀ v, Star.star (u : H →L[ℂ] H) v =
        (f x).1 (rankOne ℂ v e) ((‖P x‖⁻¹ : ℂ) • P x)) := fun x => by
    rcases eq_or_ne (P x) 0 with h0 | h0
    · exact ⟨w x, hw x, fun h => (h h0).elim⟩
    · have hn : (‖P x‖ : ℂ) ≠ 0 := by simpa using h0
      have hk : ‖(‖P x‖ : ℂ) / a x‖ = 1 := by
        rw [norm_div, Complex.norm_real, norm_norm, hPn, div_self]
        rw [← hPn]
        exact norm_ne_zero_iff.2 h0
      obtain ⟨θ, hθ⟩ := exists_toCircle_eq hk
      refine ⟨phase θ * w x, by rw [act_phase_mul, hw], fun _ v => ?_⟩
      have ha : a x ≠ 0 := fun h => h0 (by rw [hP, h, zero_smul])
      have hc : (starRingEnd ℂ) ((‖P x‖ : ℂ) / a x) = a x / ‖P x‖ := by
        rw [map_div₀, Complex.conj_ofReal]
        have hca : starRingEnd ℂ (a x) ≠ 0 := by simpa using ha
        rw [div_eq_div_iff hca hn, Complex.mul_conj', hPn, sq]
      rw [coe_phase_mul, star_smul, smul_apply, hθ, Complex.star_def, hc, hval,
        star_mul_rankOne_mul_apply, hP, map_smul, map_smul, apply_star_apply, inner_smul_right,
        inner_smul_right, inner_self_eq_one_of_norm_eq_one he, mul_one, ← hP]
      congr 1
      ring
  choose u hu hustar using hex
  have hstar : IsStrongOn (fun x => Star.star (u x)) (s ∩ P ⁻¹' {0}ᶜ) := fun v => by
    have hPu : ContinuousOn (fun x => ((‖P x‖⁻¹ : ℂ)) • P x) (s ∩ P ⁻¹' {0}ᶜ) :=
      ((Complex.continuous_ofReal.comp_continuousOn (hPc.norm.mono Set.inter_subset_left)).inv₀
        fun x hx => by simpa using hx.2).smul (hPc.mono Set.inter_subset_left)
    refine (((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := H) (F := H)).continuous).comp_continuousOn
      ((((continuous_apply (isCompactOperator_rankOne_apply v e)).comp_continuousOn hf).mono
        Set.inter_subset_left).prodMk hPu)).congr fun x hx => ?_
    exact hustar x hx.2 v
  refine ⟨u, ?_, fun x _ => hu x⟩
  simpa using hstar.star

end Frame

end KTheory
