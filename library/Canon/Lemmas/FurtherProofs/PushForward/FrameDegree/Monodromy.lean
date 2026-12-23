/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.LoopMonodromy
import Canon.Lemmas.KTheory.TwistingLifts
import Canon.Lemmas.FurtherProofs.PushForward.FrameDegree.Basic

/-!
# Frames moved by a torus

A torus that fixes a loop in the base of a twisting moves the frames over the loop.  With the
action on the frame at the start divided out, these frames over the product of a circle of the torus
with the loop have as their degree minus the monodromy of the twisting along the loop.

## Main results

* `KTheory.CompactOperatorBundle.hasFrameDegree_of_hasLoopMonodromy`.
-/

open Set
open scoped Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

omit [Nontrivial H] in
/-- A transform does not depend on the phase. -/
theorem _root_.KTheory.star_phase_mul_conj (e : UnitAddCircle) (v R : unitary (H →L[ℂ] H)) :
    star (phase e * v) * R * (phase e * v) = star v * R * v := by
  rw [mul_assoc, mul_phase_mul, star_mul, mul_assoc, ← mul_assoc (star (phase e)),
    Unitary.star_mul_self, one_mul, mul_assoc]

/-- The transforms of a strongly continuous family by operators between two continuous families of
frames are strongly continuous. -/
theorem isStrongOn_conj {Y : Type*} [TopologicalSpace Y] {f g : Y → P} (hf : Continuous f)
    (hg : Continuous g) {v R : Y → unitary (H →L[ℂ] H)} (hv : ∀ y, τ.act (g y) (v y) = f y)
    (hR : IsStrongOn R univ) : IsStrongOn (fun y => star (v y) * R y * v y) univ := by
  intro x y₀ _
  obtain ⟨O, hO, hy₀, -, v', hv', he⟩ := τ.exists_act_lift_near isOpen_univ hf.continuousOn
    hg.continuousOn (fun y _ => by rw [← hv y, τ.proj_act]) (mem_univ y₀)
  have h : IsStrongOn (fun y => star (v y) * R y * v y) O :=
    ((hv'.star.mul (hR.mono (subset_univ _))).mul hv').congr fun y hy => by
      obtain ⟨e, he'⟩ := τ.exists_phase_of_act_eq ((he y hy).trans (hv y).symm)
      rw [he', star_phase_mul_conj]
  exact ((h x).continuousAt (hO.mem_nhds hy₀)).continuousWithinAt

variable {τ}

/-- **Frames moved by a torus have the degree of the monodromy.** -/
theorem hasFrameDegree_of_hasLoopMonodromy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : (ι → ℝ) → G} (hadd : ∀ y y', a (y + y') = a y * a y')
    {γ : ℝ → X} {ℓ : ι → ℝ} (hℓ : τ.HasLoopMonodromy a γ ℓ) {F₀ : ℝ → P} (hF₀ : Continuous F₀)
    (hper : ∀ t, F₀ (t + 1) = F₀ t) (hproj : ∀ t ∈ Set.Icc (0 : ℝ) 1, τ.proj (F₀ t) = γ t)
    {π : (ι → ℝ) → unitary (H →L[ℂ] H)}
    (hπint : ∀ m : ι → ℤ, π (fun i => (m i : ℝ)) = 1)
    (hπ : ∀ y, a y • F₀ 0 = τ.act (F₀ 0) (π y)) (i : ι) {m : ℤ} (hm : ℓ i = m) :
    τ.HasFrameDegree
      (fun s t => τ.act (a (Pi.single i (-s)) • F₀ t) (π (Pi.single i s))) (-m) := by
  obtain ⟨hγ, ⟨S⟩, hS⟩ := hℓ
  have hv : ∀ t, ∃ v, t ∈ Icc (0 : ℝ) 1 → τ.act (S.frame t) v = F₀ t := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (τ.exists_act_eq _ _ ((S.proj_frame t ht).trans (hproj t ht).symm)).imp fun v hv _ => hv
    · exact ⟨1, fun h => absurd h ht⟩
  choose v hv using hv
  set u : ℝ → (ι → ℝ) → unitary (H →L[ℂ] H) := fun t y => star (v t) * S.rep t y * v t with hu
  have hvv : ∀ t (A : unitary (H →L[ℂ] H)), v t * (star (v t) * A) = A := fun t A => by
    rw [← mul_assoc, Unitary.mul_star_self, one_mul]
  have hu_add : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y y', u t (y + y') = u t y * u t y' := fun t ht y y' => by
    simp only [hu, S.rep_add t ht, mul_assoc, hvv]
  have hu_int : ∀ t ∈ Icc (0 : ℝ) 1, ∀ n : ι → ℤ, u t (fun i => (n i : ℝ)) = 1 := fun t ht n => by
    simp only [hu, S.rep_int t ht, mul_one, Unitary.star_mul_self]
  have hu_act : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, a y • F₀ t = τ.act (F₀ t) (u t y) := fun t ht y => by
    rw [← hv t ht, τ.smul_act, S.smul_frame t ht, τ.act_mul, τ.act_mul]
    simp only [hu, mul_assoc, hvv]
  have hF₁ : F₀ 1 = F₀ 0 := by simpa using hper 0
  have hu_end : ∀ y, u 1 y = phase ((∑ i, ℓ i * y i : ℝ) : UnitAddCircle) * u 0 y := fun y => by
    have h := hS S (v 0 * star (v 1)) (by
      rw [← τ.act_mul, hv 0 (by simp), ← hF₁, ← hv 1 (by simp), τ.act_mul, Unitary.mul_star_self,
        τ.act_one]) y
    have h' : v 0 * star (v 1) * S.rep 1 y = phase ((∑ i, ℓ i * y i : ℝ) : UnitAddCircle) *
        (S.rep 0 y * (v 0 * star (v 1))) := Subtype.ext (by
      rw [coe_phase_mul, AddCircle.toCircle_apply_mk, div_one]
      exact h)
    have h'' := congrArg (fun A => star (v 0) * A * v 1) h'
    simp only [mul_assoc, mul_phase_mul, Unitary.star_mul_self, mul_one] at h''
    rw [← mul_assoc (star (v 0)), Unitary.star_mul_self, one_mul] at h''
    simpa only [hu, mul_assoc] using h''
  have hu_cont : IsStrongOn (fun q : ℝ × (ι → ℝ) => u q.1 q.2) (Icc 0 1 ×ˢ univ) := by
    intro x
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun q : ↥(Icc (0 : ℝ) 1 ×ˢ (univ : Set (ι → ℝ))) => S.frame q.1.1 :=
      S.continuous_frame.comp_continuous (continuous_fst.comp continuous_subtype_val)
        fun q => q.2.1
    exact continuousOn_univ.1 (τ.isStrongOn_conj
      (hF₀.comp (continuous_fst.comp continuous_subtype_val)) hc (fun q => hv q.1.1 q.2.1)
      (IsStrongOn.comp (u := fun q : ℝ × (ι → ℝ) => S.rep q.1 q.2) S.continuous_rep
        continuous_subtype_val.continuousOn fun q _ => q.2) x)
  have hzero : u 0 0 = 1 := by simpa [Pi.zero_def] using hu_int 0 (by simp) 0
  set w : ℝ → ℝ → unitary (H →L[ℂ] H) := fun s t =>
    u t (Pi.single i (-s)) * u 0 (Pi.single i s) with hw
  have hw₀ : ∀ s, w s 0 = 1 := fun s => by
    simp only [hw]
    rw [← hu_add 0 (by simp), ← Pi.single_add, neg_add_cancel, Pi.single_zero, hzero]
  have hw₁ : ∀ s, w s 1 = phase ((-(m * s) : ℝ) : UnitAddCircle) := fun s => by
    have h := hw₀ s
    simp only [hw] at h ⊢
    rw [hu_end, mul_assoc, h, mul_one]
    simp [Pi.single_apply, hm]
  have hs : Continuous fun s : ℝ => (Pi.single i s : ι → ℝ) := by
    exact continuous_single (A := fun _ : ι => ℝ) i
  have hwc : IsStrongOn (fun q : ℝ × ℝ => w q.1 q.2) (univ ×ˢ Icc 0 1) :=
    (hu_cont.comp (g := fun q : ℝ × ℝ => (q.2, Pi.single i (-q.1)))
      (continuous_snd.prodMk (hs.comp continuous_fst.neg)).continuousOn
        fun q hq => ⟨hq.2, trivial⟩).mul
    (hu_cont.comp (g := fun q : ℝ × ℝ => (0, Pi.single i q.1))
      (continuous_const.prodMk (hs.comp continuous_fst)).continuousOn
        fun q _ => ⟨by simp, trivial⟩)
  have hfract : ∀ t, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hθ : ∀ (n : ℤ) s t, t ∈ Icc (n : ℝ) (n + 1) →
      phase ((-(m * s * ⌊t⌋) : ℝ) : UnitAddCircle) * w s (Int.fract t) =
        phase ((-(m * s * n) : ℝ) : UnitAddCircle) * w s (t - n) := fun n s t ht => by
    rcases ht.2.eq_or_lt with h | h
    · have hf : ⌊t⌋ = n + 1 := by rw [h]; simp
      rw [Int.fract, hf, h]
      push_cast
      rw [sub_self, hw₀, add_sub_cancel_left, hw₁, ← phase_add, ← AddCircle.coe_add, mul_one]
      congr 2
      ring
    · have hf : ⌊t⌋ = n := Int.floor_eq_iff.2 ⟨ht.1, h⟩
      rw [Int.fract, hf]
  have hshift : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s (b : ℤ), u t (Pi.single i (s + b)) = u t (Pi.single i s) :=
    fun t ht s b => by
      have hb : (Pi.single i (b : ℝ) : ι → ℝ) = fun j => ((Pi.single i b : ι → ℤ) j : ℝ) := by
        ext j
        rcases eq_or_ne j i with rfl | h
        · simp
        · simp [h]
      rw [Pi.single_add, hu_add t ht, hb, hu_int t ht, mul_one]
  refine ⟨fun s t => phase ((-(m * s * ⌊t⌋) : ℝ) : UnitAddCircle) * w s (Int.fract t),
    fun x => ?_, fun s t => ?_, fun s t b c => ?_⟩
  · have hcover : LocallyFinite fun n : ℤ => (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Icc (n : ℝ) (n + 1) :=
      (locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
        (Filter.tendsto_atBot_add_const_right _ 1
          (tendsto_intCast_atBot_iff.2 Filter.tendsto_id))).preimage_continuous continuous_snd
    refine hcover.continuous (iUnion_eq_univ_iff.2 fun q =>
      ⟨⌊q.2⌋, Int.floor_le q.2, (Int.lt_floor_add_one q.2).le⟩)
      (fun n => isClosed_Icc.preimage continuous_snd) fun n => ?_
    have h₁ : IsStrongOn (fun q : ℝ × ℝ => w q.1 (q.2 - n)) (Prod.snd ⁻¹' Icc (n : ℝ) (n + 1)) :=
      hwc.comp (g := fun q : ℝ × ℝ => (q.1, q.2 - n))
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn fun q hq =>
          ⟨trivial, sub_nonneg.2 hq.1, sub_le_iff_le_add'.2 hq.2⟩
    have h₂ : Continuous fun q : ℝ × ℝ => ((-(m * q.1 * n) : ℝ) : UnitAddCircle) :=
      (AddCircle.continuous_mk' (1 : ℝ)).comp
        (((continuous_const.mul continuous_fst).mul continuous_const).neg)
    exact ((h₁.phase_mul h₂.continuousOn).congr fun q hq => hθ n q.1 q.2 hq) x
  · have ha : a 0 = 1 := by simpa using hadd 0 0
    have hπ0 : π 0 = 1 := by simpa [Pi.zero_def] using hπint 0
    have hF : F₀ (Int.fract t) = F₀ t := by
      have h := (show Function.Periodic F₀ 1 from hper).sub_zsmul_eq ⌊t⌋ (x := t)
      rwa [zsmul_one] at h
    obtain ⟨e, he⟩ := τ.exists_phase_of_act_eq ((hπ (Pi.single i s)).symm.trans
      (hu_act 0 (by simp) (Pi.single i s)))
    beta_reduce
    rw [neg_zero, Pi.single_zero, ha, one_smul, hπ0, τ.act_one, τ.act_phase_mul, ← hF,
      hu_act _ (hfract t), τ.act_mul, he, mul_phase_mul, τ.act_phase_mul]
  · have hws : w (s + b) (Int.fract t) = w s (Int.fract t) := by
      have h := hshift _ (hfract t) (-s) (-b)
      rw [Int.cast_neg, ← neg_add] at h
      simp only [hw]
      rw [h, hshift 0 (by simp)]
    have hph : ((-(m * (s + b) * ((⌊t⌋ + c : ℤ) : ℝ)) : ℝ) : UnitAddCircle) =
        ((((-m : ℤ) : ℝ) * s * c : ℝ) : UnitAddCircle) +
          ((-(m * s * ⌊t⌋) : ℝ) : UnitAddCircle) := by
      refine sub_eq_zero.1 ?_
      rw [← AddCircle.coe_add, ← AddCircle.coe_sub]
      refine (AddCircle.coe_eq_zero_iff _).2 ⟨-(m * b * (⌊t⌋ + c)), ?_⟩
      push_cast
      rw [zsmul_one]
      push_cast
      ring
    have h : phase ((-(m * (s + b) * ⌊t + c⌋) : ℝ) : UnitAddCircle) *
        w (s + b) (Int.fract (t + c)) =
        phase ((((-m : ℤ) : ℝ) * s * c : ℝ) : UnitAddCircle) *
          (phase ((-(m * s * ⌊t⌋) : ℝ) : UnitAddCircle) * w s (Int.fract t)) := by
      rw [Int.fract_add_intCast, Int.floor_add_intCast, hws, hph, phase_add, mul_assoc]
    beta_reduce
    rw [h, coe_phase_mul, AddCircle.toCircle_apply_mk, div_one]

end KTheory.CompactOperatorBundle

end
