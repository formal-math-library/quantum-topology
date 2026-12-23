/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.FramedSkein
import Canon.Lemmas.Skein.Cores
import Canon.Lemmas.Skein.Fibred.SkeinPosition
import Canon.Lemmas.Skein.FramingTwistAt
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.Topology.CircleOrderIso

/-!
# The cores of the relations of the framed HOMFLYPT skein up to homotopy

The cores of the two links of a crossing change are homotopic one by one, by straight lines in the
ball; a twist of the framing does not change the free homotopy class of any core; and the core of
a flat trivial circle is null-homotopic.

## Main results

* `Skein.homotopic_of_eq_off_ball`: loops which agree off an embedded ball are homotopic.
* `Skein.exists_lift_reparam`: the parameter of an embedded loop along another one.
* `Skein.homotopic_of_strictMono_reparam`: an increasing change of parameter of an embedded loop.
* `Homfly.IsFramedSkeinTriple.homotopic_coreLoop`: the cores of `L₊` and `L₋`.
* `Skein.IsFramingTwistAt.homotopic_coreLoop`: the cores under a twist of the framing.
* `Homfly.homotopic_coreLoop_circleBand`: the core of a trivial circle.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- Two loops which agree wherever one of them is off a ball, embedded in a Hausdorff space, and
which lie in the ball together, are homotopic by straight lines in the ball. -/
theorem homotopic_of_eq_off_ball {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : Continuous φ)
    (hinj : InjOn φ standardBall) {κ κ' : C(Circle, M)}
    (hin : ∀ z, κ z ∈ φ '' standardBall → κ' z ∈ φ '' standardBall)
    (hout : ∀ z, κ z ∉ φ '' standardBall → κ' z = κ z) : κ.Homotopic κ' := by
  classical
  have hcpt : IsCompact (φ '' standardBall) := isCompact_standardBall.image hφ
  set A : Set Circle := κ ⁻¹' (φ '' standardBall) with hA
  have hAc : IsClosed A := hcpt.isClosed.preimage κ.continuous
  set p : Circle → EuclideanSpace ℝ (Fin 3) := invFunOn φ standardBall ∘ κ with hp
  set q : Circle → EuclideanSpace ℝ (Fin 3) := invFunOn φ standardBall ∘ κ' with hq
  have hinv : ContinuousOn (invFunOn φ standardBall) (φ '' standardBall) :=
    Jordan.continuousOn_invFunOn isCompact_standardBall hφ.continuousOn hinj
  have hpc : ContinuousOn p A := hinv.comp κ.continuous.continuousOn fun z hz => hz
  have hqc : ContinuousOn q A := hinv.comp κ'.continuous.continuousOn fun z hz => hin z hz
  have hpe : ∀ z ∈ A, φ (p z) = κ z := fun z hz => invFunOn_eq hz
  have hqe : ∀ z ∈ A, φ (q z) = κ' z := fun z hz => invFunOn_eq (hin z hz)
  set F : unitInterval × Circle → M := fun x =>
    if x.2 ∈ A then φ ((1 - (x.1 : ℝ)) • p x.2 + (x.1 : ℝ) • q x.2) else κ x.2 with hF
  have hedge : ∀ z ∈ closure Aᶜ, κ' z = κ z :=
    closure_minimal (fun z hz => hout z hz) (isClosed_eq κ'.continuous κ.continuous)
  have hFc : Continuous F := by
    refine continuous_if (fun x hx => ?_) ?_ (κ.continuous.comp continuous_snd).continuousOn
    · change x ∈ frontier (Prod.snd ⁻¹' A) at hx
      rw [← isOpenMap_snd.preimage_frontier_eq_frontier_preimage continuous_snd] at hx
      have hz : x.2 ∈ A := hAc.frontier_subset hx
      have hz' : κ' x.2 = κ x.2 := hedge _ (by
        rw [← frontier_compl] at hx
        exact frontier_subset_closure hx)
      have hpq : p x.2 = q x.2 := by simp only [hp, hq, comp_apply, hz']
      rw [hpq, ← add_smul, sub_add_cancel, one_smul, hqe _ hz, hz']
    · rw [show {x : unitInterval × Circle | x.2 ∈ A} = Prod.snd ⁻¹' A from rfl,
        (hAc.preimage continuous_snd).closure_eq]
      have h0 : Continuous fun x : unitInterval × Circle => 1 - (x.1 : ℝ) := by fun_prop
      have h1 : Continuous fun x : unitInterval × Circle => (x.1 : ℝ) := by fun_prop
      have hp' : ContinuousOn (fun x : unitInterval × Circle => p x.2) (Prod.snd ⁻¹' A) :=
        hpc.comp continuous_snd.continuousOn fun x hx => hx
      have hq' : ContinuousOn (fun x : unitInterval × Circle => q x.2) (Prod.snd ⁻¹' A) :=
        hqc.comp continuous_snd.continuousOn fun x hx => hx
      exact hφ.comp_continuousOn ((h0.continuousOn.smul hp').add (h1.continuousOn.smul hq'))
  refine ⟨⟨⟨F, hFc⟩, fun z => ?_, fun z => ?_⟩⟩
  · show F (0, z) = κ z
    by_cases hz : z ∈ A
    · simp [hF, if_pos hz, hpe z hz]
    · simp [hF, if_neg hz]
  · show F (1, z) = κ' z
    by_cases hz : z ∈ A
    · simp [hF, if_pos hz, hqe z hz]
    · simp [hF, if_neg hz, hout z hz]

/-- A function which, on an interval, takes integer values only is not strictly increasing. -/
theorem not_strictMonoOn_Ioo_of_forall_exists_int {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ∀ s ∈ Ioo a b, ∃ m : ℤ, g s = m) : ¬ StrictMonoOn g (Ioo a b) := by
  intro h
  set e : ℝ → ℝ := fun x => (a + b) / 2 + (b - a) / (2 * Real.pi) * Real.arctan x with he
  have hpi := Real.pi_pos
  have hmem : ∀ x, e x ∈ Ioo a b := fun x => by
    have h1 := Real.arctan_lt_pi_div_two x
    have h2 := Real.neg_pi_div_two_lt_arctan x
    have h3 : 0 < (b - a) / (2 * Real.pi) := div_pos (sub_pos.2 hab) (by positivity)
    have h4 : (b - a) / (2 * Real.pi) * Real.pi = (b - a) / 2 := by field_simp
    constructor <;> simp only [he] <;>
      nlinarith [mul_lt_mul_of_pos_left h1 h3, mul_lt_mul_of_pos_left h2 h3]
  have hmono : StrictMono e := fun x y hxy => by
    have h3 : 0 < (b - a) / (2 * Real.pi) := div_pos (sub_pos.2 hab) (by positivity)
    simp only [he]
    linarith [mul_lt_mul_of_pos_left (Real.arctan_strictMono hxy) h3]
  exact not_strictMono_of_forall_exists_int (g := g ∘ e) (fun x => hg _ (hmem x))
    fun x y hxy => h (hmem x) (hmem y) (hmono hxy)

/-- An embedded loop inside the image of another one runs along it in a continuous parameter,
increasing or decreasing; if the parameter increases the two loops are homotopic. -/
theorem exists_lift_reparam {κ κ' : C(Circle, M)} (hκ : Injective κ) (hκ' : Injective κ')
    (hrange : ∀ z, κ' z ∈ range κ) :
    ∃ F : C(ℝ, ℝ), (∀ v, κ (Circle.exp (F v)) = κ' (Circle.exp v)) ∧
      (StrictMono F ∨ StrictAnti F) ∧ (StrictMono F → κ'.Homotopic κ) := by
  have hemb : Topology.IsClosedEmbedding κ := κ.continuous.isClosedEmbedding hκ
  let g : C(Circle, Circle) :=
    ⟨fun z => hemb.isEmbedding.toHomeomorph.symm ⟨κ' z, hrange z⟩,
      hemb.isEmbedding.toHomeomorph.symm.continuous.comp
        (κ'.continuous.subtype_mk hrange)⟩
  have hg : κ.comp g = κ' := by
    ext z
    exact congrArg Subtype.val (hemb.isEmbedding.toHomeomorph.apply_symm_apply ⟨κ' z, hrange z⟩)
  have hginj : Injective g := fun z w hzw => hκ' (by
    rw [← hg]
    exact congrArg κ hzw)
  obtain ⟨F, hF⟩ := Circle.exists_lift g
  have hd := Circle.lift_add_two_pi (f := g) F.continuous hF
  set d := Circle.degree g with hdd
  have hd1 : d = 1 ∨ d = -1 := Circle.degree_eq_one_or_neg_one_of_injective g hginj
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hper : ∀ (m : ℤ) u, F (u + m * (2 * Real.pi)) = F u + m * (d * (2 * Real.pi)) := by
    intro m u
    induction m using Int.induction_on generalizing u with
    | zero => simp
    | succ i hi =>
      rw [show u + ((i + 1 : ℤ) : ℝ) * (2 * Real.pi) = u + (i : ℤ) * (2 * Real.pi) + 2 * Real.pi by
        push_cast; ring, hd, hi]
      push_cast
      ring
    | pred i hi =>
      have h1 := hd (u + ((-i - 1 : ℤ) : ℝ) * (2 * Real.pi))
      rw [show u + ((-i - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
        u + ((-i : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, hi] at h1
      push_cast at h1 ⊢
      linarith
  have hFinj : Injective F := by
    intro u v he
    obtain ⟨m, hm⟩ :=
      Circle.exp_eq_exp.1 (hginj ((hF u).symm.trans ((congrArg Circle.exp he).trans (hF v))))
    rw [hm, hper, add_eq_left] at he
    have hd0 : (d : ℝ) ≠ 0 := by
      exact_mod_cast (show d ≠ 0 by omega)
    have hm0 : (m : ℝ) = 0 := by
      rcases mul_eq_zero.1 he with h1 | h1
      · exact h1
      · exact absurd h1 (mul_ne_zero hd0 hpi.ne')
    rw [hm, hm0]
    simp
  refine ⟨F, fun v => ?_, F.continuous.strictMono_of_inj hFinj, fun hmono => ?_⟩
  · rw [hF, ← hg]
    rfl
  · have hdeg : d = 1 := by
      rcases hd1 with h | h
      · exact h
      · exfalso
        have h1 : F 0 < F (0 + 2 * Real.pi) := hmono (by linarith)
        rw [hd 0, h] at h1
        push_cast at h1
        linarith
    rw [← hg]
    simpa using (ContinuousMap.Homotopic.refl κ).comp (Circle.homotopic_id_of_degree_eq_one hdeg)

/-- An embedded loop which runs, in an increasing parameter, along an embedded loop is homotopic to
it. -/
theorem homotopic_of_strictMono_reparam {κ κ' : C(Circle, M)} (hκ : Injective κ)
    (hκ' : Injective κ') {ρ : ℝ → ℝ} (hρ : StrictMono ρ)
    (h : ∀ s, κ' (Circle.exp (2 * Real.pi * s)) = κ (Circle.exp (2 * Real.pi * ρ s))) :
    κ'.Homotopic κ := by
  obtain ⟨F, hF, hmono | hanti, hhom⟩ := exists_lift_reparam hκ hκ' fun z => by
    obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    exact ⟨_, (h s).symm⟩
  · exact hhom hmono
  · exfalso
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    refine not_strictMono_of_forall_exists_int
      (g := fun s => ρ s - F (2 * Real.pi * s) / (2 * Real.pi)) (fun s => ?_) fun u v huv => ?_
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hκ ((h s).symm.trans (hF (2 * Real.pi * s)).symm))
      refine ⟨m, ?_⟩
      field_simp
      linarith
    · have h1 := hρ huv
      have h2 := hanti (mul_lt_mul_of_pos_left huv hpi)
      have h3 := div_lt_div_of_pos_right h2 hpi
      show ρ u - F (2 * Real.pi * u) / _ < ρ v - F (2 * Real.pi * v) / _
      linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- A twist of the framing does not change the free homotopy classes of the cores. -/
theorem IsFramingTwistAt.homotopic_coreLoop {o : Manifold.Orientation I M} {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} {k : Fin n} {a : ℝ × ℝ → M} (hb : IsBandFamily I b)
    (ha : IsBandFamily I (Function.update b k a)) (h : IsFramingTwistAt o b k a) (i : Fin n) :
    (ha.coreLoop i).Homotopic (hb.coreLoop i) := by
  rcases eq_or_ne i k with rfl | hi
  · obtain ⟨-, -, ⟨ρ, hρ, hcore⟩, -⟩ := h
    refine homotopic_of_strictMono_reparam (hb.coreLoop_injective i) (ha.coreLoop_injective i) hρ
      fun s => ?_
    rw [ha.coreLoop_exp, hb.coreLoop_exp, Function.update_self]
    exact hcore s
  · have e : ha.coreLoop i = hb.coreLoop i := hb.eq_coreLoop i fun s => by
      rw [ha.coreLoop_exp, Function.update_of_ne hi]
    rw [e]

end Skein

namespace Homfly

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]

/-- The cores of `L₊` and `L₋` of a skein triple are homotopic one by one. -/
theorem IsFramedSkeinTriple.homotopic_coreLoop {o : Manifold.Orientation I M} {n m : ℕ}
    {bp bm : Fin n → ℝ × ℝ → M} {bz : Fin m → ℝ × ℝ → M} (hp : IsBandFamily I bp)
    (hm : IsBandFamily I bm) (h : IsFramedSkeinTriple o bp bm bz) (i : Fin n) :
    (hp.coreLoop i).Homotopic (hm.coreLoop i) := by
  obtain ⟨φ, hball, -, -, -, ⟨i₁, t₁, c₁, e₁, -, he₁, hover⟩, ⟨i₂, t₂, c₂, e₂, -, he₂, hunder⟩,
    hinter, hout, -⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  refine homotopic_of_eq_off_ball hball.1.continuous hball.2.2 (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    rw [hp.coreLoop_exp] at hz
    rw [hm.coreLoop_exp]
    obtain ⟨x, hx, hxe⟩ := hz
    rcases Skein.Fibred.exists_strand_of_core_eq hp hball.2.2 he₁ he₂
        (fun t ht s hs => (hover t ht s hs).1) (fun t ht s hs => (hunder t ht s hs).1) hinter hx
        hxe.symm with ⟨t, ht, -, rfl, k, hk⟩ | ⟨t, ht, -, rfl, k, hk⟩
    · have h1 := (hover t ht 0 h0).2
      rw [mul_zero, hk, hm.apply_add_int] at h1
      exact ⟨_, oppositeUnderStrip_mem_standardBall ht h0, h1.symm⟩
    · have h1 := (hunder t ht 0 h0).2
      rw [mul_zero, hk, hm.apply_add_int] at h1
      exact ⟨_, oppositeOverStrip_mem_standardBall ht h0, h1.symm⟩
  · obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    rw [hp.coreLoop_exp] at hz
    rw [hp.coreLoop_exp, hm.coreLoop_exp]
    exact hout i s 0 (by simp) hz

omit [T2Space M] [IsManifold I ∞ M] in
/-- The core of a flat trivial circle is null-homotopic. -/
theorem homotopic_coreLoop_circleBand {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : Continuous φ)
    (hb : IsBandFamily I (Fin.append b (circleBand φ))) (j : Fin 1) :
    (hb.coreLoop (Fin.natAdd n j)).Homotopic (ContinuousMap.const Circle (φ 0)) := by
  refine ⟨⟨⟨fun x => φ ((1 - (x.1 : ℝ)) •
    !₂[3 / 2 * (x.2 : ℂ).re, 3 / 2 * (x.2 : ℂ).im, 0]), hφ.comp ?_⟩, fun z => ?_, fun z => ?_⟩⟩
  · refine (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_))
    fin_cases k <;> simp <;> fun_prop
  · obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    show _ = hb.coreLoop _ _
    rw [hb.coreLoop_exp, Fin.append_right]
    simp [circleBand, flatRing, Circle.coe_exp, Complex.exp_re, Complex.exp_im]
  · simp

end Homfly
