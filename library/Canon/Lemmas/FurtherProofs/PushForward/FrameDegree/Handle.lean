/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.KTheory.LoopMonodromy
import Canon.Lemmas.FurtherProofs.PushForward.FrameDegree.Basic
import Canon.Lemmas.FurtherProofs.PushForward.FrameDegree.Lift
import Canon.Lemmas.Topology.AngleCocycle.Group.LineBundles
import Canon.Lemmas.Topology.AngleCocycle.Product

/-!
# The degree of frames over commutators

For a twisting of a simply connected compact group with a product of frames, any continuous
frames over the commutators have on a torus the monodromy of the twisting as their degree.

## Main results

* `KTheory.CompactOperatorBundle.exists_commutatorFrames`: frames over the commutators from the
  action of the group on the frames.
* `KTheory.CompactOperatorBundle.hasFrameDegree_commutator`: the degree.
-/

noncomputable section

open AngleCocycle Set Topology

namespace KTheory.CompactOperatorBundle

section Product

variable {G H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P}
  {Γ X H' P' : Type*} [Group Γ] [TopologicalSpace Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousSMul Γ X] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [Nontrivial H'] [TopologicalSpace P'] [MulAction Γ P'] {τ' : CompactOperatorBundle Γ X H' P'}
  {M : P → P → P'} {c : G → X} {l r : unitary (H →L[ℂ] H) →* unitary (H' →L[ℂ] H')}

/-- **Frames over the commutators**: one map takes the product of `p` and `q` over `x` and `x⁻¹` to
that of `y • p` and `q`, whatever `p` and `q` are, and the image of the frame `f₀` is continuous. -/
theorem exists_commutatorFrames (hM : Continuous fun q : P × P => M q.1 q.2)
    (hproj : ∀ p q, τ'.proj (M p q) = c ((τ.proj p).out * (τ.proj q).out))
    (hl : ∀ p q u, M (τ.act p u) q = τ'.act (M p q) (l u))
    (hr : ∀ p q u, M p (τ.act q u) = τ'.act (M p q) (r u)) {f₀ : P'} (h₀ : τ'.proj f₀ = c 1) :
    ∃ F : G → G → P', Continuous (fun q : G × G => F q.1 q.2) ∧
      ∀ (x y : G) (p q : P) (w : unitary (H' →L[ℂ] H')), τ.proj p = Conjugation.mk x →
        τ.proj q = Conjugation.mk x⁻¹ → τ'.act (M p q) w = f₀ →
        F x y = τ'.act (M (y • p) q) w := by
  choose p hp using fun x : G => τ.surjective_proj (Conjugation.mk x)
  choose q hq using fun x : G => τ.surjective_proj (Conjugation.mk x⁻¹)
  have hpq : ∀ x p q, τ.proj p = Conjugation.mk x → τ.proj q = Conjugation.mk x⁻¹ →
      τ'.proj (M p q) = τ'.proj f₀ := fun x p q hp hq => by
    rw [hproj, hp, hq, h₀]
    exact congrArg c (mul_inv_cancel x)
  choose w hw using fun x => τ'.exists_act_eq _ _ (hpq x _ _ (hp x) (hq x))
  have key : ∀ (x y : G) (p' q' : P) (w' : unitary (H' →L[ℂ] H')), τ.proj p' = Conjugation.mk x →
      τ.proj q' = Conjugation.mk x⁻¹ → τ'.act (M p' q') w' = f₀ →
      τ'.act (M (y • p x) (q x)) (w x) = τ'.act (M (y • p') q') w' := by
    intro x y p' q' w' hp' hq' hw'
    obtain ⟨u, rfl⟩ := τ.exists_act_eq (p x) p' ((hp x).trans hp'.symm)
    obtain ⟨v, rfl⟩ := τ.exists_act_eq (q x) q' ((hq x).trans hq'.symm)
    rw [hr, hl, τ'.act_mul, τ'.act_mul] at hw'
    obtain ⟨θ, hθ⟩ := τ'.exists_phase_of_act_eq ((hw x).trans hw'.symm)
    rw [hθ, τ'.act_phase_mul, τ.smul_act, hr, hl, τ'.act_mul, τ'.act_mul]
  refine ⟨fun x y => τ'.act (M (y • p x) (q x)) (w x), continuous_iff_continuousAt.2 ?_, key⟩
  rintro ⟨x₀, y₀⟩
  obtain ⟨U, hU, hxU, σ, hσ, hσp⟩ := τ.exists_section (Conjugation.mk x₀)
  obtain ⟨U', hU', hxU', σ', hσ', hσp'⟩ := τ.exists_section (Conjugation.mk x₀⁻¹)
  have hmk : Continuous (Conjugation.mk : G → Conjugation G) := continuous_id
  let s : Set (G × G) := {z | Conjugation.mk z.1 ∈ U ∧ Conjugation.mk z.1⁻¹ ∈ U'}
  have hs : IsOpen s := (hU.preimage (hmk.comp continuous_fst)).inter
    (hU'.preimage (hmk.comp continuous_fst.inv))
  have hσs : ContinuousOn (fun z : G × G => σ (Conjugation.mk z.1)) s :=
    hσ.comp (hmk.comp continuous_fst).continuousOn fun z hz => hz.1
  have hσs' : ContinuousOn (fun z : G × G => σ' (Conjugation.mk z.1⁻¹)) s :=
    hσ'.comp (hmk.comp continuous_fst.inv).continuousOn fun z hz => hz.2
  obtain ⟨O, hO, hxO, hOs, v, hv, hvf⟩ := τ'.exists_act_lift_near hs
    (continuousOn_const (c := f₀)) (hM.comp_continuousOn (hσs.prodMk hσs'))
    (fun z hz => (hpq z.1 _ _ (hσp _ hz.1) (hσp' _ hz.2)).symm) (y₀ := (x₀, y₀)) ⟨hxU, hxU'⟩
  have hc : ContinuousOn (fun z : G × G => τ'.act (M (z.2 • σ (Conjugation.mk z.1))
      (σ' (Conjugation.mk z.1⁻¹))) (v z)) O :=
    τ'.continuousOn_act_of_strong hv (hM.comp_continuousOn
      ((τ.continuous_smul.comp_continuousOn (continuousOn_snd.prodMk (hσs.mono hOs))).prodMk
        (hσs'.mono hOs)))
  exact (hc.congr fun z hz => key z.1 z.2 _ _ _ (hσp _ (hOs hz).1) (hσp' _ (hOs hz).2)
    (hvf z hz)).continuousAt (hO.mem_nhds hxO)

/-- The operators that one factor of a product gives do not depend on the other factor. -/
theorem star_mul_map_mul_eq (hr : ∀ p q u, M p (τ.act q u) = τ'.act (M p q) (r u))
    (hlr : ∀ u v, Commute (l u) (r v)) {f₀ : P'} {p q q' : P} (hq : τ.proj q = τ.proj q')
    {w w' : unitary (H' →L[ℂ] H')} (hw : τ'.act (M p q) w = f₀) (hw' : τ'.act (M p q') w' = f₀)
    (u : unitary (H →L[ℂ] H)) : star w * l u * w = star w' * l u * w' := by
  obtain ⟨v, rfl⟩ := τ.exists_act_eq q q' hq
  rw [hr, τ'.act_mul] at hw'
  obtain ⟨θ, rfl⟩ := τ'.exists_phase_of_act_eq (hw.trans hw'.symm)
  calc star (phase θ * (r v * w')) * l u * (phase θ * (r v * w'))
      = star (r v * w') * l u * (r v * w') :=
        Subtype.ext (star_mul_mul_eq_of_eq_smul (coe_phase_mul θ _) _)
    _ = star w' * (star (r v) * (l u * r v)) * w' := by simp only [star_mul, mul_assoc]
    _ = star w' * l u * w' := by
        rw [(hlr u v).eq, ← mul_assoc (star (r v)), Unitary.star_mul_self, one_mul]

/-- **The operators that a torus gives along a loop.** -/
theorem exists_loopFamily (hM : Continuous fun q : P × P => M q.1 q.2)
    (hproj : ∀ p q, τ'.proj (M p q) = c ((τ.proj p).out * (τ.proj q).out))
    (hl : ∀ p q u, M (τ.act p u) q = τ'.act (M p q) (l u))
    (hr : ∀ p q u, M p (τ.act q u) = τ'.act (M p q) (r u)) (hlr : ∀ u v, Commute (l u) (r v))
    (hlc : ∀ w : ℝ × ℝ → unitary (H →L[ℂ] H), (∀ v, Continuous fun s => (w s : H →L[ℂ] H) v) →
      ∀ v, Continuous fun s => (l (w s) : H' →L[ℂ] H') v)
    (hls : ∀ (u : unitary (H →L[ℂ] H)) (z : Circle), (u : H →L[ℂ] H) = (z : ℂ) • 1 →
      (l u : H' →L[ℂ] H') = (z : ℂ) • 1)
    {f₀ : P'} (h₀ : τ'.proj f₀ = c 1) {ι : Type*} [Fintype ι] [DecidableEq ι] {a : (ι → ℝ) → G}
    {γ : ℝ → Conjugation G} {ℓ : ι → ℝ} (hℓ : τ.HasLoopMonodromy a γ ℓ) (j : ι) {m : ℤ}
    (hm : ℓ j = m) :
    ∃ μ : unitInterval → ℝ → unitary (H' →L[ℂ] H'),
      IsStrongOn (fun z : unitInterval × ℝ => μ z.1 z.2) univ ∧
      (∀ (s : unitInterval) (t : ℝ), ∃ (p q : P) (w : unitary (H' →L[ℂ] H')), τ.proj p = γ s ∧
        τ.proj q = Conjugation.mk (γ s).out⁻¹ ∧ τ'.act (M p q) w = f₀ ∧
        τ'.act (M (a (Pi.single j t) • p) q) w = τ'.act f₀ (μ s t)) ∧
      (∀ s t (b : ℤ), μ s (t + b) = μ s t) ∧
      ∀ t : ℝ, μ 1 t = phase ((m * t : ℝ) : UnitAddCircle) * μ 0 t := by
  obtain ⟨hγ, ⟨S⟩, hS⟩ := hℓ
  have hfr : Continuous fun s : unitInterval => S.frame s :=
    S.continuous_frame.comp_continuous continuous_subtype_val fun s => s.2
  have hγc : Continuous fun s : unitInterval => γ s :=
    (τ.continuous_proj.comp hfr).congr fun s => S.proj_frame s s.2
  choose q hq using fun s : unitInterval => τ.surjective_proj (Conjugation.mk (γ s).out⁻¹)
  have hpq : ∀ (s : unitInterval) q, τ.proj q = Conjugation.mk (γ s).out⁻¹ →
      τ'.proj (M (S.frame s) q) = τ'.proj f₀ := fun s q hq => by
    rw [hproj, S.proj_frame s s.2, hq, h₀]
    exact congrArg c (mul_inv_cancel (γ s).out)
  choose w hw using fun s : unitInterval => τ'.exists_act_eq _ _ (hpq s _ (hq s))
  refine ⟨fun s t => star (w s) * l (S.rep s (Pi.single j t)) * w s, fun v z _ => ?_,
    fun s t => ⟨S.frame s, q s, w s, S.proj_frame s s.2, hq s, hw s, ?_⟩, fun s t b => ?_,
    fun t => ?_⟩
  · obtain ⟨U, hU, hxU, σ, hσ, hσp⟩ := τ.exists_section (Conjugation.mk (γ z.1).out⁻¹)
    have hinv : Continuous fun s : unitInterval => Conjugation.mk (γ s).out⁻¹ :=
      Continuous.inv (G := G) hγc
    obtain ⟨O, hO, hzO, hOs, u, hu, huf⟩ := τ'.exists_act_lift_near (hU.preimage hinv)
      (continuousOn_const (c := f₀)) (hM.comp_continuousOn (hfr.continuousOn.prodMk
        (hσ.comp hinv.continuousOn fun s hs => hs))) (fun s hs => (hpq s _ (hσp _ hs)).symm) hxU
    have hz : Continuous fun z : ℝ × ℝ =>
        ((projIcc (0 : ℝ) 1 zero_le_one z.1 : ℝ), (Pi.single j z.2 : ι → ℝ)) :=
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
        ((continuous_single j).comp continuous_snd)
    have hρ := hlc (fun z => S.rep (projIcc (0 : ℝ) 1 zero_le_one z.1) (Pi.single j z.2)) fun v =>
      (S.continuous_rep v).comp_continuous hz fun z => ⟨Subtype.coe_prop _, trivial⟩
    have hr' : IsStrongOn (fun z : unitInterval × ℝ => l (S.rep z.1 (Pi.single j z.2)))
        (Prod.fst ⁻¹' O) := fun v => by
      have h := (hρ v).comp (continuous_subtype_val.prodMap continuous_id :
        Continuous (Prod.map Subtype.val id : unitInterval × ℝ → ℝ × ℝ))
      refine h.continuousOn.congr fun z _ => ?_
      rw [Function.comp_apply, Prod.map_fst, projIcc_val]
      rfl
    have hu' := hu.comp (g := (Prod.fst : unitInterval × ℝ → unitInterval)) (t := Prod.fst ⁻¹' O)
      continuous_fst.continuousOn fun z hz => hz
    have hwu : ∀ s ∈ O, ∀ x, star (w s) * l x * w s = star (u s) * l x * u s := fun s hs =>
      star_mul_map_mul_eq (p := S.frame s) hr hlr ((hq s).trans (hσp _ (hOs hs)).symm) (hw s)
        (huf s hs)
    have hc : IsStrongOn (fun z : unitInterval × ℝ =>
        star (w z.1) * l (S.rep z.1 (Pi.single j z.2)) * w z.1) (Prod.fst ⁻¹' O) :=
      ((hu'.star.mul hr').mul hu').congr fun z hz => hwu z.1 hz (S.rep z.1 (Pi.single j z.2))
    exact ((hc v).continuousAt ((hO.preimage continuous_fst).mem_nhds hzO)).continuousWithinAt
  · rw [S.smul_frame s s.2, hl, τ'.act_mul, ← hw s, τ'.act_mul, ← mul_assoc, ← mul_assoc,
      Unitary.mul_star_self, one_mul]
  · have hb : (fun i => ((Pi.single j b : ι → ℤ) i : ℝ)) = Pi.single j (b : ℝ) := by
      funext i
      rcases eq_or_ne i j with rfl | h <;> simp [*]
    show star (w s) * l (S.rep s (Pi.single j (t + b))) * w s = _
    rw [Pi.single_add, S.rep_add s s.2, ← hb, S.rep_int s s.2, mul_one]
  · obtain ⟨v, hv⟩ := τ.exists_act_eq (S.frame 0) (S.frame 1) (by
      rw [S.proj_frame 0 (by simp), S.proj_frame 1 (by simp), hγ])
    have hlp : ∀ θ : UnitAddCircle, l (phase θ) = phase θ := fun θ =>
      Subtype.ext (hls _ (AddCircle.toCircle θ) (coe_phase θ))
    have hv' : v * S.rep 1 (Pi.single j t) =
        phase ((m * t : ℝ) : UnitAddCircle) * (S.rep 0 (Pi.single j t) * v) := by
      refine Subtype.ext ((hS S v hv.symm (Pi.single j t)).trans ?_)
      rw [coe_phase_mul, AddCircle.toCircle_apply_mk]
      simp [Pi.single_apply, hm]
    have h1 := hw 1
    rw [Icc.coe_one, ← hv, hl, τ'.act_mul] at h1
    have h := congrArg l hv'
    rw [map_mul, map_mul, map_mul, hlp] at h
    have h0 := star_mul_map_mul_eq (p := S.frame 0) hr hlr
      ((hq 0).trans ((hq 1).trans (by rw [Icc.coe_one, hγ, Icc.coe_zero])).symm) (hw 0) h1
      (S.rep 0 (Pi.single j t))
    show star (w 1) * l (S.rep 1 (Pi.single j t)) * w 1 =
      phase _ * (star (w 0) * l (S.rep 0 (Pi.single j t)) * w 0)
    calc star (w 1) * l (S.rep 1 (Pi.single j t)) * w 1
        = star (w 1) * (star (l v) * (l v * l (S.rep 1 (Pi.single j t)))) * w 1 := by
          rw [← mul_assoc (star (l v)), Unitary.star_mul_self, one_mul]
      _ = phase ((m * t : ℝ) : UnitAddCircle) *
            (star (l v * w 1) * l (S.rep 0 (Pi.single j t)) * (l v * w 1)) := by
          rw [h, mul_phase_mul, mul_phase_mul, star_mul]
          simp only [mul_assoc]
      _ = _ := by rw [h0]

end Product

variable {G H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P}
  {Γ X H' P' : Type*} [Group Γ] [TopologicalSpace Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousSMul Γ X] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [Nontrivial H'] [TopologicalSpace P'] [MulAction Γ P'] {τ' : CompactOperatorBundle Γ X H' P'}

/-- **Frames over the commutators have the degree of the monodromy on the torus.**  Here `M` is a
product of frames of `τ`, with values in the frames of a twisting `τ'` over the products. -/
theorem hasFrameDegree_commutator {M : P → P → P'}
    (hM : Continuous fun q : P × P => M q.1 q.2) {c : G → X}
    (hproj : ∀ p q, τ'.proj (M p q) = c ((τ.proj p).out * (τ.proj q).out))
    {l r : unitary (H →L[ℂ] H) →* unitary (H' →L[ℂ] H')}
    (hl : ∀ p q u, M (τ.act p u) q = τ'.act (M p q) (l u))
    (hr : ∀ p q u, M p (τ.act q u) = τ'.act (M p q) (r u)) (hlr : ∀ u v, Commute (l u) (r v))
    (hlc : ∀ w : ℝ × ℝ → unitary (H →L[ℂ] H), (∀ v, Continuous fun s => (w s : H →L[ℂ] H) v) →
      ∀ v, Continuous fun s => (l (w s) : H' →L[ℂ] H') v)
    (hls : ∀ (u : unitary (H →L[ℂ] H)) (z : Circle), (u : H →L[ℂ] H) = (z : ℂ) • 1 →
      (l u : H' →L[ℂ] H') = (z : ℂ) • 1)
    {F : G → G → P'} (hF : Continuous fun q : G × G => F q.1 q.2)
    (hFp : ∀ x y, τ'.proj (F x y) = c ((x * y * x⁻¹ * y⁻¹)⁻¹))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a : (ι → ℝ) → G} (ha : Continuous a)
    (hadd : ∀ y y', a (y + y') = a y * a y') (hint : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1)
    (i j : ι) {ℓ : ι → ℝ}
    (hℓ : τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single i s))) ℓ) {m : ℤ}
    (hm : ℓ j = m) :
    τ'.HasFrameDegree (fun s t => F (a (Pi.single i s)) (a (Pi.single j t))) (-m) := by
  obtain ⟨f₀, h₀⟩ := τ'.surjective_proj (c 1)
  obtain ⟨F', hF', hFM⟩ := exists_commutatorFrames hM hproj hl hr h₀
  obtain ⟨μ, hμ, hμF, hμb, hμ1⟩ := exists_loopFamily hM hproj hl hr hlr hlc hls h₀ hℓ j hm
  obtain ⟨θ, hθ, hθF⟩ := τ'.exists_unitaryLift (W := G × G) (f := fun z => F z.1 z.2)
    (g := fun z => F' z.1 z.2) (hasTrivialLineBundles_group.prod hasTrivialLineBundles_group)
    hF hF' fun z => by
      obtain ⟨p, hp⟩ := τ.surjective_proj (Conjugation.mk z.1)
      obtain ⟨q, hq⟩ := τ.surjective_proj (Conjugation.mk z.1⁻¹)
      obtain ⟨w, hw⟩ := τ'.exists_act_eq (M p q) f₀ (by
        rw [hproj, hp, hq, h₀]
        exact congrArg c (mul_inv_cancel z.1))
      rw [hFM z.1 z.2 p q w hp hq hw, τ'.proj_act, hproj, τ.proj_smul, hp, hq, hFp]
      refine congrArg c ?_
      show _ = z.2 * z.1 * z.2⁻¹ * z.1⁻¹
      group
  have hFμ : ∀ (s : unitInterval) (t : ℝ), F (a (Pi.single i s)) (a (Pi.single j t)) =
      τ'.act f₀ (μ s t * θ (a (Pi.single i s), a (Pi.single j t))) := fun s t => by
    obtain ⟨p, q, w, hp, hq, hw, h⟩ := hμF s t
    rw [← τ'.act_mul, ← h, ← hFM _ _ p q w hp hq hw]
    exact (hθF (_, _)).symm
  have hone : ∀ (k : ι) (s : ℝ) (n : ℤ), a (Pi.single k (s + n)) = a (Pi.single k s) :=
    fun k s n => by
      have hn : (fun i => ((Pi.single k n : ι → ℤ) i : ℝ)) = Pi.single k (n : ℝ) := by
        funext i
        rcases eq_or_ne i k with rfl | h <;> simp [*]
      rw [Pi.single_add, hadd, ← hn, hint, mul_one]
  let Θ : unitInterval → ℝ → unitary (H' →L[ℂ] H') := fun s t =>
    phase ((-(m * s * t) : ℝ) : UnitAddCircle) * (star (μ 0 t * θ (1, a (Pi.single j t))) *
      (μ s t * θ (a (Pi.single i s), a (Pi.single j t))))
  have hk : ∀ k : ι, Continuous fun s : ℝ => a (Pi.single k s) := fun k =>
    ha.comp (continuous_single (A := fun _ : ι => ℝ) k)
  have hΘ : IsStrongOn (fun z : unitInterval × ℝ => Θ z.1 z.2) univ := by
    have h1 : IsStrongOn (fun z : unitInterval × ℝ => μ 0 z.2) univ :=
      hμ.comp (g := fun z : unitInterval × ℝ => (0, z.2)) (by fun_prop) fun _ _ => trivial
    have h2 : IsStrongOn (fun z : unitInterval × ℝ => θ (1, a (Pi.single j z.2))) univ :=
      hθ.comp (g := fun z : unitInterval × ℝ => (1, a (Pi.single j z.2)))
        (continuous_const.prodMk ((hk j).comp continuous_snd)).continuousOn fun _ _ => trivial
    have h3 : IsStrongOn (fun z : unitInterval × ℝ =>
        θ (a (Pi.single i z.1), a (Pi.single j z.2))) univ :=
      hθ.comp (g := fun z : unitInterval × ℝ => (a (Pi.single i z.1), a (Pi.single j z.2)))
        (((hk i).comp (continuous_subtype_val.comp continuous_fst)).prodMk
          ((hk j).comp continuous_snd)).continuousOn fun _ _ => trivial
    exact ((h1.mul h2).star.mul (hμ.mul h3)).phase_mul
      ((AddCircle.continuous_mk' 1).comp (by fun_prop)).continuousOn
  have ha0 : a (Pi.single i 0) = 1 := by
    rw [Pi.single_zero, ← hint 0]
    exact congrArg a (funext fun _ => Int.cast_zero.symm)
  have ha1 : a (Pi.single i 1) = 1 := by
    have h := hone i 0 1
    rwa [zero_add, Int.cast_one, ha0] at h
  have hΘ0 : ∀ t, Θ 0 t = 1 := fun t => by
    simp only [Θ, Icc.coe_zero, ha0, mul_zero, zero_mul, neg_zero, AddCircle.coe_zero, phase_zero,
      one_mul, Unitary.star_mul_self]
  have hΘ1 : ∀ t, Θ 1 t = 1 := fun t => by
    simp only [Θ, Icc.coe_one, ha1, hμ1, mul_one]
    rw [mul_assoc (phase _), mul_phase_mul, ← mul_assoc, ← phase_add, Unitary.star_mul_self,
      ← AddCircle.coe_add, neg_add_cancel, AddCircle.coe_zero, phase_zero, one_mul]
  have hΘF : ∀ (s : unitInterval) (t : ℝ), F (a (Pi.single i s)) (a (Pi.single j t)) =
      τ'.act (F (a (Pi.single i 0)) (a (Pi.single j t))) (Θ s t) := fun s t => by
    have h := hFμ 0 t
    rw [Icc.coe_zero, ha0] at h
    rw [hFμ s t, ha0, h, τ'.act_mul, mul_phase_mul, τ'.act_phase_mul, ← mul_assoc,
      Unitary.mul_star_self, one_mul]
  have hΘb : ∀ (s : unitInterval) (t : ℝ) (d : ℤ),
      Θ s (t + d) = phase ((-(m * s * d) : ℝ) : UnitAddCircle) * Θ s t := fun s t d => by
    simp only [Θ]
    rw [hμb, hμb, hone, mul_add, neg_add_rev, AddCircle.coe_add, phase_add, mul_assoc]
  clear_value Θ
  have hfr : ∀ s : ℝ, Int.fract s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  refine ⟨fun s t => Θ ⟨Int.fract s, hfr s⟩ t, fun v => ?_, fun s t => ?_, fun s t b d => ?_⟩
  · refine (ContinuousOn.comp_fract (s := Prod.fst)
      (f := fun (q : ℝ × ℝ) (s : ℝ) => (Θ (projIcc 0 1 zero_le_one s) q.2 : H' →L[ℂ] H') v)
      (Continuous.continuousOn ?_) continuous_fst fun q => ?_).congr fun q => ?_
    · exact (continuousOn_univ.1 (hΘ v)).comp
        (f := fun x : (ℝ × ℝ) × ℝ => (projIcc 0 1 zero_le_one x.2, x.1.2))
        ((continuous_projIcc.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst))
    · rw [projIcc_left, projIcc_right]
      exact congrArg (fun u : unitary (H' →L[ℂ] H') => (u : H' →L[ℂ] H') v)
        ((hΘ0 q.2).trans (hΘ1 q.2).symm)
    · rw [projIcc_of_mem _ (hfr q.1)]
  · have h := hone i (Int.fract s) ⌊s⌋
    rw [Int.fract_add_floor] at h
    exact (congrArg (F · (a (Pi.single j t))) h).trans (hΘF ⟨_, hfr s⟩ t)
  · simp only [Int.fract_add_intCast, hΘb, coe_phase_mul, AddCircle.toCircle_apply_mk]
    congr 2
    refine Circle.exp_eq_exp.2 ⟨m * ⌊s⌋ * d, ?_⟩
    have hs := Int.fract_add_floor s
    push_cast
    linear_combination -(2 * Real.pi * m * d) * hs

end KTheory.CompactOperatorBundle
