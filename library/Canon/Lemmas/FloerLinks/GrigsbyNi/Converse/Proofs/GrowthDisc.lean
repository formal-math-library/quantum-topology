/-
Lemmas only: the disc across the closed strands as a linear sheet of the exterior of their tubes.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.GrowthDiscMap
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.GrowthSheet
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.PlanarHoles
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.CoverSheet

/-!
# The disc across closed strands

In the exterior of thin tubes about closed strands and their axis, the level one of the straightened
height is a disc bent near the strands, less `n` holes.  So it is a linear sheet: along every
strand it has the degree of the period of the cycle, about the axis the degree one, and its
Euler bound is `n - 1`.

## Main results

* `FloerLinks.GrigsbyNi.exists_discSheet`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Canon.Sutured Manifold3.DoubleSum
  Braid.ClosedBraid
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

variable {n : ℕ} {E : StrandFamily n} {ρ η : ℝ}
  {τ : Fin (numCycles E.next) → ℝ × ℂ → ℂ × ℝ} {tube : Fin n → ℝ × ℂ → ℂ × ℝ}

/-- The angle `2π t` is trivial exactly at whole numbers. -/
theorem coe_exp_two_pi_eq_one_iff (t : ℝ) :
    (Circle.exp (2 * π * t) : ℂ) = 1 ↔ ∃ k : ℤ, t = k := by
  rw [Circle.coe_eq_one, Circle.exp_eq_one]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
  exact mul_left_cancel₀ Real.two_pi_pos.ne' (h.trans (mul_comm _ _))

/-- **The disc across the strands is a linear sheet of Euler bound `n - 1`.** -/
theorem exists_discSheet (hn : 0 < n) (hτ : IsLiftedTube E ρ τ)
    (htube : IsStrandTube E τ 0 tube) (ht : IsThinTube E η tube) {A s : ℝ} (hA : 0 < A)
    (hs : 0 ≤ s) (hρ : A * ρ ≤ √s) {L₀ : Link (𝓡 3) SphereThree (numCycles E.next + 1)}
    (hL₀ : IsTwistedClosure E 0 false L₀) (T₀ : Tube L₀)
    (hT₀ : ∀ θ w, T₀ 0 (θ, w) = axisTube A s hA hs 0 (θ, w))
    (hT₀s : ∀ j p, T₀ j.succ p = torusProj 0 (τ j p)) :
    ∃ ψ, IsLinearSheet T₀ ψ
      (Fin.cons 0 fun j => (Function.minimalPeriod E.next (cycleMin E.next j) : ℤ))
      (Fin.cons 1 0) (n - 1) := by
  classical
  obtain ⟨ψ, hsm, hnorm, hψτ, hψtube, hψout⟩ := exists_discMap hτ htube T₀ hT₀s
  obtain ⟨γ, hγc, hγ⟩ := ht.exists_crossing htube hτ
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  set X := (⋃ i, T₀.circleTube i '' (univ ×ˢ ball 0 1))ᶜ
  set R := √(1 + s) / A
  set f : Fin n → ℂ → ℂ := fun i v => (tube i (γ i (0, v), v)).1
  set g : Fin n → ℂ → SphereThree := fun i v => torusProj 0 (tube i (γ i (fade v, v), v))
  set plain : ℂ → SphereThree := fun z => torusProj 0 (z, 0)
  have hR : 0 ≤ R := div_nonneg (Real.sqrt_nonneg _) hA.le
  have hρR : ρ < R := by
    rw [lt_div_iff₀ hA, mul_comm]
    exact hρ.trans_lt (Real.sqrt_lt_sqrt hs (by linarith))
  -- points over the tubes
  have hon : ∀ i u v, ∃ (j : Fin (numCycles E.next)) (θ : ℝ),
      T₀ j.succ (θ, v) = torusProj 0 (tube i (u, v)) := fun i u v => by
    obtain ⟨j, e, he⟩ := htube.exists_eq_zero i
    exact ⟨j, 2 * π / Function.minimalPeriod E.next (cycleMin E.next j) * (u + e), by
      rw [hT₀s, he, sub_eq_add_neg, ← Int.cast_neg, torusProj_add_int]⟩
  have hslice : ∀ i v, ‖v‖ ≤ 3 → plain (f i v) = torusProj 0 (tube i (γ i (0, v), v)) :=
    fun i v hv => congrArg (torusProj 0) <| Prod.ext rfl <| by
      have := (hγ i 0 h01 v hv).2.1
      simp only [lineSlide, sub_zero, one_mul, zero_mul, add_zero] at this
      exact this.symm
  have hsame : ∀ {i i' : Fin n} {l l' : ℝ} {v v' : ℂ}, l ∈ Icc (0 : ℝ) 1 → l' ∈ Icc (0 : ℝ) 1 →
      ‖v‖ ≤ 3 → ‖v'‖ ≤ 3 → torusProj 0 (tube i (γ i (l, v), v)) =
        torusProj 0 (tube i' (γ i' (l', v'), v')) → i = i' ∧ v = v' := by
    intro i i' l l' v v' hl hl' hv hv' he
    obtain ⟨h1, -, h2⟩ := htube.eq_of_torusProj_eq hτ he (by
      rw [abs_lt]
      constructor <;> linarith [(hγ i l hl v hv).1.1, (hγ i l hl v hv).1.2,
        (hγ i' l' hl' v' hv').1.1, (hγ i' l' hl' v' hv').1.2, ht.lt_half])
    exact ⟨h1, h2⟩
  have hfinj : ∀ {i i' v v'}, ‖v‖ ≤ 3 → ‖v'‖ ≤ 3 → f i v = f i' v' → i = i' ∧ v = v' :=
    fun {i i' v v'} hv hv' he =>
      hsame h01 h01 hv hv' (by rw [← hslice i v hv, he, hslice i' v' hv'])
  have hcap : ∀ z (j : Fin (numCycles E.next)) θ w, ‖w‖ ≤ 3 → T₀ j.succ (θ, w) = plain z →
      ∃ i v, ‖v‖ = ‖w‖ ∧ z = f i v := by
    intro z j θ w hw he
    obtain ⟨i, u, v, hu, hv, h'⟩ := htube.exists_mem_Ico hτ (-η) j θ w
    have hv3 : ‖v‖ ≤ 3 := hv.trans_le hw
    rw [hT₀s, h'] at he
    obtain ⟨k, hk⟩ := (torusProj_eq_iff 0).1 he.symm
    obtain ⟨hwin, h0⟩ := ht.eq_zero_of_slide_eq_int htube hτ i (l := 0) h01 hv3
      (s := u) ⟨hu.1, by linarith [hu.2]⟩ (k := k) (by simp [lineSlide, hk])
    refine ⟨i, v, hv, ?_⟩
    show z = (tube i (γ i (0, v), v)).1
    rw [← (hγ i 0 h01 v hv3).2.2 u hwin h0, hk]
  have hholes : IsHoleFamily R f := by
    refine ⟨fun i => ?_, fun i i' v hv v' hv' he => hfinj ?_ ?_ he,
      fun i v hv => (htube.norm_lt hτ i _).trans hρR⟩
    · exact continuous_fst.comp_continuousOn ((htube.contDiff hτ i).continuous.comp_continuousOn
        (((hγc i).comp (continuousOn_const.prodMk continuousOn_id) fun v hv =>
          ⟨h01, closedBall_subset_closedBall (by norm_num) hv⟩).prodMk continuousOn_id))
    · linarith [mem_closedBall_zero_iff.1 hv]
    · linarith [mem_closedBall_zero_iff.1 hv']
  -- the exterior
  have hgX : ∀ i v, g i v ∈ X ↔ 1 ≤ ‖v‖ := fun i v => by
    obtain ⟨j, θ, hj⟩ := hon i (γ i (fade v, v)) v
    show torusProj 0 (tube i (γ i (fade v, v), v)) ∈ X ↔ _
    rw [← hj, ← T₀.circleTube_exp]
    exact circleTube_mem_exterior_iff T₀ j.succ (Circle.exp θ, v)
  have hwall : ∀ p : ℂ × ℝ,
      torusProj 0 p ∈ X ↔ ‖p.1‖ ≤ R ∧
        ∀ (j : Fin (numCycles E.next)) θ w, ‖w‖ < 1 → T₀ j.succ (θ, w) ≠ torusProj 0 p := by
    intro p
    have hq : R < ‖p.1‖ ↔
        √s < A * ‖p.1‖ ∧ (√(A ^ 2 * ‖p.1‖ ^ 2 - s))⁻¹ < 1 := by
      have hp := norm_nonneg p.1
      rw [div_lt_iff₀ hA, mul_comm ‖p.1‖, ← mul_pow]
      refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
      · have h' := (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt h)).1 h
        refine ⟨(Real.sqrt_le_sqrt (by linarith)).trans_lt h, inv_lt_one_of_one_lt₀ ?_⟩
        rw [Real.lt_sqrt zero_le_one]
        linarith
      · have h0 : 0 < A * ‖p.1‖ := (Real.sqrt_nonneg s).trans_lt h1
        rw [Real.sqrt_lt' h0]
        have h3 := (Real.sqrt_lt' h0).1 h1
        rw [inv_lt_one₀ (Real.sqrt_pos.2 (by linarith)), Real.lt_sqrt zero_le_one] at h2
        linarith
    rw [show X = (⋃ i, T₀.circleTube i '' (univ ×ˢ ball 0 1))ᶜ from rfl, mem_compl_iff,
      ← setOf_norm_mem_Iio, torusProj_mem_tubes_iff hA hs hL₀ T₀ hT₀ hT₀s]
    simp only [mem_Iio, ← hq, not_or, not_lt, not_exists, not_and]
    refine ⟨fun h => ⟨h.2, fun j θ w hw he => ?_⟩, fun h => ⟨fun j θ w l hw he => ?_, h.1⟩⟩
    · obtain ⟨l, hl⟩ := (torusProj_eq_iff 0).1 ((hT₀s j (θ, w)).symm.trans he)
      exact h.1 j θ w l hw hl
    · exact h.2 j θ w hw (by rw [hT₀s, he, torusProj_add_int])
  -- the closed tubes of radius three
  set K : Set SphereThree :=
    ⋃ j : Fin (numCycles E.next), T₀.circleTube j.succ '' (univ ×ˢ closedBall 0 3)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun j => ((isCompact_univ.prod
    (isCompact_closedBall (0 : ℂ) 3)).image
      (T₀.isOpenEmbedding_circleTube j.succ).continuous).isClosed
  have hKmem : ∀ (j : Fin (numCycles E.next)) θ w, ‖w‖ ≤ 3 → T₀ j.succ (θ, w) ∈ K :=
    fun j θ w hw => mem_iUnion.2 ⟨j, (Circle.exp θ, w),
      ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, T₀.circleTube_exp j.succ θ w⟩
  have hψK : ∀ p : ℂ × ℝ, torusProj 0 p ∉ K →
      ψ (torusProj 0 p) = (Circle.exp (2 * π * p.2) : ℂ) := fun p hp =>
    hψout p fun j θ w hw he => hp (he ▸ hKmem j θ w hw.le)
  have hψg : ∀ i v, ‖v‖ ≤ 3 → ψ (g i v) = 1 := fun i v hv => by
    rw [hψtube, (hγ i _ (fade_mem_Icc v) v hv).2.1, mul_zero, Circle.exp_zero, Circle.coe_one]
  -- the points of the level one
  have hclass : ∀ x ∈ X, ψ x = 1 →
      (∃ i v, 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 3 ∧ x = g i v) ∨ ∃ z, x = plain z ∧ x ∉ K := by
    intro x hx h1
    obtain ⟨p, rfl⟩ : x ∈ range (torusProj 0) := by
      rw [range_torusProj]
      refine by_contra fun h => ?_
      obtain ⟨θ, hθ⟩ := hL₀.range_axis.ge h
      exact (Link.mem_complement _ x).1 (exterior_subset_complement T₀ hx) 0 θ hθ
    by_cases hp : torusProj 0 p ∈ K
    · obtain ⟨j, ⟨z, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 hp
      obtain ⟨i, u, v, hu, hv, h'⟩ := htube.exists_mem_Ico hτ (-η) j (Complex.arg (z : ℂ)) w
      have hv3 : ‖v‖ ≤ 3 := hv.trans_le (mem_closedBall_zero_iff.1 hw)
      have hxp : torusProj 0 p = torusProj 0 (tube i (u, v)) := by
        rw [← he, ← h', ← hT₀s]
        rfl
      rw [hxp, hψtube] at h1
      obtain ⟨k, hk⟩ := (coe_exp_two_pi_eq_one_iff _).1 h1
      obtain ⟨hwin, h0⟩ := ht.eq_zero_of_slide_eq_int htube hτ i (fade_mem_Icc v) hv3
        (s := u) ⟨hu.1, by linarith [hu.2]⟩ hk
      have hg : torusProj 0 p = g i v := by
        rw [hxp, (hγ i _ (fade_mem_Icc v) v hv3).2.2 u hwin h0]
      exact Or.inl ⟨i, v, (hgX i v).1 (hg ▸ hx), hv3, hg⟩
    · rw [hψK p hp] at h1
      obtain ⟨k, hk⟩ := (coe_exp_two_pi_eq_one_iff _).1 h1
      have hpl : torusProj 0 p = plain p.1 := by
        rw [← Prod.mk.eta (p := p), hk, ← zero_add (k : ℝ)]
        exact torusProj_add_int 0 (p.1, 0) k
      exact Or.inr ⟨p.1, hpl, hp⟩
  -- the bent holed disc
  set ι : Fin n × closedBall (0 : ℂ) 3 → ℂ := fun q => f q.1 q.2
  have hι : Injective ι := fun q q' he => by
    obtain ⟨h1, h2⟩ := hfinj (mem_closedBall_zero_iff.1 q.2.2) (mem_closedBall_zero_iff.1 q'.2.2) he
    exact Prod.ext h1 (Subtype.ext h2)
  set H : ℂ → SphereThree := extend ι (fun q => g q.1 q.2) plain
  have hHf : ∀ i v, ‖v‖ ≤ 3 → H (f i v) = g i v := fun i v hv =>
    hι.extend_apply _ plain (i, ⟨v, mem_closedBall_zero_iff.2 hv⟩)
  have hHout : ∀ z, (∀ i v, ‖v‖ ≤ 3 → f i v ≠ z) → H z = plain z := fun z hz =>
    extend_apply' _ _ _ fun ⟨q, hq⟩ => hz q.1 q.2 (mem_closedBall_zero_iff.1 q.2.2) hq
  have hplainK : ∀ z, plain z ∈ K → ∃ i v, ‖v‖ ≤ 3 ∧ f i v = z := fun z hz => by
    obtain ⟨j, ⟨y, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 hz
    obtain ⟨i, v, hv, rfl⟩ := hcap z j _ w (mem_closedBall_zero_iff.1 hw) he
    exact ⟨i, v, hv.trans_le (mem_closedBall_zero_iff.1 hw), rfl⟩
  have hdisc : ∀ i v, ‖v‖ ≤ 3 → (f i v ∈ holedDisc R f ↔ 1 ≤ ‖v‖) := fun i v hv => by
    refine ⟨fun h => not_lt.1 fun hlt => h.2 (mem_iUnion.2
      ⟨i, v, mem_ball_zero_iff.2 hlt, rfl⟩), fun h => ⟨mem_closedBall_zero_iff.2
        ((htube.norm_lt hτ i _).trans hρR).le, fun hx => ?_⟩⟩
    obtain ⟨i', v', hv', he⟩ := mem_iUnion.1 hx
    rw [mem_ball_zero_iff] at hv'
    rw [← (hfinj (by linarith) hv he).2] at h
    exact h.not_gt hv'
  have hmaps : ∀ z ∈ holedDisc R f, H z ∈ X ∧ ψ (H z) = 1 := fun z hz => by
    by_cases h : ∃ i v, ‖v‖ ≤ 3 ∧ f i v = z
    · obtain ⟨i, v, hv, rfl⟩ := h
      rw [hHf i v hv]
      exact ⟨(hgX i v).2 ((hdisc i v hv).1 hz), hψg i v hv⟩
    · push Not at h
      rw [hHout z h]
      refine ⟨(hwall (z, 0)).2 ⟨mem_closedBall_zero_iff.1 hz.1, fun j θ w hw he => ?_⟩, ?_⟩
      · obtain ⟨i, v, hv, hzv⟩ := hcap z j θ w (by linarith) he
        exact h i v (by linarith) hzv.symm
      · rw [hψK (z, 0) fun hk => ?_]
        · simp
        · obtain ⟨i, v, hv, hfv⟩ := hplainK z hk
          exact h i v hv hfv
  have hHinj : InjOn H (holedDisc R f) := by
    have key : ∀ z i v, ‖v‖ ≤ 3 → (∀ i' v', ‖v'‖ ≤ 3 → f i' v' ≠ z) → g i v ≠ plain z := by
      intro z i v hv hz he
      obtain ⟨j, θ, hj⟩ := hon i (γ i (fade v, v)) v
      obtain ⟨i', v', hv', hzv⟩ := hcap z j θ v hv (hj.trans he)
      exact hz i' v' (hv'.trans_le hv) hzv.symm
    intro z hz z' hz' he
    by_cases h : ∃ i v, ‖v‖ ≤ 3 ∧ f i v = z <;> by_cases h' : ∃ i v, ‖v‖ ≤ 3 ∧ f i v = z'
    · obtain ⟨i, v, hv, rfl⟩ := h
      obtain ⟨i', v', hv', rfl⟩ := h'
      rw [hHf i v hv, hHf i' v' hv'] at he
      obtain ⟨rfl, rfl⟩ := hsame (fade_mem_Icc v) (fade_mem_Icc v') hv hv' he
      rfl
    · obtain ⟨i, v, hv, rfl⟩ := h
      push Not at h'
      rw [hHf i v hv, hHout z' h'] at he
      exact absurd he (key z' i v hv h')
    · obtain ⟨i, v, hv, rfl⟩ := h'
      push Not at h
      rw [hHf i v hv, hHout z h] at he
      exact absurd he.symm (key z i v hv h)
    · push Not at h h'
      rw [hHout z h, hHout z' h'] at he
      obtain ⟨k, hk⟩ := (torusProj_eq_iff 0).1 he
      exact (congrArg Prod.fst hk).symm
  have himage : H '' holedDisc R f = {x | x ∈ X ∧ ψ x = 1} := by
    refine Subset.antisymm (image_subset_iff.2 hmaps) fun x hx => ?_
    rcases hclass x hx.1 hx.2 with ⟨i, v, hv1, hv3, rfl⟩ | ⟨z, rfl, hz⟩
    · exact ⟨f i v, (hdisc i v hv3).2 hv1, hHf i v hv3⟩
    · have hnf : ∀ i v, ‖v‖ ≤ 3 → f i v ≠ z := fun i v hv he => hz <| by
        obtain ⟨j, θ, hj⟩ := hon i (γ i (0, v)) v
        rw [← he, hslice i v hv, ← hj]
        exact hKmem j θ v hv
      refine ⟨z, ⟨mem_closedBall_zero_iff.2 ((hwall (z, 0)).1 hx.1).1, fun hb => ?_⟩,
        hHout z hnf⟩
      obtain ⟨i, v, hv, he⟩ := mem_iUnion.1 hb
      exact hnf i v (by linarith [mem_ball_zero_iff.1 hv]) he
  have hHc : ContinuousOn H (holedDisc R f) := by
    set S : Set ℂ := {v | 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 3}
    set C₀ : Set ℂ := closedBall 0 R \ ⋃ i, f i '' ball 0 3
    have hS : IsCompact S := (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun v hv => mem_closedBall_zero_iff.2 hv.2
    have hfc : ∀ i, ContinuousOn (f i) (closedBall 0 3) := fun i =>
      continuous_fst.comp_continuousOn ((htube.contDiff hτ i).continuous.comp_continuousOn
        (((hγc i).comp (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨h01, hv⟩).prodMk
          continuousOn_id))
    have hgc : ∀ i, ContinuousOn (g i) (closedBall 0 3) := fun i =>
      (contMDiff_torusProj 0).continuous.comp_continuousOn
        ((htube.contDiff hτ i).continuous.comp_continuousOn
          (((hγc i).comp (contDiff_fade.continuous.continuousOn.prodMk continuousOn_id) fun v hv =>
            ⟨fade_mem_Icc v, hv⟩).prodMk continuousOn_id))
    have hSb : S ⊆ closedBall 0 3 := fun v hv => mem_closedBall_zero_iff.2 hv.2
    have hcl : ∀ i, IsClosed (f i '' S) := fun i =>
      (hS.image_of_continuousOn ((hfc i).mono hSb)).isClosed
    have hC₀ : IsClosed C₀ := isClosed_closedBall.sdiff (isOpen_iUnion fun i =>
      Brouwer.isOpen_image_of_injOn isOpen_ball ((hfc i).mono ball_subset_closedBall)
        fun v hv v' hv' he => (hfinj (mem_closedBall_zero_iff.1 (ball_subset_closedBall hv))
          (mem_closedBall_zero_iff.1 (ball_subset_closedBall hv')) he).2)
    refine ContinuousOn.mono ?_ (show holedDisc R f ⊆ C₀ ∪ ⋃ i, f i '' S from fun z hz => ?_)
    · refine ContinuousOn.union_of_isClosed ?_
        ((locallyFinite_of_finite _).continuousOn_iUnion hcl fun i => ?_) hC₀
        (isClosed_iUnion_of_finite hcl)
      · refine ((contMDiff_torusProj 0).continuous.comp
          (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).continuousOn.congr
            fun z hz => ?_
        by_cases h : ∃ i v, ‖v‖ ≤ 3 ∧ f i v = z
        · obtain ⟨i, v, hv, rfl⟩ := h
          have h3 : 3 ≤ ‖v‖ := not_lt.1 fun hlt =>
            hz.2 (mem_iUnion.2 ⟨i, v, mem_ball_zero_iff.2 hlt, rfl⟩)
          rw [hHf i v hv]
          show torusProj 0 (tube i (γ i (fade v, v), v)) = plain (f i v)
          rw [fade_of_ge h3, hslice i v hv]
        · push Not at h
          exact hHout z h
      · rw [continuousOn_iff_isClosed]
        intro t ht'
        refine ⟨f i '' (S ∩ g i ⁻¹' t), ((hS.of_isClosed_subset
          (((hgc i).mono hSb).preimage_isClosed_of_isClosed hS.isClosed ht')
            inter_subset_left).image_of_continuousOn
              ((hfc i).mono (inter_subset_left.trans hSb))).isClosed, ?_⟩
        ext z
        constructor
        · rintro ⟨hzt, v, hv, rfl⟩
          exact ⟨⟨v, ⟨hv, show g i v ∈ t by rw [← hHf i v hv.2]; exact hzt⟩, rfl⟩, v, hv, rfl⟩
        · rintro ⟨⟨v, ⟨hv, hvt⟩, rfl⟩, hz⟩
          exact ⟨show H (f i v) ∈ t by rw [hHf i v hv.2]; exact hvt, hz⟩
    · by_cases hb : z ∈ ⋃ i, f i '' ball 0 3
      · obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 hb
        rw [mem_ball_zero_iff] at hv
        exact Or.inr (mem_iUnion.2 ⟨i, v, ⟨(hdisc i v hv.le).1 hz, hv.le⟩, rfl⟩)
      · exact Or.inl ⟨hz.1, hb⟩
  -- the sheet
  refine ⟨ψ, fun x hx => (hsm x ?_).contMDiffWithinAt, fun x _ => hnorm x, fun i => ?_,
    fun x hx h1 => ?_, ?_⟩
  · refine by_contra fun h => ?_
    obtain ⟨θ, hθ⟩ := hL₀.range_axis.ge h
    exact (Link.mem_complement _ x).1 hx 0 θ hθ
  · induction i using Fin.cases with
    | zero =>
      intro θ w hw _
      set t := Complex.arg w / (2 * π)
      have htw : (Circle.exp (2 * π * t) : ℂ) = w / (‖w‖ : ℂ) := by
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp,
          eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)), mul_comm]
        exact Complex.norm_mul_exp_arg_mul_I w
      obtain ⟨p, hp, hpt⟩ : ∃ p : ℂ × ℝ, T₀ 0 (θ, w) = torusProj 0 p ∧ p.2 = t :=
        ⟨_, by rw [hT₀, axisTube_eq_torusProj A s hA hs θ hw htw], rfl⟩
      rw [hp, hψout p fun j θ' w' _ he => Fin.succ_ne_zero j (T₀.injective (he.trans hp.symm)).1,
        hpt, htw]
      simp
    | succ j =>
      intro θ w hw hw2
      rw [hψτ]
      simp only [Fin.cons_succ, Pi.zero_apply, zpow_zero, mul_one, discTurn, fade_of_le hw2.le,
        sub_self, zero_mul, zero_add, one_mul]
      refine congrArg (fun u => ((Circle.exp u : Circle) : ℂ)) ?_
      push_cast
      field_simp
  · have hd : ∀ {γ' : ℝ → ℂ × ℝ} {t₀ : ℝ}, torusProj 0 (γ' t₀) = x →
        MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) (torusProj 0 (γ' t₀)) := by
      intro γ' t₀ he
      exact ((Complex.imCLM.contMDiff.contMDiffAt).comp _
        (hsm _ ((range_torusProj 0).le ⟨_, rfl⟩))).mdifferentiableAt (by simp)
    rcases hclass x hx h1 with ⟨i, v, -, hv3, rfl⟩ | ⟨z, rfl, hzK⟩
    · set t₀ := γ i (fade v, v)
      exact mfderiv_im_ne_zero_of_curve (γ := fun u => torusProj 0 (tube i (u, v)))
        (f := lineSlide tube i (fade v) v) (t := t₀) (hd (γ' := fun u => tube i (u, v)) rfl)
        (((contMDiff_torusProj 0).comp ((htube.contDiff hτ i).comp
          (contDiff_id.prodMk contDiff_const)).contMDiff).mdifferentiableAt (by simp))
        (Eventually.of_forall fun u => hψtube i u v) (htube.hasDerivAt_slide hτ i _ v t₀)
        (ht.slide_speed_pos i (fade_mem_Icc v) hv3 (hγ i _ (fade_mem_Icc v) v hv3).1).ne' h1
    · have hc : Continuous fun u : ℝ => torusProj 0 (z, u) :=
        (contMDiff_torusProj 0).continuous.comp (continuous_const.prodMk continuous_id)
      exact mfderiv_im_ne_zero_of_curve (γ := fun u => torusProj 0 (z, u)) (f := id) (t := 0)
        (hd (γ' := fun u => (z, u)) rfl)
        (((contMDiff_torusProj 0).comp
          (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp))
        ((hc.continuousAt.eventually (hK.isOpen_compl.mem_nhds hzK)).mono fun u hu => hψK _ hu)
        (hasDerivAt_id 0) one_ne_zero h1
  · rw [← himage]
    set Z := H '' holedDisc R f
    have hcomp := hholes.isCompact_holedDisc
    have : CompactSpace (holedDisc R f) := isCompact_iff_compactSpace.1 hcomp
    have hχ : HasEulerChar Z (1 - n) := (hholes.hasEulerChar_holedDisc hR).of_homeomorph
      (Continuous.homeoOfEquivCompactToT2
        (f := Equiv.Set.imageOfInjOn H (holedDisc R f) hHinj)
        ((hHc.domRestrict).subtype_mk _))
    intro Y hY hW
    obtain ⟨W, hW, rfl⟩ := hW
    rcases eq_empty_or_nonempty (Z ∩ W) with he | ⟨y, hy⟩
    · rw [he]
      exact ⟨0, hasEulerChar_of_isEmpty, by simp⟩
    · have hsub : Z ⊆ W := fun x hx => by_contra fun hxW => by
        obtain ⟨q, hqZ, hqW, hqY⟩ := (hholes.isPreconnected_holedDisc.image H hHc) W (Z ∩ W)ᶜ hW
          hY.isOpen_compl (fun u hu => by
            by_cases huW : u ∈ W
            · exact Or.inl huW
            · exact Or.inr fun hh => huW hh.2)
          ⟨y, hy.1, hy.2⟩ ⟨x, hx, fun hh => hxW hh.2⟩
        exact hqY ⟨hqZ, hqW⟩
      rw [inter_eq_left.2 hsub]
      exact ⟨_, hχ, by omega⟩

end FloerLinks.GrigsbyNi

end
