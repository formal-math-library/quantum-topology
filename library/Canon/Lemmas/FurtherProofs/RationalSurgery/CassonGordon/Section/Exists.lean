/-
The section with a tube around its zero surface and the push of its phase.
-/
import Canon.Lemmas.CassonGordon.Section.EquivariantSection
import Canon.Lemmas.CassonGordon.Section.Motion
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Signature.SectionData
import Canon.Lemmas.FurtherProofs.RationalSurgery.Geometry.Manifold.Slice.RegularFibre
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Sections with tubes and pushes

A finite group, embedded in the circle by `χ`, acts freely on a compact 4-dimensional space which
is a manifold off a closed invariant set with a neighbourhood whose translates are disjoint.
Then there is a section of the flat bundle of `χ` whose zeros form a closed smooth surface with a
tube, together with a push of the phase.

## Main results

* `Manifold.exists_scaled_section`: a section regular where its norm is at most `2`.
* `Manifold.exists_tubedSection_push`: the tube and the push of a section.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Function Metric Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold
open FurtherProofs.RationalSurgery

variable {G : Type} [CommGroup G] [Fintype G] (χ : G →* Circle)
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousConstSMul G M]
  {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [IsManifold (𝓡 4) ∞ N] [MulAction G N]

/-- **A section regular where it is small.**  It has norm greater than `2` on the closed set,
where it is locally a positive multiple of a value of the character. -/
theorem exists_scaled_section (hfree : ∀ (g : G) (x : M), g • x = x → g = 1) {C UC : Set M}
    (hC : IsClosed C) (hCinv : ∀ g : G, ∀ x ∈ C, g • x ∈ C) (hUC : IsOpen UC)
    (hUCdisj : ∀ g : G, ∀ x ∈ UC, g • x ∈ UC → g = 1) (hCUC : ∀ x ∈ C, ∃ g : G, g • x ∈ UC)
    (hsm : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : N → N)) {e : N → M} (he : IsOpenEmbedding e)
    (heq : ∀ (g : G) (y : N), e (g • y) = g • e y) (hrange : range e = Cᶜ) :
    ∃ (k : ℝ) (s : C(M, ℂ)), 2 < k ∧ (∀ (g : G) (x : M), s (g • x) = χ g * s x) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (s ∘ e) ∧ {x | ‖s x‖ ≤ 2} ⊆ range e ∧
      (∀ x ∉ range e, ∃ g : G, ‖s x‖⁻¹ • s x = (χ g : ℂ)) ∧
      (∀ (g : G), ∀ x ∈ C, g • x ∈ UC → ∀ᶠ z in 𝓝 x, s z = k * (χ g⁻¹ : ℂ)) ∧
      ∀ y, ‖s (e y)‖ ≤ 2 → Surjective (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (s ∘ e) y) := by
  obtain ⟨s₀, hs₀eq, hs₀sm, hs₀C, hs₀germ, hs₀reg⟩ :=
    exists_equivariant_regular_zeros χ hfree hC hCinv hUC hUCdisj hCUC hsm he heq hrange
  set R : Set N := {y | Surjective (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (s₀ ∘ e) y)} with hR
  have hbad : IsClosed (e '' R)ᶜ :=
    (he.isOpenMap R (isOpen_setOf_surjective_mfderiv_complex hs₀sm)).isClosed_compl
  have hne : ∀ x ∈ (e '' R)ᶜ, 0 < ‖s₀ x‖ := fun x hx => norm_pos_iff.2 fun h0 => by
    by_cases hxr : x ∈ range e
    · obtain ⟨y, rfl⟩ := hxr
      exact hx ⟨y, hs₀reg y h0, rfl⟩
    · exact hs₀C x (not_not.1 fun hxC => hxr (hrange.ge hxC)) h0
  obtain ⟨δ, hδ, hδbad⟩ := hbad.isCompact.exists_forall_le' s₀.continuous.norm.continuousOn hne
  set k : ℝ := max 3 (3 / δ) with hk
  have hk0 : 0 < k := lt_of_lt_of_le three_pos (le_max_left _ _)
  have hnorm : ∀ x, ‖(k : ℂ) * s₀ x‖ = k * ‖s₀ x‖ := fun x => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
  have hsmall : ∀ x, ‖(k : ℂ) * s₀ x‖ ≤ 2 → x ∈ e '' R := fun x hx => by
    by_contra hcon
    rw [hnorm] at hx
    have h1 : 3 / δ * δ ≤ k * ‖s₀ x‖ :=
      mul_le_mul (le_max_right _ _) (hδbad x hcon) hδ.le hk0.le
    rw [div_mul_cancel₀ _ hδ.ne'] at h1
    linarith
  refine ⟨k, ⟨fun x => (k : ℂ) * s₀ x, continuous_const.mul s₀.continuous⟩,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun g x => by simp only [ContinuousMap.coe_mk, hs₀eq, mul_left_comm],
    (ContinuousLinearMap.mul ℝ ℂ (k : ℂ)).contMDiff.comp hs₀sm,
    fun x hx => image_subset_range _ _ (hsmall x hx), fun x hx => ?_, fun g x hx hgx => ?_,
    fun y hy => ?_⟩
  · have hxC : x ∈ C := not_not.1 fun hxC => hx (hrange.ge hxC)
    obtain ⟨g, hg⟩ := hCUC x hxC
    refine ⟨g⁻¹, ?_⟩
    rw [ContinuousMap.coe_mk, (hs₀germ g x hxC hg).self_of_nhds, norm_mul, Circle.norm_coe,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hk0.le, ← Complex.real_smul, smul_smul,
      inv_mul_cancel₀ hk0.ne', one_smul]
  · exact (hs₀germ g x hx hgx).mono fun z hz => by simp [hz]
  · obtain ⟨y', hy', hye⟩ := hsmall (e y) hy
    rw [he.injective hye] at hy'
    have h : mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (ContinuousLinearMap.mul ℝ ℂ (k : ℂ) ∘ (s₀ ∘ e)) y =
        (ContinuousLinearMap.mul ℝ ℂ (k : ℂ)).comp (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (s₀ ∘ e) y) :=
      ((ContinuousLinearMap.mul ℝ ℂ (k : ℂ)).hasMFDerivAt.comp y
        (hs₀sm.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    intro z
    obtain ⟨v, hv⟩ := hy' ((k : ℂ)⁻¹ * (show ℂ from z))
    refine ⟨v, (congrArg (fun A : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ => A v) h).trans ?_⟩
    show (k : ℂ) * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (s₀ ∘ e) y v) = z
    rw [hv]
    exact mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hk0.ne') _

/-- **The section with its zero surface, tube and push.** -/
theorem exists_tubedSection_push (hfree : ∀ (g : G) (x : M), g • x = x → g = 1) {C UC : Set M}
    (hC : IsClosed C) (hCinv : ∀ g : G, ∀ x ∈ C, g • x ∈ C) (hUC : IsOpen UC)
    (hUCdisj : ∀ g : G, ∀ x ∈ UC, g • x ∈ UC → g = 1) (hCUC : ∀ x ∈ C, ∃ g : G, g • x ∈ UC)
    (hsm : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : N → N)) {e : N → M} (he : IsOpenEmbedding e)
    (heq : ∀ (g : G) (y : N), e (g • y) = g • e y) (hrange : range e = Cᶜ) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : T2Space F) (_ : CompactSpace F)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F) (_ : IsManifold (𝓡 2) ∞ F)
      (_ : MulAction G F) (_ : ContinuousConstSMul G F),
      (∀ g : G, ContMDiff (𝓡 2) (𝓡 2) ∞ (g • · : F → F)) ∧
      (∀ (g : G) (a : F), g • a = a → g = 1) ∧
      ∃ S : AlgebraicTopology.TubedSection χ M F, Nonempty S.Push ∧
        ∃ k : ℝ, 1 < k ∧ ∀ (g : G), ∀ x ∈ C, g • x ∈ UC → ∀ᶠ z in 𝓝 x, S.fn z =
          k * (χ g⁻¹ : ℂ) := by
  obtain ⟨k, s, hk, hseq, hs, hsr, hsC, hsgerm, hsreg⟩ :=
    exists_scaled_section χ hfree hC hCinv hUC hUCdisj hCUC hsm he heq hrange
  have hseqN : ∀ (g : G) y, s (e (g • y)) = χ g * s (e y) := fun g y => by rw [heq, hseq]
  have hQ : IsCompact {y | ‖(s ∘ e) y‖ ≤ 2} :=
    he.isInducing.isCompact_preimage' (isClosed_le s.continuous.norm continuous_const).isCompact hsr
  obtain ⟨τ, pr, hτ, hpr, hτs, hprs, hτeq⟩ :=
    exists_tube_of_regular χ hsm hs hseqN hQ hsreg
  obtain ⟨c, β, ε, P, hε, hβ, hoff, hPc, hP0, hPs, hPtube⟩ :=
    exists_phase_motion χ hsm he s hs hseqN hsC hsreg hτ.continuous hpr.continuous hτs hprs
  have hprs' : ∀ y, ‖s (e y)‖ < 1 / 2 → s (e (pr y)) = 0 ∧ τ (pr y, s (e y)) = y := fun y h =>
    hprs y (show ‖s (e y)‖ < 1 by linarith)
  -- the surface
  let Z : SubMulAction G N :=
    { carrier := (s ∘ e) ⁻¹' {0}
      smul_mem' := fun g y hy => by
        show s (e (g • y)) = 0
        rw [hseqN, show s (e y) = 0 from hy, mul_zero] }
  have hZ : ∀ y, y ∈ Z ↔ s (e y) = 0 := fun y => Iff.rfl
  have hslice : ∀ p : ((s ∘ e) ⁻¹' {0} : Set N),
      Nonempty (SliceAt (𝓡 4) (EuclideanSpace ℝ (Fin 2)) ((s ∘ e) ⁻¹' {0}) p) := fun p =>
    nonempty_sliceAt_fibre (by simp [Complex.finrank_real_complex]) p.2 hs
      (hsreg p (by rw [show s (e p) = 0 from p.2]; simp))
  let d := fun p => Classical.choice (hslice p)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Z := sliceChartedSpace d
  have hval : ContMDiff (𝓡 2) (𝓡 4) ∞ (Subtype.val : Z → N) := contMDiff_slice_val d
  have hmfd : IsManifold (𝓡 2) ∞ Z := isManifold_slice d
  have hact : ∀ g : G, ContMDiff (𝓡 2) (𝓡 2) ∞ (g • · : Z → Z) := fun g =>
    contMDiff_slice_of_comp_val d ((hsm g).comp hval)
  have hcs : ContinuousConstSMul G Z := ⟨fun g => (hact g).continuous⟩
  have hcpt : CompactSpace Z := isCompact_iff_compactSpace.1
    (hQ.of_isClosed_subset (isClosed_singleton.preimage hs.continuous)
      fun y hy => by
        show ‖s (e y)‖ ≤ 2
        rw [show s (e y) = 0 from hy]; simp)
  have hhalf : ∀ z : ball (0 : ℂ) 1, ‖(z : ℂ) / 2‖ < 1 / 2 := fun z => by
    rw [norm_div, Complex.norm_ofNat]
    linarith [mem_ball_zero_iff.1 z.2]
  -- the tube in the manifold
  let T : C(Z × ball (0 : ℂ) 1, N) := ⟨fun p => τ (p.1, (p.2 : ℂ) / 2),
    hτ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).div_const _))⟩
  have hTs : ∀ p, s (e (T p)) = (p.2 : ℂ) / 2 ∧ pr (T p) = p.1 := fun p =>
    hτs p.1 _ p.1.2 ((hhalf p.2).trans (by norm_num))
  have hTrange : range T = {y | ‖s (e y)‖ < 1 / 2} := by
    ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨p, rfl⟩
      show ‖s (e (T p))‖ < 1 / 2
      rw [(hTs p).1]
      exact hhalf p.2
    · have hy' : ‖s (e y)‖ < 1 / 2 := hy
      refine ⟨(⟨pr y, (hprs' y hy').1⟩, ⟨2 * s (e y), ?_⟩), ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]; linarith
      · show τ (pr y, 2 * s (e y) / 2) = y
        rw [mul_div_cancel_left₀ _ (two_ne_zero' ℂ)]
        exact (hprs' y hy').2
  have hTemb : IsOpenEmbedding T := by
    refine .of_continuous_injective_isOpenMap T.continuous (fun p p' h => ?_) fun U hU => ?_
    · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · rw [← (hTs p).2, h, (hTs p').2]
      · have h2 := (hTs p).1.symm.trans ((congrArg (fun y => s (e y)) h).trans (hTs p').1)
        exact (div_left_inj' (two_ne_zero' ℂ)).1 h2
    · have hcoord : T '' U = {y | ∃ h : ‖s (e y)‖ < 1 / 2, ((⟨pr y, (hprs' y h).1⟩,
          ⟨2 * s (e y), by rw [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]; linarith⟩) :
            Z × ball (0 : ℂ) 1) ∈ U} := by
        ext y
        refine ⟨?_, fun ⟨hy', hyU⟩ => ⟨_, hyU, ?_⟩⟩
        · rintro ⟨p, hp, rfl⟩
          refine ⟨by rw [(hTs p).1]; exact hhalf p.2, ?_⟩
          convert hp using 1
          refine Prod.ext (Subtype.ext (hTs p).2) (Subtype.ext ?_)
          show 2 * s (e (T p)) = p.2
          rw [(hTs p).1, mul_div_cancel₀ _ (two_ne_zero' ℂ)]
        · show τ (pr y, 2 * s (e y) / 2) = y
          rw [mul_div_cancel_left₀ _ (two_ne_zero' ℂ)]
          exact (hprs' y hy').2
      rw [hcoord]
      have hWo : IsOpen {y : N | ‖s (e y)‖ < 1 / 2} :=
        isOpen_lt hs.continuous.norm continuous_const
      let coord : {y : N // ‖s (e y)‖ < 1 / 2} → Z × ball (0 : ℂ) 1 := fun y =>
        (⟨pr y, (hprs' y y.2).1⟩,
          ⟨2 * s (e y), by rw [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]; linarith [y.2]⟩)
      have hcc : Continuous coord :=
        (Continuous.subtype_mk (hpr.continuous.comp continuous_subtype_val) _).prodMk
          (Continuous.subtype_mk
            (continuous_const.mul (hs.continuous.comp continuous_subtype_val)) _)
      have h := hWo.isOpenMap_subtype_val _ (hU.preimage hcc)
      convert h using 1
      ext y
      simp only [mem_ofPred_eq, mem_image, mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right, coord]
  let S : AlgebraicTopology.TubedSection χ M Z :=
    { fn := ⟨fun x => 2 * s x, continuous_const.mul s.continuous⟩
      fn_smul := fun g x => by
        show 2 * s (g • x) = _
        rw [hseq]; exact mul_left_comm _ _ _
      tube := ⟨fun p => e (T p), he.continuous.comp T.continuous⟩
      isOpenEmbedding_tube := he.comp hTemb
      fn_tube := fun p => by
        show 2 * s (e (T p)) = _
        rw [(hTs p).1, mul_div_cancel₀ _ (two_ne_zero' ℂ)]
      range_tube := by
        show range (e ∘ T) = _
        rw [range_comp, hTrange]
        ext x
        show x ∈ e '' _ ↔ ‖2 * s x‖ < 1
        rw [norm_mul, Complex.norm_ofNat]
        refine ⟨?_, fun hx => ?_⟩
        · rintro ⟨y, hy, rfl⟩
          linarith [show ‖s (e y)‖ < 1 / 2 from hy]
        · obtain ⟨y, rfl⟩ := hsr (show ‖s x‖ ≤ 2 by linarith)
          exact ⟨y, show ‖s (e y)‖ < 1 / 2 by linarith, rfl⟩
      tube_smul := fun g a z z' hz => by
        show g • e (τ (a, (z : ℂ) / 2)) = e (τ ((g • a : Z), (z' : ℂ) / 2))
        rw [← heq, hτeq, hz, mul_div_assoc]
        rfl }
  refine ⟨Z, inferInstance, inferInstance, hcpt, inferInstance, hmfd, inferInstance, hcs, hact,
    fun g a h => hfree g (e a) (by rw [← heq]; exact congrArg e (congrArg Subtype.val h)), S, ?_,
    2 * k, by linarith, fun g x hx hgx => (hsgerm g x hx hgx).mono fun z hz => ?_⟩
  swap
  · show 2 * s z = _
    rw [hz, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc]
  -- the push
  have hne : ∀ y : S.Punctured, s (y : M) ≠ 0 := fun y h =>
    y.2 (by show 2 * s _ = 0; rw [h, mul_zero])
  have hphase : ∀ y : S.Punctured, (S.phase y : ℂ) = ‖s (y : M)‖⁻¹ • s (y : M) := fun y => by
    show 2 * s (y : M) / ((‖2 * s (y : M)‖ : ℝ) : ℂ) = _
    rw [norm_mul, Complex.norm_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat,
      mul_div_mul_left _ _ (two_ne_zero' ℂ), Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  refine ⟨{
    c := c
    nhd := {θ | ∃ g : G, ‖(θ : ℂ) - χ g * c‖ < ε}
    isOpen_nhd := by
      rw [Set.ofPred_exists]
      exact isOpen_iUnion fun g => isOpen_lt (by fun_prop) continuous_const
    mem_nhd := fun g => ⟨g, by simp [hε]⟩
    rot := ⟨fun p => Circle.exp ((p.1 : ℝ) * β p.2) * p.2, by fun_prop⟩
    rot_zero := fun θ => by simp
    rot_one := fun θ ⟨g, hg⟩ g' h => hoff θ (Circle.norm_coe θ) g g' hg ?_
    move := ⟨fun p => ⟨P ((p.1 : ℝ), p.2.1), ?_⟩, ?_⟩
    move_zero := fun y => Subtype.ext (hP0 _ (hne y))
    phase_move := fun t y => ?_
    move_polar := fun t a r θ => ?_ }⟩
  · have h' := congrArg (fun w : Circle => (w : ℂ)) h
    simpa [Circle.coe_exp] using h'
  · exact mul_ne_zero two_ne_zero (hPs _ p.1.2 _ (hne p.2)).1
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p => ?_) _
    exact (hPc _ p.1.2 _ (hne p.2)).comp_of_eq
      (((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).continuousAt) rfl
  · refine Circle.coe_injective ?_
    show (S.phase _ : ℂ) = Circle.exp ((t : ℝ) * β (S.phase y)) * S.phase y
    rw [hphase, hphase, Circle.coe_exp]
    exact (hPs _ t.2 _ (hne y)).2
  · refine Subtype.ext ?_
    show P ((t : ℝ), e (τ ((a : N), (((r : ℝ) : ℂ) * θ) / 2))) =
      e (τ ((a : N), (((r : ℝ) : ℂ) * ((Circle.exp ((t : ℝ) * β θ) * θ : Circle) : ℂ)) / 2))
    have hr : (0 : ℝ) < r / 2 := half_pos r.2.1
    have hrw : ((r : ℝ) : ℂ) * θ / 2 = ((r : ℝ) / 2) • (θ : ℂ) := by
      rw [Complex.real_smul]; push_cast; ring
    rw [hrw, hPtube _ t.2 (a : N) _ a.2 (smul_ne_zero hr.ne' (Circle.coe_ne_zero θ))
      (by rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]; linarith [r.2.2])]
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul, Circle.coe_mul, Circle.coe_exp]
    congr 3
    rw [Complex.real_smul]; push_cast; ring

end FurtherProofs.RationalSurgery.Manifold
