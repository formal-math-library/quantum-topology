/-
Homotopies of degree zero round a meridian, extended over a solid torus.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.PointZeros
import Canon.Lemmas.FloerAnalysis.SpinClass.LogBeside
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.UrysohnsLemma

/-!
# Homotopies over a solid torus

A homotopy of maps without zeros to `ℝ × ℂ`, given outside an open solid torus, whose ends are
given on the solid torus, extends with one zero as soon as the lifts to spinors round the boundary
of a meridian disc have degree zero: the pair of lifts on the boundary of the cylinder over the
disc extends without zeros, as smooth maps of three-space miss a value near zero, and the ball
that is left is filled by a cone with its centre on the core.

## Main results

* `FloerTheory.NegativeDefinite.exists_extension_of_lift`: maps with lifts on compact sets of
  three-space extend without zeros.
* `FloerTheory.NegativeDefinite.exists_homotopy_solidTorus`: the extension over the solid torus.
-/

open scoped Topology ContDiff Real
open Set Filter Metric Function Module PoleDegree EulerVect FloerAnalysis.SpinClass

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- Pairs without zeros on a compact set of three-space extend without zeros. -/
theorem exists_extension_pair {D : Set (ℝ × ℂ)} (hD : IsCompact D) {g : ℝ × ℂ → ℂ × ℂ}
    (hg : ContinuousOn g D) (h0 : ∀ p ∈ D, g p ≠ 0) :
    ∃ G : ℝ × ℂ → ℂ × ℂ, Continuous G ∧ (∀ p, G p ≠ 0) ∧ EqOn G g D := by
  obtain ⟨G₀, hG₀⟩ := ContinuousMap.exists_restrict_eq hD.isClosed ⟨_, hg.domRestrict⟩
  have hG₀D : ∀ p ∈ D, G₀ p = g p := fun p hp => DFunLike.congr_fun hG₀ ⟨p, hp⟩
  obtain ⟨δ, hδ, hδD⟩ : ∃ δ > (0 : ℝ), ∀ p ∈ D, δ ≤ ‖G₀ p‖ := by
    rcases D.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨p, hp, hmin⟩ := hD.exists_isMinOn hne G₀.continuous.norm.continuousOn
    exact ⟨‖G₀ p‖, norm_pos_iff.2 (by rw [hG₀D p hp]; exact h0 p hp), fun q hq => hmin hq⟩
  obtain ⟨Q, hQ, hQd, -⟩ := G₀.continuous.exists_contDiff_approx ⊤
    (continuous_const (y := δ / 2)) fun _ => half_pos hδ
  obtain ⟨c, hc, hcd⟩ := ((hQ.of_le (by simp)).dense_compl_range_of_finrank_lt_finrank
    (by simp [finrank_prod, Complex.finrank_real_complex])).exists_dist_lt 0 (half_pos hδ)
  rw [dist_zero_left] at hcd
  set P : ℝ × ℂ → ℂ × ℂ := fun p => Q p - c with hP
  have hPc : Continuous P := hQ.continuous.sub continuous_const
  have hP0 : ∀ p, P p ≠ 0 := fun p h => hc ⟨p, sub_eq_zero.1 h⟩
  have hclose : ∀ p, ‖G₀ p - P p‖ < δ := fun p => by
    have h1 := hQd p
    rw [dist_eq_norm, norm_sub_rev] at h1
    calc ‖G₀ p - P p‖ = ‖(G₀ p - Q p) + c‖ := by simp only [hP]; congr 1; abel
      _ ≤ ‖G₀ p - Q p‖ + ‖c‖ := norm_add_le _ _
      _ < δ := by linarith
  set W : Set (ℝ × ℂ) := {p | ‖G₀ p - P p‖ < ‖G₀ p‖}
  have hW : IsOpen W := isOpen_lt (G₀.continuous.sub hPc).norm G₀.continuous.norm
  obtain ⟨φ, hφD, hφW, hφI⟩ := exists_continuous_zero_one_of_isClosed hD.isClosed hW.isClosed_compl
    (disjoint_compl_right.mono_left fun p hp => (hclose p).trans_le (hδD p hp))
  refine ⟨fun p => (1 - φ p) • G₀ p + φ p • P p,
    ((continuous_const.sub φ.continuous).smul G₀.continuous).add (φ.continuous.smul hPc),
    fun p e => ?_, fun p hp => by simp [show φ p = 0 from hφD hp, hG₀D p hp]⟩
  by_cases hp : p ∈ W
  · have h1 : G₀ p = φ p • (G₀ p - P p) := by
      rw [smul_sub, eq_sub_iff_add_eq, ← sub_eq_zero]
      refine Eq.trans ?_ e
      module
    have h2 : ‖G₀ p‖ ≤ ‖G₀ p - P p‖ := by
      conv_lhs => rw [h1, norm_smul, Real.norm_of_nonneg (hφI p).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφI p).2
    exact absurd hp (not_lt.2 h2)
  · exact hP0 p (by simpa [show φ p = 1 from hφW hp] using e)

/-- **Maps with lifts extend.**  A map without zeros on a compact set of three-space that lifts
to spinors there extends without zeros. -/
theorem exists_extension_of_lift {D : Set (ℝ × ℂ)} (hD : IsCompact D) {v : ℝ × ℂ → ℝ × ℂ}
    (hv : ContinuousOn v D) (h0 : ∀ p ∈ D, v p ≠ 0) {T : ℝ × ℂ → ℂ × ℂ} (hT : ContinuousOn T D)
    (hTp : ∀ p ∈ D, IsSpinor (v p) (T p) ∧ T p ≠ 0) :
    ∃ V : ℝ × ℂ → ℝ × ℂ, Continuous V ∧ (∀ p, V p ≠ 0) ∧ EqOn V v D := by
  obtain ⟨G, hG, hG0, hGT⟩ := exists_extension_pair hD hT fun p hp => (hTp p hp).2
  obtain ⟨l, hl⟩ := ContinuousMap.exists_restrict_eq hD.isClosed
    ⟨_, ((continuous_len.comp_continuousOn hv).log fun p hp =>
      (len_pos (h0 p hp)).ne').domRestrict⟩
  set N : ℝ × ℂ → ℝ := fun p => Complex.normSq (G p).1 + Complex.normSq (G p).2
  have hN : ∀ p, 0 < N p := fun p => normSq_add_pos (hG0 p)
  refine ⟨fun p => (Real.exp (l p) / N p) • spinorRotation (G p) (1, 0), ?_, fun p => ?_,
    fun p hp => ?_⟩
  · have hNc : Continuous N := (Complex.continuous_normSq.comp hG.fst).add
      (Complex.continuous_normSq.comp hG.snd)
    exact ((Real.continuous_exp.comp l.continuous).div hNc fun p => (hN p).ne').smul
      ((continuousOn_univ.1 (continuousOn_spinorRotation hG.continuousOn)).clm_apply
        continuous_const)
  · refine smul_ne_zero (div_ne_zero (Real.exp_ne_zero _) (hN p).ne') fun e => ?_
    simpa using injective_spinorRotation (hG0 p) (e.trans (map_zero _).symm)
  · have hlp : Real.exp (l p) = len (v p) := by
      rw [show l p = Real.log (len (v p)) from DFunLike.congr_fun hl ⟨p, hp⟩,
        Real.exp_log (len_pos (h0 p hp))]
    show (Real.exp (l p) / N p) • spinorRotation (G p) (1, 0) = v p
    rw [div_eq_inv_mul, mul_smul, hlp]
    simp only [N, hGT hp]
    rw [spinorRotation_north (hTp p hp).1, smul_smul,
      inv_mul_cancel₀ (normSq_add_pos (hTp p hp).2).ne', one_smul]

/-- The boundary of the cylinder over the closed disc. -/
private theorem exists_glue {Z : Type*} [TopologicalSpace Z] {f₀ f₁ : ℂ → Z} {f : ℝ × ℂ → Z}
    (h₀ : ContinuousOn f₀ (closedBall 0 1)) (h₁ : ContinuousOn f₁ (closedBall 0 1))
    (h : ContinuousOn f (Icc 0 1 ×ˢ sphere 0 1))
    (he : ∀ w ∈ sphere (0 : ℂ) 1, f (0, w) = f₀ w ∧ f (1, w) = f₁ w) :
    ∃ F : ℝ × ℂ → Z,
      ContinuousOn F (({0, 1} : Set ℝ) ×ˢ closedBall 0 1 ∪ Icc 0 1 ×ˢ sphere 0 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, F (0, w) = f₀ w ∧ F (1, w) = f₁ w) ∧
      EqOn F f (Icc 0 1 ×ˢ sphere 0 1) := by
  classical
  set F : ℝ × ℂ → Z := fun p =>
    if p.2 ∈ sphere (0 : ℂ) 1 then f p else if p.1 = 0 then f₀ p.2 else f₁ p.2
  have hs : EqOn F f (Icc 0 1 ×ˢ sphere 0 1) := fun p hp => if_pos hp.2
  have hd : ∀ w, F (0, w) = f₀ w ∧ F (1, w) = f₁ w := fun w => by
    by_cases hw : w ∈ sphere (0 : ℂ) 1
    · simp only [F, if_pos hw]
      exact he w hw
    · simp only [F, if_neg hw]
      norm_num
  refine ⟨F, ?_, fun w _ => hd w, hs⟩
  have hbase : ∀ {t : ℝ} {g : ℂ → Z}, ContinuousOn g (closedBall 0 1) → (∀ w, F (t, w) = g w) →
      ContinuousOn F (({t} : Set ℝ) ×ˢ closedBall 0 1) := fun {t g} hg e =>
    (hg.comp continuous_snd.continuousOn fun p hp => hp.2).congr fun p hp => by
      obtain ⟨s, w⟩ := p
      obtain rfl : s = t := hp.1
      exact e w
  rw [insert_eq, union_prod]
  exact (((hbase h₀ fun w => (hd w).1).union_of_isClosed (hbase h₁ fun w => (hd w).2)
    (isClosed_singleton.prod isClosed_closedBall) (isClosed_singleton.prod isClosed_closedBall)
    ).union_of_isClosed (h.congr hs)
    ((isClosed_singleton.prod isClosed_closedBall).union
      (isClosed_singleton.prod isClosed_closedBall)) (isClosed_Icc.prod isClosed_sphere))

/-- **The cylinder over a disc.**  Maps on the two ends and on the side whose lifts to spinors
differ on the rim of the last end by a factor of degree zero extend without zeros. -/
theorem exists_cylinder_extension {b₀ b₁ : ℂ → ℝ × ℂ} {ψ : ℝ × ℂ → ℝ × ℂ}
    (hb₀ : ContinuousOn b₀ (closedBall 0 1)) (hb₁ : ContinuousOn b₁ (closedBall 0 1))
    (hb₀0 : ∀ w ∈ closedBall (0 : ℂ) 1, b₀ w ≠ 0) (hb₁0 : ∀ w ∈ closedBall (0 : ℂ) 1, b₁ w ≠ 0)
    (hψ : ContinuousOn ψ (Icc 0 1 ×ˢ sphere 0 1))
    (hψ0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1, ψ p ≠ 0)
    (hψe : ∀ w ∈ sphere (0 : ℂ) 1, ψ (0, w) = b₀ w ∧ ψ (1, w) = b₁ w) {s₀ s₁ : ℂ → ℂ × ℂ}
    (hs₀ : ContinuousOn s₀ (closedBall 0 1))
    (hs₀p : ∀ w ∈ closedBall (0 : ℂ) 1, IsSpinor (b₀ w) (s₀ w) ∧ s₀ w ≠ 0)
    (hs₁ : ContinuousOn s₁ (closedBall 0 1))
    (hs₁p : ∀ w ∈ closedBall (0 : ℂ) 1, IsSpinor (b₁ w) (s₁ w) ∧ s₁ w ≠ 0) {S : ℝ × ℂ → ℂ × ℂ}
    (hS : ContinuousOn S (Icc 0 1 ×ˢ sphere 0 1))
    (hSp : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1, IsSpinor (ψ p) (S p) ∧ S p ≠ 0)
    (hS0 : ∀ w ∈ sphere (0 : ℂ) 1, S (0, w) = s₀ w)
    (hdeg : Winds (fun θ => spinorFactor (s₁ (rim θ)) (S (1, rim θ))) 0) :
    ∃ V : ℝ × ℂ → ℝ × ℂ, Continuous V ∧ (∀ p, V p ≠ 0) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, V (0, w) = b₀ w ∧ V (1, w) = b₁ w) ∧
      EqOn V ψ (Icc 0 1 ×ˢ sphere 0 1) := by
  obtain ⟨l, hl, hle⟩ :=
    exists_log_extension (g := fun w => spinorFactor (s₁ w) (S (1, w))) hdeg
  set t₁ : ℂ → ℂ × ℂ := fun w => (Complex.exp (l w) * (s₁ w).1, Complex.exp (l w) * (s₁ w).2)
  have ht₁ : ContinuousOn t₁ (closedBall 0 1) :=
    ((Complex.continuous_exp.comp hl).continuousOn.mul hs₁.fst).prodMk
      ((Complex.continuous_exp.comp hl).continuousOn.mul hs₁.snd)
  have ht₁p : ∀ w ∈ closedBall (0 : ℂ) 1, IsSpinor (b₁ w) (t₁ w) ∧ t₁ w ≠ 0 := fun w hw =>
    ⟨(hs₁p w hw).1.mul _, fun e => (hs₁p w hw).2 (Prod.ext
      ((mul_eq_zero.1 (congrArg Prod.fst e)).resolve_left (Complex.exp_ne_zero _))
      ((mul_eq_zero.1 (congrArg Prod.snd e)).resolve_left (Complex.exp_ne_zero _)))⟩
  have ht₁S : ∀ w ∈ sphere (0 : ℂ) 1, S (1, w) = t₁ w := fun w hw => by
    have hw' : w ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hw
    have hm : (1, w) ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1 := ⟨right_mem_Icc.2 zero_le_one, hw⟩
    have hr : rim (Complex.arg w) = w := by
      have := Complex.norm_mul_exp_arg_mul_I w
      rwa [mem_sphere_zero_iff_norm.1 hw, Complex.ofReal_one, one_mul] at this
    have he : Complex.exp (l w) = spinorFactor (s₁ w) (S (1, w)) := by
      simpa only [hr] using hle (Complex.arg w)
    have h1 := (hSp _ hm).1
    rw [(hψe w hw).2] at h1
    show S (1, w) = (_, _)
    rw [he]
    exact eq_spinorFactor (hb₁0 w hw') (hs₁p w hw').1 (hs₁p w hw').2 h1
  obtain ⟨v, hv, hve, hvs⟩ := exists_glue hb₀ hb₁ hψ hψe
  obtain ⟨T, hT, hTe, hTs⟩ := exists_glue hs₀ ht₁ hS fun w hw => ⟨hS0 w hw, ht₁S w hw⟩
  set D : Set (ℝ × ℂ) := ({0, 1} : Set ℝ) ×ˢ closedBall 0 1 ∪ Icc 0 1 ×ˢ sphere 0 1
  have hD : IsCompact D := (((Set.toFinite _).isCompact).prod (isCompact_closedBall _ _)).union
    (isCompact_Icc.prod (isCompact_sphere _ _))
  have hp : ∀ p ∈ D, v p ≠ 0 ∧ IsSpinor (v p) (T p) ∧ T p ≠ 0 := by
    rintro ⟨t, w⟩ (⟨rfl | rfl, hw⟩ | hp)
    · rw [(hve w hw).1, (hTe w hw).1]
      exact ⟨hb₀0 w hw, hs₀p w hw⟩
    · rw [(hve w hw).2, (hTe w hw).2]
      exact ⟨hb₁0 w hw, ht₁p w hw⟩
    · rw [hvs hp, hTs hp]
      exact ⟨hψ0 _ hp, hSp _ hp⟩
  obtain ⟨V, hV, hV0, hVv⟩ := exists_extension_of_lift hD hv (fun p h => (hp p h).1) hT
    fun p h => (hp p h).2
  refine ⟨V, hV, hV0, fun w hw => ⟨?_, ?_⟩, fun p hp => ?_⟩
  · rw [hVv (show ((0 : ℝ), w) ∈ D from Or.inl ⟨Or.inl rfl, hw⟩), (hve w hw).1]
  · rw [hVv (show ((1 : ℝ), w) ∈ D from Or.inl ⟨Or.inr rfl, hw⟩), (hve w hw).2]
  · rw [hVv (Or.inr hp), hvs hp]

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **Over a solid torus.**  A homotopy given off an open solid torus and the feet `F`, whose lifts
round the boundary of the meridian disc at `a` have degree zero, extends to the whole space with
the given ends on the solid torus and one zero, at the time one half on the core. -/
theorem exists_homotopy_solidTorus {h : ℝ × ℂ → X} (hh : Continuous h)
    (hper : ∀ w, Periodic (fun t => h (t, w)) (2 * π)) {ρ : ℝ} (hρ : 0 < ρ)
    (hinj : ∀ {t t' : ℝ} {w w' : ℂ}, ‖w‖ ≤ ρ → ‖w'‖ ≤ ρ → h (t, w) = h (t', w') →
      w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * π))
    {K : Set X} (hK : IsClosed K) (hcover : ∀ x ∉ h '' (univ ×ˢ closedBall 0 ρ), x ∈ K)
    (hmeet : ∀ t w, ‖w‖ ≤ ρ → (h (t, w) ∈ K ↔ ‖w‖ = ρ)) {F : Set X}
    (hF : ∀ t w, ‖w‖ = ρ → h (t, w) ∉ F) {b₀ b₁ : X → ℝ × ℂ}
    (hb₀ : ContinuousOn b₀ (h '' (univ ×ˢ closedBall 0 ρ)))
    (hb₁ : ContinuousOn b₁ (h '' (univ ×ˢ closedBall 0 ρ)))
    (hb₀0 : ∀ x ∈ h '' (univ ×ˢ closedBall 0 ρ), b₀ x ≠ 0)
    (hb₁0 : ∀ x ∈ h '' (univ ×ˢ closedBall 0 ρ), b₁ x ≠ 0) {Ψ : ℝ → X → ℝ × ℂ}
    (hΨ : ContinuousOn (fun p : ℝ × X => Ψ p.1 p.2) (Icc 0 1 ×ˢ (K \ F)))
    (hΨ0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ K \ F, Ψ τ x ≠ 0)
    (hΨe : ∀ x ∈ K \ F, Ψ 0 x = b₀ x ∧ Ψ 1 x = b₁ x) (a : ℝ) {s₀ s₁ : ℂ → ℂ × ℂ}
    (hs₀ : ContinuousOn s₀ (closedBall 0 1))
    (hs₀p : ∀ w ∈ closedBall (0 : ℂ) 1, IsSpinor (b₀ (h (a, ρ * w))) (s₀ w) ∧ s₀ w ≠ 0)
    (hs₁ : ContinuousOn s₁ (closedBall 0 1))
    (hs₁p : ∀ w ∈ closedBall (0 : ℂ) 1, IsSpinor (b₁ (h (a, ρ * w))) (s₁ w) ∧ s₁ w ≠ 0)
    {S : ℝ × ℂ → ℂ × ℂ} (hS : ContinuousOn S (Icc 0 1 ×ˢ sphere 0 1))
    (hSp : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1,
      IsSpinor (Ψ p.1 (h (a, ρ * p.2))) (S p) ∧ S p ≠ 0)
    (hS0 : ∀ w ∈ sphere (0 : ℂ) 1, S (0, w) = s₀ w)
    (hdeg : Winds (fun θ => spinorFactor (s₁ (rim θ)) (S (1, rim θ))) 0) :
    ∃ Φ : ℝ → X → ℝ × ℂ, ContinuousOn (fun p : ℝ × X => Φ p.1 p.2) (Icc 0 1 ×ˢ Fᶜ) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∉ F, (τ, x) ≠ (1 / 2, h (a + π, 0)) → Φ τ x ≠ 0) ∧
      (∀ x ∉ F, Φ 0 x = b₀ x ∧ Φ 1 x = b₁ x) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ K \ F, Φ τ x = Ψ τ x := by
  classical
  have hπ := Real.pi_pos
  set Vt : Set X := h '' (univ ×ˢ closedBall 0 ρ)
  have hscale : ∀ {w : ℂ}, ‖(ρ : ℂ) * w‖ = ρ * ‖w‖ := fun {w} => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hle : ∀ {w : ℂ}, ‖w‖ ≤ 1 → ‖(ρ : ℂ) * w‖ ≤ ρ := fun {w} hw => by
    rw [hscale]; exact mul_le_of_le_one_right hρ.le hw
  have hmemV : ∀ t, ∀ {w : ℂ}, ‖w‖ ≤ 1 → h (t, (ρ : ℂ) * w) ∈ Vt := fun t {w} hw =>
    mem_image_of_mem h ⟨mem_univ _, mem_closedBall_zero_iff.2 (hle hw)⟩
  have hside : ∀ t, ∀ {w : ℂ}, ‖w‖ = 1 → h (t, (ρ : ℂ) * w) ∈ K \ F := fun t {w} hw => by
    have e : ‖(ρ : ℂ) * w‖ = ρ := by rw [hscale, hw, mul_one]
    exact ⟨(hmeet _ _ e.le).2 e, hF _ _ e⟩
  -- the cylinder over the meridian disc
  set d : ℂ → X := fun w => h (a, (ρ : ℂ) * w) with hd
  have hdc : Continuous d := hh.comp (by fun_prop)
  have hd1 : MapsTo d (closedBall 0 1) Vt := fun w hw => hmemV a (mem_closedBall_zero_iff.1 hw)
  obtain ⟨V, hV, hV0, hVe, hVs⟩ := exists_cylinder_extension (b₀ := b₀ ∘ d) (b₁ := b₁ ∘ d)
    (ψ := fun p => Ψ p.1 (d p.2)) (hb₀.comp hdc.continuousOn hd1) (hb₁.comp hdc.continuousOn hd1)
    (fun w hw => hb₀0 _ (hd1 hw)) (fun w hw => hb₁0 _ (hd1 hw))
    (hΨ.comp (f := fun p : ℝ × ℂ => (p.1, d p.2))
      (continuous_fst.prodMk (hdc.comp continuous_snd)).continuousOn fun p hp =>
        ⟨hp.1, hside a (mem_sphere_zero_iff_norm.1 hp.2)⟩)
    (fun p hp => hΨ0 _ hp.1 _ (hside a (mem_sphere_zero_iff_norm.1 hp.2)))
    (fun w hw => hΨe _ (hside a (mem_sphere_zero_iff_norm.1 hw)))
    hs₀ hs₀p hs₁ hs₁p hS hSp hS0 hdeg
  -- the torus cut along the disc
  set j : ℝ × ℂ → X := fun q => h (a + π + π * q.1, (ρ : ℂ) * q.2) with hj
  have hjc : Continuous j := hh.comp (by fun_prop)
  set Q : Set (ℝ × ℂ) := closedBall (0 : ℝ × ℂ) 1
  have hQ : ∀ {q : ℝ × ℂ}, q ∈ Q ↔ |q.1| ≤ 1 ∧ ‖q.2‖ ≤ 1 := fun {q} => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  have hcut : ∀ q : ℝ × ℂ, |q.1| = 1 → j q = d q.2 := fun q hq => by
    rcases (abs_eq zero_le_one).1 hq with e | e
    · show h (_, _) = h (a, _)
      rw [e, show a + π + π * 1 = a + 2 * π by ring]
      exact hper _ a
    · show h (_, _) = h (a, _)
      rw [e, show a + π + π * -1 = a by ring]
  have hjV : j '' Q = Vt := by
    refine subset_antisymm (image_subset_iff.2 fun q hq => hmemV _ (hQ.1 hq).2) ?_
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    obtain ⟨t', ⟨h1, h2⟩, e⟩ := (hper w).exists_mem_Ico (by positivity : (0 : ℝ) < 2 * π) t a
    refine ⟨((t' - a - π) / π, (ρ : ℂ)⁻¹ * w), hQ.2 ⟨?_, ?_⟩, ?_⟩
    · rw [abs_le, le_div_iff₀ hπ, div_le_iff₀ hπ]
      constructor <;> linarith
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ.le, ← div_eq_inv_mul,
        div_le_one hρ]
      exact mem_closedBall_zero_iff.1 hw
    · show h (a + π + π * ((t' - a - π) / π), (ρ : ℂ) * ((ρ : ℂ)⁻¹ * w)) = h (t, w)
      rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hρ.ne'), mul_div_cancel₀ _ hπ.ne',
        show a + π + (t' - a - π) = t' by ring]
      exact e.symm
  -- the values on the boundary of the box
  set G : ℝ × ℝ × ℂ → ℝ × ℂ := fun p =>
    if ‖p.2.2‖ = 1 then Ψ p.1 (j p.2) else if p.1 = 0 then b₀ (j p.2) else
      if p.1 = 1 then b₁ (j p.2) else V (p.1, p.2.2)
  set C₁ : Set (ℝ × ℝ × ℂ) := Icc 0 1 ×ˢ (Q ∩ {q | ‖q.2‖ = 1})
  set C₂ : Set (ℝ × ℝ × ℂ) := ({0} : Set ℝ) ×ˢ Q
  set C₃ : Set (ℝ × ℝ × ℂ) := ({1} : Set ℝ) ×ˢ Q
  set C₄ : Set (ℝ × ℝ × ℂ) := Icc 0 1 ×ˢ (Q ∩ {q | |q.1| = 1})
  have hG₁ : EqOn G (fun p => Ψ p.1 (j p.2)) C₁ := fun p hp => if_pos hp.2.2
  have hG₂ : EqOn G (fun p => b₀ (j p.2)) C₂ := fun p hp => by
    have h0 : p.1 = 0 := hp.1
    by_cases hw : ‖p.2.2‖ = 1
    · simp only [G, if_pos hw, h0]
      exact (hΨe _ (hside _ hw)).1
    · simp only [G, if_neg hw, if_pos h0]
  have hG₃ : EqOn G (fun p => b₁ (j p.2)) C₃ := fun p hp => by
    have h1 : p.1 = 1 := hp.1
    by_cases hw : ‖p.2.2‖ = 1
    · simp only [G, if_pos hw, h1]
      exact (hΨe _ (hside _ hw)).2
    · simp only [G, if_neg hw, if_neg (h1 ▸ one_ne_zero : p.1 ≠ 0), if_pos h1]
  have hG₄ : EqOn G (fun p => V (p.1, p.2.2)) C₄ := fun p hp => by
    obtain ⟨ht, hq, hu⟩ := hp
    have hw' := (hQ.1 hq).2
    simp only [G, hcut _ hu]
    split_ifs with hw h0 h1
    · exact (hVs (show (p.1, p.2.2) ∈ _ from ⟨ht, mem_sphere_zero_iff_norm.2 hw⟩)).symm
    · rw [h0]; exact ((hVe _ (mem_closedBall_zero_iff.2 hw')).1).symm
    · rw [h1]; exact ((hVe _ (mem_closedBall_zero_iff.2 hw')).2).symm
    · rfl
  have hQc : IsCompact Q := isCompact_closedBall _ _
  have hC₁ : IsClosed C₁ := isClosed_Icc.prod
    (hQc.isClosed.inter (isClosed_eq continuous_snd.norm continuous_const))
  have hC₂ : IsClosed C₂ := isClosed_singleton.prod hQc.isClosed
  have hC₃ : IsClosed C₃ := isClosed_singleton.prod hQc.isClosed
  have hC₄ : IsClosed C₄ := isClosed_Icc.prod
    (hQc.isClosed.inter (isClosed_eq continuous_fst.abs continuous_const))
  have hGc : ContinuousOn G (((C₁ ∪ C₂) ∪ C₃) ∪ C₄) := by
    refine ((ContinuousOn.union_of_isClosed (ContinuousOn.congr ?_ hG₁)
      (ContinuousOn.congr ?_ hG₂) hC₁ hC₂).union_of_isClosed (ContinuousOn.congr ?_ hG₃)
      (hC₁.union hC₂) hC₃).union_of_isClosed (ContinuousOn.congr ?_ hG₄)
      ((hC₁.union hC₂).union hC₃) hC₄
    · exact hΨ.comp (f := fun p : ℝ × ℝ × ℂ => (p.1, j p.2))
        (continuous_fst.prodMk (hjc.comp continuous_snd)).continuousOn
        fun p hp => ⟨hp.1, hside _ hp.2.2⟩
    · exact hb₀.comp (hjc.comp continuous_snd).continuousOn
        fun p hp => hjV ▸ mem_image_of_mem j hp.2
    · exact hb₁.comp (hjc.comp continuous_snd).continuousOn
        fun p hp => hjV ▸ mem_image_of_mem j hp.2
    · exact (hV.comp (by fun_prop)).continuousOn
  obtain ⟨H, hH⟩ := ContinuousMap.exists_restrict_eq
    (((hC₁.union hC₂).union hC₃).union hC₄) ⟨_, hGc.domRestrict⟩
  have hHG : ∀ p ∈ ((C₁ ∪ C₂) ∪ C₃) ∪ C₄, H p = G p := fun p hp =>
    DFunLike.congr_fun hH ⟨p, hp⟩
  have hrim : ∀ {q : ℝ × ℂ}, q ∈ sphere (0 : ℝ × ℂ) 1 → q ∈ Q ∧ (|q.1| = 1 ∨ ‖q.2‖ = 1) :=
    fun {q} hq => by
      refine ⟨sphere_subset_closedBall hq, ?_⟩
      rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs] at hq
      rcases max_choice |q.1| ‖q.2‖ with e | e
      · exact Or.inl (e.symm.trans hq)
      · exact Or.inr (e.symm.trans hq)
  obtain ⟨H', hH', hH'0, hH'H⟩ := exists_coneMap (c := (0 : ℝ × ℂ)) one_pos
    H.continuous.continuousOn
    (fun q hq => ⟨by
      have hm : ((0 : ℝ), q) ∈ C₂ := ⟨rfl, hq⟩
      rw [hHG _ (Or.inl (Or.inl (Or.inr hm))), hG₂ hm]
      exact hb₀0 _ (hjV ▸ mem_image_of_mem j hq), by
      have hm : ((1 : ℝ), q) ∈ C₃ := ⟨rfl, hq⟩
      rw [hHG _ (Or.inl (Or.inr hm)), hG₃ hm]
      exact hb₁0 _ (hjV ▸ mem_image_of_mem j hq)⟩)
    fun t ht q hq => by
      obtain ⟨hqQ, hu | hw⟩ := hrim hq
      · have hm : (t, q) ∈ C₄ := ⟨ht, hqQ, hu⟩
        rw [hHG _ (Or.inr hm), hG₄ hm]
        exact hV0 _
      · have hm : (t, q) ∈ C₁ := ⟨ht, hqQ, hw⟩
        rw [hHG _ (Or.inl (Or.inl (Or.inl hm))), hG₁ hm]
        exact hΨ0 _ ht _ (hside _ hw)
  have hb : ∀ p ∈ ((C₁ ∪ C₂) ∪ C₃) ∪ C₄, H' p = G p := fun p hp => by
    refine (hH'H p ?_ ?_).trans (hHG p hp)
    · rcases hp with ((hp | hp) | hp) | hp
      · exact ⟨hp.1, hp.2.1⟩
      · exact ⟨by rw [show p.1 = 0 from hp.1]; norm_num, hp.2⟩
      · exact ⟨by rw [show p.1 = 1 from hp.1]; norm_num, hp.2⟩
      · exact ⟨hp.1, hp.2.1⟩
    · have hs : ∀ q ∈ Q, |q.1| = 1 ∨ ‖q.2‖ = 1 → q ∈ sphere (0 : ℝ × ℂ) 1 := fun q hq h1 => by
        rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs]
        exact le_antisymm (max_le (hQ.1 hq).1 (hQ.1 hq).2)
          (h1.elim (fun e => le_max_of_le_left e.ge) fun e => le_max_of_le_right e.ge)
      rcases hp with ((hp | hp) | hp) | hp
      · exact Or.inr (Or.inr (hs _ hp.2.1 (Or.inr hp.2.2)))
      · exact Or.inl hp.1
      · exact Or.inr (Or.inl hp.1)
      · exact Or.inr (Or.inr (hs _ hp.2.1 (Or.inl hp.2.2)))
  -- the homotopy
  set Φ : ℝ → X → ℝ × ℂ := fun τ x => if x ∈ Vt then H' (τ, invFunOn j Q x) else Ψ τ x with hΦdef
  have hΦj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ Q, Φ τ (j q) = H' (τ, q) := fun τ hτ q hq => by
    simp only [Φ, if_pos (hjV ▸ mem_image_of_mem j hq)]
    set q' := invFunOn j Q (j q)
    have hq' : q' ∈ Q := invFunOn_apply_mem hq
    obtain ⟨hw, k, hk⟩ := hinj (hle (hQ.1 hq').2) (hle (hQ.1 hq).2) (invFunOn_apply_eq (f := j) hq)
    have hw' : q'.2 = q.2 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') hw
    have hu : q'.1 - q.1 = 2 * k := mul_left_cancel₀ hπ.ne' (by linarith)
    by_cases e : q'.1 = q.1
    · rw [show q' = q from Prod.ext e hw']
    · -- both are on the cut
      have h1 := abs_le.1 (hQ.1 hq).1
      have h2 := abs_le.1 (hQ.1 hq').1
      have hk0 : k ≠ 0 := fun h => e (by rw [h] at hu; simp at hu; linarith)
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have h3 : |q.1| = 1 ∧ |q'.1| = 1 := by
        rcases le_abs.1 hk1 with h | h
        · exact ⟨by rw [abs_of_nonpos (by linarith)]; linarith,
            by rw [abs_of_nonneg (by linarith)]; linarith⟩
        · exact ⟨by rw [abs_of_nonneg (by linarith)]; linarith,
            by rw [abs_of_nonpos (by linarith)]; linarith⟩
      have hm : (τ, q) ∈ C₄ := ⟨hτ, hq, h3.1⟩
      have hm' : (τ, q') ∈ C₄ := ⟨hτ, hq', h3.2⟩
      rw [hb _ (Or.inr hm), hb _ (Or.inr hm'), hG₄ hm, hG₄ hm']
      exact congrArg (fun w => V (τ, w)) hw'
  have hΦK : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ K \ F, Φ τ x = Ψ τ x := fun τ hτ x hx => by
    by_cases hV' : x ∈ Vt
    · obtain ⟨q, hq, rfl⟩ := hjV.symm ▸ hV'
      have hn := (hmeet _ _ (hle (hQ.1 hq).2)).1 hx.1
      rw [hscale] at hn
      have hm : (τ, q) ∈ C₁ := ⟨hτ, hq, mul_left_cancel₀ hρ.ne' (hn.trans (mul_one ρ).symm)⟩
      rw [hΦj τ hτ q hq, hb _ (Or.inl (Or.inl (Or.inl hm))), hG₁ hm]
    · simp only [Φ, if_neg hV']
  refine ⟨Φ, ?_, fun τ hτ x hx hne => ?_, fun x hx => ?_, hΦK⟩
  · have hVc : IsClosed Vt := hjV ▸ (hQc.image hjc).isClosed
    refine continuousOn_of_closed_cover (C := univ ×ˢ K) (C' := univ ×ˢ Vt)
      (isClosed_univ.prod hK) (isClosed_univ.prod hVc) ?_ ?_ ?_
    · exact fun p _ => (em (p.2 ∈ Vt)).symm.imp (fun h => ⟨mem_univ _, hcover _ h⟩)
        fun h => ⟨mem_univ _, h⟩
    · exact (hΨ.mono fun p hp => ⟨hp.1.1, hp.2.2, hp.1.2⟩).congr fun p hp =>
        hΦK _ hp.1.1 _ ⟨hp.2.2, hp.1.2⟩
    · have h1 : ContinuousOn (fun p : ℝ × X => Φ p.1 p.2)
          ((fun p : ℝ × ℝ × ℂ => (p.1, j p.2)) '' (Icc 0 1 ×ˢ Q)) :=
        continuousOn_image_of_comp (isCompact_Icc.prod hQc)
          (continuous_fst.prodMk (hjc.comp continuous_snd)).continuousOn
          (hH'.congr fun p hp => hΦj _ hp.1 _ hp.2)
      refine h1.mono fun p hp => ?_
      obtain ⟨q, hq, e⟩ : p.2 ∈ j '' Q := hjV.symm ▸ hp.2.2
      exact ⟨(p.1, q), ⟨hp.1.1, hq⟩, Prod.ext rfl e⟩
  · by_cases hV' : x ∈ Vt
    · obtain ⟨q, hq, rfl⟩ := hjV.symm ▸ hV'
      rw [hΦj τ hτ q hq]
      refine hH'0 (τ, q) ⟨hτ, hq⟩ fun e => hne ?_
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      simp [j]
    · simp only [Φ, if_neg hV']
      exact hΨ0 τ hτ x ⟨hcover x hV', hx⟩
  · by_cases hxK : x ∈ K
    · rw [hΦK 0 (left_mem_Icc.2 zero_le_one) x ⟨hxK, hx⟩,
        hΦK 1 (right_mem_Icc.2 zero_le_one) x ⟨hxK, hx⟩]
      exact hΨe x ⟨hxK, hx⟩
    obtain ⟨q, hq, rfl⟩ := hjV.symm ▸ (by by_contra h; exact hxK (hcover x h) : x ∈ Vt)
    have hm₂ : ((0 : ℝ), q) ∈ C₂ := ⟨rfl, hq⟩
    have hm₃ : ((1 : ℝ), q) ∈ C₃ := ⟨rfl, hq⟩
    rw [hΦj 0 (left_mem_Icc.2 zero_le_one) q hq, hΦj 1 (right_mem_Icc.2 zero_le_one) q hq,
      hb _ (Or.inl (Or.inl (Or.inr hm₂))), hb _ (Or.inl (Or.inr hm₃)), hG₂ hm₂, hG₃ hm₃]
    exact ⟨rfl, rfl⟩

end FloerTheory.NegativeDefinite

end
