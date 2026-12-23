/-
Straightened segments from a line to the side in a general direction.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.Direction
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.StripArc

/-!
# Straightened segments to the side

Lines straightened by a diffeomorphism fixed near the side cross the levels `0` and `1` once,
upwards.  The straightened segments from one of the lines to the side in a general direction form
an embedded strip off the other lines which crosses both levels regularly, once at the line and
horizontally near the side.

## Main definitions and results

* `FloerLinks.GrigsbyNi.IsCrossedByLines`, `FloerLinks.GrigsbyNi.stripMap`,
  `FloerLinks.GrigsbyNi.IsStripDirection`.
* `FloerLinks.GrigsbyNi.IsCrossedByLines.exists_stripDirection`
* `FloerLinks.GrigsbyNi.IsStripDirection.isStripLevel`
-/

open Set Metric Topology Filter Function
open scoped ContDiff ComplexConjugate Manifold

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

variable {ι : Type*}

/-- The straightened vertical lines over the points `P` cross the level `0` at the times `x`, the
level `1` at the times `y`, both upwards and nowhere else; `Ψ` fixes the outside of radius `ρ`. -/
structure IsCrossedByLines (Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (ρ : ℝ) (P : ι → ℂ) (x y : ι → ℝ) :
    Prop where
  rho_lt : ρ < 1
  fix : ∀ p : ℂ × ℝ, ρ ≤ ‖p.1‖ → Ψ p = p
  norm_lt : ∀ i, ‖P i‖ < ρ
  injective : Injective P
  zero : ∀ i t, (Ψ (P i, t)).2 = 0 ↔ t = x i
  one : ∀ i t, (Ψ (P i, t)).2 = 1 ↔ t = y i
  deriv_zero : ∀ i, 0 < (fderiv ℝ Ψ (P i, x i) (0, 1)).2
  deriv_one : ∀ i, 0 < (fderiv ℝ Ψ (P i, y i) (0, 1)).2

/-- The straightened segments from the line over `p` in the direction `e`. -/
def stripMap (Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (p e : ℂ) (w : ℂ) : ℂ × ℝ := Ψ (p + w.re • e, w.im)

/-- The strip map is smooth. -/
theorem contDiff_stripMap (Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (p e : ℂ) :
    ContDiff ℝ ∞ (stripMap Ψ p e) :=
  Ψ.contDiff.comp ((contDiff_const.add
    (Complex.reCLM.contDiff.smul contDiff_const)).prodMk Complex.imCLM.contDiff)

/-- The strip map in straightened coordinates. -/
theorem symm_stripMap (Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (p e w : ℂ) :
    Ψ.symm (stripMap Ψ p e w) = (p + w.re • e, w.im) :=
  Ψ.symm_apply_apply _

/-- The strip map is injective. -/
theorem injective_stripMap (Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (p : ℂ) {e : ℂ} (he : e ≠ 0) :
    Injective (stripMap Ψ p e) := fun v w h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Ψ.injective h)
  exact Complex.ext (smul_left_injective ℝ he (add_left_cancel h1)) h2

/-- The strip map is an immersion. -/
theorem injective_fderiv_stripMap (Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (p : ℂ) {e : ℂ} (he : e ≠ 0)
    (w : ℂ) : Injective (fderiv ℝ (stripMap Ψ p e) w) := by
  have h1 : HasFDerivAt (fun w : ℂ => ((p + w.re • e : ℂ), w.im))
      ((Complex.reCLM.smulRight e).prod Complex.imCLM) w :=
    (((Complex.reCLM.hasFDerivAt).smul_const e).const_add p).prodMk Complex.imCLM.hasFDerivAt
  have h2 : HasFDerivAt (stripMap Ψ p e) _ w :=
    (Ψ.contDiff.differentiable (by simp) _).hasFDerivAt.comp w h1
  rw [h2.fderiv]
  refine (injective_fderiv_of_leftInverse Ψ.contDiff Ψ.symm.contDiff Ψ.symm_apply_apply _).comp ?_
  intro a b hab
  obtain ⟨hre, him⟩ := Prod.mk.inj hab
  exact Complex.ext (smul_left_injective ℝ he hre) him

/-- A point of the line has `lineDist` zero and its parameter is its coordinate. -/
theorem lineDist_add_smul {e : ℂ} (he : ‖e‖ = 1) (p : ℂ) (r : ℝ) :
    lineDist e p (p + r • e) = 0 ∧ ((p + r • e - p) * conj e).re = r := by
  simp [lineDist, Complex.real_smul, mul_assoc, Complex.mul_conj', he]

/-- A point whose `lineDist` vanishes is on the line. -/
theorem eq_add_smul_of_lineDist_eq_zero {e p v : ℂ} (he : ‖e‖ = 1) (h : lineDist e p v = 0) :
    v = p + ((v - p) * conj e).re • e := by
  have h1 : conj e * e = 1 := by
    rw [mul_comm, Complex.mul_conj', he]
    simp
  have h2 : (v - p) * conj e = (((v - p) * conj e).re : ℂ) := Complex.ext rfl h
  rw [Complex.real_smul, ← h2, mul_assoc, h1, mul_one, add_sub_cancel]

namespace IsCrossedByLines

variable {Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {ρ : ℝ} {P : ι → ℂ} {x y : ι → ℝ}
  (hP : IsCrossedByLines Ψ ρ P x y)

include hP in
/-- Outside of radius `ρ` also the inverse is the identity. -/
theorem symm_fix {p : ℂ × ℝ} (hp : ρ ≤ ‖p.1‖) : Ψ.symm p = p := by
  conv_lhs => rw [← hP.fix p hp]
  exact Ψ.symm_apply_apply p

include hP in
/-- The heights `0` and `1` are crossed at `x` and `y`. -/
theorem height {c : ℝ} (hc : c = 0 ∨ c = 1) (i : ι) (t : ℝ) :
    ((Ψ (P i, t)).2 = c ↔ t = if c = 0 then x i else y i) ∧
      0 < (fderiv ℝ Ψ (P i, if c = 0 then x i else y i) (0, 1)).2 := by
  rcases hc with rfl | rfl
  · simpa using ⟨hP.zero i t, hP.deriv_zero i⟩
  · simpa using ⟨hP.one i t, hP.deriv_one i⟩

include hP in
/-- The left side crosses a level once. -/
theorem left_iff (k : ι) (e : ℂ) {c : ℝ} (hc : c = 0 ∨ c = 1) {w : ℂ} (hw : w.re = 0) :
    (stripMap Ψ (P k) e w).2 = c ↔
      w = ((if c = 0 then x k else y k : ℝ) : ℂ) * Complex.I := by
  rw [show stripMap Ψ (P k) e w = Ψ (P k, w.im) by simp [stripMap, hw], (hP.height hc k w.im).1]
  exact ⟨fun e => Complex.ext (by simp [hw]) (by simp [e]), fun e => by rw [e]; simp⟩

include hP in
/-- In a level the straightened position is regular at a line. -/
theorem injective_fderiv_fst_symm {c : ℝ} (hc : c = 0 ∨ c = 1) (i : ι) {z : ℂ} {t : ℝ}
    (hz : Ψ (P i, t) = (z, c)) : Injective (fderiv ℝ (fun v => (Ψ.symm (v, c)).1) z) := by
  have ht := ((hP.height hc i t).1).1 (by rw [hz])
  have hpos : 0 < (fderiv ℝ Ψ (P i, t) (0, 1)).2 := ht ▸ (hP.height hc i t).2
  have hd : HasFDerivAt (fun v => (Ψ.symm (v, c)).1) _ z :=
    (((Ψ.symm.contDiff.differentiable (by simp) (z, c)).hasFDerivAt).comp (f := fun v => (v, c)) z
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const c z))).fst
  rw [hd.fderiv, injective_iff_map_eq_zero]
  intro v hv
  set q := fderiv ℝ Ψ.symm (z, c) (v, 0)
  have hq : q = q.2 • (0, 1) := Prod.ext (by simpa [q] using hv) (by simp)
  have hinv := ((Ψ.contDiff.differentiable (by simp) _).hasFDerivAt.comp (z, c)
    (Ψ.symm.contDiff.differentiable (by simp) (z, c)).hasFDerivAt).unique
      ((hasFDerivAt_id (z, c)).congr_of_eventuallyEq (Eventually.of_forall Ψ.apply_symm_apply))
  have h1 : fderiv ℝ Ψ (Ψ.symm (z, c)) q = ((v, 0) : ℂ × ℝ) := DFunLike.congr_fun hinv (v, (0 : ℝ))
  rw [show Ψ.symm (z, c) = (P i, t) by rw [← hz, Ψ.symm_apply_apply], hq, map_smul] at h1
  have h2 : q.2 = 0 := by
    have := congrArg Prod.snd h1
    simp only [Prod.smul_snd, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  rw [h2, zero_smul] at h1
  exact (congrArg Prod.fst h1).symm

/-- Where the distance from the line is regular in a level, the strip crosses the level
regularly. -/
theorem fderiv_stripMap_ne_zero {e : ℂ} (he : ‖e‖ = 1) (k : ι) {w : ℂ} {c : ℝ}
    (hw : (stripMap Ψ (P k) e w).2 = c)
    (hreg : fderiv ℝ (fun v => lineDist e (P k) (Ψ.symm (v, c)).1) (stripMap Ψ (P k) e w).1 ≠ 0) :
    fderiv ℝ (fun v => (stripMap Ψ (P k) e v).2) w ≠ 0 := by
  intro h0
  set f := stripMap Ψ (P k) e with hf
  have hfd := (contDiff_stripMap Ψ (P k) e).differentiable (by simp) w
  have hhor : ∀ v, (fderiv ℝ f w v).2 = 0 := fun v =>
    (DFunLike.congr_fun (hfd.hasFDerivAt.snd.fderiv) v).symm.trans (by rw [h0]; rfl)
  set A : ℂ →ₗ[ℝ] ℂ := (LinearMap.fst ℝ ℂ ℝ).comp (fderiv ℝ f w).toLinearMap
  have hA : Surjective A := LinearMap.injective_iff_surjective.1 fun a b hab =>
    injective_fderiv_stripMap Ψ (P k) (norm_ne_zero_iff.1 (he ▸ one_ne_zero)) w
      (Prod.ext hab ((hhor a).trans (hhor b).symm))
  refine hreg (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨u, rfl⟩ := hA v
  set L : ℂ × ℝ → ℝ := fun p => lineDist e (P k) (Ψ.symm p).1
  have hL : ContDiff ℝ ∞ L := Complex.imCLM.contDiff.comp
    (((contDiff_fst.comp Ψ.symm.contDiff).sub contDiff_const).mul contDiff_const)
  have hLf : L ∘ f = fun _ => 0 := funext fun v => by
    show lineDist e (P k) (Ψ.symm (f v)).1 = 0
    rw [hf, symm_stripMap]
    exact (lineDist_add_smul he _ _).1
  have h1 : HasFDerivAt (L ∘ f) ((fderiv ℝ L (f w)).comp (fderiv ℝ f w)) w :=
    (hL.differentiable (by simp) _).hasFDerivAt.comp w hfd.hasFDerivAt
  rw [hLf] at h1
  have h2 : fderiv ℝ L (f w) (fderiv ℝ f w u) = 0 :=
    DFunLike.congr_fun (h1.unique (hasFDerivAt_const (0 : ℝ) w)) u
  have hbase : f w = ((f w).1, c) := Prod.ext rfl hw
  have hLd : HasFDerivAt L (fderiv ℝ L (f w)) ((f w).1, c) :=
    hbase ▸ (hL.differentiable (by simp) (f w)).hasFDerivAt
  have h3 : HasFDerivAt (fun v => L (v, c))
      ((fderiv ℝ L (f w)).comp ((ContinuousLinearMap.id ℝ ℂ).prod 0)) (f w).1 :=
    hLd.comp (f := fun v => (v, c)) (f w).1 ((hasFDerivAt_id _).prodMk (hasFDerivAt_const c _))
  rw [show (fun v => lineDist e (P k) (Ψ.symm (v, c)).1) = fun v => L (v, c) from rfl, h3.fderiv]
  show fderiv ℝ L (f w) (A u, 0) = 0
  rw [show (A u, (0 : ℝ)) = fderiv ℝ f w u from Prod.ext rfl (hhor u).symm, h2]

end IsCrossedByLines

/-- A unit direction from the line over `P k`: the side is at length `X`, within `δ` of it nothing
moves, no other line is met and both levels are met regularly. -/
structure IsStripDirection (Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (ρ : ℝ) (P : ι → ℂ) (k : ι) (e : ℂ)
    (X δ : ℝ) : Prop where
  norm : ‖e‖ = 1
  pos : 0 < δ ∧ δ < X
  side : ‖P k + X • e‖ = 1
  inside : ∀ r ∈ Ico 0 X, ‖P k + r • e‖ < 1
  near : ∀ r, X - δ ≤ r → ρ ≤ ‖P k + r • e‖
  line : ∀ l, lineDist e (P k) (P l) = 0 → k = l
  regular : ∀ c : ℝ, c = 0 ∨ c = 1 → ∀ z, (∃ r : ℝ, 0 < r ∧ (Ψ.symm (z, c)).1 = P k + r • e) →
    fderiv ℝ (fun v => lineDist e (P k) (Ψ.symm (v, c)).1) z ≠ 0

namespace IsCrossedByLines

variable {Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {ρ : ℝ} {P : ι → ℂ} {x y : ι → ℝ}
  (hP : IsCrossedByLines Ψ ρ P x y)

include hP in
/-- Every line has a general direction. -/
theorem exists_stripDirection [Finite ι] (k : ι) :
    ∃ e X δ, IsStripDirection Ψ ρ P k e X δ := by
  obtain ⟨e, he, hline, hreg⟩ := exists_direction
    (φ := fun (b : Bool) v => (Ψ.symm (v, if b then 1 else 0)).1)
    (fun b => contDiff_fst.comp (Ψ.symm.contDiff.comp (contDiff_id.prodMk contDiff_const))) P
    hP.injective
  have hk1 : ‖P k‖ < 1 := (hP.norm_lt k).trans hP.rho_lt
  set N : ℝ → ℝ := fun r => ‖P k + r • e‖
  have hN : Continuous N := by fun_prop
  obtain ⟨X, hX, hX1⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 2 by norm_num) hN.continuousOn
    (show (1 : ℝ) ∈ Icc _ _ from ⟨by simpa [N] using hk1.le, by
      have := norm_sub_norm_le ((2 : ℝ) • e) (-P k)
      rw [norm_neg, norm_smul, he, sub_neg_eq_add, add_comm ((2 : ℝ) • e)] at this
      show (1 : ℝ) ≤ ‖P k + (2 : ℝ) • e‖
      rw [Real.norm_two] at this
      linarith⟩)
  have hX0 : 0 < X := hX.1.lt_of_ne fun h0 => by
    rw [← h0] at hX1
    simp [N] at hX1
    exact hk1.ne hX1
  have hinside : ∀ r ∈ Ico 0 X, N r < 1 := fun r hr => by
    have hs0 : 0 ≤ r / X := div_nonneg hr.1 hX0.le
    have hs1 : r / X < 1 := (div_lt_one hX0).2 hr.2
    have heq : P k + r • e = (1 - r / X) • P k + (r / X) • (P k + X • e) := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hX0.ne', ← add_assoc, ← add_smul, sub_add_cancel,
        one_smul]
    show ‖P k + r • e‖ < 1
    rw [heq]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, show ‖P k + X • e‖ = 1 from hX1, mul_one,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 - r / X), Real.norm_of_nonneg hs0]
    nlinarith
  have houtside : ∀ r, X < r → 1 ≤ N r := fun r hr => by
    by_contra hlt
    have hs0 : 0 < X / r := div_pos hX0 (hX0.trans hr)
    have hs1 : X / r ≤ 1 := (div_le_one (hX0.trans hr)).2 hr.le
    have heq : P k + X • e = (1 - X / r) • P k + (X / r) • (P k + r • e) := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ (hX0.trans hr).ne', ← add_assoc, ← add_smul,
        sub_add_cancel, one_smul]
    have h1 := norm_add_le ((1 - X / r) • P k) ((X / r) • (P k + r • e))
    rw [← heq, show ‖P k + X • e‖ = 1 from hX1, norm_smul, norm_smul,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 - X / r), Real.norm_of_nonneg hs0.le] at h1
    nlinarith [mul_lt_mul_of_pos_left (not_le.1 hlt) hs0, norm_nonneg (P k)]
  obtain ⟨η, hη, hηρ⟩ := Metric.eventually_nhds_iff.1
    (((hN.tendsto X).eventually (eventually_gt_nhds (hX1.symm ▸ hP.rho_lt : ρ < N X))))
  refine ⟨e, X, min (η / 2) (X / 2), he, ⟨lt_min (by linarith) (by linarith),
    (min_le_right _ _).trans_lt (by linarith)⟩, hX1, hinside, fun r hr => ?_, hline k,
    fun c hc z hz => ?_⟩
  · rcases lt_or_ge X r with hlt | hle
    · exact hP.rho_lt.le.trans (houtside r hlt)
    · refine (hηρ ?_).le
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith [min_le_left (η / 2) (X / 2)]
  · rcases hc with rfl | rfl
    exacts [hreg false k z hz, hreg true k z hz]

end IsCrossedByLines

namespace IsStripDirection

variable {Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {ρ : ℝ} {P : ι → ℂ} {x y : ι → ℝ} {k : ι} {e : ℂ} {X δ : ℝ}
  (hd : IsStripDirection Ψ ρ P k e X δ) (hP : IsCrossedByLines Ψ ρ P x y)

include hd in
/-- The direction is not zero. -/
theorem ne_zero : e ≠ 0 := norm_ne_zero_iff.1 (hd.norm ▸ one_ne_zero)

include hd hP in
/-- Near the side nothing moves. -/
theorem stripMap_eq {w : ℂ} (hw : X - δ ≤ w.re) :
    stripMap Ψ (P k) e w = (P k + w.re • e, w.im) :=
  hP.fix _ (hd.near w.re hw)

include hd hP in
/-- Only the side of the strip is on the side of the cylinder. -/
theorem norm_fst_lt {w : ℂ} (hw : w.re ∈ Ico 0 X) : ‖(stripMap Ψ (P k) e w).1‖ < 1 := by
  by_contra hn
  have h1 := hP.symm_fix (p := stripMap Ψ (P k) e w) (hP.rho_lt.le.trans (not_lt.1 hn))
  rw [symm_stripMap] at h1
  exact hn (h1 ▸ hd.inside _ hw)

include hd hP in
/-- The strip lies in the closed cylinder. -/
theorem norm_fst_le {w : ℂ} (hw : w.re ∈ Icc 0 X) : ‖(stripMap Ψ (P k) e w).1‖ ≤ 1 := by
  rcases hw.2.lt_or_eq with hlt | heq
  · exact (hd.norm_fst_lt hP ⟨hw.1, hlt⟩).le
  · rw [hd.stripMap_eq hP (by linarith [hd.pos.1]), heq, hd.side]

include hd in
/-- The strip meets the lines only in its line. -/
theorem eq_of_mem_line {w : ℂ} {i : ι} {t : ℝ} (hw : stripMap Ψ (P k) e w = Ψ (P i, t)) :
    i = k ∧ w.re = 0 := by
  have h1 : P k + w.re • e = P i := congrArg Prod.fst (Ψ.injective hw)
  obtain rfl := hd.line i (h1 ▸ (lineDist_add_smul hd.norm _ _).1)
  exact ⟨rfl, (smul_eq_zero.1 (add_eq_left.1 h1)).resolve_right hd.ne_zero⟩

include hd hP in
/-- The strip reaches heights in `[0, 1]` only in a bounded range. -/
theorem exists_bound : ∃ M, 0 ≤ M ∧ ∀ w : ℂ, w.re ∈ Icc 0 X →
    (stripMap Ψ (P k) e w).2 ∈ Icc 0 1 → |w.im| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := ((((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image Ψ.symm.continuous).image
      continuous_snd).isBounded.exists_norm_le
  refine ⟨max M₀ 0, le_max_right _ _, fun w hw hh => le_max_of_le_left ?_⟩
  have h1 := hM₀ _ ⟨_, ⟨stripMap Ψ (P k) e w,
    ⟨mem_closedBall_zero_iff.2 (hd.norm_fst_le hP hw), hh⟩, rfl⟩, rfl⟩
  rw [symm_stripMap] at h1
  exact h1

include hd hP in
/-- **The levels of the strip** are strip levels. -/
theorem isStripLevel {c M : ℝ} (hc : c = 0 ∨ c = 1)
    (hM : ∀ w : ℂ, w.re ∈ Icc 0 X → (stripMap Ψ (P k) e w).2 = c → |w.im| ≤ M) :
    IsStripLevel (fun w => (stripMap Ψ (P k) e w).2) c X δ M (if c = 0 then x k else y k) := by
  set a := if c = 0 then x k else y k
  set h : ℂ → ℝ := fun w => (stripMap Ψ (P k) e w).2
  have hhs : ContDiff ℝ ∞ h := contDiff_snd.comp (contDiff_stripMap Ψ (P k) e)
  have hline : HasDerivAt (fun s : ℝ => h ((s : ℂ) * Complex.I))
      (fderiv ℝ h ((a : ℂ) * Complex.I) Complex.I) a := by
    have := (hhs.differentiable (by simp) ((a : ℂ) * Complex.I)).hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_id a).ofReal_comp.mul_const Complex.I)
    simpa [Function.comp_def] using this
  have hpos : 0 < fderiv ℝ h ((a : ℂ) * Complex.I) Complex.I := by
    have h1 : HasDerivAt (fun s : ℝ => (Ψ (P k, s)).2) (fderiv ℝ Ψ (P k, a) (0, 1)).2 a :=
      HasFDerivAt.comp_hasDerivAt (l := Prod.snd) (l' := ContinuousLinearMap.snd ℝ ℂ ℝ) a hasFDerivAt_snd
        (HasFDerivAt.comp_hasDerivAt (f := fun s => (P k, s)) a
          (Ψ.contDiff.differentiable (by simp) (P k, a)).hasFDerivAt
          ((hasDerivAt_const a (P k)).prodMk (hasDerivAt_id a)))
    rw [hline.unique (h1.congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [h, stripMap]))]
    exact (hP.height hc k a).2
  refine ⟨hhs, hd.pos, (hP.left_iff k e hc (by simp)).2 rfl,
    fun w hw hwc => (hP.left_iff k e hc hw).1 hwc, hpos,
    fun w hw => congrArg Prod.snd (hd.stripMap_eq hP hw), hM, fun w hw hwc h0 => ?_⟩
  rcases hw.1.eq_or_lt with hw0 | hw0
  · rw [(hP.left_iff k e hc hw0.symm).1 hwc] at h0
    exact hpos.ne' (by rw [h0]; rfl)
  · refine IsCrossedByLines.fderiv_stripMap_ne_zero hd.norm k hwc (hd.regular c hc _ ⟨w.re, hw0, ?_⟩) h0
    rw [show ((stripMap Ψ (P k) e w).1, c) = stripMap Ψ (P k) e w from Prod.ext rfl hwc.symm,
      symm_stripMap]

end IsStripDirection

end GrigsbyNi

end FloerLinks
