/-
Germs of motions of space that straighten a strand through a level.
-/
import Canon.Lemmas.Manifold.GermKeeping
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold.SupportedFamilyEquiv
import Canon.Lemmas.RibbonGraph.AxisGerm
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Straight germs

A strand through a level is a vertical line with a framing.  A chart carries the level to a level
and the strand to a vertical line framed towards the viewer.  Then a motion with small support,
which keeps the level and near it the strand with its framing, makes the chart affine.

## Main definitions

* `OnStrand`: the points of a vertical strand, with their tangent and framing vectors.

## Main results

* `exists_isSupportedFamily_keeping_level`: germs that keep a level extend to isotopies that keep
  it.
* `exists_straight_germ`: **a chart of a strand becomes affine**.
-/

open Set Function Filter Metric Manifold
open scoped ContDiff Topology

noncomputable section

namespace Kirby.DiskValue

/-- **Germs that keep a level**, its upper side and the orientation of space are the ends of
isotopies that keep the level and have small support. -/
theorem exists_isSupportedFamily_keeping_level {B : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {z : ℝ × ℝ × ℝ}
    {O : Set (ℝ × ℝ × ℝ)} (hB : ContDiff ℝ ∞ B) (hz : B z = z)
    (hl : ∀ᶠ y in 𝓝 z, y.2.2 = z.2.2 → (B y).2.2 = z.2.2) (hd : 0 < (fderiv ℝ B z).det)
    (hu : 0 < (fderiv ℝ B z (0, 0, 1)).2.2) (hO : IsOpen O) (hzO : z ∈ O) :
    ∃ Θ, IsSupportedFamily O Θ ∧ (∀ t y, (Θ t y).2.2 = z.2.2 ↔ y.2.2 = z.2.2) ∧
      Θ 1 =ᶠ[𝓝 z] B := by
  let e : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ
  have he : ∀ p, (e p).2.2 = p.2 := fun _ => rfl
  have he' : ∀ y, (e.symm y).2 = y.2.2 := fun _ => rfl
  let B' (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := e.symm (B (z + e p) - z)
  have hc : ContDiff ℝ ∞ fun p => z + e p := contDiff_const.add e.contDiff
  have hB' : ContDiff ℝ ∞ B' := e.symm.contDiff.comp ((hB.comp hc).sub contDiff_const)
  have hD : fderiv ℝ B' 0 = (e.symm : _ →L[ℝ] _) ∘L fderiv ℝ B z ∘L (e : _ →L[ℝ] _) := by
    have h1 : HasFDerivAt (fun p => z + e p) (e : _ →L[ℝ] _) 0 := e.hasFDerivAt.const_add z
    have h2 : HasFDerivAt B (fderiv ℝ B z) (z + e 0) := by
      rw [map_zero, add_zero]
      exact (hB.differentiable (by simp) z).hasFDerivAt
    exact (e.symm.hasFDerivAt.comp _
      ((HasFDerivAt.comp (f := fun p => z + e p) 0 h2 h1).sub_const z)).fderiv
  have hcz : Tendsto (fun p => z + e p) (𝓝 0) (𝓝 z) :=
    hc.continuous.tendsto' _ _ (by simp)
  have hBA : ∀ᶠ p in 𝓝 (0 : (ℝ × ℝ) × ℝ), p.2 = 0 → (B' p).2 = 0 := by
    filter_upwards [hcz.eventually hl] with p hp h
    simp only [B', he', Prod.snd_sub]
    rw [hp (by simp [he, h]), sub_self]
  have hdet := LinearMap.det_eq_mul_det_of_snd_inl (snd_fderiv_inl_eq_zero rfl
    (hB'.differentiable (by simp) 0) hBA)
  have hF : LinearMap.det ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ ∘L fderiv ℝ B' 0 ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) =
        (fderiv ℝ B z (0, 0, 1)).2.2 := by
    rw [LinearMap.det_ring, hD]
    rfl
  have hd' : (fderiv ℝ B z).det = LinearMap.det (fderiv ℝ B' 0 : _ →ₗ[ℝ] (ℝ × ℝ) × ℝ) := by
    rw [hD]
    exact (LinearMap.det_conj (fderiv ℝ B z : _ →ₗ[ℝ] _) e.symm.toLinearEquiv).symm
  obtain ⟨Θ, hΘ, hΘl, hΘB⟩ := exists_isSupportedFamily_keeping_fst (B := B') (z := 0)
    (O := (fun p => z + e p) ⁻¹' O) rfl (Eventually.of_forall fun p => hB'.contDiffAt) hBA
    (pos_of_mul_pos_left (hdet ▸ hd' ▸ hd) (hF ▸ hu).le) (hF ▸ hu) (hO.preimage hc.continuous) (by
      have : B' 0 = 0 := by simp [B', hz]
      rw [this, segment_same, singleton_subset_iff, mem_preimage, map_zero, add_zero]
      exact hzO)
  have hinj : Injective fun y : ℝ × ℝ × ℝ => z + y := add_right_injective z
  obtain ⟨R, hR, hRΘ⟩ := (hΘ.comp_equiv e.symm).exists_conj (φ := fun y => z + y)
    ((hO.preimage hc.continuous).preimage e.symm.continuous) (by fun_prop) hinj.injOn fun y _ => by
      rw [fderiv_const_add, fderiv_fun_id]
      exact bijective_id
  have hR' : ∀ t y, R t (z + y) = z + e (Θ t (e.symm y)) := fun t y => by
    by_cases hy : z + y ∈ O
    · exact hRΘ t y (by simpa using hy)
    · have h1 : e.symm y ∉ (fun p => z + e p) ⁻¹' O := by simpa using hy
      rw [hΘ.eq_of_notMem t h1, e.apply_symm_apply]
      refine hR.eq_of_notMem t ?_
      rintro ⟨x, hx, hxy⟩
      exact hy (hxy ▸ by simpa using hx)
  refine ⟨R, hR.mono (by rintro _ ⟨y, hy, rfl⟩; simpa using hy), fun t y => ?_, ?_⟩
  · have h1 := hR' t (y - z)
    rw [add_sub_cancel] at h1
    have h2 := hΘl t (e.symm (y - z))
    rw [he', Prod.snd_sub, Prod.snd_sub, sub_eq_zero] at h2
    rw [h1, ← h2]
    simp [he]
  · have h1 : Tendsto (fun y => e.symm (y - z)) (𝓝 z) (𝓝 0) :=
      (e.symm.continuous.comp (continuous_sub_right z)).tendsto' _ _ (by simp)
    filter_upwards [h1.eventually hΘB] with y hy
    have h2 := hR' 1 (y - z)
    rw [add_sub_cancel] at h2
    rw [h2, hy]
    simp [B']

/-- The velocity `v` and the framing vector `w` at the point `u` are those of a vertical strand
through `P` in the direction `o` with the framing `(1, 0, 0)`. -/
def OnStrand (P : ℝ × ℝ × ℝ) (o : ℝ) (u v w : ℝ × ℝ × ℝ) : Prop :=
  (u.1 = P.1 ∧ u.2.1 = P.2.1) ∧ (v.1 = 0 ∧ v.2.1 = 0 ∧ 0 < o * v.2.2) ∧ w.2.1 = 0 ∧ 0 < w.1

/-- A map that keeps a level keeps the horizontal vectors there. -/
theorem height_fderiv_eq_zero {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {P : ℝ × ℝ × ℝ} {c : ℝ}
    (hg : DifferentiableAt ℝ g P) (hl : ∀ᶠ u in 𝓝 P, u.2.2 = P.2.2 → (g u).2.2 = c)
    {v : ℝ × ℝ × ℝ} (hv : v.2.2 = 0) : (fderiv ℝ g P v).2.2 = 0 := by
  have h1 : HasDerivAt (fun ε : ℝ => P + ε • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add P
  have h2 : HasDerivAt (fun ε : ℝ => (g (P + ε • v)).2.2) (fderiv ℝ g P v).2.2 0 :=
    (HasFDerivAt.comp_hasDerivAt_of_eq 0 hg.hasFDerivAt h1 (by simp)).snd.snd
  refine h2.unique ((hasDerivAt_const 0 c).congr_of_eventuallyEq ?_)
  have h3 : Tendsto (fun ε : ℝ => P + ε • v) (𝓝 0) (𝓝 P) := by simpa using h1.continuousAt.tendsto
  filter_upwards [h3.eventually hl] with ε hε
  exact hε (by simp [hv])

/-- **Straight germs.**  The map `g` of space keeps the orientation at `P` and carries the level of
`P` to a level, and its inverse `F` carries the vertical line through the image `p` of `P`, framed
towards the viewer, to the line through `P`.  Then a motion with small support, which keeps the
level, makes the germ of `F` affine, and the line through `P` stays straight and framed near `P`. -/
theorem exists_straight_germ {g F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {P p : ℝ × ℝ × ℝ}
    {U : Set (ℝ × ℝ × ℝ)} (hg : ContDiff ℝ ∞ g) (hF : ContDiff ℝ ∞ F) (hP : g P = p)
    (hFg : ∀ᶠ u in 𝓝 P, F (g u) = u) (hgF : ∀ᶠ q in 𝓝 p, g (F q) = q)
    (hd : 0 < (fderiv ℝ g P).det) (hl : ∀ᶠ u in 𝓝 P, u.2.2 = P.2.2 → (g u).2.2 = p.2.2)
    (hline : ∀ᶠ z in 𝓝 p.2.2, (F (p.1, p.2.1, z)).1 = P.1 ∧ (F (p.1, p.2.1, z)).2.1 = P.2.1 ∧
      ∃ y > 0, ∃ w, fderiv ℝ F (p.1, p.2.1, z) (0, -1, 0) = (y, 0, w))
    (hU : IsOpen U) (hPU : P ∈ U) :
    ∃ (M : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ IsSupportedFamily U M ∧
      (∀ t u, (M t u).2.2 = P.2.2 ↔ u.2.2 = P.2.2) ∧
      (∀ᶠ q in 𝓝 p, M 1 (F q) =
        (P.1 - (q.2.1 - p.2.1), P.2.1 + σ * (q.1 - p.1), P.2.2 + σ * (q.2.2 - p.2.2))) ∧
      ∀ᶠ u in 𝓝 P, ∀ o v w, OnStrand P o (M 1 u) (fderiv ℝ (M 1) u v) (fderiv ℝ (M 1) u w) ↔
        OnStrand P o u v w := by
  have hgd := hg.differentiable (by simp)
  have hFd := hF.differentiable (by simp)
  -- the sign
  have hne : (fderiv ℝ g P (0, 0, 1)).2.2 ≠ 0 := fun h => by
    rw [ContinuousLinearMap.det, ← RibbonGraphB.det3_eq_det] at hd
    simp only [RibbonGraphB.det3, h, height_fderiv_eq_zero (hgd P) hl] at hd
    simp at hd
  obtain ⟨σ, hσ, hσg⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (fderiv ℝ g P (0, 0, 1)).2.2 := by
    rcases hne.lt_or_gt with h | h
    exacts [⟨-1, Or.inr rfl, by linarith⟩, ⟨1, Or.inl rfl, by linarith⟩]
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- the affine map
  let A (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
    (P.1 - (q.2.1 - p.2.1), P.2.1 + σ * (q.1 - p.1), P.2.2 + σ * (q.2.2 - p.2.2))
  have hA : ContDiff ℝ ∞ A := by fun_prop
  have hAd : ∀ q v, fderiv ℝ A q v = (-v.2.1, σ * v.1, σ * v.2.2) := fun q v => by
    have h0 := hasFDerivAt_id (𝕜 := ℝ) q
    have h1 : HasFDerivAt A _ q := ((h0.snd.fst.sub_const p.2.1).const_sub P.1).prodMk
      ((((h0.fst.sub_const p.1).const_mul σ).const_add P.2.1).prodMk
        (((h0.snd.snd.sub_const p.2.2).const_mul σ).const_add P.2.2))
    rw [h1.fderiv]
    simp
  have hAp : A p = P := by simp [A]
  have hAg : ∀ v, fderiv ℝ (A ∘ g) P v = fderiv ℝ A p (fderiv ℝ g P v) := fun v => by
    rw [fderiv_comp P (hA.differentiable (by simp) _) (hgd P), hP]
    rfl
  obtain ⟨M, hM, hMl, hMA⟩ := exists_isSupportedFamily_keeping_level (B := A ∘ g) (z := P)
    (hA.comp hg) (by rw [comp_apply, hP, hAp]) (by
      filter_upwards [hl] with u hu h
      simp [A, hu h]) (by
      rw [fderiv_comp P (hA.differentiable (by simp) _) (hgd P), ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      refine mul_pos ?_ hd
      rw [← RibbonGraphB.det3_eq_det]
      simp [hAd, RibbonGraphB.det3, hσσ]) (by rwa [hAg, hAd]) hU hPU
  have hFp : F p = P := hP ▸ hFg.self_of_nhds
  have hMF : ∀ᶠ q in 𝓝 p, M 1 (F q) = A q := by
    filter_upwards [(hF.continuous.tendsto' p P hFp).eventually hMA, hgF] with q h1 h2
    rw [h1, comp_apply, h2]
  refine ⟨M, σ, hσ, hM, hMl, hMF, ?_⟩
  -- the line stays straight
  have hMc := hM.contDiff 1
  have hMd := hMc.differentiable (by simp)
  let q (z : ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.1, z)
  have hqp : Tendsto q (𝓝 p.2.2) (𝓝 p) := by
    have : Continuous q := by fun_prop
    exact this.tendsto _
  have hFq : ∀ z, HasDerivAt (fun z => F (q z)) (fderiv ℝ F (q z) (0, 0, 1)) z := fun z =>
    (hFd _).hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z p.1).prodMk
      ((hasDerivAt_const z p.2.1).prodMk (hasDerivAt_id z)))
  have hup : ∀ᶠ u in 𝓝 P, 0 < (fderiv ℝ (M 1) u (0, 0, 1)).2.2 := by
    have h1 : Continuous fun u => (fderiv ℝ (M 1) u (0, 0, 1)).2.2 :=
      ((hMc.continuous_fderiv (by simp)).clm_apply continuous_const).snd.snd
    refine h1.continuousAt.eventually_const_lt ?_
    simp only [hMA.fderiv_eq, hAg, hAd, hσg]
  have hgood : ∀ᶠ z in 𝓝 p.2.2, (F (q z) = (P.1, P.2.1, (F (q z)).2.2) ∧
      (fderiv ℝ F (q z) (0, 0, 1)).2.2 ≠ 0) ∧ (M 1 (F (q z)) = A (q z)) ∧
      (∃ α > 0, fderiv ℝ (M 1) (F (q z)) (0, 0, 1) = (0, 0, α)) ∧
        ∃ β > 0, ∃ κ, fderiv ℝ (M 1) (F (q z)) (1, 0, 0) = (β, 0, κ) := by
    filter_upwards [hline.eventually_nhds, hqp.eventually hMF.eventually_nhds,
      ((hF.continuous.tendsto' p P hFp).comp hqp).eventually hup] with z h1 h2 h3
    obtain ⟨h4, h5, y, hy, w, h6⟩ := h1.self_of_nhds
    obtain ⟨c, h7⟩ : ∃ c, fderiv ℝ F (q z) (0, 0, 1) = (0, 0, c) := by
      have e1 : HasDerivAt (fun z => (F (q z)).1) (fderiv ℝ F (q z) (0, 0, 1)).1 z := (hFq z).fst
      have e2 : HasDerivAt (fun z => (F (q z)).2.1) (fderiv ℝ F (q z) (0, 0, 1)).2.1 z :=
        (hFq z).snd.fst
      exact ⟨_, Prod.ext (e1.unique ((hasDerivAt_const z P.1).congr_of_eventuallyEq
        (h1.mono fun _ h => h.1))) (Prod.ext (e2.unique
          ((hasDerivAt_const z P.2.1).congr_of_eventuallyEq (h1.mono fun _ h => h.2.1))) rfl)⟩
    have h8 : ∀ v, fderiv ℝ (M 1) (F (q z)) (fderiv ℝ F (q z) v) = (-v.2.1, σ * v.1, σ * v.2.2) :=
      fun v => by
        rw [← hAd (q z), ← EventuallyEq.fderiv_eq (f₁ := M 1 ∘ F) (f := A) h2,
          fderiv_comp _ (hMd _) (hFd _)]
        rfl
    have h9 := h8 (0, 0, 1)
    have h10 := h8 (0, -1, 0)
    rw [h7, show ((0 : ℝ), (0 : ℝ), c) = c • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_smul] at h9
    rw [h6, show (y, (0 : ℝ), w) = y • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (0 : ℝ), (1 : ℝ))
      by simp, map_add, map_smul, map_smul] at h10
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, mul_one, neg_zero,
      neg_neg, Prod.fst_add, Prod.snd_add] at h9 h10
    have hc : c ≠ 0 := by
      rintro rfl
      have := h9.2.2
      rcases hσ with rfl | rfl <;> norm_num at this
    have h11 := (mul_eq_zero.1 h9.1).resolve_left hc
    have h12 := (mul_eq_zero.1 h9.2.1).resolve_left hc
    rw [h11, h12, mul_zero, add_zero, add_zero] at h10
    refine ⟨⟨Prod.ext h4 (Prod.ext h5 rfl), h7 ▸ hc⟩, h2.self_of_nhds,
      ⟨_, h3, Prod.ext h11 (Prod.ext h12 rfl)⟩, _,
        pos_of_mul_pos_right (one_pos.trans_eq h10.1.symm) hy.le, _,
          Prod.ext rfl (Prod.ext ((mul_eq_zero.1 h10.2.1).resolve_left hy.ne') rfl)⟩
  have hline' : ∀ᶠ t in 𝓝 P.2.2, ((M 1 (P.1, P.2.1, t)).1 = P.1 ∧
      (M 1 (P.1, P.2.1, t)).2.1 = P.2.1) ∧
        (∃ α > 0, fderiv ℝ (M 1) (P.1, P.2.1, t) (0, 0, 1) = (0, 0, α)) ∧
          ∃ β > 0, ∃ κ, fderiv ℝ (M 1) (P.1, P.2.1, t) (1, 0, 0) = (β, 0, κ) := by
    have h1 : HasDerivAt (fun z => (F (q z)).2.2) (fderiv ℝ F (q p.2.2) (0, 0, 1)).2.2 p.2.2 :=
      (hFq _).snd.snd
    have h2 : ContDiff ℝ ∞ fun z => (F (q z)).2.2 := (hF.comp (by fun_prop)).snd.snd
    have h3 := HasStrictDerivAt.map_nhds_eq (h2.contDiffAt.hasStrictDerivAt' h1 (by simp))
      hgood.self_of_nhds.1.2
    rw [show q p.2.2 = p from rfl, hFp] at h3
    rw [← h3, eventually_map]
    filter_upwards [hgood] with z hz
    rw [← hz.1.1, hz.2.1]
    exact ⟨by simp [A, q], hz.2.2⟩
  have h3 : Continuous fun u : ℝ × ℝ × ℝ => u.2.2 := by fun_prop
  filter_upwards [(h3.tendsto P).eventually hline', hMA, hFg,
    ((h3.tendsto p).comp (hg.continuous.tendsto' P p hP)).eventually hline] with u h1 h2 h3 h4 o v w
  by_cases hu : u.1 = P.1 ∧ u.2.1 = P.2.1
  · obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨rfl, rfl⟩ := hu
    obtain ⟨h5, ⟨α, hα, h6⟩, β, hβ, κ, h7⟩ := h1
    have h8 := hM.det_fderiv_pos 1 (P.1, P.2.1, u3)
    rw [ContinuousLinearMap.det, ← RibbonGraphB.det3_eq_det, h6, h7] at h8
    have h9 : ∀ v : ℝ × ℝ × ℝ, fderiv ℝ (M 1) (P.1, P.2.1, u3) v = v.1 • (β, 0, κ) +
        v.2.1 • fderiv ℝ (M 1) (P.1, P.2.1, u3) (0, 1, 0) + v.2.2 • (0, 0, α) := fun v => by
      rw [← h6, ← h7, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
      simp
    generalize fderiv ℝ (M 1) (P.1, P.2.1, u3) (0, 1, 0) = y at h8 h9
    simp only [RibbonGraphB.det3] at h8
    have h10 : y.2.1 ≠ 0 := fun h => by simp [h] at h8
    have h11 : ∀ x : ℝ, 0 < o * (x * α) ↔ 0 < o * x := fun x => by
      rw [← mul_assoc, mul_pos_iff_of_pos_right hα]
    simp only [OnStrand, h5, h9, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_zero, add_zero, zero_add, mul_eq_zero, h10, or_false, true_and]
    refine and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨h, h', h''⟩
      rw [h', zero_mul, add_zero, mul_eq_zero, or_iff_left hβ.ne'] at h
      rw [h, h', zero_mul, zero_mul, zero_add, zero_add, h11] at h''
      exact ⟨h, h', h''⟩
    · rintro ⟨h, h', h''⟩
      simpa [h, h', h11] using h''
    · rintro ⟨h, h'⟩
      exact ⟨h, pos_of_mul_pos_left (by simpa [h] using h') hβ.le⟩
    · rintro ⟨h, h'⟩
      exact ⟨h, by simpa [h] using mul_pos h' hβ⟩
  · refine iff_of_false (fun h => hu ?_) fun h => hu h.1
    have h5 := h.1
    rw [h2] at h5
    simp only [comp_apply, A, sub_eq_self, add_eq_left, mul_eq_zero, sub_eq_zero] at h5
    have h6 : g u = (p.1, p.2.1, (g u).2.2) := by
      refine Prod.ext (h5.2.resolve_left ?_) (Prod.ext h5.1 rfl)
      rcases hσ with rfl | rfl <;> norm_num
    have h7 := h4.1
    have h8 := h4.2.1
    simp only [comp_apply] at h7 h8
    rw [← h6, h3] at h7 h8
    exact ⟨h7, h8⟩

end Kirby.DiskValue

end
