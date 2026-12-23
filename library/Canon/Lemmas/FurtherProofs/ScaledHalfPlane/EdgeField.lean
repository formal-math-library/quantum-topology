/-
Sections on the half plane with marked points are smooth up to the boundary if a smooth field of
linear maps carries their boundary values to a constant totally real subspace.
-/
import Canon.Lemmas.FloerAnalysis.REG.EdgeRegularity
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.WeakSection

/-!
# Regularity at the edge with moving boundary conditions

A continuous map that solves a Cauchy-Riemann system with smooth coefficients inside the half plane
and has values in totally real subspaces on the boundary is smooth up to the boundary.  The
subspaces depend smoothly on the point: near a boundary point a smooth field of linear maps carries
them to a constant one.

## Main results

* `FloerAnalysis.exists_contDiffOn_closedRect_of_field`: regularity on a rectangle.
* `ScaledHalfPlane.contDiffWithinAt_of_field`: regularity on the half plane.
-/

open Set Filter Metric
open scoped ContDiff Topology

namespace FloerAnalysis

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A linear equation on the half rectangle, with an edge condition that a smooth field of linear
maps carries to a constant one: continuous solutions are smooth up to the edge near the origin. -/
theorem exists_contDiffOn_closedRect_of_field [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    {P : E →L[ℝ] W} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {T : E →L[ℝ] E}
    {B : ℝ × ℝ → E →L[ℝ] E} {f u : ℝ × ℝ → E} {Φ : ℝ × ℝ → E →L[ℝ] E}
    (hΦ : ContDiffOn ℝ ∞ Φ (closedRect a b)) (hΦ0 : Φ (0, 0) = .id ℝ E)
    (hB : ContDiffOn ℝ ∞ B (closedRect a b)) (hf : ContDiffOn ℝ ∞ f (closedRect a b))
    (hsq : ∀ v, T (T v) = -v) (hinj : ∀ v, P v = 0 → P (T v) = 0 → v = 0)
    (hu : ContinuousOn u (closedRect a b)) (hsm : ContDiffOn ℝ ∞ u (openRect a b))
    (heq : ∀ z ∈ openRect a b,
      dirDeriv (1, 0) u z + T (dirDeriv (0, 1) u z) = f z - B z (u z))
    (hedge : ∀ t ∈ Icc (-b) b, P (Φ (0, t) (u (0, t))) = 0) :
    ∃ r > 0, ContDiffOn ℝ ∞ u (closedRect r r) := by
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ closedRect a b := ⟨⟨le_rfl, ha.le⟩, by linarith, hb.le⟩
  -- the field is invertible near the origin
  obtain ⟨c, hc, hca, hcb, hinv⟩ : ∃ c > 0, c ≤ a ∧ c ≤ b ∧
      ∀ z ∈ closedRect c c, (Φ z).IsInvertible := by
    have h1 : ∀ᶠ z in 𝓝[closedRect a b] ((0 : ℝ), (0 : ℝ)), (Φ z).IsInvertible := by
      have h2 : ∀ᶠ A : E →L[ℝ] E in 𝓝 (Φ (0, 0)), A.IsInvertible := by
        rw [hΦ0]
        exact (ContinuousLinearEquiv.refl ℝ E).nhds
      exact (hΦ.continuousOn _ h00).eventually h2
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    obtain ⟨c, hc, hca, hcb, hcε⟩ : ∃ c > 0, c ≤ a ∧ c ≤ b ∧ c < ε :=
      ⟨min (min a b) (ε / 2), by positivity, (min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans_lt (half_lt_self hε)⟩
    refine ⟨c, hc, hca, hcb, fun z hz => h2 ⟨?_, closedRect_mono hca hcb hz⟩⟩
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact (max_le (abs_le.2 ⟨by linarith [hz.1.1], hz.1.2⟩) (abs_le.2 hz.2)).trans_lt hcε
  have hsub : closedRect c c ⊆ closedRect a b := closedRect_mono hca hcb
  have hΦc : ContDiffOn ℝ ∞ Φ (closedRect c c) := hΦ.mono hsub
  have hΨ : ContDiffOn ℝ ∞ (fun z => (Φ z).inverse) (closedRect c c) := fun z hz =>
    (hinv z hz).contDiffAt_map_inverse.comp_contDiffWithinAt z (hΦc z hz)
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ Φ (closedRect c c)) (closedRect c c) :=
    hΦc.fderivWithin (uniqueDiffOn_closedRect hc hc) (by simp)
  set A : ℝ × ℝ → E →L[ℝ] E := fun z => (Φ z).comp (T.comp (Φ z).inverse) with hA
  have hAs : ContDiffOn ℝ ∞ A (closedRect c c) := hΦc.clm_comp (contDiffOn_const.clm_comp hΨ)
  set D : ℝ × ℝ → E →L[ℝ] E := fun z =>
    (fderivWithin ℝ Φ (closedRect c c) z (1, 0) +
      (A z).comp (fderivWithin ℝ Φ (closedRect c c) z (0, 1)) - (Φ z).comp (B z)).comp (Φ z).inverse
    with hDdef
  have hDs : ContDiffOn ℝ ∞ D (closedRect c c) :=
    (((hD.clm_apply contDiffOn_const).add (hAs.clm_comp (hD.clm_apply contDiffOn_const))).sub
      (hΦc.clm_comp (hB.mono hsub))).clm_comp hΨ
  set v : ℝ × ℝ → E := fun z => Φ z (u z) with hv
  have hback : ∀ z ∈ closedRect c c, (Φ z).inverse (v z) = u z := fun z hz =>
    (hinv z hz).inverse_apply_self _
  have heqv : ∀ z ∈ openRect c c, dirDeriv (1, 0) v z + A z (dirDeriv (0, 1) v z) =
      Φ z (f z) + D z (v z) := fun z hz => by
    have hz' := openRect_subset_closedRect hz
    have hn : closedRect c c ∈ 𝓝 z :=
      mem_of_superset (isOpen_openRect.mem_nhds hz) openRect_subset_closedRect
    have h1 : HasFDerivAt Φ (fderivWithin ℝ Φ (closedRect c c) z) z :=
      ((hΦc.differentiableOn (by simp) z hz').hasFDerivWithinAt).hasFDerivAt hn
    have h2 : HasFDerivAt u (fderiv ℝ u z) z :=
      ((hsm.contDiffAt (isOpen_openRect.mem_nhds (openRect_mono hca hcb hz))).differentiableAt
        (by simp)).hasFDerivAt
    have h3 : ∀ e, dirDeriv e v z = Φ z (fderiv ℝ u z e) +
        fderivWithin ℝ Φ (closedRect c c) z e (u z) := fun e => by
      rw [dirDeriv, (h1.clm_apply h2).fderiv]
      simp
    have h4 := congrArg (Φ z) (heq z (openRect_mono hca hcb hz))
    simp only [dirDeriv, map_add, map_sub] at h4
    simp only [h3, hA, hDdef, ContinuousLinearMap.comp_apply, map_add, hback z hz',
      (hinv z hz').inverse_apply_self, add_apply, sub_apply]
    rw [← sub_eq_zero] at h4 ⊢
    rw [← h4]
    abel
  have hfst : MapsTo (Prod.fst : (ℝ × ℝ) × E → ℝ × ℝ) (closedRect c c ×ˢ univ) (closedRect c c) :=
    fun x hx => hx.1
  obtain ⟨r, hr, hrs⟩ := exists_contDiffOn_closedRect (P := P) (O := univ) (u := v)
    (A := fun x => A x.1) (B := fun x => Φ x.1 (f x.1) + D x.1 x.2) isOpen_univ hc hc
    (hAs.comp contDiffOn_fst hfst)
    (((hΦc.clm_apply (hf.mono hsub)).comp contDiffOn_fst hfst).add
      ((hDs.comp contDiffOn_fst hfst).clm_apply contDiffOn_snd))
    (fun x hx y => by
      simp only [hA, ContinuousLinearMap.comp_apply, (hinv _ hx.1).inverse_apply_self, hsq, map_neg,
        (hinv _ hx.1).self_apply_inverse])
    (fun y h1 h2 => hinj y h1 (by simpa [hA, hΦ0] using h2))
    (hΦc.continuousOn.clm_apply (hu.mono hsub)) (mapsTo_univ _ _)
    ((hΦc.mono openRect_subset_closedRect).clm_apply (hsm.mono (openRect_mono hca hcb)))
    heqv fun t ht => hedge t ⟨(neg_le_neg hcb).trans ht.1, ht.2.trans hcb⟩
  refine ⟨min r c, lt_min hr hc, ?_⟩
  exact ((hΨ.mono (closedRect_mono (min_le_right _ _) (min_le_right _ _))).clm_apply
    (hrs.mono (closedRect_mono (min_le_left _ _) (min_le_left _ _)))).congr fun z hz =>
      (hback z (closedRect_mono (min_le_right _ _) (min_le_right _ _) hz)).symm

end FloerAnalysis

namespace ScaledHalfPlane

open FloerAnalysis
open KnotContact (upperHalf)

variable {d : ℕ} {X : Finset ℂ}

/-- A continuous map that solves the equation inside the half plane is smooth at a boundary point if
a smooth field of linear maps carries its boundary values near the point to a constant totally real
subspace. -/
theorem contDiffWithinAt_of_field {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {P : (Fin d → ℂ) →L[ℝ] W}
    (hP : ∀ a, P a = 0 → P (Complex.I • a) = 0 → a = 0)
    {B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} (hB : ContDiffOn ℝ ∞ B (upperHalf \ X))
    {f : ℂ → Fin d → ℂ} (hf : ContDiffOn ℝ ∞ f (upperHalf \ X)) {v : ℂ → Fin d → ℂ}
    (hv : ContinuousOn v (upperHalf \ X))
    (hin : ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ ∞ v z ∧
      fderiv ℝ v z 1 + Complex.I • fderiv ℝ v z Complex.I + B z (v z) = f z)
    {Φ : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} (hΦ : ContDiffOn ℝ ∞ Φ (upperHalf \ X)) {s : ℝ}
    (hs : (s : ℂ) ∉ X) (hΦs : Φ s = .id ℝ (Fin d → ℂ))
    (hedge : ∀ᶠ t : ℝ in 𝓝 s, P (Φ t (v t)) = 0) : ContDiffWithinAt ℝ ∞ v upperHalf s := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 X.finite_toSet.isClosed.isOpen_compl (s : ℂ) hs
  obtain ⟨η, hη, hedge'⟩ := Metric.eventually_nhds_iff.1 hedge
  set a := min (ε / 3) (η / 2) with ha
  have ha0 : 0 < a := by positivity
  have haε : a ≤ ε / 3 := min_le_left _ _
  set e : ℝ × ℝ → ℂ := fun p => s + halfCoord p with he
  have hes : ContDiff ℝ ∞ e := contDiff_const.add halfCoord.contDiff
  have him : ∀ p, (e p).im = p.1 := fun p => by simp [he, halfCoord_im]
  have hmaps : MapsTo e (closedRect a a) (upperHalf \ X) := fun p hp => by
    refine ⟨show 0 ≤ (e p).im by rw [him]; exact hp.1.1, hball (mem_ball_iff_norm.2 ?_)⟩
    rw [he, add_sub_cancel_left]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [halfCoord_re, halfCoord_im]
    have h1 := abs_le.2 hp.2
    have h2 := abs_le.2 ⟨(neg_nonpos.2 ha0.le).trans hp.1.1, hp.1.2⟩
    linarith
  have hopen : ∀ p ∈ openRect a a, 0 < (e p).im := fun p hp => by rw [him]; exact hp.1.1
  have hcomp {F : Type _} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℂ → F}
      (hg : ContDiffOn ℝ ∞ g (upperHalf \ X)) : ContDiffOn ℝ ∞ (g ∘ e) (closedRect a a) :=
    hg.comp hes.contDiffOn hmaps
  obtain ⟨r, hr, hsm⟩ := exists_contDiffOn_closedRect_of_field (P := P)
    (T := -Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ))
    (B := fun p => -Complex.I • B (e p)) (f := fun p => -Complex.I • f (e p)) (u := v ∘ e) ha0 ha0
    (hcomp hΦ) (by simp only [Function.comp_apply, he, ← Prod.zero_eq_mk, map_zero, add_zero, hΦs])
    ((hcomp hB).const_smul _) ((hcomp hf).const_smul _)
    (fun y => by simp [smul_smul])
    (fun y h₁ h₂ => hP y h₁ (by simpa using h₂))
    (hv.comp hes.continuous.continuousOn hmaps)
    (fun p hp => ((hin _ (hopen p hp)).1.comp p hes.contDiffAt).contDiffWithinAt)
    (fun p hp => by
      obtain ⟨h₁, h₂⟩ := hin _ (hopen p hp)
      have h₃ := ((h₁.differentiableAt (by simp)).hasFDerivAt.comp p
        (halfCoord.hasFDerivAt.const_add (s : ℂ))).fderiv
      have h₄ : fderiv ℝ (v ∘ e) p = (fderiv ℝ v (e p)).comp (halfCoord : (ℝ × ℝ) →L[ℝ] ℂ) := h₃
      simp only [dirDeriv, h₄, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        halfCoord_fst, halfCoord_snd, smul_apply, ContinuousLinearMap.id_apply, Function.comp_apply]
      funext i
      have h₅ := congrFun h₂ i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h₅ ⊢
      linear_combination -Complex.I * h₅ + fderiv ℝ v (e p) Complex.I i * Complex.I_sq)
    (fun t ht => by
      have h₁ : e (0, t) = ((s + t : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [he, halfCoord_re, halfCoord_im]
      simp only [Function.comp_apply, h₁]
      refine hedge' ?_
      rw [Real.dist_eq, add_sub_cancel_left]
      exact (abs_le.2 ht).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη)))
  set e' : ℂ → ℝ × ℝ := fun z => halfCoord.symm (z - s) with he'
  have hes' : ContDiff ℝ ∞ e' := halfCoord.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have h0 : e' s = (0, 0) := by simp [he', Prod.zero_eq_mk]
  have hee : ∀ z, e (e' z) = z := fun z => by simp [he, he']
  have hnhds : e' ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) r) ∈ 𝓝 (s : ℂ) :=
    hes'.continuous.continuousAt.preimage_mem_nhds (by
      rw [h0]
      exact prod_mem_nhds (Ioo_mem_nhds (neg_neg_of_pos hr) hr)
        (Ioo_mem_nhds (neg_neg_of_pos hr) hr))
  have hfin : ContDiffWithinAt ℝ ∞ ((v ∘ e) ∘ e')
      (e' ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) r) ∩ upperHalf) s :=
    (hsm (e' s) (by rw [h0]; exact ⟨⟨le_rfl, hr.le⟩, by simp [hr.le]⟩)).comp
      (s : ℂ) hes'.contDiffAt.contDiffWithinAt fun y hy =>
        ⟨⟨by rw [← him, hee]; exact hy.2, hy.1.1.2.le⟩, hy.1.2.1.le, hy.1.2.2.le⟩
  exact (hfin.mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds hnhds)
    self_mem_nhdsWithin)).congr (fun y _ => by simp [hee]) (by simp [hee])

end ScaledHalfPlane
