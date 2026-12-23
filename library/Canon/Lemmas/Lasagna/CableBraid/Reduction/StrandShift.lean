/-
Braid cobordisms of nearby paths are isotopic.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidDiagram
import Canon.Lemmas.Lasagna.CableBraid.Reduction.ShellShift
import Canon.Lemmas.Lasagna.SupportedIsotopy
import Canon.Lemmas.Lasagna.SurfaceField
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Nearby braids

Moving the strands of a braid by a small multiple of given displacements, which are zero at both
ends, moves its cobordism by an isotopy rel boundary: the disc coordinate is shifted near each
strand by a translation, so the framing is carried exactly.

## Main results

* `Lasagna.IsBraidPath.exists_forall_isIsotopicRel_add`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter Function

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {σ : CablePerm k} {γ Δ : Strand k → ℝ → ℂ}

/-- The times near `[1/2, 1]` at which no strands of a component meet, and a separation there. -/
theorem IsBraidPath.exists_separation (h : IsBraidPath σ γ) :
    ∃ e δ : ℝ, 0 < e ∧ e < 1 / 4 ∧ 0 < δ ∧ ∀ r ∈ Icc (1 / 2 - e) (1 + e), ∀ a b : Strand k,
      a.1 = b.1 → a ≠ b → δ ≤ ‖γ a r - γ b r‖ := by
  let U : Set ℝ := {r | ∀ a b : Strand k, a.1 = b.1 → a ≠ b → γ a r ≠ γ b r}
  have hU : IsOpen U := by
    simp only [U, ne_eq, ofPred_forall]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
        isOpen_ne_fun (h.1 a).continuous (h.1 b).continuous
  obtain ⟨e, he, hsub⟩ := isCompact_Icc.exists_cthickening_subset_open hU
    fun r (hr : r ∈ Icc (1 / 2 : ℝ) 1) a b hi hne e => hne (h.eq_of_meet hr hi e)
  refine ⟨min e (1 / 8), ?_⟩
  have he' : 0 < min e (1 / 8) := lt_min he (by norm_num)
  have hJ : Icc (1 / 2 - min e (1 / 8)) (1 + min e (1 / 8)) ⊆ U := by
    intro r hr
    refine hsub (mem_cthickening_of_dist_le r (max (1 / 2) (min r 1)) e _
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩ ?_)
    have := min_le_left e (1 / 8)
    rw [Real.dist_eq, abs_le]
    rcases le_total r 1 with hr1 | hr1
    · rw [min_eq_left hr1]
      rcases le_total (1 / 2) r with h2 | h2
      · rw [max_eq_right h2]; exact ⟨by linarith, by linarith⟩
      · rw [max_eq_left h2]; exact ⟨by linarith [hr.1], by linarith⟩
    · rw [min_eq_right hr1, max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      exact ⟨by linarith, by linarith [hr.2]⟩
  have hex : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ∀ a b : Strand k,
      ∀ r ∈ Icc (1 / 2 - min e (1 / 8)) (1 + min e (1 / 8)), a.1 = b.1 → a ≠ b →
        δ ≤ ‖γ a r - γ b r‖ := by
    refine (eventually_mem_nhdsWithin).and (eventually_all.2 fun a => eventually_all.2 fun b => ?_)
    by_cases hab : a.1 = b.1 ∧ a ≠ b
    · obtain ⟨c, hc, hle⟩ :=
        (isCompact_Icc (a := 1 / 2 - min e (1 / 8)) (b := 1 + min e (1 / 8))).exists_forall_le'
          ((h.1 a).continuous.sub (h.1 b).continuous).norm.continuousOn
          (a := 0) fun r hr => norm_pos_iff.2 (sub_ne_zero.2 (hJ hr a b hab.1 hab.2))
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hc)] with δ hδ r hr _ _
      exact le_trans (le_of_lt hδ) (hle r hr)
    · exact Eventually.of_forall fun δ r _ h1 h2 => absurd ⟨h1, h2⟩ hab
  obtain ⟨δ, hδ, hsep⟩ := hex.exists
  exact ⟨δ, he', (min_le_right _ _).trans_lt (by norm_num), hδ, fun r hr a b => hsep a b r hr⟩

/-- **Nearby braids are isotopic rel boundary.** -/
theorem IsBraidPath.exists_forall_isIsotopicRel_add (h : IsBraidPath σ γ)
    (hΔ : ∀ a, ContDiff ℝ ∞ (Δ a)) (hΔ0 : ∀ a, Δ a (1 / 2) = 0 ∧ Δ a 1 = 0) (T : Knot.Tube L) :
    ∃ ε > (0 : ℝ), ∀ s : ℝ, |s| < ε →
      ∀ E E' : Diagram (fun _ : Unit => cable T k) (cable T k), IsBraidDiagram T γ E →
        IsBraidDiagram T (fun a r => γ a r + s • Δ a r) E' → E.IsIsotopicRel E' := by
  classical
  obtain ⟨e, δ, he, he4, hδ, hsep⟩ := h.exists_separation
  let η : ContDiffBump (3 / 4 : ℝ) := ⟨1 / 4 + e / 2, 1 / 4 + e, by linarith, by linarith⟩
  let χ : ContDiffBump (0 : ℂ) := ⟨δ / 3, δ / 2, by linarith, by linarith⟩
  let D : Fin m → ℝ × ℂ → ℂ := fun i q =>
    ∑ a : Strand k, if a.1 = i then (η q.1 * χ (q.2 - γ a q.1)) • Δ a q.1 else 0
  let K : Set (ℝ × ℂ) := ⋃ a : Strand k, (fun q : ℝ × ℂ => (q.1, γ a q.1 + q.2)) ''
    (Icc (1 / 2 - e) (1 + e) ×ˢ closedBall 0 (δ / 2))
  have hK : IsCompact K := isCompact_iUnion fun a =>
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image
      (continuous_fst.prodMk (((h.1 a).continuous.comp continuous_fst).add continuous_snd))
  have hpos : ∀ q ∈ K, 0 < q.1 := fun q hq => by
    obtain ⟨a, ⟨r, z⟩, ⟨hr, -⟩, rfl⟩ := mem_iUnion.1 hq
    show 0 < r
    linarith [hr.1]
  have hD : ∀ i, ∀ q ∉ K, D i q = 0 := fun i q hq => by
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with ha
    · rcases eq_or_ne (η q.1 * χ (q.2 - γ a q.1)) 0 with h0 | h0
      · rw [h0, zero_smul]
      · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
        suffices hm : (q.1, q.2 - γ a q.1) ∈ Icc (1 / 2 - e) (1 + e) ×ˢ closedBall (0 : ℂ) (δ / 2) by
          exact (hq (mem_iUnion.2 ⟨a, (q.1, q.2 - γ a q.1), hm, by simp⟩)).elim
        refine ⟨?_, ?_⟩
        · have := η.support_eq.subset h1
          rw [Metric.mem_ball, Real.dist_eq] at this
          simp only [η] at this
          rw [abs_lt] at this
          constructor <;> linarith
        · exact ball_subset_closedBall (χ.support_eq.subset h2)
    · rfl
  have hs : ∀ i, ContDiff ℝ ∞ (D i) := fun i => ContDiff.sum fun a _ => by
    by_cases ha : a.1 = i
    · simp only [ha, if_true]
      exact ((η.contDiff.comp contDiff_fst).mul (χ.contDiff.comp
        (contDiff_snd.sub ((h.1 a).comp contDiff_fst)))).smul ((hΔ a).comp contDiff_fst)
    · simp only [ha, if_false]
      exact contDiff_const
  obtain ⟨ε, hε, hfam⟩ := exists_isSupportedFamily_shellShift (T := T) hK hpos hs hD
  refine ⟨ε, hε, fun s hsε E E' hE hE' => ?_⟩
  set γ' : Strand k → ℝ → ℂ := fun a r => γ a r + s • Δ a r with hγ'
  -- near each strand the displacement is that of the strand
  let J : Set ℝ := Ioo (1 / 2 - e / 2) (1 + e / 2)
  have hJ : ∀ r ∈ Icc (1 / 2 : ℝ) 1, r ∈ J := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hloc : ∀ (a : Strand k), ∀ r ∈ J, ∀ w : ℂ, ‖w - γ a r‖ < δ / 3 →
      D a.1 (r, w) = Δ a r := fun a r hr w hw => by
    have hη : η r = 1 := η.one_of_mem_closedBall (by
      show dist r (3 / 4) ≤ 1 / 4 + e / 2
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hr.1, hr.2])
    simp only [D]
    rw [Finset.sum_eq_single a, if_pos rfl, hη, one_mul,
      χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw.le), one_smul]
    · intro b _ hb
      split_ifs with hbi
      · rw [χ.zero_of_le_dist, mul_zero, zero_smul]
        show δ / 2 ≤ dist _ _
        rw [dist_zero_right]
        have h1 := hsep r ⟨by linarith [hr.1], by linarith [hr.2]⟩ b a hbi hb
        have h2 : ‖γ b r - γ a r‖ ≤ ‖w - γ b r‖ + ‖w - γ a r‖ := by
          have := norm_sub_le (w - γ a r) (w - γ b r)
          rw [show w - γ a r - (w - γ b r) = γ b r - γ a r by ring] at this
          linarith
        linarith
      · rfl
    · simp
  have hΘ := hfam s hsε
  set Θ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun t => shellShift T D (s * Real.smoothTransition t) with hΘdef
  have hpt : ∀ (a : Strand k), ∀ r ∈ J, ∀ θ : ℝ,
      Θ 1 (strandSheet T γ a (r, θ)) = strandSheet T γ' a (r, θ) := fun a r hr θ => by
    have hr0 : 0 < r := by linarith [hr.1]
    have := shellShift_apply (T := T) (D := D) s a.1
      (p := (r, a.direction * θ, γ a r)) hr0
    simp only [hloc a r hr (γ a r) (by simpa using by positivity)] at this
    simpa [hΘdef, strandSheet, tubeShellPoint, hγ'] using this
  have hder : ∀ (a : Strand k), ∀ r ∈ J, ∀ θ : ℝ, ∀ v : ℝ × ℝ,
      fderiv ℝ (Θ 1) (strandSheet T γ a (r, θ)) (fderiv ℝ (strandSheet T γ a) (r, θ) v) =
        fderiv ℝ (strandSheet T γ' a) (r, θ) v := fun a r hr θ v => by
    have hev : (Θ 1 ∘ strandSheet T γ a) =ᶠ[𝓝 (r, θ)] strandSheet T γ' a := by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (r, θ) ∈ J ×ˢ (univ : Set ℝ) from ⟨hr, trivial⟩)] with q hq
      exact hpt a q.1 hq.1 q.2
    rw [← hev.fderiv_eq, fderiv_comp _ ((hΘ.contDiff 1).differentiable (by simp) _)
      ((contDiff_strandSheet T a (h.1 a)).differentiable (by simp) _)]
    rfl
  have hfield : ∀ (a : Strand k), ∀ r ∈ J, ∀ θ : ℝ,
      fderiv ℝ (Θ 1) (strandSheet T γ a (r, θ)) (strandSheetField T γ (fun _ _ => Complex.I) a (r, θ)) =
        strandSheetField T γ' (fun _ _ => Complex.I) a (r, θ) := fun a r hr θ => by
    have hr0 : 0 < r := by linarith [hr.1]
    have hline : ∀ c : ℂ, HasDerivAt (fun u : ℝ => tubeShellPoint T a.1
        (r, a.direction * θ, c + u • Complex.I))
        (r • fderiv ℝ (tubeFun T a.1) (a.direction * θ, c) ((0 : ℝ), Complex.I)) 0 := fun c => by
      have hlin : HasDerivAt (fun u : ℝ => (a.direction * θ, c + u • Complex.I))
          ((0 : ℝ), Complex.I) 0 :=
        (hasDerivAt_const 0 _).prodMk
          ((show HasDerivAt (fun u : ℝ => u • Complex.I) Complex.I 0 by
            simpa using (hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add c)
      have h2 := (((contDiff_tubeFun T a.1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hlin).const_smul r
      rw [zero_smul, add_zero] at h2
      exact h2
    have h1 := ((hΘ.contDiff 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hline (γ a r))
    have hev : (Θ 1 ∘ fun u : ℝ => tubeShellPoint T a.1 (r, a.direction * θ, γ a r + u • Complex.I))
        =ᶠ[𝓝 0] fun u => tubeShellPoint T a.1 (r, a.direction * θ, γ' a r + u • Complex.I) := by
      have hsmall : ∀ᶠ u in 𝓝 (0 : ℝ), |u| < δ / 3 :=
        continuous_abs.continuousAt.eventually (Iio_mem_nhds (by simpa using by positivity))
      filter_upwards [hsmall] with u hu
      simp only [comp_apply, hΘdef, Real.smoothTransition.one, mul_one]
      rw [shellShift_apply (T := T) _ _ (by exact hr0)]
      simp only [hloc a r hr (γ a r + u • Complex.I) (by simpa [norm_smul] using hu), hγ']
      congr 3
      abel
    have h2 := (hline (γ' a r)).unique (h1.congr_of_eventuallyEq hev.symm)
    simp only [zero_smul, add_zero] at h2
    exact h2.symm
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  let F : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4) := fun t =>
    { toFun := Θ t
      invFun := Θ' t
      left_inv := fun x => (hinv t x).1
      right_inv := fun x => (hinv t x).2
      contMDiff_toFun := (hΘ.contDiff t).contMDiff
      contMDiff_invFun := (hΘ'.contDiff t).contMDiff }
  obtain ⟨N, hN, hNproj, hNn, hNt⟩ := E'.surface.exists_continuousOn_field
  have hfix : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)), ‖x‖ = 1 / 2 ∨ ‖x‖ = 1 → Θ t x = x := by
    intro t x hx
    by_cases hh : ∃ a : Fin m × (ℝ × ℝ × ℂ), 0 < a.2.1 ∧ x = tubeShellPoint T a.1 a.2
    · obtain ⟨⟨i, p⟩, hp, rfl⟩ := hh
      rw [norm_tubeShellPoint T i hp.le] at hx
      have h0 : D i (p.1, p.2.2) = 0 := Finset.sum_eq_zero fun a _ => by
        have h2 : Δ a p.1 = 0 := by
          rcases hx with e1 | e1 <;> [rw [show p.1 = 1 / 2 from e1]; rw [show p.1 = 1 from e1]]
          exacts [(hΔ0 a).1, (hΔ0 a).2]
        simp [h2]
      simp only [hΘdef, shellShift_apply _ _ hp, h0, smul_zero, add_zero]
    · rw [hΘdef]
      exact dif_neg hh
  have hbE : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖(E.ball ()).sphereMap p‖ = 1 / 2 := fun p => by
    rw [show (E.ball ()).sphereMap p = (1 / 2 : ℝ) • (p : EuclideanSpace ℝ (Fin 4)) from
      hE.1 p (sphere_subset_closedBall p.2), norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (by norm_num)]
  have hmap : ∀ (a : Strand k), ∀ r ∈ J, ∀ (θ : ℝ) (w w' : EuclideanSpace ℝ (Fin 4)),
      fderiv ℝ (Θ 1) (strandSheet T γ a (r, θ)) w = w' →
      tangentMap (𝓡 4) (𝓡 4) (Θ 1)
          (⟨strandSheet T γ a (r, θ), w⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) =
        ⟨strandSheet T γ' a (r, θ), w'⟩ := fun a r hr θ w w' hw => by
    rw [tangentMap_euclidean_apply]
    exact Bundle.TotalSpace.ext (hpt a r hr θ) (heq_of_eq hw)
  refine ⟨fun _ p hp => by rw [hE.1 p hp, hE'.1 p hp], F, fun _ x => (N x).snd, hΘ.1,
    hΘ.2.1, fun t p => ⟨hfix t p (Or.inr (norm_eq_of_mem_sphere p)), fun _ =>
      hfix t _ (Or.inl (hbE p))⟩, ?_, ?_, ?_, fun t _ q hq => hNt q hq, fun _ _ _ _ => rfl,
    ?_, ?_⟩
  · show Θ 1 '' E.surface.carrier = E'.surface.carrier
    rw [hE.2.1, hE'.2.1]
    ext x
    simp only [mem_image, mem_strandCylinders_iff]
    constructor
    · rintro ⟨_, ⟨a, r, θ, hr, rfl⟩, rfl⟩
      exact ⟨a, r, θ, hr, hpt a r (hJ r hr) θ⟩
    · rintro ⟨a, r, θ, hr, rfl⟩
      exact ⟨_, ⟨a, r, θ, hr, rfl⟩, hpt a r (hJ r hr) θ⟩
  · show Prod.map (tangentMap (𝓡 4) (𝓡 4) (Θ 1)) (tangentMap (𝓡 4) (𝓡 4) (Θ 1)) '' _ = _
    rw [hE.2.2.1, hE'.2.2.1]
    ext x
    constructor
    · rintro ⟨_, ⟨a, r, θ, u, v, hr, huv, rfl⟩, rfl⟩
      exact ⟨a, r, θ, u, v, hr, huv, Prod.ext (hmap a r (hJ r hr) θ _ _ (hder a r (hJ r hr) θ u))
        (hmap a r (hJ r hr) θ _ _ (hder a r (hJ r hr) θ v))⟩
    · rintro ⟨a, r, θ, u, v, hr, huv, rfl⟩
      exact ⟨_, ⟨a, r, θ, u, v, hr, huv, rfl⟩,
        Prod.ext (hmap a r (hJ r hr) θ _ _ (hder a r (hJ r hr) θ u))
          (hmap a r (hJ r hr) θ _ _ (hder a r (hJ r hr) θ v))⟩
  · refine ContinuousOn.comp (g := fun x => (N x).snd) (t := E'.surface.carrier) ?_
      continuousOn_snd fun q hq => hq.2
    exact ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      (𝓡 4)).continuous).comp_continuousOn hN)
  · show tangentMap (𝓡 4) (𝓡 4) (Θ 1) '' E.surface.normal = _
    have e : tangentMap (𝓡 4) (𝓡 4) (Θ 1) '' E.surface.normal = E'.surface.normal := by
      rw [hE.2.2.2, hE'.2.2.2]
      ext x
      simp only [mem_image, mem_strandCylinderField_iff]
      constructor
      · rintro ⟨_, ⟨a, r, θ, hr, rfl⟩, rfl⟩
        exact ⟨a, r, θ, hr, hmap a r (hJ r hr) θ _ _ (hfield a r (hJ r hr) θ)⟩
      · rintro ⟨a, r, θ, hr, rfl⟩
        exact ⟨_, ⟨a, r, θ, hr, rfl⟩, hmap a r (hJ r hr) θ _ _ (hfield a r (hJ r hr) θ)⟩
    rw [e, hNn]
    exact image_congr fun x hx => Bundle.TotalSpace.ext (hNproj x hx) (heq_of_eq rfl)
  · rw [hNn]
    exact image_congr fun x hx => Bundle.TotalSpace.ext (hNproj x hx) (heq_of_eq rfl)

end Lasagna

end
