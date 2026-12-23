/-
Smooth arcs on the rim of a surface.
-/
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.Jordan.SmoothDisc
import Canon.Lemmas.Manifold.CollarNeighbourhood
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ForkDisc

/-!
# Smooth arcs on the rim

An injective local diffeomorphism of a surface to the plane takes an arc of the rim into a smooth
Jordan curve on which the rim is zero.  The arc is then the middle half of a rim arc, which can be
kept away from a closed set that does not meet the arc.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_angles`: an arc on a circle is an interval of angles.
* `FurtherTheorems.GraphLikeBasis.exists_isRimArc`: the rim arc.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- An arc on an embedded circle runs through an interval of angles which is shorter than a full
turn. -/
theorem exists_angles {X : Type*} [TopologicalSpace X] [T2Space X] {γ : Circle → X}
    (hγ : Continuous γ) (hinj : Injective γ) {A : Set X} {p q : X} (hA : Jordan.IsArc A p q)
    (hAγ : A ⊆ range γ) :
    ∃ m l : ℝ, l ≠ 0 ∧ |l| < Real.pi ∧ (fun t => γ (Circle.exp (m + l * t))) '' Icc (-1) 1 = A ∧
      γ (Circle.exp (m - l)) = p ∧ γ (Circle.exp (m + l)) = q := by
  obtain ⟨α, hα, hαi, rfl, rfl, rfl⟩ := hA
  have hr : ∀ t : I, ∃ z, γ z = α t := fun t => hAγ (mem_image_of_mem α t.2)
  choose a ha using hr
  have hac : Continuous a := by
    rw [(hγ.isClosedEmbedding hinj).isEmbedding.continuous_iff]
    exact hα.domRestrict.congr fun t => (ha t).symm
  have hai : Injective a := fun s t h =>
    Subtype.ext (hαi s.2 t.2 (by rw [← ha, ← ha, h]))
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (a 0)
  obtain ⟨Γ, hΓ, hΓ0⟩ := Circle.isCoveringMap_exp.exists_path_lifts ⟨a, hac⟩ θ₀ hθ₀.symm
  have hΓa : ∀ t, Circle.exp (Γ t) = a t := fun t => congrFun hΓ t
  have hΓi : Injective Γ := fun s t h => hai (by rw [← hΓa, ← hΓa, h])
  have hsub : uIcc (Γ 0) (Γ 1) ⊆ range Γ :=
    (isPreconnected_range Γ.continuous).ordConnected.uIcc_subset (mem_range_self 0)
      (mem_range_self 1)
  have hrange : range Γ = uIcc (Γ 0) (Γ 1) := by
    refine subset_antisymm ?_ hsub
    rintro _ ⟨t, rfl⟩
    rcases Γ.continuous.strictMono_of_inj_boundedOrder' hΓi with h | h
    exacts [Icc_subset_uIcc ⟨h.monotone t.2.1, h.monotone t.2.2⟩,
      Icc_subset_uIcc' ⟨h.antitone t.2.2, h.antitone t.2.1⟩]
  -- the angles make less than a full turn
  have hlt : |Γ 1 - Γ 0| < 2 * Real.pi := by
    by_contra! h
    obtain ⟨k, hk, hk0, hke⟩ : ∃ k, Γ 0 + k ∈ uIcc (Γ 0) (Γ 1) ∧ k ≠ 0 ∧
        Circle.exp (Γ 0 + k) = Circle.exp (Γ 0) := by
      have hpi := Real.pi_pos
      rcases le_abs.1 h with h | h
      · exact ⟨2 * Real.pi, Icc_subset_uIcc ⟨by linarith, by linarith⟩, by positivity,
          Circle.periodic_exp _⟩
      · exact ⟨-(2 * Real.pi), Icc_subset_uIcc' ⟨by linarith, by linarith⟩, by linarith,
          Circle.periodic_exp.sub_eq _⟩
    obtain ⟨t, ht⟩ := hsub hk
    have : t = 0 := hai (by rw [← hΓa, ← hΓa, ht, hke])
    rw [this] at ht
    exact hk0 (by linarith)
  have h01 : Γ 0 ≠ Γ 1 := fun h => zero_ne_one (hΓi h)
  refine ⟨(Γ 0 + Γ 1) / 2, (Γ 1 - Γ 0) / 2, div_ne_zero (sub_ne_zero.2 h01.symm) two_ne_zero, ?_,
    ?_, ?_, ?_⟩
  · rw [abs_div, abs_two]
    linarith
  · have himg : (fun t => (Γ 0 + Γ 1) / 2 + (Γ 1 - Γ 0) / 2 * t) '' Icc (-1) 1 = range Γ := by
      rw [hrange, ← uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        ← image_image (fun x => (Γ 0 + Γ 1) / 2 + x) (fun t => (Γ 1 - Γ 0) / 2 * t),
        image_const_mul_uIcc, image_const_add_uIcc]
      congr 1 <;> ring
    rw [← image_image (fun x => γ (Circle.exp x)), himg, ← range_comp, image_eq_range]
    exact congrArg range (funext fun t => by rw [comp_apply, hΓa, ha])
  · rw [show (Γ 0 + Γ 1) / 2 - (Γ 1 - Γ 0) / 2 = Γ 0 by ring, hΓa, ha]
    rfl
  · rw [show (Γ 0 + Γ 1) / 2 + (Γ 1 - Γ 0) / 2 = Γ 1 by ring, hΓa, ha]
    rfl

/-- An increasing smooth function which is the identity on `[-1, 1]` and moves the points `-2` and
`2` close to this interval. -/
theorem exists_squeeze {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ (∀ t ∈ Icc (-1 : ℝ) 1, ψ t = t) ∧
      ψ (-2) = -1 - δ ∧ ψ 2 = 1 + δ := by
  have hadd : ∀ k : ℝ, ∀ t, deriv (fun s => s + k) t = 1 := fun k t => by simp
  obtain ⟨h, hh, hh', h1, h2⟩ := Real.exists_increasing_join (f := id) (g := fun t => t + (δ - 1))
    (p := -3) (q := 3) (p' := 0) (q' := 3) (a₀ := -1) (a := 1) (b := 2) (b₀ := 2)
    contDiff_id.contDiffOn (fun t _ => by simp) (by fun_prop) (fun t _ => by simp [hadd])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by simp only [id]; linarith)
  obtain ⟨ψ, hψ, hψ', h3, h4⟩ := Real.exists_increasing_join (f := fun t => t + (1 - δ)) (g := h)
    (p := -3) (q := 3) (p' := -3) (q' := 3) (a₀ := -2) (a := -2) (b := -1) (b₀ := 2)
    (by fun_prop) (fun t _ => by simp [hadd]) hh.contDiffOn (fun t _ => hh' t)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [h1 _ (by norm_num), id]; linarith)
  refine ⟨ψ, hψ, hψ', fun t ht => ?_, ?_, ?_⟩
  · rw [h4 t ⟨ht.1, ht.2.trans one_le_two⟩, h1 t ht, id]
  · rw [h3 _ (by norm_num)]
    ring
  · rw [h4 _ (by norm_num), h2 _ (by norm_num)]
    ring

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A regular smooth curve in the image of an injective local diffeomorphism comes from one. -/
theorem exists_lift {e : F → ℂ} (he : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ e) (hinj : Injective e)
    {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) (hG' : ∀ t, deriv G t ≠ 0) (hr : ∀ t, G t ∈ range e) :
    ∃ c : ℝ → F, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ c ∧ (∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t ≠ 0) ∧
      ∀ t, e (c t) = G t := by
  choose c hc using hr
  have : Nonempty F := ⟨c 0⟩
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ c := fun t => by
    have h1 := Manifold.contMDiffAt_of_leftInverse_of_isLocalDiffeomorph he
      (leftInverse_invFun hinj) (c t)
    rw [hc] at h1
    exact (h1.comp t hG.contMDiff.contMDiffAt).congr_of_eventuallyEq
      (.of_forall fun s => by rw [comp_apply, ← hc, leftInverse_invFun hinj])
  refine ⟨c, hsm, fun t h0 => hG' t ?_, hc⟩
  have h1 := mfderiv_comp t ((he.contMDiff (c t)).mdifferentiableAt (by simp))
    ((hsm t).mdifferentiableAt (by simp))
  rw [h0, show e ∘ c = G from funext hc, mfderiv_eq_fderiv] at h1
  rw [← fderiv_apply_one_eq_deriv, h1]
  exact map_zero (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e (c t))

/-- **An arc of the rim is the middle half of a rim arc** if the surface embeds in the plane such
that the arc lies on a smooth Jordan curve along which the rim runs.  The rim arc does not meet a
given closed set which is disjoint from the arc. -/
theorem exists_isRimArc {ρ : F → ℝ} {e : F → ℂ} (he : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ e)
    (hinj : Injective e) {J : Set ℂ} (hJ : Jordan.IsJordanCurve J)
    (hsm : ∀ z ∈ J, PlaneCurve.IsCurveAt J z) (hJe : J ⊆ range e) (hJρ : ∀ x, e x ∈ J → ρ x = 0)
    {C N : Set F} {p q : F} (hC : Jordan.IsArc C p q) (hCJ : e '' C ⊆ J) (hN : IsClosed N)
    (hCN : Disjoint C N) :
    ∃ c : ℝ → F, IsRimArc ρ c ∧ c '' Icc (-1) 1 = C ∧ c (-1) = p ∧ c 1 = q ∧
      Disjoint (c '' Icc (-2) 2) N := by
  obtain ⟨γ, hγ, hγi, rfl⟩ := hJ
  obtain ⟨β, O, hβ, -, hO, hβi, hβd, hβJ, -, -⟩ := PlaneCurve.exists_smoothDisc hγ hγi hsm
  have hmem : ∀ z : Circle, (z : ℂ) ∈ O := fun z =>
    hO (mem_closedBall_zero_iff.2 (Circle.norm_coe z).le)
  set κ : Circle → ℂ := fun z => β z
  have hκ : Continuous κ := hβ.continuous.comp continuous_subtype_val
  have hκi : Injective κ := fun z w h => Subtype.ext (hβi (hmem z) (hmem w) h)
  have hκJ : range κ = range γ := by
    rw [← hβJ, image_eq_range]
    rfl
  -- the arc is an interval of angles
  have hA : Jordan.IsArc (e '' C) (e p) (e q) := by
    obtain ⟨α, hα, hαi, rfl, rfl, rfl⟩ := hC
    exact ⟨e ∘ α, he.contMDiff.continuous.comp_continuousOn hα, hinj.comp_injOn hαi,
      image_comp .., rfl, rfl⟩
  obtain ⟨m, l, hl, hlπ, himg, hp, hq⟩ := exists_angles hκ hκi hA (hκJ ▸ hCJ)
  set G : ℝ → ℂ := fun t => κ (Circle.exp (m + l * t))
  have hE : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (Circle.exp (m + l * t) : ℂ))
      (Circle.exp (m + l * t) * (l * Complex.I)) t := fun t => by
    simp only [Circle.coe_exp]
    exact ((((hasDerivAt_id t).const_mul l).const_add m).ofReal_comp.mul_const
      Complex.I).cexp.congr_deriv (by simp)
  have hG : ContDiff ℝ ∞ G := by
    refine hβ.comp (g := β) ?_
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add
      (contDiff_const.mul contDiff_id))).mul contDiff_const).cexp
  have hG' : ∀ t, deriv G t ≠ 0 := fun t h0 => by
    have h1 := (hβ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hE t)
    have h2 := (injective_iff_map_eq_zero _).1 (hβd _ (hmem _)) _ (h1.deriv.symm.trans h0)
    simp [hl] at h2
  obtain ⟨c₀, hc₀, -, hec₀⟩ := exists_lift he hinj hG hG' fun t => hJe (hκJ ▸ mem_range_self _)
  have hC₀ : c₀ '' Icc (-1) 1 = C :=
    hinj.image_injective (by rw [← himg, image_image]; simp [hec₀, G])
  obtain ⟨δ, hδ, hδN, hδl⟩ : ∃ δ, 0 < δ ∧ (∀ t ∈ Icc (-1 - δ) (1 + δ), c₀ t ∉ N) ∧
      |l| * (1 + δ) < Real.pi := by
    obtain ⟨r, hr, hrN⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_cthickening_subset_open
      (hN.isOpen_compl.preimage hc₀.continuous)
      fun t ht => disjoint_left.1 hCN (hC₀ ▸ mem_image_of_mem c₀ ht)
    have hl0 := abs_pos.2 hl
    refine ⟨min r ((Real.pi / |l| - 1) / 2), ?_, ?_, ?_⟩
    · exact lt_min hr (half_pos (sub_pos.2 ((one_lt_div hl0).2 hlπ)))
    · intro t ht
      have hmin := min_le_left r ((Real.pi / |l| - 1) / 2)
      refine hrN ?_
      rw [show Icc (-1 : ℝ) 1 = Metric.closedBall 0 1 by rw [Real.closedBall_eq_Icc]; norm_num,
        cthickening_closedBall hr.le zero_le_one, Real.closedBall_eq_Icc]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · have hmin := min_le_right r ((Real.pi / |l| - 1) / 2)
      calc |l| * (1 + min r ((Real.pi / |l| - 1) / 2)) ≤ |l| * (1 + (Real.pi / |l| - 1) / 2) := by
            gcongr
        _ = (|l| + Real.pi) / 2 := by field_simp; ring
        _ < Real.pi := by linarith
  obtain ⟨ψ, hψ, hψ', hψ1, hψm, hψp⟩ := exists_squeeze hδ
  have hmono := strictMono_of_deriv_pos hψ'
  have hψI : MapsTo ψ (Icc (-2) 2) (Icc (-1 - δ) (1 + δ)) := fun t ht =>
    ⟨hψm ▸ hmono.monotone ht.1, hψp ▸ hmono.monotone ht.2⟩
  have hangle : ∀ t ∈ Icc (-2 : ℝ) 2, m + l * ψ t ∈ Ioo (m - Real.pi) (m + Real.pi) := by
    intro t ht
    have h1 : |l * ψ t| < Real.pi := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [(hψI ht).1], (hψI ht).2⟩)
        (abs_nonneg l)).trans_lt hδl
    exact ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩
  obtain ⟨c, hc, hc', hec⟩ := exists_lift he hinj (hG.comp hψ) (fun t => by
    rw [((hG.differentiable (by simp) _).hasDerivAt.scomp t
      (hψ.differentiable (by simp) t).hasDerivAt).deriv]
    exact smul_ne_zero (hψ' t).ne' (hG' _)) fun t => hJe (hκJ ▸ mem_range_self _)
  obtain rfl : c = c₀ ∘ ψ := funext fun t => hinj (by rw [hec, comp_apply, comp_apply, hec₀])
  refine ⟨c₀ ∘ ψ, ⟨hc, hc', fun t => hJρ _ ?_, fun s hs t ht h => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hec]
    exact hκJ ▸ mem_range_self _
  · have h1 : G (ψ s) = G (ψ t) := by
      rw [← hec₀, ← hec₀]
      exact congrArg e h
    have h2 := Circle.exp_injOn_of_forall_sub_mem_Ioo (s := Ioo (m - Real.pi) (m + Real.pi))
      (fun x hx y hy => ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩) (hangle s hs)
      (hangle t ht) (hκi h1)
    exact hmono.injective (mul_left_cancel₀ hl (add_left_cancel h2))
  · rw [image_comp, image_congr hψ1, image_id', hC₀]
  · rw [comp_apply, hψ1 _ (by norm_num)]
    exact hinj (by rw [hec₀, ← hp]; simp [G, sub_eq_add_neg])
  · rw [comp_apply, hψ1 _ (by norm_num)]
    exact hinj (by rw [hec₀, ← hq]; simp [G])
  · rw [disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    exact hδN _ (hψI ht)

end FurtherTheorems.GraphLikeBasis
