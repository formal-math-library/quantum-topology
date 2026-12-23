/-
The generators of a wound diagram with the least point measures of the fibre function.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FrameReflection
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FibreMeans

/-!
# The generators with the least point measures

With one bump every point of a generator has a point measure of at least one for the fibre function.
At a point of a core about a tunnel in the upper half of the circle it is larger, since the fibre
function is two on one side at least.  So only the two generators over the least one have the point
measures one.

## Main results

* `FurtherProofs.ContactClass.lt_pointMeasureAt`: strict lower bounds for point measures.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.eq_fallTuple_or_eq_returnTuple`: the generators
  with the least point measures.
-/

open scoped Manifold ContDiff Real ComplexConjugate
open Set Filter Function Topology Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Isotopy Manifold3.TunnelFilling

noncomputable section

namespace FurtherProofs.ContactClass

/-- A lower bound near a crossing that is not attained at some points is a strict one for the
mean. -/
theorem lt_pointMeasureAt {S : Type} [TopologicalSpace S] {n : ℕ} {a b : Fin n → Set S} {f : S → ℤ}
    {p : S} (hf : ∀ x ∈ offCurves a b, ∀ y ∈ connectedComponentIn (offCurves a b) x, f y = f x)
    (hp : IsCrossing a b p) {c : ℤ} (h : ∀ᶠ y in 𝓝 p, y ∈ offCurves a b → c ≤ f y)
    (h' : ∃ᶠ y in 𝓝 p, y ∈ offCurves a b ∧ c < f y) : c < pointMeasureAt a b f p := by
  have hc := Classical.choose_spec hp
  have hj : ∀ j, (c : ℚ) ≤ f (quadrantPoint (crossingChart hp) j) := fun j => by
    obtain ⟨y, ⟨hy, hyo⟩, he⟩ := exists_apply_eq_quadrantPoint hf hc h j
    exact_mod_cast he ▸ hy hyo
  obtain ⟨_, ⟨hy, hlt⟩, z, hz, rfl⟩ :=
    (h'.and_eventually (HS.image_ball_mem_nhds hc one_pos le_rfl)).exists
  obtain ⟨him, hre⟩ := hc.2.2 z hz
  obtain ⟨j, hzj⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 hz)
    (fun e => hy (Or.inr (hre.2 e))) fun e => hy (Or.inl (him.2 e))
  have hlt' : (c : ℚ) < f (quadrantPoint (crossingChart hp) j) := by
    exact_mod_cast CornerChart.apply_eq_quadrantPoint hf hc hzj ▸ hlt
  have hsum := Finset.sum_lt_sum (fun j (_ : j ∈ Finset.univ) => hj j) ⟨j, Finset.mem_univ j, hlt'⟩
  rw [pointMeasureAt, dif_pos hp, lt_div_iff₀ (by norm_num)]
  simpa [mul_comm] using hsum

/-- Near an angle at which the cosine is not positive it is negative somewhere. -/
theorem frequently_cos_neg {s : ℝ} (h : Real.cos s ≤ 0) : ∃ᶠ t in 𝓝 s, Real.cos t < 0 := by
  intro hn
  have h0 : ∀ᶠ t in 𝓝 s, Real.cos s ≤ Real.cos t := hn.mono fun t ht => h.trans (not_lt.1 ht)
  have h1 : Real.sin s = 0 := by simpa using IsLocalMin.deriv_eq_zero h0
  have h2 : Real.cos s = 0 := h.antisymm (not_lt.1 hn.self_of_nhds)
  simpa [h1, h2] using Real.sin_sq_add_cos_sq s

namespace BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {A : C(B.Surface, Circle)} {b : B.Surface → ℝ} {f : B.Surface → ℤ}

/-- **The angle on the cores about the tunnels** is in the right half of the circle.  Near a point
with an angle in the upper half there are points with angles above `1`. -/
theorem IsFrame.core_angle (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ)
    (hF : B.IsFrame F) (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    {j : Fin (B.number + 1)} (hj : j ≠ F.μ) (u : Circle) : 0 < (A (F.core j u) : ℂ).re ∧
      (0 ≤ (A (F.core j u) : ℂ).im → ∃ᶠ v in 𝓝 u, 0 < (A (F.core j v) : ℂ).im) := by
  have := X.t2Space
  obtain ⟨⟨δ, σ, hT⟩, -⟩ := hF
  rw [hT.index_eq] at hj
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hj
  obtain ⟨A₀, hA₀, -, -, hA₀φ⟩ := exists_backAngle B.isPageTunnels hρ
  have hr : 0 < √(sideSq 0) := Real.sqrt_pos.2 (sideSq_pos (by simp))
  -- the core as a circle about the tunnel
  have hβ : Continuous fun v => B.tunnel i (sidePoint 0 v) :=
    (B.isPageTunnels.isTunnelCharts.1 i).1.contMDiff.continuous.comp
      (continuous_sidePoint.comp (f := fun v : Circle => ((0 : ℝ), v)) (by fun_prop))
  have hι : Continuous B.inclusion :=
    (contMDiff_level B.isCollar.isLocalDiffeomorph).continuous.comp B.toLevel.continuous
  have hγ : IsEmbedding (B.inclusion ∘ F.core i.castSucc) := ((hι.comp
    (F.isSmoothEmbedding_core _).contMDiff.continuous).isClosedEmbedding
      (B.injective_inclusion.comp (F.isSmoothEmbedding_core _).isEmbedding.injective)).isEmbedding
  have hcore : range (B.inclusion ∘ F.core i.castSucc) =
      range fun v => B.tunnel i (sidePoint 0 v) := by
    rw [range_comp]
    exact (hT.level_core i.castSucc).trans (by rw [upperCircle, Fin.snoc_castSucc])
  choose g hg using fun v => hcore.symm.subset (mem_range_self v)
  have hgc : Continuous g := hγ.continuous_iff.2 (hβ.congr fun v => (hg v).symm)
  have hA : ∀ v, A (F.core i.castSucc (g v)) =
      Circle.exp (-Real.arctan (√(sideSq 0) * (v : ℂ).re)) := fun v => Circle.ext <| by
    rw [hAρ, ← hA₀ (B.inclusion _) (B.isCollar.mem_complement _), show B.inclusion _ = _ from hg v,
      hA₀φ]
    simp [Surgery.sidePoint]
  have him : ∀ v, (A (F.core i.castSucc (g v)) : ℂ).im =
      -Real.sin (Real.arctan (√(sideSq 0) * (v : ℂ).re)) := fun v => by
    rw [hA, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  obtain ⟨v, hv⟩ := hcore.subset (mem_range_self u)
  obtain ⟨s, rfl⟩ := Circle.exp_surjective v
  obtain rfl : u = g (Circle.exp s) := hγ.injective (hv.symm.trans (hg _).symm)
  refine ⟨?_, fun h => ?_⟩
  · rw [hA, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    exact Real.cos_arctan_pos _
  · rw [him, neg_nonneg, Real.sin_arctan_le_zero, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h
    refine ((hgc.comp Circle.exp.continuous).tendsto s).frequently
      ((frequently_cos_neg (nonpos_of_mul_nonpos_right h hr)).mono fun t ht => ?_)
    rw [comp_apply, him, neg_pos, Real.sin_arctan_lt_zero, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re]
    exact mul_neg_of_pos_of_neg hr ht

/-- **The point measures in the upper half of the circle** are larger than one for one bump. -/
theorem IsFrame.one_lt_pointMeasureAt (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ)
    (hF : B.IsFrame F) (hA : IsFrameAngle F (Fin.last B.number) A)
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    (h : IsFibreFunction F (Fin.last B.number) A (bumpShift 1) b f) {i j : Fin (B.number + 1)}
    (hj : j ≠ F.μ) {u : Circle} (hu : F.core j u ∈ range (F.lower i))
    (him : 0 ≤ (A (F.core j u) : ℂ).im) :
    1 < pointMeasureAt (range ∘ F.lower) (range ∘ F.wound (bumpShift 1)) f
      (F.wound (bumpShift 1) j u) := by
  have hg := F.isWoundProfile_bumpShift 1
  have hla := F.isCurveFamily_lower
  have hwg := F.isCurveFamily_wound hg.isShift
  set W : Set B.Surface := (range (F.lower (Fin.last B.number)) ∪
    range (F.wound (bumpShift 1) F.μ))ᶜ with hW
  have hWo : IsOpen W := ((hla.isClosed_range _).union (hwg.isClosed_range _)).isOpen_compl
  have hf : ContinuousOn f W := by simpa [hW] using (h.isSplit hA 0).continuousOn
  have hreg : ∀ x ∈ offCurves (range ∘ F.lower) (range ∘ F.wound (bumpShift 1)),
      ∀ y ∈ connectedComponentIn (offCurves (range ∘ F.lower) (range ∘ F.wound (bumpShift 1))) x,
        f y = f x := fun x hx y hy => by
    have := DomainBoundary.eq_on_regions_of_isPeriodicDomain (h.isPeriodicDomain hA x) x hx y hy
    simpa [sub_eq_zero] using this
  have hcr : IsCrossing (range ∘ F.lower) (range ∘ F.wound (bumpShift 1))
      (F.wound (bumpShift 1) j u) :=
    MOV.exists_isCrossingChart_of_crosses hla hwg hg.crosses_lower
      ⟨mem_iUnion.2 ⟨i, (F.wound_mem_iff _ hj).2 hu⟩, mem_iUnion.2 ⟨j, u, rfl⟩⟩
  -- the fibre function over the points with angles above `1`
  have h2 : ∀ v, 0 < (A (F.core j v) : ℂ).im →
      F.wound (bumpShift 1) j v ∈ W ∧ f (F.wound (bumpShift 1) j v) = 2 := fun v hv => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective v
    have ht := (translateHeight_spec.2.2 s).trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
    have hoff : ∀ t : ℝ, |t| < 1 → F.band j (s, t) ∈ W := fun t ht h' => h'.elim (fun h' => by
      have h1 := ((F.isRadial j).mem_iff _ (s, 0) (by simp)).2
        (((F.isRadial j).mem_iff _ (s, t) ht).1 h')
      rw [F.core_exp, (hA.eq_one_iff _).2 h1] at hv
      simp at hv) (band_notMem_range_wound hg.isShift hj ht)
    rw [F.wound_exp _ hj]
    refine ⟨hoff _ ht, (eq_of_continuousOn_of_isPreconnected hf
      ((isPreconnected_Ioo (a := (-1 : ℝ)) (b := 1)).image (fun t => F.band j (s, t))
        ((F.isBand j).contMDiff.continuous.comp (by fun_prop)).continuousOn) ?_
      ⟨_, abs_lt.1 ht, rfl⟩ ⟨0, by simp, rfl⟩).trans ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact hoff t (abs_lt.2 ht)
    rw [h.of_notMem _ fun q hq e => hj (F.band_disjoint j F.μ _ q (by simp) hq e.symm), if_pos]
    have hre := (hF.core_angle hρ hAρ hj (Circle.exp s)).1
    obtain ⟨h3, h4⟩ := coreLevel_mem (2 * π) (A (F.band j (s, 0)))
    rw [F.core_exp, ← exp_coreLevel (2 * π) (A _), Circle.coe_exp] at hv hre
    rw [Complex.exp_ofReal_mul_I_im] at hv
    rw [Complex.exp_ofReal_mul_I_re] at hre
    by_contra! hle
    rw [hF.s₀_eq] at hle
    have h5 := B.isUpperBands.angle_mem.1
    rcases le_total (coreLevel (2 * π) (A (F.band j (s, 0)))) π with h6 | h6
    · exact hre.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))
    · rw [← Real.sin_sub_two_pi] at hv
      exact hv.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
  -- such points and points off the curves are near
  have hd : Dense (offCurves (range ∘ F.lower) (range ∘ F.wound (bumpShift 1))) := by
    rw [offCurves, compl_union]
    exact (dense_compl_iUnion_range hla).inter_of_isOpen_left (dense_compl_iUnion_range hwg)
      (isClosed_iUnion_of_finite hla.isClosed_range).isOpen_compl
  have hcl := closure_minimal (hd.open_subset_closure_inter
    (hf.isOpen_inter_preimage hWo (isOpen_discrete {2}))) isClosed_closure
      (mem_closure_iff_frequently.2 (((hwg.continuous j).tendsto u).frequently
        (((hF.core_angle hρ hAρ hj u).2 him).mono h2)))
  refine lt_pointMeasureAt hreg hcr (c := 1) ?_ ((mem_closure_iff_frequently.1 hcl).mono
    fun y hy => ⟨hy.2, (by norm_num : (1 : ℤ) < 2).trans_eq (Eq.symm hy.1.2)⟩) |>.trans_eq' ?_
  · have hC : F.wound (bumpShift 1) j u ∉ F.band F.μ '' (univ ×ˢ Icc (-(7 / 8)) (7 / 8)) := by
      rintro ⟨q, ⟨-, hq⟩, e⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [F.wound_exp _ hj] at e
      exact hj (F.band_disjoint j F.μ _ q
        ((translateHeight_spec.2.2 s).trans_lt (by norm_num))
        ((abs_le.2 hq).trans_lt (by norm_num)) e.symm)
    filter_upwards [((F.isBand F.μ).isClosed_image_middle (δ := 7 / 8)).isOpen_compl.mem_nhds hC]
      with y hy _
    exact h.one_le_of_notMem hA (fun t => bumpShift_eq_zero 1) hy
  · norm_num

/-- **The generators with the least point measures** for one bump are the two over the least one. -/
theorem IsFrame.eq_fallTuple_or_eq_returnTuple
    (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ) (hF : B.IsFrame F)
    (hA : IsFrameAngle F (Fin.last B.number) A)
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    (h : IsFibreFunction F (Fin.last B.number) A (bumpShift 1) b f)
    {c : Fin (B.number + 1) → Circle} (hc : IsLeastTuple F A c)
    {τ : Fin (B.number + 1) → Circle}
    (hτ : IsCrossingTuple (range ∘ F.lower) (F.wound (bumpShift 1)) τ)
    (hsum : ∑ j, pointMeasureAt (range ∘ F.lower) (range ∘ F.wound (bumpShift 1)) f
      (F.wound (bumpShift 1) j (τ j)) ≤ B.number + 1) :
    τ = F.fallTuple 1 c 0 ∨ τ = F.returnTuple 1 c 0 := by
  obtain ⟨e, he⟩ := id hτ
  have him : ∀ j, j ≠ F.μ → (A (F.core j (τ j)) : ℂ).im < 0 := fun j hj => by
    by_contra! h0
    have h1 := Finset.sum_lt_sum (fun j (_ : j ∈ Finset.univ) => h.one_le_pointMeasureAt hA (he j))
      ⟨j, Finset.mem_univ j,
        hF.one_lt_pointMeasureAt hρ hA hAρ h hj ((F.wound_mem_iff _ hj).1 (he j)) h0⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    push_cast at h1
    linarith
  rcases F.isCrossingTuple_wound_iff.1 hτ with ⟨σ, k, hσ, hk, h'⟩ | ⟨e', he'⟩
  · obtain rfl : k = 0 := by omega
    have hσj : ∀ j, j ≠ F.μ → σ j = τ j := fun j hj => by
      rcases h' with rfl | rfl
      · rw [WindingFrame.fallTuple, update_of_ne hj]
      · rw [WindingFrame.returnTuple, update_of_ne hj]
    have hσA : ∀ j, j ≠ F.μ → (A (F.core j (σ j)) : ℂ).im < 0 := fun j hj => hσj j hj ▸ him j hj
    obtain ⟨e', he'⟩ := id hσ
    have hσc : σ = c := funext fun j => (eq_or_ne j F.μ).elim (fun hj => by
      rw [hj, hA.apply_eq_one hσ hσA, hA.apply_eq_one hc.isCrossingTuple hc.im_neg])
      fun hj => hc.eq_of_im_neg j hj _ _ (he' j) (hσA j hj)
    exact hσc ▸ h'
  · have h1 : ∀ j, j ≠ F.μ → F.core j (τ j) ∈ range (F.lower (e' j)) := fun j hj => by
      have := he' j
      rw [WindingFrame.longFamily, update_of_ne hj] at this
      rw [← F.wound_mem_iff (bumpShift 1) hj, WindingFrame.wound, update_of_ne hj]
      exact this
    have h2 := he' F.μ
    rw [WindingFrame.longFamily, update_self, hA.perm_apply_eq h1 him] at h2
    exact (hA.long_notMem _ h2).elim

end BookFrame

end FurtherProofs.ContactClass

end
