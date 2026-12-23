/-
Conical charts of bifolds across three axes.
-/
import Canon.InstantonFloer.Webs.Cobordism.Conical
import Canon.Lemmas.FurtherProofs.WebHomology.VertexSphere
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Conical charts at a vertex

A chart of a bifold in normal coordinates at a vertex is the corner map, up to a homeomorphism of
space which is smooth off the origin.

## Main result

* `FurtherProofs.WebHomology.exists_eq_vertexMap`
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function InstantonWeb GaugeAnalysis.WebAtlas InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.WebHomology

variable {q φ : Coord 3 → Coord 3}

theorem stretch_univ (r : ℝ) (v : Coord 3) : stretch Finset.univ r v = r • v :=
  coord_ext fun k => by simp [stretch]

theorem map_smul_of_isSquareAcross (hq : IsSquareAcross Finset.univ q) {r : ℝ} (hr : 0 ≤ r)
    (v : Coord 3) : q (r • v) = r ^ 2 • q v := by
  rw [← stretch_univ, hq.2.1 r hr, stretch_univ]

theorem norm_of_isSquareAcross (hq : IsSquareAcross Finset.univ q) (v : Coord 3) :
    ‖q v‖ = ‖v‖ ^ 2 := by
  simpa [stretch_univ] using hq.2.2.1 v

theorem continuous_of_isSquareAcross (hq : IsSquareAcross Finset.univ q) : Continuous q := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · have h0 : q 0 = 0 := by simpa using norm_of_isSquareAcross hq 0
    rw [ContinuousAt, h0]
    exact squeeze_zero_norm (fun w => (norm_of_isSquareAcross hq w).le)
      ((by fun_prop : Continuous fun w : Coord 3 => ‖w‖ ^ 2).tendsto' 0 0 (by simp))
  · exact (hq.2.2.2.2 (by simp) v (by simpa [stretch_univ] using hv.symm)).1.continuousAt

/-- Up to an isometry the fibres are the orbits of the even sign changes. -/
theorem exists_isometry_fibres (hq : IsSquareAcross Finset.univ q)
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ∞ φ 0) (h0 : φ 0 = 0)
    (h : ∃ U ∈ 𝓝 (0 : Coord 3), (∀ v ∈ U, ∀ v' ∈ U,
      q v = q v' ↔ ∃ s ∈ signGroup (Finset.univ : Finset (Fin 3)), φ v' = signAct s (φ v)) ∧
      ∀ v ∈ U, IsFree (Finset.univ : Finset (Fin 3)) (φ v) →
        IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ∞ q v) :
    ∃ B : Coord 3 ≃ₗᵢ[ℝ] Coord 3,
      (∀ x y, q (B x) = q (B y) ↔
        ∃ s ∈ signGroup (Finset.univ : Finset (Fin 3)), y = signAct s x) ∧
      ∀ x, IsFree (Finset.univ : Finset (Fin 3)) x → IsDiffeoAt q (B x) := by
  obtain ⟨U, hU, hfib, hfree⟩ := h
  have hd := isDiffeoAt_iff.2 hφ
  let A := equivOfBijective (fderiv ℝ φ 0) hd.bij
  have hA : HasFDerivAt φ (A : Coord 3 →L[ℝ] Coord 3) 0 := hd.differentiableAt.hasFDerivAt
  have hlim (v : Coord 3) : Tendsto (fun r : ℝ => r • φ (r⁻¹ • v)) atTop (𝓝 (A v)) := by
    simpa [h0] using hA.lim_real v
  have hsmall (v : Coord 3) : Tendsto (fun r : ℝ => r⁻¹ • v) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const v
  -- the derivative of the coordinates carries the fibres to the orbits
  have h1 (v v' : Coord 3) : q v = q v' ↔
      ∃ s ∈ signGroup (Finset.univ : Finset (Fin 3)), A v' = signAct s (A v) := by
    constructor
    · intro e
      by_contra hne
      push Not at hne
      have h2 : ∀ᶠ r : ℝ in atTop, ∀ s ∈ signGroup (Finset.univ : Finset (Fin 3)),
          φ (r⁻¹ • v') ≠ signAct s (φ (r⁻¹ • v)) := by
        refine eventually_all.2 fun s => eventually_imp_distrib_left.2 fun hs => ?_
        filter_upwards [((hlim v').sub (((signEquiv s).continuous.tendsto _).comp
          (hlim v))).eventually_ne (sub_ne_zero.2 (hne s hs))] with r hr e
        exact hr (by rw [comp_apply, e, ← signEquiv_apply, map_smul, sub_self])
      obtain ⟨r, h3, h4, h5, hr⟩ := (h2.and (((hsmall v).eventually_mem hU).and
        (((hsmall v').eventually_mem hU).and (eventually_gt_atTop 0)))).exists
      obtain ⟨s, hs, h6⟩ := (hfib _ h4 _ h5).1 (by
        rw [map_smul_of_isSquareAcross hq (inv_nonneg.2 hr.le), e,
          map_smul_of_isSquareAcross hq (inv_nonneg.2 hr.le)])
      exact h3 s hs h6
    · rintro ⟨s, hs, e⟩
      let g : Coord 3 → Coord 3 := fun y => hφ.localInverse (signAct s (φ y))
      have hs0 : signAct s (φ 0) = φ 0 := by rw [h0, ← signEquiv_apply, map_zero]
      have hi : hφ.localInverse (φ 0) = 0 := hφ.localInverse_left_inv hφ.localInverse_mem_target
      have hg : HasFDerivAt g ((A.symm : Coord 3 →L[ℝ] Coord 3).comp
          ((signEquiv s : Coord 3 →L[ℝ] Coord 3).comp (A : Coord 3 →L[ℝ] Coord 3))) 0 := by
        have h2 : HasFDerivAt hφ.localInverse (A.symm : Coord 3 →L[ℝ] Coord 3)
            (signAct s (φ 0)) := by
          rw [hs0]
          exact .of_local_left_inverse hφ.localInverse_contMDiffAt.continuousAt (by rwa [hi])
            hφ.localInverse_eventuallyEq_right
        exact h2.comp 0 ((signEquiv s).hasFDerivAt.comp 0 hA)
      have hg0 : g 0 = 0 := (congrArg hφ.localInverse hs0).trans hi
      have h2 : Tendsto (fun r : ℝ => r • g (r⁻¹ • v)) atTop (𝓝 v') := by
        have h3 := hg.lim_real v
        simpa [hg0, ← e] using h3
      have h3 : ∀ᶠ y in 𝓝 0, y ∈ U ∧ g y ∈ U ∧ φ (g y) = signAct s (φ y) := by
        have h4 : Tendsto (fun y => signAct s (φ y)) (𝓝 0) (𝓝 (φ 0)) := by
          have h5 := (signEquiv s).continuous.continuousAt.comp hd.differentiableAt.continuousAt
          rwa [ContinuousAt, comp_apply, signEquiv_apply, hs0] at h5
        exact (eventually_mem_set.2 hU).and (((hg0 ▸ hg.continuousAt.tendsto).eventually_mem hU).and
          (h4.eventually hφ.localInverse_eventuallyEq_right))
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
        (((continuous_of_isSquareAcross hq).tendsto v').comp h2)
      filter_upwards [hsmall v h3, eventually_gt_atTop 0] with r ⟨h4, h5, h6⟩ hr
      rw [comp_apply, map_smul_of_isSquareAcross hq hr.le, ← (hfib _ h4 _ h5).2 ⟨s, hs, h6⟩,
        map_smul_of_isSquareAcross hq (inv_nonneg.2 hr.le), smul_smul, ← mul_pow,
        mul_inv_cancel₀ hr.ne', one_pow, one_smul]
  -- the axes are orthogonal
  let a (k : Fin 3) : Coord 3 := A.symm (EuclideanSpace.single k 1)
  have hAa (k : Fin 3) : A (a k) = EuclideanSpace.single k 1 := A.apply_symm_apply _
  have ha (k : Fin 3) : 0 < ‖a k‖ := norm_pos_iff.2 fun h => by
    have h2 := hAa k
    rw [h, map_zero] at h2
    simpa using h2.symm
  have horth : Pairwise fun i j => ⟪a i, a j⟫ = 0 := fun i j hij => by
    have h2 : q (a i + a j) = q (a i - a j) := by
      refine (h1 _ _).2 ⟨fun l => if l = i then 1 else -1,
        ⟨fun k hk => absurd (Finset.mem_univ k) hk, by clear hij; revert i; decide⟩, ?_⟩
      rw [map_sub, map_add, hAa, hAa]
      refine coord_ext fun l => ?_
      by_cases hl : l = i
      · simp [hl, hij]
      · by_cases hl' : l = j <;> simp [hl, hl', hij.symm]
    have h3 := congrArg norm h2
    rw [norm_of_isSquareAcross hq, norm_of_isSquareAcross hq, norm_add_sq_real,
      norm_sub_sq_real] at h3
    linarith
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := ℝ) (by simp) a
  have hb (k : Fin 3) : b k = ‖a k‖⁻¹ • a k :=
    InnerProductSpace.gramSchmidtOrthonormalBasis_apply_of_orthogonal _ horth
      (norm_pos_iff.1 (ha k))
  have hB (x : Coord 3) (k : Fin 3) : A (b.repr.symm x) k = ‖a k‖⁻¹ * x k := by
    rw [← b.sum_repr_symm, map_sum]
    simp [hb, hAa, Pi.single_apply, mul_comm]
  refine ⟨b.repr.symm, fun x y => (h1 _ _).trans ?_, fun x hx => ?_⟩
  · refine exists_congr fun s => and_congr_right fun _ =>
      ⟨fun e => coord_ext fun k => ?_, fun e => coord_ext fun k => ?_⟩
    · have h2 := congrArg (fun v : Coord 3 => v k) e
      simp only [signAct_apply, hB] at h2 ⊢
      rw [mul_left_comm] at h2
      exact mul_left_cancel₀ (inv_ne_zero (ha k).ne') h2
    · rw [signAct_apply, hB, hB, e, signAct_apply, mul_left_comm]
  · have h2 : IsFree (Finset.univ : Finset (Fin 3)) (A (b.repr.symm x)) :=
      isFree_iff.2 fun i hi j hj h3 h4 => isFree_iff.1 hx i hi j hj
        (by simpa [hB, (ha i).ne'] using h3) (by simpa [hB, (ha j).ne'] using h4)
    obtain ⟨r, h3, h4, hr⟩ :=
      (((hlim _).eventually_mem ((GaugeAnalysis.isOpen_setOf_isFree _).mem_nhds h2)).and
        (((hsmall _).eventually_mem hU).and (eventually_gt_atTop 0))).exists
    refine isDiffeoAt_of_smul (inv_ne_zero hr.ne') (pow_ne_zero 2 (inv_ne_zero hr.ne'))
      (map_smul_of_isSquareAcross hq (inv_nonneg.2 hr.le)) (isDiffeoAt_iff.2 (hfree _ h4 ?_))
    simpa [isFree_iff, hr.ne'] using h3

/-- **Three axes**: up to a homeomorphism which is smooth off the origin, the map is the corner
map. -/
theorem exists_eq_vertexMap (hq : IsSquareAcross Finset.univ q)
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ∞ φ 0) (h0 : φ 0 = 0)
    (h : ∃ U ∈ 𝓝 (0 : Coord 3), (∀ v ∈ U, ∀ v' ∈ U,
      q v = q v' ↔ ∃ s ∈ signGroup (Finset.univ : Finset (Fin 3)), φ v' = signAct s (φ v)) ∧
      ∀ v ∈ U, IsFree (Finset.univ : Finset (Fin 3)) (φ v) →
        IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ∞ q v) :
    ∃ (B : Coord 3 ≃ₗᵢ[ℝ] Coord 3) (Θ : Coord 3 ≃ₜ Coord 3),
      (∀ t : ℝ, 0 ≤ t → ∀ x, Θ (t • x) = t • Θ x) ∧
      (∀ x ≠ 0, IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ∞ Θ x) ∧
      ∀ v, q (B v) = Θ (vertexMap v) := by
  obtain ⟨B, hB, hBd⟩ := exists_isometry_fibres hq hφ h0 h
  have hfib (x y : Coord 3) : q (B x) = q (B y) ↔ vertexMap x = vertexMap y :=
    (hB x y).trans (vertexMap_eq_iff x y).symm
  let Θ : Coord 3 → Coord 3 := fun x => q (B (surjInv surjective_vertexMap x))
  have hΘ (x : Coord 3) : Θ (vertexMap x) = q (B x) :=
    (hfib _ _).2 (surjInv_eq surjective_vertexMap _)
  have hi : Injective Θ := fun x y e => by
    obtain ⟨x, rfl⟩ := surjective_vertexMap x
    obtain ⟨y, rfl⟩ := surjective_vertexMap y
    rwa [hΘ, hΘ, hfib] at e
  have hc : Continuous Θ := (isOpenMap_vertexMap.isQuotientMap isProperMap_vertexMap.continuous
    surjective_vertexMap).continuous_iff.2 <| by
      rw [show Θ ∘ vertexMap = q ∘ B from funext hΘ]
      exact (continuous_of_isSquareAcross hq).comp B.continuous
  have hn (x : Coord 3) : ‖Θ x‖ = ‖x‖ := by
    obtain ⟨x, rfl⟩ := surjective_vertexMap x
    rw [hΘ, norm_of_isSquareAcross hq, B.norm_map, norm_vertexMap]
  have hs (t : ℝ) (ht : 0 ≤ t) (x : Coord 3) : Θ (t • x) = t • Θ x := by
    obtain ⟨x, rfl⟩ := surjective_vertexMap x
    rw [← Real.sq_sqrt ht, ← vertexMap_smul (Real.sqrt_nonneg t), hΘ, hΘ, map_smul,
      map_smul_of_isSquareAcross hq (Real.sqrt_nonneg t)]
  have hd (x : Coord 3) (hx : x ≠ 0) : IsDiffeoAt Θ x := by
    refine isDiffeoAt_of_vertexMap hc hi hn hs (fun y hy => ?_) hx
    have hy0 : y ≠ 0 := fun h => absurd (isFree_iff.1 hy 0 (by simp) 1 (by simp) (by simp [h])
      (by simp [h])) (by simp)
    obtain ⟨h1, c, h2⟩ := hq.2.2.2.2 (by simp) (B y)
      (by simpa [stretch_univ, eq_comm (a := (0 : Coord 3))] using hy0)
    rw [show Θ ∘ vertexMap = q ∘ B from funext hΘ]
    refine ⟨(hBd y hy).comp (.of_linear B.toContinuousLinearEquiv), c, fun w hw => ?_⟩
    rw [← B.norm_map w, ← h2 _ (by rw [stretch_univ, zero_smul]) ((B.inner_map_map y w).trans hw),
      (h1.hasFDerivAt.comp y B.toContinuousLinearEquiv.hasFDerivAt).fderiv]
    rfl
  have hp : IsProperMap Θ := isProperMap_iff_tendsto_cocompact.2 ⟨hc, by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa [hn] using tendsto_norm_cobounded_atTop⟩
  -- the image of the complement of the origin is open and closed there
  have h00 (x : Coord 3) : Θ x = 0 ↔ x = 0 := by rw [← norm_eq_zero, hn, norm_eq_zero]
  have hsurj : Surjective Θ := by
    have h1 : IsOpen (Θ '' {0}ᶜ) := isOpen_iff_mem_nhds.2 <| by
      rintro _ ⟨x, hx, rfl⟩
      exact (hd x hx).image_mem_nhds (isOpen_ne.mem_nhds hx)
    have h2 : {0}ᶜ ⊆ Θ '' {0}ᶜ := by
      refine IsPreconnected.subset_left_of_subset_union h1
        hp.isClosedMap.isClosed_range.isOpen_compl
        (disjoint_compl_right.mono_left (image_subset_range _ _)) (fun y hy => ?_) ?_
        (isConnected_compl_singleton_of_one_lt_rank (E := Coord 3)
          (by rw [← Module.finrank_eq_rank]; simp) 0).isPreconnected
      · by_cases h2 : y ∈ range Θ
        · obtain ⟨x, rfl⟩ := h2
          exact .inl ⟨x, (h00 x).not.1 hy, rfl⟩
        · exact .inr h2
      · obtain ⟨x, hx⟩ := exists_ne (0 : Coord 3)
        exact ⟨Θ x, (h00 x).not.2 hx, x, hx, rfl⟩
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, (h00 0).2 rfl⟩
    · exact (h2 hy).imp fun x hx => hx.2
  exact ⟨B, (Equiv.ofBijective Θ ⟨hi, hsurj⟩).toHomeomorphOfContinuousClosed hc hp.isClosedMap, hs,
    fun x hx => isDiffeoAt_iff.1 (hd x hx), fun v => (hΘ v).symm⟩

end FurtherProofs.WebHomology
