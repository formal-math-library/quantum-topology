/-
Boxes at the linear zeros of index two of a field on a four-manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Node
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleExtension
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SaddleCoordinates

/-!
# Boxes at linear zeros of index two

A linear chart at a zero of index two, read in pairs of complex numbers and scaled down, is a box
of the flow.  So finitely many such zeros have boxes with disjoint images.  Along the first axis
an orbit in a box tends to the centre and meets the unit circle there only once.

## Main definitions

* `HandleCalculus.Cerf.unsquash`: the inverse of `squash` on the open disc.

## Main results

* `HandleCalculus.Cerf.exists_isFlowBox`, `exists_flowBoxes`: boxes with disjoint images.
* `HandleCalculus.Cerf.isFlowBox_precomp`: boxes in linearly changed coordinates.
* `HandleCalculus.Cerf.box_tendsto_center`, `box_core_eq`: the first axis of a box.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

/-! ### The squashed plane -/

/-- The inverse of `squash` on the open unit disc. -/
def unsquash (v : ℂ) : ℂ := (Real.sqrt (1 - ‖v‖ ^ 2))⁻¹ • v

theorem one_sub_norm_squash (w : ℂ) : 1 - ‖squash w‖ ^ 2 = (1 + ‖w‖ ^ 2)⁻¹ := by
  have h : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [squash, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt h.le]
  field_simp
  ring

theorem norm_squash_lt_one (w : ℂ) : ‖squash w‖ < 1 := by
  have h : 0 < (1 + ‖w‖ ^ 2)⁻¹ := by positivity
  nlinarith [one_sub_norm_squash w, norm_nonneg (squash w)]

@[simp]
theorem unsquash_squash (w : ℂ) : unsquash (squash w) = w := by
  have h : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [unsquash, one_sub_norm_squash, Real.sqrt_inv, inv_inv, squash, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]

theorem squash_unsquash {v : ℂ} (hv : ‖v‖ < 1) : squash (unsquash v) = v := by
  have h : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have e : 1 + ‖unsquash v‖ ^ 2 = (1 - ‖v‖ ^ 2)⁻¹ := by
    rw [unsquash, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt h.le]
    field_simp
    ring
  rw [squash, e, unsquash, smul_smul, Real.sqrt_inv, inv_inv,
    mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]

theorem contDiff_squash : ContDiff ℝ ∞ squash := by
  have h : ∀ w : ℂ, 0 < 1 + ‖w‖ ^ 2 := fun w => by positivity
  have hc : ContDiff ℝ ∞ fun w : ℂ => (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ :=
    ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun w => (h w).ne').inv
      fun w => (Real.sqrt_pos.2 (h w)).ne'
  exact hc.smul contDiff_id

theorem contDiffAt_unsquash {v : ℂ} (hv : ‖v‖ < 1) : ContDiffAt ℝ ∞ unsquash v := by
  have h : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have hc : ContDiffAt ℝ ∞ (fun w : ℂ => (Real.sqrt (1 - ‖w‖ ^ 2))⁻¹) v :=
    ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt h.ne').inv
      (Real.sqrt_pos.2 h).ne'
  exact hc.smul contDiffAt_id

@[simp]
theorem squash_zero : squash 0 = 0 := by simp [squash]

/-! ### Boxes -/

/-- Pairs of complex numbers as points of four-space. -/
def boxCoords : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := saddleEquiv (LinearIsometryEquiv.refl ℝ ℂ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}

/-- A box in coordinates changed by a linear map which commutes with the flow of boxes and keeps
the box is a box. -/
theorem isFlowBox_precomp {c : ℂ × ℂ → M} (hc : IsFlowBox φ c) (L : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ))
    (hm : ∀ p ∈ boxDomain, L p ∈ (boxDomain : Set (ℂ × ℂ)))
    (hL : ∀ t p, boxFlow t (L p) = L (boxFlow t p)) : IsFlowBox φ fun p => c (L p) where
  isLocalDiffeomorphAt p hp := (L.toDiffeomorph.isLocalDiffeomorph p).comp (K := 𝓡 4) (P := M)
    (g := c) (hg := hc.isLocalDiffeomorphAt _ (hm p hp))
  injOn := hc.injOn.comp L.injective.injOn fun p hp => hm p hp
  flow_eq p hp t ht := by
    show φ t (c (L p)) = c (L (boxFlow t p))
    rw [hc.flow_eq _ (hm p hp) t (by rw [hL]; exact hm _ ht), hL]

/-- Along the first axis the orbits of a box tend to its centre. -/
theorem box_tendsto_center {c : ℂ × ℂ → M} (hc : IsFlowBox φ c) {x : ℂ} (hx : ‖x‖ < 2) :
    Tendsto (fun t => φ t (c (x, 0))) atTop (𝓝 (c 0)) := by
  have h0 : (0 : ℂ × ℂ) ∈ boxDomain := by simp [boxDomain]
  have hcont : ContinuousAt c 0 := (hc.isLocalDiffeomorphAt 0 h0).contMDiffAt.continuousAt
  have hlim : Tendsto (fun t : ℝ => boxFlow t ((x, 0) : ℂ × ℂ)) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => Real.exp (-t) • x) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.smul_const x
    have h2 := this.prodMk_nhds (tendsto_const_nhds (x := (0 : ℂ)))
    simp only [boxFlow_apply, smul_zero]
    exact h2
  refine (hcont.tendsto.comp hlim).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine (hc.flow_eq _ ⟨hx, by simp⟩ t ⟨?_, by simp⟩).symm
  simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp]
  exact (mul_le_of_le_one_left (norm_nonneg x) (Real.exp_le_one_iff.2 (by linarith))).trans_lt hx

/-- The points of the first unit circle of a box lie on different orbits. -/
theorem box_core_eq [IsManifold (𝓡 4) ∞ M] (hφ : IsFlowOf φ X) {c : ℂ × ℂ → M}
    (hc : IsFlowBox φ c) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {t : ℝ}
    (h : φ t (c (u, 0)) = c (v, 0)) : t = 0 ∧ u = v := by
  have key : ∀ {u v : ℂ} {t : ℝ}, ‖u‖ = 1 → ‖v‖ = 1 → 0 ≤ t → φ t (c (u, 0)) = c (v, 0) →
      t = 0 ∧ u = v := by
    intro u v t hu hv ht h
    have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hm : boxFlow t ((u, 0) : ℂ × ℂ) ∈ boxDomain :=
      ⟨by simp only [boxFlow_apply, norm_smul, hu, Real.norm_eq_abs, Real.abs_exp]; linarith,
        by simp [boxFlow_apply]⟩
    rw [hc.flow_eq _ ⟨by linarith, by simp⟩ t hm] at h
    have e := congrArg Prod.fst (hc.injOn hm ⟨by linarith, by simp⟩ h)
    simp only [boxFlow_apply] at e
    have hn := congrArg norm e
    rw [norm_smul, hu, hv, mul_one, Real.norm_eq_abs, Real.abs_exp] at hn
    obtain rfl : t = 0 := by simpa using (Real.exp_eq_one_iff _).1 hn
    exact ⟨rfl, by simpa using e⟩
  rcases le_total 0 t with ht | ht
  · exact key hu hv ht h
  · obtain ⟨h1, h2⟩ := key hv hu (show 0 ≤ -t by linarith) (by rw [← h, hφ.neg_apply])
    exact ⟨by linarith, h2.symm⟩

variable [IsManifold (𝓡 4) ∞ M] [T2Space M]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] in
/-- A box scaled down lies in a cube. -/
theorem boxCoords_smul_mem_coordBox {r : ℝ} (hr : 0 ≤ r) {q : ℂ × ℂ} (hq : q ∈ boxDomain) :
    boxCoords ((r / 2) • q) ∈ coordBox r := by
  refine saddleEquiv_mem_coordBox _ ?_
  rw [norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ r / 2), Prod.norm_def]
  nlinarith [max_le hq.1.le hq.2.le]

/-- A linear chart of index two, read in pairs of complex numbers and scaled into a cube of its
target, is a box. -/
theorem isFlowBox_chart
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ X) {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}
    (he : IsLinearChart X p 2 e) {r : ℝ} (hr : 0 < r) (hrs : coordBox r ⊆ e.target) :
    IsFlowBox φ fun q => e.symm (boxCoords ((r / 2) • q)) := by
  let L : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (r / 2) (half_pos hr).ne')).trans boxCoords
  have hL : ∀ t q, linFlow 2 t (L q) = L (boxFlow t q) := fun t q => by
    show linFlow 2 t (saddleEquiv _ ((r / 2) • q)) = saddleEquiv _ ((r / 2) • boxFlow t q)
    rw [linFlow_saddleEquiv, ← map_smul]
    rfl
  have hmem : ∀ q ∈ (boxDomain : Set (ℂ × ℂ)), L q ∈ coordBox r := fun q hq =>
    boxCoords_smul_mem_coordBox hr.le hq
  refine ⟨fun q hq => ?_, fun q hq q' hq' h => ?_, fun q hq t ht => ?_⟩
  · exact (L.toDiffeomorph.isLocalDiffeomorph q).comp (K := 𝓡 4) (P := M) (g := e.symm)
      (hg := isLocalDiffeomorphAt_symm_of_mem_maximalAtlas he.mem_atlas (hrs (hmem q hq)))
  · exact L.injective (e.symm.injOn (hrs (hmem q hq)) (hrs (hmem q' hq')) h)
  · show φ t (e.symm (L q)) = e.symm (L (boxFlow t q))
    rw [he.flow_symm hφ hX hrs (hmem q hq) (by rw [hL]; exact hmem _ ht), hL]

/-- At a linear zero of index two there is a box, centred there, within a given neighbourhood. -/
theorem exists_isFlowBox
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ X) {p : M} (hp : IsLinearZero X p 2) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ c : ℂ × ℂ → M, IsFlowBox φ c ∧ c 0 = p ∧ c '' boxDomain ⊆ U := by
  obtain ⟨e, he⟩ := hp.exists_chart
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ e.target := he.map_center ▸ e.map_source he.mem_source
  have hp0 : e.symm 0 = p := by rw [← he.map_center, e.left_inv he.mem_source]
  obtain ⟨r, hr, hrs⟩ := exists_coordBox_subset
    (inter_mem (e.open_target.mem_nhds h0) ((e.continuousAt_symm h0).preimage_mem_nhds
      (hp0.symm ▸ hU)))
  refine ⟨_, isFlowBox_chart hX hφ he hr fun y hy => (hrs hy).1, ?_, ?_⟩
  · simp [hp0]
  · rintro _ ⟨q, hq, rfl⟩
    exact (hrs (boxCoords_smul_mem_coordBox hr.le hq)).2

/-- Finitely many linear zeros of index two have boxes with disjoint images. -/
theorem exists_flowBoxes
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ X) (hfin : {p | IsLinearZero X p 2}.Finite) :
    ∃ (m : ℕ) (c : Fin m → ℂ × ℂ → M), (∀ i, IsFlowBox φ (c i)) ∧
      (Pairwise fun i j => Disjoint (c i '' boxDomain) (c j '' boxDomain)) ∧
      ∀ p, IsLinearZero X p 2 ↔ ∃ i, c i 0 = p := by
  obtain ⟨U, hU, hdis⟩ := hfin.t2_separation
  obtain ⟨m, e⟩ := Finite.exists_equiv_fin {p | IsLinearZero X p 2} (h := hfin.to_subtype)
  obtain ⟨e⟩ := e
  choose c hc hc0 hcU using fun i =>
    exists_isFlowBox hX hφ (e.symm i).2 ((hU _).2.mem_nhds (hU (e.symm i).1).1)
  refine ⟨m, c, hc, fun i j hij => (hdis (e.symm i).2 (e.symm j).2
    fun h => hij (e.symm.injective (Subtype.ext h))).mono (hcU i) (hcU j), fun p => ?_⟩
  refine ⟨fun hp => ⟨e ⟨p, hp⟩, by rw [hc0, e.symm_apply_apply]⟩, ?_⟩
  rintro ⟨i, rfl⟩
  rw [hc0]
  exact (e.symm i).2

end HandleCalculus.Cerf

end
