/-
Linear fields at the critical points of a height inside a piece of a trisection.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.AdaptedChart
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Glued.PieceHeight

/-!
# Critical points of piece heights

Near a point off the surface the map of a piece is inverted by a chart of the manifold.  An adapted
chart of a height of the model at a non-degenerate critical point inside it becomes a chart of the
manifold along whose linear field the carried height rises, and the space on which the second
derivative is positive bounds the index.

## Main results

* `HandleCalculus.Trisect.exists_pieceChart`: the chart inverse to the map of a piece.
* `HandleCalculus.Trisect.exists_zeroChart`: the linear field at a critical point.
* `HandleCalculus.Trisect.index_le_one_of_pos`, `three_le_index_of_neg`: bounds on the index.
-/

noncomputable section

open Set Filter Function Module Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A form of index `i` positive on a space of dimension three has `i ≤ 1`. -/
theorem index_le_one_of_pos {i : ℕ} (hi : i ≤ 4) (P : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E4)
    (hP : ∀ x, x ≠ 0 → 0 < morseForm i (P x)) : i ≤ 1 := by
  classical
  by_contra hlt
  set N : Submodule ℝ E4 := coordSubspace {l : Fin 4 | (l : ℕ) < i}
  have hinj : Injective P := (injective_iff_map_eq_zero P).2 fun x hx => by_contra fun hne => by
    have := hP x hne
    simp [hx, morseForm] at this
  have hbot : N ⊓ LinearMap.range P = ⊥ := eq_bot_iff.2 fun w ⟨hwN, x, hx⟩ => by
    subst hx
    by_contra hw
    refine (hP x fun e => hw (by simp [e])).not_ge (Finset.sum_nonpos fun l _ => ?_)
    rcases lt_or_ge (l : ℕ) i with hl | hl
    · simp [morseSign, hl, sq_nonneg]
    · simp [hwN l (by simp [hl])]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq N (LinearMap.range P)
  rw [hbot, finrank_bot, LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin,
    finrank_coordSubspace, Fintype.card_subtype] at h1
  have h2 := Submodule.finrank_le (N ⊔ LinearMap.range P)
  rw [finrank_euclideanSpace_fin] at h2
  have h3 : (Finset.univ.filter fun l : Fin 4 => l ∈ {l : Fin 4 | (l : ℕ) < i}).card = i := by
    interval_cases i <;> rfl
  omega

/-- A form of index `i` negative on a space of dimension three has `3 ≤ i`. -/
theorem three_le_index_of_neg {i : ℕ} (hi : i ≤ 4) (P : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E4)
    (hP : ∀ x, x ≠ 0 → morseForm i (P x) < 0) : 3 ≤ i := by
  classical
  by_contra hlt
  set N : Submodule ℝ E4 := coordSubspace {l : Fin 4 | i ≤ (l : ℕ)}
  have hinj : Injective P := (injective_iff_map_eq_zero P).2 fun x hx => by_contra fun hne => by
    have := hP x hne
    simp [hx, morseForm] at this
  have hbot : N ⊓ LinearMap.range P = ⊥ := eq_bot_iff.2 fun w ⟨hwN, x, hx⟩ => by
    subst hx
    by_contra hw
    refine (hP x fun e => hw (by simp [e])).not_ge (Finset.sum_nonneg fun l _ => ?_)
    rcases lt_or_ge (l : ℕ) i with hl | hl
    · simp [hwN l (by simp [hl])]
    · simp [morseSign, not_lt.2 hl, sq_nonneg]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq N (LinearMap.range P)
  rw [hbot, finrank_bot, LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin,
    finrank_coordSubspace, Fintype.card_subtype] at h1
  have h2 := Submodule.finrank_le (N ⊔ LinearMap.range P)
  rw [finrank_euclideanSpace_fin] at h2
  have h3 : (Finset.univ.filter fun l : Fin 4 => l ∈ {l : Fin 4 | i ≤ (l : ℕ)}).card = 4 - i := by
    interval_cases i <;> rfl
  omega

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M} (hT : IsTrisection g k T) {c : Fin 3}
  {f : E4 → M} (hfs : ContinuousOn f (Trisection.model (k c)))
  (hinj : InjOn f (Trisection.model (k c))) (himg : f '' Trisection.model (k c) = T c)
  (hfl : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f (Trisection.model (k c) \ f ⁻¹' ⋂ d, T d))
include hfs hinj himg hfl

/-- Near a point off the surface the map of a piece is inverted by a chart. -/
theorem exists_pieceChart {q : E4} (hq : q ∈ Trisection.model (k c)) (hnS : f q ∉ ⋂ d, T d) :
    ∃ χ : OpenPartialHomeomorph M E4, χ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M ∧
      f q ∈ χ.source ∧ χ (f q) = q ∧ (∀ z ∈ χ.target, χ.symm z = f z) ∧
      ∀ᶠ y in 𝓝 (f q), y ∈ T c → invFunOn f (Trisection.model (k c)) y = χ y := by
  obtain ⟨Φ, hqΦ, he, hqt, hsymm, hev⟩ :=
    exists_localInverse_piece hfs hinj hq (hfl ⟨q, hq, hnS⟩)
  exact ⟨Φ.toOpenPartialHomeomorph.symm, Φ.toOpenPartialHomeomorph.symm
    |>.mem_maximalAtlas_of_contMDiffOn Φ.contMDiffOn_invFun Φ.contMDiffOn, hqt, hsymm,
    fun z hz => (he hz).symm, hev.mono fun y hy hyT => hy (himg.symm.subset hyT)⟩

include hT

/-- **Linear fields at critical points.**  At a non-degenerate critical point of a function on
the model inside it, the carried function is non-degenerate and rises along the linear field of a
chart inside the piece, whose index is that of the second derivative. -/
theorem exists_zeroChart {h : E4 → ℝ} (hh : ContDiff ℝ ∞ h) {q : E4}
    (hq : Model.height (k c) q < 0) (hfq : f q ∈ interior (T c)) (h0 : fderiv ℝ h q = 0)
    (hnd : Injective (fderiv ℝ (fderiv ℝ h) q)) :
    ∃ (i : ℕ) (e : OpenPartialHomeomorph M E4) (D : E4 ≃L[ℝ] E4), i ≤ 4 ∧
      e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M ∧ f q ∈ e.source ∧ e (f q) = 0 ∧
      e.source ⊆ interior (T c) ∧
      (∀ y ∈ e.source, y ≠ f q → 0 < fderiv ℝ
        ((fun z => h (invFunOn f (Trisection.model (k c)) z)) ∘ e.symm) (e y) (linField i (e y))) ∧
      IsNondegenerateCriticalPoint (𝓡 4) (fun z => h (invFunOn f (Trisection.model (k c)) z))
        (f q) ∧
      ∀ v, fderiv ℝ (fderiv ℝ h) q v v = 2 * morseForm i (D v) := by
  set H : M → ℝ := fun z => h (invFunOn f (Trisection.model (k c)) z)
  have hqm : q ∈ Trisection.model (k c) := Model.mem_model_iff.2 hq.le
  have hnS : f q ∉ ⋂ d, T d := fun hs => disjoint_left.1
    (hT.disjoint_interior ((by decide : ∀ c : Fin 3, c ≠ c + 1) c)) hfq (mem_iInter.1 hs _)
  have hh' : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h := hh.contMDiff
  have h2 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) 2 h q := hh'.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hrefl : (OpenPartialHomeomorph.refl E4) ∈ IsManifold.maximalAtlas (𝓡 4) ∞ E4 := by
    have := IsManifold.chart_mem_maximalAtlas (I := 𝓡 4) (n := ∞) q
    rwa [chartAt_self_eq] at this
  have hndq : IsNondegenerateCriticalPoint (𝓡 4) h q := by
    refine (isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas hrefl (mem_univ q)
      BoundarylessManifold.isInteriorPoint h2).2 ?_
    simpa [comp_def] using ⟨h0, fun u hu => hnd (by
      rw [map_zero]; exact ContinuousLinearMap.ext fun v => by simpa using hu v)⟩
  obtain ⟨i, e₀, he₀⟩ := exists_isAdaptedChart_of_nondegenerate hh' hndq hndq.2.2.1
  obtain ⟨D, hD⟩ := exists_chartHessian_eq_of_mem_maximalAtlas he₀.mem_atlas he₀.mem_source h2
    hndq.2.2.1
  obtain ⟨χ, hχ, hqχ, hχq, -, hev⟩ := exists_pieceChart hfs hinj himg hfl hqm hnS
  obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1 (hev.and (isOpen_interior.mem_nhds hfq))
  set e := (χ.restr O).trans e₀
  have hχO := restr_mem_maximalAtlas' hχ hOo
  have hsrc : ∀ y ∈ e.source, y ∈ χ.source ∧ y ∈ O ∧ χ y ∈ e₀.source := fun y hy => by
    rw [OpenPartialHomeomorph.trans_source, χ.restr_source' O hOo] at hy
    exact ⟨hy.1.1, hy.1.2, hy.2⟩
  have he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M :=
    e.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he₀.mem_atlas).comp'
        (contMDiffOn_of_mem_maximalAtlas hχO))
      ((contMDiffOn_symm_of_mem_maximalAtlas hχO).comp'
        (contMDiffOn_symm_of_mem_maximalAtlas he₀.mem_atlas))
  have hqe : f q ∈ e.source := by
    rw [OpenPartialHomeomorph.trans_source, χ.restr_source' O hOo]
    exact ⟨⟨hqχ, hqO⟩, by show χ (f q) ∈ e₀.source; rw [hχq]; exact he₀.mem_source⟩
  have hread : EqOn (H ∘ e.symm) (h ∘ e₀.symm) e.target := fun z hz => by
    have hy := hsrc _ (e.map_target hz)
    show h _ = _
    rw [(hO _ hy.2.1).1 (interior_subset (hO _ hy.2.1).2)]
    show h (χ (χ.symm (e₀.symm z))) = h (e₀.symm z)
    rw [χ.right_inv]
    exact hz.2.1
  have hread' : ∀ z ∈ e.target, H ∘ e.symm =ᶠ[𝓝 z] h ∘ e₀.symm := fun z hz =>
    (e.open_target.eventually_mem hz).mono hread
  have he0 : e (f q) = 0 := by
    show e₀ (χ (f q)) = 0
    rw [hχq, he₀.map_center]
  refine ⟨i, e, D, he₀.le, he, hqe, he0, fun y hy => (hO y (hsrc y hy).2.1).2, fun y hy hne => ?_,
    ?_, fun v => ?_⟩
  · have hy' := hsrc y hy
    rw [(hread' _ (e.map_source hy)).fderiv_eq]
    refine he₀.fderiv_pos (χ y) hy'.2.2 fun e' => hne ?_
    exact χ.injOn hy'.1 hqχ (e'.trans hχq.symm)
  · have hsm : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) 2 H (f q) :=
      ((contMDiffOn_pieceHeight hT hfs hinj himg hfl hh).contMDiffAt
        (isOpen_interior.mem_nhds hfq)).of_le (WithTop.coe_le_coe.2 le_top)
    rw [isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas he hqe
      BoundarylessManifold.isInteriorPoint hsm]
    have hk := (isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas he₀.mem_atlas he₀.mem_source
      BoundarylessManifold.isInteriorPoint h2).1 hndq
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id, id_eq, comp_apply] at hk ⊢
    rw [he₀.map_center] at hk
    rw [he0, (hread' 0 (he0 ▸ e.map_source hqe)).fderiv.fderiv_eq,
      (hread' 0 (he0 ▸ e.map_source hqe)).fderiv_eq]
    exact hk
  · have e1 : chartHessian (𝓡 4) h q = fderiv ℝ (fderiv ℝ h) q := by
      simp [chartHessian, extChartAt, chartAt_self_eq]
    have := hD v v
    rw [e1, he₀.map_center] at this
    rw [this, he₀.hessian]

end HandleCalculus.Trisect

end
