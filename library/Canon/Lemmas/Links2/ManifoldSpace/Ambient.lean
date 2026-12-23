import Canon.Lemmas.Links2.ManifoldSpace.Push

/-!
# Embeddings of the ambient space near the identity

Maps that tend to the identity with all derivatives, and are the identity outside a compact part of
an open set `U`, are finally embeddings of the ambient space.

## Main results

* `Published2.ManifoldSpace.IsAmbient`: embeddings with support in a compact part of `U`.
* `Published2.ManifoldSpace.TendstoId.eventually_isAmbient`: maps near the identity.
-/

open Set Filter HigherBord
open scoped ContDiff Topology NNReal

namespace Published2.ManifoldSpace

variable {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {U K₁ : Set V}
  {Φ Ψ : V → V} {Θ : P → V → V}

/-- The map `Φ` is a smooth embedding of the ambient space that keeps `U` and is the identity
outside a compact part of `U`. -/
structure IsAmbient (U : Set V) (Φ : V → V) : Prop where
  contDiff : ContDiff ℝ ∞ Φ
  isEmbedding : Topology.IsEmbedding Φ
  mapsTo : MapsTo Φ U U
  eq_zero_of_fderiv (y v : V) (h : fderiv ℝ Φ y v = 0) : v = 0
  exists_isCompact : ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ y ∉ K, Φ y = y

theorem isAmbient_id (U : Set V) : IsAmbient U id where
  contDiff := contDiff_id
  isEmbedding := .id
  mapsTo := mapsTo_id U
  eq_zero_of_fderiv y v h := by simpa using h
  exists_isCompact := ⟨∅, isCompact_empty, empty_subset U, fun _ _ => rfl⟩

theorem IsAmbient.comp (hΨ : IsAmbient U Ψ) (hΦ : IsAmbient U Φ) : IsAmbient U (Ψ ∘ Φ) where
  contDiff := hΨ.contDiff.comp hΦ.contDiff
  isEmbedding := hΨ.isEmbedding.comp hΦ.isEmbedding
  mapsTo := hΨ.mapsTo.comp hΦ.mapsTo
  eq_zero_of_fderiv y v h := by
    rw [fderiv_comp y (hΨ.contDiff.differentiable (by simp) _)
      (hΦ.contDiff.differentiable (by simp) _)] at h
    exact hΦ.eq_zero_of_fderiv y v (hΨ.eq_zero_of_fderiv _ _ h)
  exists_isCompact := by
    obtain ⟨K, hK, hKU, h⟩ := hΨ.exists_isCompact
    obtain ⟨K', hK', hKU', h'⟩ := hΦ.exists_isCompact
    refine ⟨K ∪ K', hK.union hK', union_subset hKU hKU', fun y hy => ?_⟩
    rw [Function.comp_apply, h' y fun h => hy (.inr h), h y fun h => hy (.inl h)]

/-- The derivatives of the displacements tend to zero everywhere at once. -/
theorem TendstoId.eventually_norm_lt (h : TendstoId l K₁ Θ) (hK₁ : IsCompact K₁) (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ q in l, ∀ y, ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun y => Θ q y - y) y‖ < δ := by
  have hzero (i : ℕ) (y : V) : iteratedFDeriv ℝ i (0 : V → V) y = 0 :=
    congrFun (iteratedFDeriv_fun_zero (n := i)) y
  have h1 (y : V) : TendstoJets ⊤ l (fun q y => Θ q y - y) 0 y :=
    (TendstoJets.comp (f' := fun _ w => w.1 - w.2) (g' := fun w : V × V => w.1 - w.2)
      (.const (by fun_prop) _) ((h.tendstoJets y).prodMk (.const contDiff_id y))).congr
      (.of_forall fun _ => rfl) (.of_forall fun y => sub_self y)
  have h2 : ∀ᶠ q in l, ∀ y ∈ K₁, ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun y => Θ q y - y) y‖ < δ := by
    refine eventually_forall_of_isCompact
      (p := fun z => ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun y => Θ z.1 y - y) z.2‖ < δ) hK₁ fun y _ =>
      (eventually_all_finite (Set.finite_le_nat k)).2 fun i _ => ?_
    have h3 := ((h1 y).tendsto i le_top).norm
    rw [hzero, norm_zero] at h3
    exact h3.eventually_lt_const hδ
  filter_upwards [h2] with q hq y i hi
  by_cases hy : y ∈ K₁
  · exact hq y hy i hi
  · have : (fun y => Θ q y - y) =ᶠ[𝓝 y] 0 := by
      filter_upwards [hK₁.isClosed.isOpen_compl.mem_nhds hy] with y' hy'
      simp [h.apply_eq q y' hy']
    rwa [(this.iteratedFDeriv ℝ i).eq_of_nhds, hzero, norm_zero]

/-- Maps near the identity are embeddings of the ambient space. -/
theorem TendstoId.eventually_isAmbient (h : TendstoId l K₁ Θ) (hU : IsOpen U) (hK₁ : IsCompact K₁)
    (hKU : K₁ ⊆ U) : ∀ᶠ q in l, IsAmbient U (Θ q) := by
  have h1 : ∀ᶠ q in l, ∀ y ∈ K₁, ContDiffAt ℝ ∞ (Θ q) y :=
    eventually_forall_of_isCompact (p := fun z => ContDiffAt ℝ ∞ (Θ z.1) z.2) hK₁ fun y _ =>
      (h.tendstoJets y).eventually_contDiffAt
  have h2 : ∀ᶠ q in l, ∀ y ∈ K₁, Θ q y ∈ U :=
    eventually_forall_of_isCompact (p := fun z => Θ z.1 z.2 ∈ U) hK₁ fun y hy =>
      (h.tendstoJets y).tendsto_apply.eventually (hU.mem_nhds (hKU hy))
  filter_upwards [h1, h2, h.eventually_norm_lt hK₁ 1 one_half_pos] with q hq hqU hqn
  have hc : ContDiff ℝ ∞ (Θ q) := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ K₁
    · exact hq y hy
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hK₁.isClosed.isOpen_compl.mem_nhds hy] with y' hy'
      exact h.apply_eq q y' hy'
  have hd (y : V) : HasFDerivAt (fun y => Θ q y - y) (fderiv ℝ (Θ q) y - .id ℝ V) y :=
    (hc.differentiable (by simp) y).hasFDerivAt.sub (hasFDerivAt_id y)
  have hn (y : V) : ‖fderiv ℝ (fun y => Θ q y - y) y‖ ≤ 1 / 2 := by
    rw [← norm_iteratedFDeriv_one]
    exact (hqn y 1 le_rfl).le
  have hL : LipschitzWith (1 / 2) fun y => Θ q y - y :=
    lipschitzWith_of_nnnorm_fderiv_le (fun y => (hd y).differentiableAt) fun y => by
      simpa [← NNReal.coe_le_coe] using hn y
  have hA := (AntilipschitzWith.id (α := V)).add_lipschitzWith hL (by
    rw [inv_one]
    exact NNReal.half_lt_self one_ne_zero)
  simp only [id, add_sub_cancel] at hA
  refine ⟨hc, hA.isEmbedding hc.continuous, fun y hy => ?_, fun y v hv => ?_, K₁, hK₁, hKU,
    h.apply_eq q⟩
  · by_cases hyK : y ∈ K₁
    · exact hqU y hyK
    · rwa [h.apply_eq q y hyK]
  · have h3 := (fderiv ℝ (fun y => Θ q y - y) y).le_of_opNorm_le (hn y) v
    rw [(hd y).fderiv] at h3
    simp only [sub_apply, hv, ContinuousLinearMap.id_apply, zero_sub, norm_neg]
      at h3
    exact norm_le_zero_iff.1 (by linarith)

end Published2.ManifoldSpace
