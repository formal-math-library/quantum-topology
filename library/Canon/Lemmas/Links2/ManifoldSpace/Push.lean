import Canon.Lemmas.Links2.ManifoldSpace.Uniform
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Pushing a submanifold to the sets near it

Sets `M q` that tend to a submanifold `M₀` of an open set are, on a given compact part, the images
of `M₀` under maps that tend to the identity with all derivatives and are the identity outside a
compact set.

## Main results

* `Published2.ManifoldSpace.exists_push`: the maps.
-/

open Set Filter HigherBord
open scoped ContDiff Topology

namespace Published2.ManifoldSpace

variable {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {d : ℕ}
  {M : P → Set V} {M₀ U : Set V}

/-- The maps `Φ q` tend to the identity with all derivatives and are the identity outside `K₁`. -/
structure TendstoId (l : Filter P) (K₁ : Set V) (Φ : P → V → V) : Prop where
  tendstoJets (y : V) : TendstoJets ⊤ l Φ id y
  apply_eq (q : P) (y : V) (hy : y ∉ K₁) : Φ q y = y

/-- Near a point of `M₀` there are maps that push `M₀` into the sets near it. -/
theorem exists_push_nhds [FiniteDimensional ℝ V] (l : Filter P) (hU : IsOpen U)
    (hM₀ : IsSubmanifold d M₀) (hcl : closure M₀ ∩ U ⊆ M₀) {x : V} (hx : x ∈ M₀) (hxU : x ∈ U) :
    ∃ t ∈ 𝓝 x, ∃ K₁, IsCompact K₁ ∧ K₁ ⊆ U ∧ ∀ M : P → Set V, (∀ y ∈ U, TendstoAt l M M₀ y) →
      ∃ Φ, TendstoId l K₁ Φ ∧
        ∀ᶠ q in l, ∀ y ∈ M₀, (y ∈ t → Φ q y ∈ M q) ∧ (y ∈ M q → Φ q y = y) := by
  have := FiniteDimensional.proper ℝ V
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient
    (tangentSpace M₀ x).closed_of_finiteDimensional
  have hd := finrank_tangentSpace hM₀ hx
  obtain ⟨_, σ, hσ, hσx, hπσ, hσM, -, -⟩ := (tendstoAt_const l).exists_graph hM₀ hx π hd
    fun v hv h0 => by simpa [h0] using (hπ ⟨v, hv⟩).symm
  obtain ⟨R, hR, hRB⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (hU.mem_nhds hxU) hσM)
  have hσc : Tendsto σ (𝓝 (π x)) (𝓝 x) := by
    simpa only [hσx] using hσ.contDiffAt.self_of_nhds.continuousAt.tendsto
  obtain ⟨r, hr, hrA⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem
    (Metric.closedBall_mem_nhds x hR) (π.continuous.continuousAt.eventually
      ((hπσ.and hσ.contDiffAt).eventually_nhds.and (hσc (Metric.ball_mem_nhds x hR)))))
  let χ : ContDiffBump x := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨Metric.closedBall x (r / 2), Metric.closedBall_mem_nhds x (by positivity),
    Metric.closedBall x r, isCompact_closedBall x r,
    fun y hy => (hRB (hrA hy).1).1, fun M hM => ?_⟩
  obtain ⟨H, hH, hHM⟩ := exists_uniform_graph (π := π) hd hM₀ hcl hM (isCompact_closedBall x R)
    (fun y hy => (hRB hy).1) (fun y hy => (hRB hy).2)
    ((isCompact_closedBall x r).image π.continuous)
    (forall_mem_image.2 fun y hy => Metric.ball_subset_interior_closedBall (hrA hy).2.2)
    (forall_mem_image.2 fun y hy => (hrA hy).2.1)
  have hχ (y : V) (hy : y ∉ Metric.closedBall x r) : χ y = 0 :=
    χ.zero_of_le_dist (not_le.1 (mt Metric.mem_closedBall.2 hy)).le
  refine ⟨fun q y => y + χ y • (H q (π y) - σ (π y)), ⟨fun y => ?_, fun q y hy => ?_⟩, ?_⟩
  · by_cases hy : y ∈ Metric.closedBall x r
    · have hm : ContDiff ℝ ∞ fun w : V × V × V => w.1 + χ w.1 • (w.2.1 - w.2.2) :=
        contDiff_fst.add ((χ.contDiff.comp contDiff_fst).smul (by fun_prop))
      have hHy := hH (π y) ⟨y, hy, rfl⟩
      have h3 : TendstoJets ⊤ l (fun q y => (y, H q (π y), σ (π y)))
          (fun y => (y, σ (π y), σ (π y))) y :=
        (TendstoJets.const contDiff_id y).prodMk ((hHy.comp (.const π.contDiff y)).prodMk
          (hHy.limit.comp (.const π.contDiff y)))
      exact (TendstoJets.comp (.const hm _) h3).congr (.of_forall fun _ => rfl)
        (.of_forall fun y => by simp)
    · refine (TendstoJets.const contDiff_id y).congr ?_ .rfl
      filter_upwards [tendsto_snd.eventually (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy)]
        with z hz
      simp [hχ _ hz]
  · simp [hχ y hy]
  · filter_upwards [hHM] with q hq y hyM
    have hσy (hy : y ∈ Metric.closedBall x r) : σ (π y) = y := ((hRB (hrA hy).1).2.1 hyM).symm
    refine ⟨fun hy => ?_, fun hyq => ?_⟩
    · have hy' := Metric.closedBall_subset_closedBall (by linarith : r / 2 ≤ r) hy
      have h1 : χ y = 1 := χ.one_of_mem_closedBall hy
      simpa [h1, hσy hy'] using (hq (π y) ⟨y, hy', rfl⟩).1
    · by_cases hy : y ∈ Metric.closedBall x r
      · have h1 := (hq (π y) ⟨y, hy, rfl⟩).2 y (hrA hy).1 rfl hyq
        simp [hσy hy, ← h1]
      · simp [hχ y hy]

theorem TendstoId.comp {K₁ K₂ : Set V} {Φ Ψ : P → V → V} (hΦ : TendstoId l K₁ Φ)
    (hΨ : TendstoId l K₂ Ψ) : TendstoId l (K₁ ∪ K₂) fun q => Φ q ∘ Ψ q where
  tendstoJets y := TendstoJets.comp (g := id) (hΦ.tendstoJets y) (hΨ.tendstoJets y)
  apply_eq q y hy := by
    rw [Function.comp_apply, hΨ.apply_eq q y fun h => hy (.inr h),
      hΦ.apply_eq q y fun h => hy (.inl h)]

theorem tendstoId_id (l : Filter P) (K₁ : Set V) : TendstoId l K₁ fun _ => id :=
  ⟨fun y => .const contDiff_id y, fun _ _ _ => rfl⟩

/-- On a compact set there are maps that push `M₀` into the sets near it. -/
theorem exists_push_into [FiniteDimensional ℝ V] (l : Filter P) (hU : IsOpen U)
    (hM₀ : IsSubmanifold d M₀) (hcl : closure M₀ ∩ U ⊆ M₀) {K : Set V} (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ K₁, IsCompact K₁ ∧ K₁ ⊆ U ∧ ∀ M : P → Set V, (∀ y ∈ U, TendstoAt l M M₀ y) →
      ∃ Φ, TendstoId l K₁ Φ ∧
        ∀ᶠ q in l, ∀ y ∈ M₀, (y ∈ K → Φ q y ∈ M q) ∧ (y ∈ M q → Φ q y = y) := by
  refine hK.induction_on (p := fun t => ∃ K₁, IsCompact K₁ ∧ K₁ ⊆ U ∧ ∀ M : P → Set V,
    (∀ y ∈ U, TendstoAt l M M₀ y) → ∃ Φ, TendstoId l K₁ Φ ∧
      ∀ᶠ q in l, ∀ y ∈ M₀, (y ∈ t → Φ q y ∈ M q) ∧ (y ∈ M q → Φ q y = y)) ?_ ?_ ?_ ?_
  · exact ⟨∅, isCompact_empty, empty_subset U, fun M _ => ⟨_, tendstoId_id l ∅,
      .of_forall fun q y _ => ⟨fun h => h.elim, fun _ => rfl⟩⟩⟩
  · rintro s t hst ⟨K₁, hK₁, hKU, h⟩
    refine ⟨K₁, hK₁, hKU, fun M hM => ?_⟩
    obtain ⟨Φ, hΦ, hΦM⟩ := h M hM
    exact ⟨Φ, hΦ, hΦM.mono fun q hq y hy => ⟨fun h => (hq y hy).1 (hst h), (hq y hy).2⟩⟩
  · rintro s t ⟨K₁, hK₁, hKU₁, h₁⟩ ⟨K₂, hK₂, hKU₂, h₂⟩
    refine ⟨K₁ ∪ K₂, hK₁.union hK₂, union_subset hKU₁ hKU₂, fun M hM => ?_⟩
    obtain ⟨Φ, hΦ, hΦM⟩ := h₁ M hM
    obtain ⟨Ψ, hΨ, hΨM⟩ := h₂ _ fun y hy => (hM y hy).preimage (hΦ.tendstoJets y)
    refine ⟨_, hΦ.comp hΨ, ?_⟩
    filter_upwards [hΦM, hΨM] with q h1 h2 y hy
    refine ⟨?_, fun hyM => ?_⟩
    · rintro (hys | hyt)
      · have := (h1 y hy).1 hys
        rwa [Function.comp_apply, (h2 y hy).2 this]
      · exact (h2 y hy).1 hyt
    · have h3 := (h1 y hy).2 hyM
      rw [Function.comp_apply, (h2 y hy).2 (by rwa [mem_preimage, h3]), h3]
  · intro x hx
    by_cases hxM : x ∈ M₀
    · obtain ⟨t, ht, h⟩ := exists_push_nhds l hU hM₀ hcl hxM (hKU hx)
      exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, h⟩
    · refine ⟨(closure M₀)ᶜ, mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds
        fun h => hxM (hcl ⟨h, hKU hx⟩)), ∅, isCompact_empty, empty_subset U, fun M _ =>
        ⟨_, tendstoId_id l ∅, .of_forall fun q y hy => ⟨fun h => (h (subset_closure hy)).elim,
          fun _ => rfl⟩⟩⟩

/-- **Sets near a submanifold are its images** on a compact part of `U`, under maps that tend to the
identity. -/
theorem exists_push [FiniteDimensional ℝ V] (hU : IsOpen U) (hM₀ : IsSubmanifold d M₀)
    (hcl : closure M₀ ∩ U ⊆ M₀) (hM : ∀ y ∈ U, TendstoAt l M M₀ y) {K : Set V} (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ (K₁ : Set V) (Φ : P → V → V), IsCompact K₁ ∧ K₁ ⊆ U ∧ TendstoId l K₁ Φ ∧
      ∀ᶠ q in l, M q ∩ K = Φ q '' M₀ ∩ K := by
  have := FiniteDimensional.proper ℝ V
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨K₁, hK₁, hKU₁, h⟩ := exists_push_into l hU hM₀ hcl hL hLU
  obtain ⟨Φ, hΦ, hΦM⟩ := h M hM
  refine ⟨K₁, Φ, hK₁, hKU₁, hΦ, ?_⟩
  have h1 : ∀ᶠ q in l, ∀ y ∈ K₁ \ interior L, Φ q y ∉ K :=
    eventually_forall_of_isCompact (p := fun z => Φ z.1 z.2 ∉ K) (hK₁.diff isOpen_interior)
      fun y hy => (hΦ.tendstoJets y).tendsto_apply.eventually
        (hK.isClosed.isOpen_compl.mem_nhds fun h => hy.2 (hKL h))
  have h2 : ∀ᶠ q in l, ∀ y ∈ K, y ∈ M q → y ∈ Φ q '' M₀ := by
    refine eventually_forall_of_isCompact (p := fun z => z.2 ∈ M z.1 → z.2 ∈ Φ z.1 '' M₀) hK
      fun x hx => ?_
    by_cases hxM : x ∈ M₀
    swap
    · exact ((hM x (hKU hx)).eventually_notMem fun h => hxM (hcl ⟨h, hKU hx⟩)).mono
        fun z hz hz' => (hz hz').elim
    obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient
      (tangentSpace M₀ x).closed_of_finiteDimensional
    obtain ⟨H, σ, hH, hσ, hπσ, hσM, -, hHM⟩ :=
      ((hM x (hKU hx)).preimage (hΦ.tendstoJets x)).exists_graph hM₀ hxM π
        (finrank_tangentSpace hM₀ hxM) fun v hv h0 => by simpa [h0] using (hπ ⟨v, hv⟩).symm
    obtain ⟨s, t, hs, ht, -, -, -, hΦs⟩ := (hΦ.tendstoJets x).exists_inverse le_top
      (by rw [fderiv_id]; exact ⟨.refl ℝ _, rfl⟩)
    have hsx : Tendsto (fun z : P × V => s z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 x) := by
      have := hs.tendsto_apply
      rwa [ht] at this
    have hπx : Tendsto (fun z : P × V => π (s z.1 z.2)) (l ×ˢ 𝓝 x) (𝓝 (π x)) :=
      (π.continuous.tendsto x).comp hsx
    have hσx : Tendsto (fun z : P × V => σ (π (s z.1 z.2))) (l ×ˢ 𝓝 x) (𝓝 x) := by
      have := hH.contDiffAt.self_of_nhds.continuousAt.tendsto.comp hπx
      rwa [hσ] at this
    filter_upwards [hΦs, (tendsto_fst.prodMk hsx).eventually hHM,
      (tendsto_fst.prodMk hσx).eventually hHM, hπx.eventually hπσ, hσx.eventually hσM,
      hσx.eventually (isOpen_interior.mem_nhds (hKL hx)), tendsto_fst.eventually hΦM]
      with z h1 h2 h3 h4 h5 h6 h7 hz
    have hm : σ (π (s z.1 z.2)) ∈ M₀ := h5.2 (by rw [h4])
    have h8 := h3.1 ((h7 _ hm).1 (interior_subset h6))
    have h9 := h2.1 (by rwa [mem_preimage, h1])
    rw [h4, ← h9] at h8
    exact ⟨s z.1 z.2, h8 ▸ hm, h1⟩
  filter_upwards [hΦM, h1, h2] with q hq h1 h2
  ext y
  refine ⟨fun hy => ⟨h2 y hy.2 hy.1, hy.2⟩, ?_⟩
  rintro ⟨⟨m, hm, rfl⟩, hmK⟩
  refine ⟨(hq m hm).1 ?_, hmK⟩
  by_contra hmL
  by_cases hm₁ : m ∈ K₁
  · exact h1 m ⟨hm₁, fun h => hmL (interior_subset h)⟩ hmK
  · rw [hΦ.apply_eq q m hm₁] at hmK
    exact hmL (interior_subset (hKL hmK))

end Published2.ManifoldSpace
