import Canon.Lemmas.Links2.ManifoldSpace.Limit

/-!
# Graphs over a compact set

Sets that tend to a submanifold `M₀` near all points of a compact set on which `M₀` is the graph of
a function are there graphs of functions, with one neighbourhood of parameters for the whole set.

## Main results

* `Published2.ManifoldSpace.eventually_forall_of_isCompact`: conditions that hold near each point
  of a compact set.
* `Published2.ManifoldSpace.exists_uniform_graph`: the functions over a compact set.
-/

open Set Filter HigherBord
open scoped ContDiff Topology

namespace Published2.ManifoldSpace

/-- A condition that holds near each point of a compact set, far along the parameters, holds on the
whole set. -/
theorem eventually_forall_of_isCompact {α β : Type*} [TopologicalSpace β] {l : Filter α} {K : Set β}
    (hK : IsCompact K) {p : α × β → Prop} (h : ∀ y ∈ K, ∀ᶠ z in l ×ˢ 𝓝 y, p z) :
    ∀ᶠ q in l, ∀ y ∈ K, p (q, y) := by
  obtain ⟨t, ht, u, hu, htu⟩ := mem_prod_iff.1 (hK.mem_prod_nhdsSet_of_forall (s := {z | p z}) h)
  filter_upwards [ht] with q hq y hy
  exact htu ⟨hq, subset_of_mem_nhdsSet hu hy⟩

variable {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {d : ℕ}
  {M : P → Set V} {M₀ U : Set V}

/-- **Graphs over a compact set**: let `M₀` be on the compact set `B` the graph of a function `σ`
over the compact set `A₁`. Sets that tend to `M₀` are there, far along the parameters, graphs of
functions that tend to `σ`. -/
theorem exists_uniform_graph [FiniteDimensional ℝ V] {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [FiniteDimensional ℝ A] {π : V →L[ℝ] A} (hA : Module.finrank ℝ A = d)
    (hM₀ : IsSubmanifold d M₀) (hcl : closure M₀ ∩ U ⊆ M₀) (hM : ∀ y ∈ U, TendstoAt l M M₀ y)
    {B : Set V} (hB : IsCompact B) (hBU : B ⊆ U) {σ : A → V} (hσB : ∀ y ∈ B, y ∈ M₀ ↔ y = σ (π y))
    {A₁ : Set A} (hA₁ : IsCompact A₁) (hσ : ∀ a ∈ A₁, σ a ∈ interior B)
    (hπσ : ∀ a ∈ A₁, ∀ᶠ a' in 𝓝 a, π (σ a') = a' ∧ ContDiffAt ℝ ∞ σ a') :
    ∃ H : P → A → V, (∀ a ∈ A₁, TendstoJets ⊤ l H σ a) ∧
      ∀ᶠ q in l, ∀ a ∈ A₁, H q a ∈ M q ∧ ∀ y ∈ B, π y = a → y ∈ M q → y = H q a := by
  let H (q : P) (a : A) : V := open Classical in
    if h : ∃ y ∈ B, π y = a ∧ y ∈ M q then h.choose else 0
  have key (a : A) (ha : a ∈ A₁) : ∃ H' : P → A → V, TendstoJets ⊤ l H' σ a ∧
      ∀ᶠ z : P × A in l ×ˢ 𝓝 a, H' z.1 z.2 = H z.1 z.2 ∧ H' z.1 z.2 ∈ M z.1 ∧
        ∀ y ∈ B, π y = z.2 → y ∈ M z.1 → y = H' z.1 z.2 := by
    have hπa : π (σ a) = a := (hπσ a ha).self_of_nhds.1
    have hBn : B ∈ 𝓝 (σ a) := mem_interior_iff_mem_nhds.1 (hσ a ha)
    have hy : σ a ∈ M₀ := (hσB _ (interior_subset (hσ a ha))).2 (by rw [hπa])
    have hσc : ContDiffAt ℝ ∞ σ a := (hπσ a ha).self_of_nhds.2
    obtain ⟨H', σ', hH', hσ', -, hσM', hπH', hHM'⟩ :=
      (hM _ (hBU (mem_of_mem_nhds hBn))).exists_graph hM₀ hy π hA fun v => eq_zero_of_graph hM₀ hy
        (by
          rw [hπa]
          exact hσc.differentiableAt (by simp))
        (by filter_upwards [hBn] with y hy using (hσB y hy).1)
    rw [hπa] at hH' hσ' hπH'
    have hσσ : σ' =ᶠ[𝓝 a] σ := by
      filter_upwards [hσc.continuousAt.tendsto hBn, hσc.continuousAt.eventually hσM', hπσ a ha]
        with b hb hb' hb''
      rw [hb''.1] at hb'
      exact (hb'.1 ((hσB _ hb).2 (by rw [hb''.1]))).symm
    have hF : IsCompact (B ∩ π ⁻¹' {a}) := hB.inter_right (isClosed_singleton.preimage π.continuous)
    obtain ⟨t, ht, u, hu, htu⟩ := mem_prod_iff.1 (hF.mem_prod_nhdsSet_of_forall
      (s := {z : P × V | z.2 ∈ M z.1 → z.2 = H' z.1 (π z.2)}) (l := l) fun y ⟨hyB, hya⟩ => by
        by_cases hyM : y ∈ M₀
        · have : y = σ a := ((hσB y hyB).1 hyM).trans (congrArg σ hya)
          rw [this]
          exact hHM'.mono fun z hz => hz.1
        · exact ((hM y (hBU hyB)).eventually_notMem fun h => hyM (hcl ⟨h, hBU hyB⟩)).mono
            fun z hz hz' => (hz hz').elim)
    obtain ⟨O, hO, hFO, hOu⟩ := mem_nhdsSet_iff_exists.1 hu
    have haO : a ∉ π '' (B \ O) := by
      rintro ⟨y, ⟨hyB, hyO⟩, hya⟩
      exact hyO (hFO ⟨hyB, hya⟩)
    refine ⟨H', hH'.congr (.of_forall fun _ => rfl) hσσ, ?_⟩
    have hw := tendsto_fst.prodMk (hσ' ▸ hH'.tendsto_apply)
    filter_upwards [tendsto_fst.eventually ht, hπH', hw.eventually hHM',
      (hσ' ▸ hH'.tendsto_apply).eventually hBn, tendsto_snd.eventually
        (((hB.diff hO).image π.continuous).isClosed.isOpen_compl.mem_nhds haO)]
      with z h1 h2 h3 h4 h5
    have hu' (y : V) (hyB : y ∈ B) (hyz : π y = z.2) (hyM : y ∈ M z.1) : y = H' z.1 z.2 := by
      have hyO : y ∈ O := by_contra fun hyO => h5 ⟨y, ⟨hyB, hyO⟩, hyz⟩
      have hyu : (z.1, y) ∈ t ×ˢ u := ⟨h1, hOu hyO⟩
      exact hyz ▸ htu hyu hyM
    have hHz : H' z.1 z.2 ∈ M z.1 := h3.2 (by rw [h2])
    have h : ∃ y ∈ B, π y = z.2 ∧ y ∈ M z.1 := ⟨_, h4, h2, hHz⟩
    refine ⟨?_, hHz, hu'⟩
    exact ((dif_pos h).trans
      (hu' _ h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2)).symm
  choose! H' hH' hH using key
  refine ⟨H, fun a ha => (hH' a ha).congr ((hH a ha).mono fun z hz => hz.1) .rfl, ?_⟩
  refine eventually_forall_of_isCompact (p := fun z => H z.1 z.2 ∈ M z.1 ∧
    ∀ y ∈ B, π y = z.2 → y ∈ M z.1 → y = H z.1 z.2) hA₁ fun a ha => ?_
  filter_upwards [hH a ha] with z hz
  rw [← hz.1]
  exact hz.2

end Published2.ManifoldSpace
