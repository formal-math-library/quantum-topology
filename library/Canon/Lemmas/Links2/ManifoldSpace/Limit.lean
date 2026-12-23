import Canon.Lemmas.Bordism.Higher.Tangent
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.Links2.ManifoldSpace.Jets

/-!
# Limits of submanifolds

Sets `M q`, for parameters `q` that run along a filter, tend near a point to a set `M₀` when they
are the preimages of `M₀` under maps that tend to the identity with all derivatives. Near a point of
a submanifold `M₀` they are then graphs of functions that tend to the function with the graph `M₀`.

## Main results

* `Published2.ManifoldSpace.TendstoAt`: convergence of sets near a point.
* `Published2.ManifoldSpace.TendstoAt.exists_graph`: sets near a submanifold are graphs.
* `Published2.ManifoldSpace.TendstoAt.of_map`: convergence along another filter of parameters.
-/

open Set Filter HigherBord
open scoped ContDiff Topology

namespace Published2.ManifoldSpace

variable {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {d : ℕ}
  {M : P → Set V} {M₀ : Set V} {x : V}

/-- The sets `M q` **tend to the set** `M₀` near the point `x`, when `q` runs along the filter `l`:
they are the preimages of `M₀` under maps that tend to the identity with all derivatives. -/
def TendstoAt (l : Filter P) (M : P → Set V) (M₀ : Set V) (x : V) : Prop :=
  ∃ Θ : P → V → V, TendstoJets ⊤ l Θ id x ∧
    ∀ᶠ z : P × V in l ×ˢ 𝓝 x, z.2 ∈ M z.1 ↔ Θ z.1 z.2 ∈ M₀

/-- The constant family. -/
theorem tendstoAt_const (l : Filter P) : TendstoAt l (fun _ => M₀) M₀ x :=
  ⟨fun _ => id, .const contDiff_id x, .of_forall fun _ => Iff.rfl⟩

/-- Sets that tend to a closed set leave the points outside. -/
theorem TendstoAt.eventually_notMem (h : TendstoAt l M M₀ x) (hx : x ∉ closure M₀) :
    ∀ᶠ z : P × V in l ×ˢ 𝓝 x, z.2 ∉ M z.1 := by
  obtain ⟨Θ, hΘ, hM⟩ := h
  filter_upwards [hM, hΘ.tendsto_apply.eventually (isClosed_closure.isOpen_compl.mem_nhds hx)]
    with z hz hz' h
  exact hz' (subset_closure (hz.1 h))

/-- Sets that leave a point tend there to each closed set that does not contain it. -/
theorem tendstoAt_of_eventually_notMem (h : ∀ᶠ z : P × V in l ×ˢ 𝓝 x, z.2 ∉ M z.1)
    (hx : x ∉ closure M₀) : TendstoAt l M M₀ x := by
  refine ⟨fun _ => id, .const contDiff_id x, ?_⟩
  filter_upwards [h, tendsto_snd.eventually (isClosed_closure.isOpen_compl.mem_nhds hx)]
    with z hz hz'
  exact iff_of_false hz fun h => hz' (subset_closure h)

/-- The preimages under maps that tend to the identity have the same limit. -/
theorem TendstoAt.preimage (h : TendstoAt l M M₀ x) {Φ : P → V → V}
    (hΦ : TendstoJets ⊤ l Φ id x) : TendstoAt l (fun q => Φ q ⁻¹' M q) M₀ x := by
  obtain ⟨Θ, hΘ, hM⟩ := h
  refine ⟨fun q => Θ q ∘ Φ q, hΘ.comp hΦ, ?_⟩
  exact (tendsto_fst.prodMk hΦ.tendsto_apply).eventually hM

/-- A projection is injective on the tangent spaces of a graph over it. -/
theorem eq_zero_of_graph [FiniteDimensional ℝ V] {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {π : V →L[ℝ] A} {σ : A → V} (hM₀ : IsSubmanifold d M₀) (hx : x ∈ M₀)
    (hσ : DifferentiableAt ℝ σ (π x)) (h : ∀ᶠ y in 𝓝 x, y ∈ M₀ → y = σ (π y)) {v : V}
    (hv : v ∈ tangentSpace M₀ x) (h0 : π v = 0) : v = 0 := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨c, g, -, hg⟩ := hM₀ x hx
  rw [tangentSpace_eq_ker hg hx] at hv
  obtain ⟨γ, hγ, hγ0, hγM⟩ := hg.exists_curve hx hv
  have hγσ : γ =ᶠ[𝓝 0] fun t => σ (π (γ t)) := by
    filter_upwards [hγM, (hγ0 ▸ hγ.continuousAt.tendsto).eventually h] with t ht ht'
    exact ht' ht
  have hσ' : HasFDerivAt σ (fderiv ℝ σ (π x)) (π (γ 0)) := by
    rw [hγ0]
    exact hσ.hasFDerivAt
  have h2 := (hσ'.comp_hasDerivAt 0 (π.hasFDerivAt.comp_hasDerivAt 0 hγ)).congr_of_eventuallyEq hγσ
  rw [hγ.unique h2, h0, map_zero]

/-- **Sets near a submanifold are graphs**: for a linear map `π` that is injective on the tangent
space of the `d`-dimensional submanifold `M₀` at `x`, with values in a space of dimension `d`, the
sets `M q` near `x` have one point `H q a` over each `a`, and `H q` tends to the parametrisation `σ`
of `M₀` with all derivatives. -/
theorem TendstoAt.exists_graph [FiniteDimensional ℝ V] {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [FiniteDimensional ℝ A] (h : TendstoAt l M M₀ x) (hM₀ : IsSubmanifold d M₀)
    (hx : x ∈ M₀) (π : V →L[ℝ] A) (hA : Module.finrank ℝ A = d)
    (hπ : ∀ v ∈ tangentSpace M₀ x, π v = 0 → v = 0) :
    ∃ (H : P → A → V) (σ : A → V), TendstoJets ⊤ l H σ (π x) ∧ σ (π x) = x ∧
      (∀ᶠ a in 𝓝 (π x), π (σ a) = a) ∧ (∀ᶠ y in 𝓝 x, y ∈ M₀ ↔ y = σ (π y)) ∧
      (∀ᶠ z : P × A in l ×ˢ 𝓝 (π x), π (H z.1 z.2) = z.2) ∧
        ∀ᶠ z : P × V in l ×ˢ 𝓝 x, z.2 ∈ M z.1 ↔ z.2 = H z.1 (π z.2) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨Θ, hΘ, hM⟩ := h
  obtain ⟨c, g, hc, hg⟩ := hM₀ x hx
  have hg0 : g x = 0 := hg.apply_eq_zero hx
  have hT : TendstoJets ⊤ l (fun q y => (π y, g (Θ q y))) (fun y => (π y, g y)) x :=
    (TendstoJets.const π.contDiff x).prodMk ((TendstoJets.const hg.1 (id x)).comp hΘ)
  have hd : HasFDerivAt (fun y => (π y, g y)) (π.prod (fderiv ℝ g x)) x :=
    π.hasFDerivAt.prodMk (hg.differentiableAt x).hasFDerivAt
  have hinv : (fderiv ℝ (fun y => (π y, g y)) x).IsInvertible := by
    rw [hd.fderiv]
    have hi : Function.Injective (π.prod (fderiv ℝ g x)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
      exact hπ v (by rw [tangentSpace_eq_ker hg hx]; exact hv.2) hv.1
    have hf : Module.finrank ℝ V = Module.finrank ℝ (A × (Fin c → ℝ)) := by
      rw [Module.finrank_prod, Module.finrank_fin_fun, hA, ← hc, add_comm]
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hi hf).toContinuousLinearEquiv, rfl⟩
  obtain ⟨s, t, hs, ht, hts, hst, hs1, hs2⟩ := hT.exists_inverse le_top hinv
  simp only [hg0] at hs ht hst hs2
  obtain ⟨-, -, O, hO, hxO, hMO⟩ := id hg
  have hzero (y : V) (hy : y ∈ O) : y ∈ M₀ ↔ g y = 0 := by
    have := Set.ext_iff.1 hMO y
    simpa [hy] using this
  have hι : ContDiff ℝ ∞ fun a : A => (a, (0 : Fin c → ℝ)) := by fun_prop
  have hιx : Tendsto (fun a : A => (a, (0 : Fin c → ℝ))) (𝓝 (π x)) (𝓝 (π x, 0)) :=
    hι.continuous.continuousAt
  refine ⟨fun q a => s q (a, 0), fun a => t (a, 0),
    TendstoJets.comp (f := fun _ a => (a, (0 : Fin c → ℝ))) hs (.const hι (π x)), ht,
    (hιx.eventually hst).mono fun a ha => congrArg Prod.fst ha, ?_,
    ((tendsto_fst.prodMk (hιx.comp tendsto_snd)).eventually hs2).mono fun z hz =>
      congrArg Prod.fst hz, ?_⟩
  · filter_upwards [hO.mem_nhds hxO, hts, (hιx.comp π.continuous.continuousAt).eventually hst]
      with y hy hy' hy''
    rw [hzero y hy]
    exact ⟨fun h => by rw [← h, hy'], fun h => by rw [h]; exact congrArg Prod.snd hy''⟩
  · filter_upwards [hM, hΘ.tendsto_apply.eventually (hO.mem_nhds hxO), hs1,
      (tendsto_fst.prodMk ((hιx.comp π.continuous.continuousAt).comp tendsto_snd)).eventually hs2]
      with z hz hz' hz1 hz2
    rw [hz, hzero _ hz']
    exact ⟨fun h => by rw [← h, hz1], fun h => by
      have := congrArg Prod.snd hz2
      simp only [Function.comp_apply, ← h] at this
      exact this⟩

/-- Sets that are graphs of functions which tend to a parametrisation of `M₀` tend to `M₀`. -/
theorem tendstoAt_of_graph {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {π : V →L[ℝ] A}
    {H : P → A → V} {σ : A → V} (hH : TendstoJets ⊤ l H σ (π x))
    (hπσ : ∀ᶠ a in 𝓝 (π x), π (σ a) = a) (hM₀ : ∀ᶠ y in 𝓝 x, y ∈ M₀ ↔ y = σ (π y))
    (hπH : ∀ᶠ z : P × A in l ×ˢ 𝓝 (π x), π (H z.1 z.2) = z.2)
    (hM : ∀ᶠ z : P × V in l ×ˢ 𝓝 x, z.2 ∈ M z.1 ↔ z.2 = H z.1 (π z.2)) : TendstoAt l M M₀ x := by
  have hπ : TendstoJets ⊤ l (fun _ => π) π x := .const π.contDiff x
  have hd : ContDiff ℝ ∞ fun w : V × V × V => w.1 - w.2.1 + w.2.2 := by fun_prop
  have h3 : TendstoJets ⊤ l (fun q y => (y, H q (π y), σ (π y)))
      (fun y => (y, σ (π y), σ (π y))) x :=
    (TendstoJets.const contDiff_id x).prodMk ((hH.comp hπ).prodMk (hH.limit.comp hπ))
  have hΘ : TendstoJets ⊤ l (fun q y => y - H q (π y) + σ (π y)) id x :=
    (TendstoJets.comp (.const hd _) h3).congr
      (.of_forall fun _ => rfl) (.of_forall fun y => sub_add_cancel y _)
  refine ⟨_, hΘ, ?_⟩
  have hπx := (π.continuous.tendsto x).comp (tendsto_snd (f := l) (g := 𝓝 x))
  filter_upwards [hM, hΘ.tendsto_apply.eventually hM₀, hπx.eventually hπσ,
    (tendsto_fst.prodMk hπx).eventually hπH] with z hz hz₀ hz₁ hz₂
  simp only [Function.comp_apply] at hz₁ hz₂
  rw [hz, hz₀, map_add, map_sub, hz₁, hz₂, sub_self, zero_add, add_eq_right, sub_eq_zero]

section Map

variable {P' : Type*} {l' : Filter P'} {u : P' → P}

theorem prod_le_map_prodMap {α : Type*} (hl : l ≤ l'.map u) (f : Filter α) :
    l ×ˢ f ≤ (l' ×ˢ f).map (Prod.map u id) := by
  rw [← Filter.prod_map_map_eq', map_id]
  exact prod_mono hl le_rfl

theorem TendstoJets.of_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {f : P → E → F} {g : E → F} {x : E}
    (hl : l ≤ l'.map u) (h : TendstoJets n l' (fun z => f (u z)) g x) : TendstoJets n l f g x :=
  have hle := prod_le_map_prodMap hl (𝓝 x)
  ⟨h.contDiffAt, hle h.eventually_contDiffAt, fun k hk =>
    (tendsto_map'_iff.2 (h.tendsto k hk)).mono_left hle⟩

/-- Sets tend to a submanifold along a filter of parameters when they do so along a filter with a
larger image. -/
theorem TendstoAt.of_map [FiniteDimensional ℝ V] (hM₀ : IsSubmanifold d M₀) (hx : x ∈ M₀)
    (hl : l ≤ l'.map u) (h : TendstoAt l' (fun z => M (u z)) M₀ x) : TendstoAt l M M₀ x := by
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient
    (tangentSpace M₀ x).closed_of_finiteDimensional
  obtain ⟨H', σ, hH', hσ, hπσ, hσM, hπH, hM⟩ := h.exists_graph hM₀ hx π
    (finrank_tangentSpace hM₀ hx) fun v hv h0 => by simpa [h0] using (hπ ⟨v, hv⟩).symm
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 hM
  let H (q : P) (a : tangentSpace M₀ x) : V :=
    open Classical in if h : ∃ y, pb y ∧ π y = a ∧ y ∈ M q then h.choose else x
  have hH : ∀ᶠ z : P' × tangentSpace M₀ x in l' ×ˢ 𝓝 (π x), H' z.1 z.2 = H (u z.1) z.2 := by
    filter_upwards [tendsto_fst.eventually ha, hπH,
      hH'.tendsto_apply.eventually (by rw [hσ]; exact hb)] with z hz hz₁ hz₂
    have h : ∃ y, pb y ∧ π y = z.2 ∧ y ∈ M (u z.1) := ⟨_, hz₂, hz₁, (hab hz hz₂).2 (by rw [hz₁])⟩
    have h' : H (u z.1) z.2 = h.choose := dif_pos h
    refine (h'.trans ((hab hz h.choose_spec.1).1 h.choose_spec.2.2 |>.trans ?_)).symm
    exact congrArg (H' z.1) h.choose_spec.2.1
  refine tendstoAt_of_graph (.of_map hl (hH'.congr hH .rfl)) hπσ hσM
    (prod_le_map_prodMap hl _ (eventually_map.2 ?_))
    (prod_le_map_prodMap hl _ (eventually_map.2 ?_))
  · filter_upwards [hH, hπH] with z hz hz'
    exact hz ▸ hz'
  · filter_upwards [hM, (tendsto_fst.prodMk
      ((π.continuous.tendsto x).comp tendsto_snd)).eventually hH] with z hz hz'
    exact hz'.symm ▸ hz

end Map

end Published2.ManifoldSpace
