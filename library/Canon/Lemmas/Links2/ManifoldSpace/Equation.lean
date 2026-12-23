import Canon.Lemmas.Links2.ManifoldSpace.Family
import Canon.Lemmas.Links2.ManifoldSpace.Limit
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Continuous families as families with limits

A family of submanifolds is continuous exactly when its members tend, near each parameter `p` and
each point, to the member `M p`.

## Main results

* `Published2.ManifoldSpace.tendstoAt_of_equation`: sets whose equations converge.
* `Published2.ManifoldSpace.IsContinuousFamily.tendstoAt`: the members of a continuous family.
* `Published2.ManifoldSpace.isContinuousFamily_of_tendstoAt`: families with limits are continuous.
-/

open Set Filter HigherBord
open scoped ContDiff Topology

namespace Published2.ManifoldSpace

variable {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {d : ℕ}
  {M : P → Set V} {M₀ : Set V} {x : V}

/-- Sets cut out by equations that tend to a regular equation of `M₀` tend to `M₀`. -/
theorem tendstoAt_of_equation [FiniteDimensional ℝ V] {c : ℕ} {f : P → V → Fin c → ℝ}
    {g : V → Fin c → ℝ} (hf : TendstoJets ⊤ l f g x) (hg : Function.Surjective (fderiv ℝ g x))
    (hM₀ : ∀ᶠ y in 𝓝 x, y ∈ M₀ ↔ g y = 0)
    (hM : ∀ᶠ z : P × V in l ×ˢ 𝓝 x, z.2 ∈ M z.1 ↔ f z.1 z.2 = 0) : TendstoAt l M M₀ x := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient
    (LinearMap.ker (fderiv ℝ g x : V →ₗ[ℝ] Fin c → ℝ)).closed_of_finiteDimensional
  have hπ' : TendstoJets ⊤ l (fun _ => π) π x := .const π.contDiff x
  have hT : TendstoJets ⊤ l (fun q y => (π y, f q y)) (fun y => (π y, g y)) x := hπ'.prodMk hf
  have hd : HasFDerivAt (fun y => (π y, g y)) (π.prod (fderiv ℝ g x)) x :=
    π.hasFDerivAt.prodMk (hf.contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hinv : (fderiv ℝ (fun y => (π y, g y)) x).IsInvertible := by
    rw [hd.fderiv]
    have hi : Function.Injective (π.prod (fderiv ℝ g x)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
      exact congrArg Subtype.val ((hπ ⟨v, hv.2⟩).symm.trans hv.1)
    have hf : Module.finrank ℝ V = Module.finrank ℝ
        (LinearMap.ker (fderiv ℝ g x : V →ₗ[ℝ] Fin c → ℝ) × (Fin c → ℝ)) := by
      rw [Module.finrank_prod, ← (fderiv ℝ g x : V →ₗ[ℝ] Fin c → ℝ).finrank_range_add_finrank_ker,
        LinearMap.range_eq_top.2 hg, finrank_top, add_comm]
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hi hf).toContinuousLinearEquiv, rfl⟩
  obtain ⟨_, t, ht, -, hts, hst, -, -⟩ := (hπ'.prodMk hf.limit).exists_inverse le_top hinv
  have hΘ : TendstoJets ⊤ l (fun q y => t (π y, f q y)) id x :=
    (TendstoJets.comp (g := fun y => (π y, g y)) ht.limit hT).congr (.of_forall fun _ => rfl) hts
  refine ⟨_, hΘ, ?_⟩
  filter_upwards [hM, hΘ.tendsto_apply.eventually hM₀, hT.tendsto_apply.eventually hst]
    with z hz hz₀ hz'
  have h2 : g (t (π z.2, f z.1 z.2)) = f z.1 z.2 := congrArg Prod.snd hz'
  rw [hz, hz₀, h2]

/-- The members of a continuous family tend to the member at each parameter. -/
theorem IsContinuousFamily.tendstoAt [TopologicalSpace P] [FiniteDimensional ℝ V] {U : Set V}
    (h : IsContinuousFamily ⊤ d U M) (p : P) (hx : x ∈ U) : TendstoAt (𝓝 p) M (M p) x := by
  by_cases hxM : x ∈ M p
  · obtain ⟨c, f, -, hf, hfs, N, hN, hM, hfN⟩ := h.exists_equation p x hxM
    refine tendstoAt_of_equation (f := f) (g := f p)
      ⟨.of_forall fun y => (hf p).contDiffAt, .of_forall fun z => (hf z.1).contDiffAt,
        fun k hk => ?_⟩ hfs ?_ ?_
    · rw [← nhds_prod_eq]
      exact ((hfN k hk).continuousAt hN).tendsto
    · have hc : Continuous fun y : V => (p, y) := by fun_prop
      filter_upwards [hc.continuousAt.preimage_mem_nhds hN] with y hy
      exact hM _ hy
    · rw [← nhds_prod_eq]
      filter_upwards [hN] with z hz
      exact hM z hz
  · have hcl : (p, x) ∉ closure {z : P × V | z.2 ∈ M z.1} := fun h' =>
      hxM (h.mem_of_mem_closure _ h' hx)
    have hev : ∀ᶠ z : P × V in 𝓝 p ×ˢ 𝓝 x, z.2 ∉ M z.1 := by
      rw [← nhds_prod_eq]
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with z hz hzM
      exact hz (subset_closure hzM)
    refine tendstoAt_of_eventually_notMem hev fun hxc => ?_
    have hc : Continuous fun y : V => (p, y) := by fun_prop
    exact hcl (map_mem_closure hc hxc fun y hy => hy)

theorem eventually_of_eventually_prod {α β : Type*} [TopologicalSpace α] {a : α} {f : Filter β}
    {p : α × β → Prop} (h : ∀ᶠ z in 𝓝 a ×ˢ f, p z) : ∀ᶠ b in f, p (a, b) := by
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 h
  exact hb.mono fun b hb => hab ha.self_of_nhds hb

/-- The limit at a parameter of functions with all derivatives is the function there. -/
theorem TendstoJets.self [TopologicalSpace P] {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {p : P} {f : P → E → F}
    {g : E → F} {x : E} (h : TendstoJets n (𝓝 p) f g x) : TendstoJets n (𝓝 p) f (f p) x := by
  refine ⟨eventually_of_eventually_prod h.eventually_contDiffAt, h.eventually_contDiffAt,
    fun k hk => ?_⟩
  have ht := h.tendsto k hk
  rw [← nhds_prod_eq] at ht ⊢
  exact (continuousAt_of_tendsto_nhds ht).tendsto

/-- Near each of its points a member of a family with limits lies in a family of graphs that vary
continuously with all derivatives. -/
theorem exists_section [TopologicalSpace P] [FiniteDimensional ℝ V] {U : Set V}
    (hM : ∀ p, M p ⊆ U ∧ IsSubmanifold d (M p)) (h : ∀ p, ∀ x ∈ U, TendstoAt (𝓝 p) M (M p) x)
    {p : P} (hx : x ∈ M p) {π : V →L[ℝ] tangentSpace (M p) x}
    (hπ : ∀ v : tangentSpace (M p) x, π v = v) :
    ∃ H : P → tangentSpace (M p) x → V, H p (π x) = x ∧
      (∀ᶠ z : P × tangentSpace (M p) x in 𝓝 (p, π x), π (H z.1 z.2) = z.2 ∧
        TendstoJets ⊤ (𝓝 z.1) H (H z.1) z.2) ∧
        ∀ᶠ z : P × V in 𝓝 (p, x), z.2 ∈ M z.1 ↔ z.2 = H z.1 (π z.2) := by
  have hd := finrank_tangentSpace (hM p).2 hx
  obtain ⟨H, σ, hH, hσ, hπσ, -, hπH, hHM⟩ := (h p x ((hM p).1 hx)).exists_graph (hM p).2 hx π hd
    fun v hv h0 => by simpa [h0] using (hπ ⟨v, hv⟩).symm
  have hHx : Tendsto (fun z : P × tangentSpace (M p) x => (z.1, H z.1 z.2)) (𝓝 (p, π x))
      (𝓝 (p, x)) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact tendsto_fst.prodMk (by simpa only [hσ] using hH.tendsto_apply)
  have hHc := hH.eventually_contDiffAt
  rw [← nhds_prod_eq] at hπH hHM hHc
  refine ⟨H, (hHM.self_of_nhds.1 hx).symm, ?_, hHM⟩
  filter_upwards [hπH.eventually_nhds, hHx.eventually hHM.eventually_nhds, hHc]
    with ⟨q, a⟩ hz hz' hzc
  have hπa : π (H q a) = a := hz.self_of_nhds
  refine ⟨hπa, ?_⟩
  have hy : H q a ∈ M q := hz'.self_of_nhds.2 (by rw [hπa])
  have hHq : ∀ᶠ w : P × V in 𝓝 q ×ˢ 𝓝 (H q a), w.2 ∈ M w.1 ↔ w.2 = H w.1 (π w.2) := by
    rwa [← nhds_prod_eq]
  obtain ⟨H', σ', hH', hσ', -, -, hπH', hHM'⟩ :=
    (h q _ ((hM q).1 hy)).exists_graph (hM q).2 hy π hd fun v => eq_zero_of_graph (hM q).2 hy
      (by rw [hπa]; exact hzc.differentiableAt (by simp))
      ((eventually_of_eventually_prod hHq).mono fun y hy' => hy'.1)
  rw [hπa] at hH' hσ' hπH'
  refine (hH'.congr ?_ .rfl).self
  have hw := tendsto_fst.prodMk (hσ' ▸ hH'.tendsto_apply)
  filter_upwards [hπH', hw.eventually hHM', hw.eventually hHq] with w h1 h2 h3
  rw [h1] at h2 h3
  exact h3.1 (h2.2 rfl)

/-- Families of submanifolds with limits are continuous. -/
theorem isContinuousFamily_of_tendstoAt [TopologicalSpace P] [FiniteDimensional ℝ V] {U : Set V}
    (hM : ∀ p, M p ⊆ U ∧ closure (M p) ∩ U ⊆ M p ∧ IsSubmanifold d (M p))
    (h : ∀ p, ∀ x ∈ U, TendstoAt (𝓝 p) M (M p) x) : IsContinuousFamily ⊤ d U M where
  subset p := (hM p).1
  mem_of_mem_closure := by
    intro z hz hzU
    by_contra hzM
    have h1 := (h z.1 z.2 hzU).eventually_notMem fun hc => hzM ((hM z.1).2.1 ⟨hc, hzU⟩)
    rw [← nhds_prod_eq] at h1
    obtain ⟨w, hw, hwM⟩ := mem_closure_iff_nhds.1 hz _ h1
    exact hw hwM
  exists_equation p x hx := by
    have : CompleteSpace V := FiniteDimensional.complete ℝ V
    obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient
      (tangentSpace (M p) x).closed_of_finiteDimensional
    obtain ⟨H, hHx, hH, hHM⟩ := exists_section (fun p => ⟨(hM p).1, (hM p).2.2⟩) h hx hπ
    obtain ⟨c, g, hc, hg⟩ := (hM p).2.2 x hx
    let ρ := fderiv ℝ g x
    have hi (v : V) (h1 : π v = 0) (h2 : ρ v = 0) : v = 0 := by
      have hv : v ∈ tangentSpace (M p) x := by rw [tangentSpace_eq_ker hg hx]; exact h2
      exact congrArg Subtype.val ((hπ ⟨v, hv⟩).symm.trans h1)
    rw [nhds_prod_eq] at hH
    obtain ⟨⟨Q, r⟩, ⟨⟨hpQ, hQ⟩, hr⟩, hQr⟩ := ((nhds_basis_opens p).prod
      (Metric.nhds_basis_ball (x := π x))).eventually_iff.1 hH
    replace hQr {q : P} (hq : q ∈ Q) {a : tangentSpace (M p) x} (ha : a ∈ Metric.ball (π x) r) :
        π (H q a) = a ∧ TendstoJets ⊤ (𝓝 q) H (H q) a := hQr (x := (q, a)) ⟨hq, ha⟩
    let χ : ContDiffBump (π x) := ⟨r / 4, r / 2, by positivity, by linarith⟩
    let f (q : P) (y : V) : Fin c → ℝ :=
      open Classical in if q ∈ Q then ρ (y - χ (π y) • H q (π y)) else 0
    have hf (q : P) : ContDiff ℝ ∞ (f q) := by
      by_cases hq : q ∈ Q
      · have hχ : ContDiff ℝ ∞ fun a => χ a • H q a := by
          refine contDiff_iff_contDiffAt.2 fun a => ?_
          by_cases ha : a ∈ Metric.ball (π x) r
          · exact χ.contDiffAt.smul (hQr hq ha).2.contDiffAt.self_of_nhds
          · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
            have ha' : a ∉ tsupport χ := fun h' => ha (by
              rw [χ.tsupport_eq] at h'
              exact Metric.closedBall_subset_ball (by simp only [χ]; linarith) h')
            filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds ha'] with b hb
            rw [image_eq_zero_of_notMem_tsupport hb, zero_smul]
        simp only [f, hq, if_true]
        exact ρ.contDiff.comp (contDiff_id.sub (hχ.comp π.contDiff))
      · simp only [f, hq, if_false]
        exact contDiff_const
    have hfH {q : P} (hq : q ∈ Q) {y : V} (hy : π y ∈ Metric.ball (π x) (r / 4)) :
        f q y = ρ (y - H q (π y)) := by
      have : χ (π y) = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      simp only [f, hq, if_true, this, one_smul]
    have hr4 : 0 < r / 4 := by positivity
    have hr4' : r / 4 < r := by linarith
    refine ⟨c, f, hc, hf, fun w => ?_, {z | z.1 ∈ Q ∧ π z.2 ∈ Metric.ball (π x) (r / 4) ∧
      (z.2 ∈ M z.1 ↔ z.2 = H z.1 (π z.2))}, ?_, fun z ⟨hzQ, hzr, hz⟩ => ?_,
      fun k _ z ⟨hzQ, hzr, _⟩ => ContinuousAt.continuousWithinAt ?_⟩
    · have hs : Function.Surjective (π.prod ρ) := by
        refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := (π.prod ρ).toLinearMap) ?_).1 ?_
        · rw [Module.finrank_prod, Module.finrank_fin_fun, finrank_tangentSpace (hM p).2.2 hx,
            ← hc, add_comm]
        · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
          exact hi v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
      obtain ⟨v, hv⟩ := hs (0, w)
      have h1 : π v = 0 := congrArg Prod.fst hv
      have h2 : ρ v = w := congrArg Prod.snd hv
      have hH' := ((hQr hpQ (Metric.mem_ball_self hr)).2.contDiffAt.self_of_nhds.differentiableAt
        (by simp)).hasFDerivAt.comp x π.hasFDerivAt
      have hfp : f p =ᶠ[𝓝 x] ρ ∘ (id - H p ∘ π) := by
        filter_upwards [π.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr4)]
          with y hy
        exact hfH hpQ hy
      have hd := (ρ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub hH')).congr_of_eventuallyEq hfp
      exact ⟨v, by simp [hd.fderiv, h1, h2]⟩
    · filter_upwards [continuousAt_fst.preimage_mem_nhds (hQ.mem_nhds hpQ),
        (π.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds
          (Metric.ball_mem_nhds _ hr4), hHM] with z h1 h2 h3
      exact ⟨h1, h2, h3⟩
    · rw [hz, hfH hzQ hzr]
      refine ⟨fun h => by rw [← h, sub_self, map_zero], fun h => sub_eq_zero.1 (hi _ ?_ h)⟩
      rw [map_sub, (hQr hzQ (Metric.ball_subset_ball hr4'.le hzr)).1, sub_self]
    · have hm : ContDiff ℝ ∞ fun w : V × V => ρ (w.1 - w.2) := by fun_prop
      have h1 : TendstoJets ⊤ (𝓝 z.1) (fun q y => (y, H q (π y))) (fun y => (y, H z.1 (π y))) z.2 :=
        (TendstoJets.const contDiff_id z.2).prodMk (TendstoJets.comp
          (hQr hzQ (Metric.ball_subset_ball hr4'.le hzr)).2 (.const π.contDiff z.2))
      have h2 : TendstoJets ⊤ (𝓝 z.1) f _ z.2 := (TendstoJets.comp (.const hm _) h1).congr (by
        filter_upwards [tendsto_fst.eventually (hQ.mem_nhds hzQ), tendsto_snd.eventually
          (π.continuous.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hzr))]
          with w hw hw'
        exact (hfH hw hw').symm) .rfl
      have h3 := h2.tendsto k le_top
      rw [← nhds_prod_eq] at h3
      exact continuousAt_of_tendsto_nhds h3

end Published2.ManifoldSpace
