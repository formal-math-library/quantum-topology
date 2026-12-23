/-
Differentials with given simple poles on a compact Riemann surface.
-/
import Canon.Geometry.Manifold.RiemannSurface.RegularForms
import Canon.Lemmas.FurtherTheory.RiemannRelations.DualForm
import Canon.Lemmas.FurtherTheory.RiemannRelations.PolarForm
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension

/-!
# Differentials with given simple poles

Two points `P` and `Q` of a component of a compact Riemann surface have a smooth function `f` with a
simple zero at `P`, a simple pole at `Q` and no other, whose logarithmic `∂̄` is the conjugate of a
holomorphic differential.  Then the logarithmic `∂` of `f` is a differential with simple poles at
`P` and `Q`, of residues `1` and `-1`.  So there are differentials with given residues at finitely
many points as soon as these add up to zero over each component.

## Main definitions

* `RiemannSurface.HasPoles`: the differentials with given residues.

## Main results

* `RiemannSurface.exists_hasPoles`: their existence.
-/

open Filter Set Topology StableMappingClass.Moduli CurveField.Complex
open scoped Manifold ComplexConjugate

noncomputable section

namespace RiemannSurface

/-- A function of the plane that is a power of the coordinate times a smooth function without zero,
whose logarithmic `∂̄` is the conjugate of a holomorphic function, has a logarithmic `∂` with at
most a simple pole. -/
theorem exists_wirtinger_div_eq {n : ℤ} {F ψ : ℂ → ℂ} {z₀ : ℂ} (hψ : AnalyticAt ℂ ψ z₀)
    (h : IsLocalSolution n F (fun z => conj (ψ z)) z₀) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G z₀ ∧ ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℝ F z ∧
      wirtinger F z / F z = n / (z - z₀) + G z := by
  obtain ⟨g, hg0, hgs, hgb, hgF⟩ := h
  set u : ℂ → ℂ := Complex.log ∘ fun z => (g z₀)⁻¹ * g z
  have hcont : Tendsto (fun z => (g z₀)⁻¹ * g z) (𝓝 z₀) (𝓝 1) := by
    have := hgs.continuousAt.tendsto.const_mul (g z₀)⁻¹
    rwa [inv_mul_cancel₀ hg0] at this
  have hu : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ u z ∧ wirtinger u z = wirtinger g z / g z ∧
      wirtingerBar u z = conj (ψ z) := by
    filter_upwards [hcont.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane),
      eventually_differentiableAt hgs, hgb, hgs.continuousAt.eventually_ne hg0] with z h1 h2 h3 h4
    have h5 := Complex.hasDerivAt_log h1
    have h6 := h2.const_mul (g z₀)⁻¹
    have h7 := wirtinger_comp (g := fun z => (g z₀)⁻¹ * g z)
      (h5.differentiableAt.restrictScalars ℝ) h6
    rw [(wirtinger_const_mul (g z₀)⁻¹ h2).1, (wirtinger_const_mul (g z₀)⁻¹ h2).2,
      (wirtinger_of_differentiableAt h5.differentiableAt).1,
      (wirtinger_of_differentiableAt h5.differentiableAt).2, h5.deriv, h3] at h7
    refine ⟨(h5.differentiableAt.restrictScalars ℝ).comp z h6, h7.1.trans ?_, h7.2.trans ?_⟩ <;>
    · field_simp
      ring
  refine ⟨wirtinger u, FurtherTheory.RiemannRelations.analyticAt_wirtinger (θ := fun z => -ψ z)
    hψ.neg (hu.mono fun z h => ⟨h.1, by rw [h.2.2, map_neg, neg_neg]⟩), ?_⟩
  filter_upwards [eventually_nhdsNE_eventually_nhds_iff.2 hgF, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds hu, mem_nhdsWithin_of_mem_nhds (eventually_differentiableAt hgs),
    mem_nhdsWithin_of_mem_nhds (hgs.continuousAt.eventually_ne hg0)] with z h1 h2 h3 h4 h5
  have h6 : z - z₀ ≠ 0 := sub_ne_zero.2 h2
  have h7 : HasDerivAt (fun w => (w - z₀) ^ n) (n * (z - z₀) ^ (n - 1)) z := by
    simpa using (hasDerivAt_zpow n (z - z₀) (.inl h6)).comp_sub_const z z₀
  have h8 := h7.differentiableAt.restrictScalars ℝ
  refine ⟨(h8.mul h4).congr_of_eventuallyEq h1, ?_⟩
  rw [(wirtinger_congr h1).1, h1.self_of_nhds, (wirtinger_mul h8 h4).1,
    (wirtinger_of_differentiableAt h7.differentiableAt).1, h7.deriv, h3.2.1, zpow_sub_one₀ h6]
  have h9 : (z - z₀) ^ n ≠ 0 := zpow_ne_zero _ h6
  field_simp

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The coefficients `ω` are those of a differential that is holomorphic off the set `S` and has at
the points of `S` at most simple poles, with the residues `a`. -/
structure HasPoles (ω : atlas ℂ X → ℂ → ℂ) (S : Set X) (a : X → ℂ) : Prop where
  /-- The differential; its coefficients are set to `0` at the points of `S`. -/
  isForm : ∀ e e' : atlas ℂ X, DifferentiableOn ℂ (ω e) (e.1.target ∩ e.1.symm ⁻¹' Sᶜ) ∧
    EqOn (ω e) 0 (e.1.target ∩ e.1.symm ⁻¹' Sᶜ)ᶜ ∧ ∀ z ∈ (e'.1.symm.trans e.1).source,
      ω e' z = ω e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z
  /-- The residues. -/
  hasSimpleResidue : ∀ x ∈ S, HasSimpleResidue ω x (a x)

/-- Linear combinations of differentials with simple poles. -/
theorem HasPoles.sum {ι : Type*} {s : Finset ι} {ω : ι → atlas ℂ X → ℂ → ℂ} {S : Set X}
    {a : ι → X → ℂ} (c : ι → ℂ) (h : ∀ i ∈ s, HasPoles (ω i) S (a i)) :
    HasPoles (∑ i ∈ s, c i • ω i) S (∑ i ∈ s, c i • a i) := by
  have hs : ∀ (e : atlas ℂ X) (z : ℂ), (∑ i ∈ s, c i • ω i) e z = ∑ i ∈ s, c i * ω i e z :=
    fun e z => by simp
  refine ⟨fun e e' => ⟨?_, fun z hz => ?_, fun z hz => ?_⟩, fun x hx => ?_⟩
  · exact (DifferentiableOn.fun_sum fun i hi => ((h i hi).isForm e e').1.const_mul (c i)).congr
      fun z _ => hs e z
  · rw [hs]
    exact Finset.sum_eq_zero fun i hi => by rw [((h i hi).isForm e e').2.1 hz]; simp
  · rw [hs, hs, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [((h i hi).isForm e e').2.2 z hz, mul_assoc]
  · have := tendsto_finsetSum s fun i hi => ((h i hi).hasSimpleResidue x hx).const_mul (c i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine this.congr fun z => ?_
    rw [hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

variable [RiemannSurface X]

/-- Coefficients that transform as those of a differential next to each point, and have no poles on
an open set, are those of a differential on the set wherever they are continuous. -/
theorem exists_isForm {U : Set X} (hU : IsOpen U) {u : atlas ℂ X → ℂ → ℂ}
    (hu : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target ∩ e.1.symm ⁻¹' U, ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧
      u e =ᶠ[𝓝[≠] z] G)
    (ht : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source, ∀ᶠ w in 𝓝[≠] z,
      u e' w = u e ((e'.1.symm.trans e.1) w) * deriv (e'.1.symm.trans e.1) w) :
    ∃ ω : atlas ℂ X → ℂ → ℂ, (∀ e e' : atlas ℂ X,
      DifferentiableOn ℂ (ω e) (e.1.target ∩ e.1.symm ⁻¹' U) ∧
      EqOn (ω e) 0 (e.1.target ∩ e.1.symm ⁻¹' U)ᶜ ∧ ∀ z ∈ (e'.1.symm.trans e.1).source,
        ω e' z = ω e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z) ∧
      ∀ e : atlas ℂ X, ∀ z ∈ e.1.target ∩ e.1.symm ⁻¹' U, ContinuousAt (u e) z → ω e z = u e z := by
  have hopen : ∀ e : atlas ℂ X, IsOpen (e.1.target ∩ e.1.symm ⁻¹' U) := fun e =>
    e.1.isOpen_inter_preimage_symm hU
  have hspec : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target ∩ e.1.symm ⁻¹' U,
      AnalyticAt ℂ (extendedValue (e.1.target ∩ e.1.symm ⁻¹' U) (u e)) z ∧
        extendedValue (e.1.target ∩ e.1.symm ⁻¹' U) (u e) =ᶠ[𝓝[≠] z] u e := fun e z hz =>
    extendedValue_spec (hopen e) (fun z hz => by
      obtain ⟨G, hG, h⟩ := hu e z hz
      exact hG.meromorphicAt.congr h.symm) (fun z hz => by
      obtain ⟨G, hG, h⟩ := hu e z hz
      rw [meromorphicOrderAt_congr h]
      exact hG.meromorphicOrderAt_nonneg) hz
  refine ⟨fun e => extendedValue (e.1.target ∩ e.1.symm ⁻¹' U) (u e), fun e e' =>
    ⟨fun z hz => (hspec e z hz).1.differentiableAt.differentiableWithinAt,
      fun z hz => if_neg hz, fun z hz => ?_⟩, fun e z hz hc => ?_⟩
  · set τ := e'.1.symm.trans e.1
    have h1 : e.1.symm (τ z) = e'.1.symm z := symm_transition e e' hz
    have h2 : z ∈ e'.1.target ∧ τ z ∈ e.1.target := by
      simp only [τ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        mem_inter_iff, mem_preimage, OpenPartialHomeomorph.trans_apply] at hz ⊢
      exact ⟨hz.1, e.1.map_source hz.2⟩
    by_cases hzU : e'.1.symm z ∈ U
    · have hτ : AnalyticAt ℂ τ z :=
        (differentiableOn_transition e e').analyticAt (τ.open_source.mem_nhds hz)
      have hl := hspec e' z ⟨h2.1, hzU⟩
      have hr := hspec e (τ z) ⟨h2.2, by rwa [mem_preimage, h1]⟩
      have hτne : Tendsto τ (𝓝[≠] z) (𝓝[≠] τ z) := tendsto_nhdsWithin_iff.2
        ⟨(τ.continuousAt hz).tendsto.mono_left nhdsWithin_le_nhds, τ.eventually_ne_nhdsWithin hz⟩
      refine tendsto_nhds_unique
        (hl.1.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
        ((((ContinuousAt.comp hr.1.continuousAt hτ.continuousAt).mul
          hτ.deriv.continuousAt).tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))).congr' ?_)
      filter_upwards [hl.2, hτne.eventually hr.2, ht e e' z hz] with w h3 h4 h5
      rw [h3, h5, ← h4]
      rfl
    · beta_reduce
      rw [extendedValue, extendedValue, if_neg fun h => hzU h.2,
        if_neg fun h => hzU (by simpa only [mem_preimage, h1] using h.2), zero_mul]
  · exact (if_pos hz).trans (hc.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

/-- A weak solution of a divisor whose form is the conjugate of a holomorphic form gives a
differential with simple poles whose residues are the divisor. -/
theorem exists_hasPoles_of_isWeakSolution {D : X →₀ ℤ} {f : X → ℂ} {ψ : atlas ℂ X → ℂ → ℂ}
    (hψ : ψ ∈ holomorphicOneForms X) (h : IsWeakSolution D f fun e z => conj (ψ e z))
    {S : Set X} (hS : S.Finite) (hD : ∀ x ∉ S, D x = 0) : ∃ ω, HasPoles ω S fun x => (D x : ℂ) := by
  set u : atlas ℂ X → ℂ → ℂ := fun e w => wirtinger (f ∘ e.1.symm) w / f (e.1.symm w)
  have hloc : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧ ∀ᶠ w in 𝓝[≠] z,
      DifferentiableAt ℝ (f ∘ e.1.symm) w ∧ u e w = D (e.1.symm z) / (w - z) + G w := by
    intro e z hz
    set p := e.1.symm z
    set T := e.1.symm.trans (chartMem p).1
    have hzT : z ∈ T.source := ⟨hz, mem_chart_source ℂ p⟩
    refine exists_wirtinger_div_eq (F := f ∘ e.1.symm)
      ((hψ e e).1.analyticAt (e.1.open_target.mem_nhds hz)) ((h.isLocal p).comp (T := T)
        ((differentiableOn_transition (chartMem p) e).analyticAt (T.open_source.mem_nhds hzT))
        (deriv_transition_ne_zero (chartMem p) e hzT) ?_ ?_)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (T.open_source.mem_nhds hzT)] with w hw
      exact congrArg f (symm_transition (chartMem p) e hw).symm
    · filter_upwards [T.open_source.mem_nhds hzT] with w hw
      rw [(hψ (chartMem p) e).2.2 w hw, map_mul]
  have ht : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source, ∀ᶠ w in 𝓝[≠] z,
      u e' w = u e ((e'.1.symm.trans e.1) w) * deriv (e'.1.symm.trans e.1) w := fun e e' z hz => by
    set τ := e'.1.symm.trans e.1
    have hτz : τ z ∈ e.1.target := by
      simp only [τ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        mem_inter_iff, mem_preimage, OpenPartialHomeomorph.trans_apply] at hz ⊢
      exact e.1.map_source hz.2
    have hτne : Tendsto τ (𝓝[≠] z) (𝓝[≠] τ z) := tendsto_nhdsWithin_iff.2
      ⟨(τ.continuousAt hz).tendsto.mono_left nhdsWithin_le_nhds, τ.eventually_ne_nhdsWithin hz⟩
    obtain ⟨G, -, hGu⟩ := hloc e (τ z) hτz
    filter_upwards [hτne.eventually hGu, mem_nhdsWithin_of_mem_nhds (τ.open_source.mem_nhds hz)]
      with w h1 h2
    have h3 : f ∘ e'.1.symm =ᶠ[𝓝 w] (f ∘ e.1.symm) ∘ τ := by
      filter_upwards [τ.open_source.mem_nhds h2] with v hv
      exact congrArg f (symm_transition e e' hv).symm
    simp only [u]
    rw [(wirtinger_congr h3).1,
      (wirtinger_comp_holomorphic h1.1 (differentiableAt_transition e e' h2)).1,
      symm_transition e e' h2, div_mul_eq_mul_div]
  obtain ⟨ω, hω, hωu⟩ := exists_isForm hS.isClosed.isOpen_compl (fun e z hz => by
    obtain ⟨G, hG, hGu⟩ := hloc e z hz.1
    refine ⟨G, hG, hGu.mono fun w hw => ?_⟩
    rw [hw.2, hD _ hz.2, Int.cast_zero, zero_div, zero_add]) ht
  refine ⟨ω, hω, fun x hx => ?_⟩
  set c := chartAt ℂ x x
  have hc : c ∈ (chartMem x).1.target := mem_chart_target ℂ x
  have hcx : (chartMem x).1.symm c = x := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  obtain ⟨G, hG, hGu⟩ := hloc (chartMem x) c hc
  rw [hcx] at hGu
  refine (tendsto_mul_of_principalPart hG.continuousAt (hGu.mono fun w hw => hw.2)).congr' ?_
  have hSx : (S \ {x})ᶜ ∈ 𝓝 ((chartMem x).1.symm c) := by
    rw [hcx]
    exact hS.sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [eventually_nhdsNE_eventually_nhds_iff.2 (hGu.mono fun w hw => hw.2),
    mem_nhdsWithin_of_mem_nhds hG.eventually_analyticAt,
    mem_nhdsWithin_of_mem_nhds (((chartMem x).1.continuousAt_symm hc).preimage_mem_nhds hSx),
    mem_nhdsWithin_of_mem_nhds ((chartMem x).1.open_target.mem_nhds hc), self_mem_nhdsWithin]
    with w h1 h2 h3 h4 h5
  rw [hωu (chartMem x) w ⟨h4, fun h => h3 ⟨h, fun h6 => h5 ?_⟩⟩]
  · refine ContinuousAt.congr ?_ (EventuallyEq.symm h1)
    exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.2 h5)).add h2.continuousAt
  · exact (chartMem x).1.symm.injOn h4 hc (h6.trans hcx.symm)

variable [CompactSpace X]

/-- **A weak solution changed by a function has an antiholomorphic form.** -/
theorem exists_isWeakSolution_conj {D : X →₀ ℤ} {f : X → ℂ} {σ : atlas ℂ X → ℂ → ℂ}
    (h : IsWeakSolution D f σ) : ∃ f' : X → ℂ, ∃ ψ ∈ holomorphicOneForms X,
      IsWeakSolution D f' fun e z => conj (ψ e z) := by
  obtain ⟨ψ, hψ⟩ := formToDual_surjective (dualPairing X ⟨σ, h.mem⟩)
  have hc := conjForm_mem ψ.2
  obtain ⟨v, hv, hvd⟩ := (exists_dbar_eq_iff (sub_mem hc h.mem)).2 fun θ hθ => by
    rw [sub_eq_add_neg, FurtherTheory.RiemannRelations.formPairing_add_left hc (neg_mem h.mem) hθ,
      FurtherTheory.RiemannRelations.formPairing_neg_left h.mem hθ]
    exact add_neg_eq_zero.2 (LinearMap.congr_fun hψ ⟨θ, hθ⟩)
  have := h.exp_smul hv
  rw [hvd, add_sub_cancel] at this
  exact ⟨_, ψ.1, ψ.2, this⟩

/-- **Differentials with two simple poles** on a component of a compact surface. -/
theorem exists_hasPoles_single_sub_single [DecidableEq X] {S : Set X} (hS : S.Finite) {P Q : X}
    (hP : P ∈ S) (hQ : Q ∈ S) (h : (P : ConnectedComponents X) = Q) :
    ∃ ω, HasPoles ω S (Pi.single P 1 - Pi.single Q 1) := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ X
  have hj : Joined Q P := by
    rw [← mem_pathComponent_iff, pathComponent_eq_connectedComponent]
    exact ConnectedComponents.coe_eq_coe'.1 h
  obtain ⟨f, σ, hf, -⟩ := FurtherTheory.RiemannRelations.exists_isWeakSolution_of_curve
    hj.somePath.continuous_extend isClosed_empty (fun _ => notMem_empty _) 0 1
  rw [Path.extend_one, Path.extend_zero] at hf
  obtain ⟨f', ψ, hψ, hf'⟩ := exists_isWeakSolution_conj hf
  obtain ⟨ω, hω⟩ := exists_hasPoles_of_isWeakSolution hψ hf' hS fun x hx => by
    rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hP hx).symm,
      Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hQ hx).symm, sub_zero]
  refine ⟨ω, ?_⟩
  convert hω using 1
  funext x
  simp only [Pi.sub_apply, Finsupp.sub_apply, Pi.single_apply, Finsupp.single_apply, Int.cast_sub,
    Int.cast_ite, Int.cast_one, Int.cast_zero, eq_comm]

open scoped Classical in
/-- **Differentials with given simple poles.**  On a compact surface there is a differential with
given residues at finitely many points, if these add up to zero over every component. -/
theorem exists_hasPoles {S : Finset X} {a : X → ℂ}
    (ha : ∀ K : ConnectedComponents X, ∑ x ∈ S with ConnectedComponents.mk x = K, a x = 0) :
    ∃ ω, HasPoles ω S a := by
  have hρ : ∀ K : ConnectedComponents X, ∃ y : X, (∃ x ∈ S, (x : ConnectedComponents X) = K) →
      y ∈ S ∧ (y : ConnectedComponents X) = K := fun K => by
    by_cases h : ∃ x ∈ S, (x : ConnectedComponents X) = K
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨(ConnectedComponents.surjective_coe K).choose, fun h' => (h h').elim⟩
  choose ρ hρ using hρ
  have hρS : ∀ x ∈ S, ρ x ∈ S ∧ (ρ x : ConnectedComponents X) = x := fun x hx =>
    hρ x ⟨x, hx, rfl⟩
  have hω : ∀ x : X, ∃ ω, x ∈ S → HasPoles ω (S : Set X) (Pi.single x 1 - Pi.single (ρ x) 1) :=
    fun x => by
      by_cases hx : x ∈ S
      · obtain ⟨ω, hω⟩ := exists_hasPoles_single_sub_single S.finite_toSet hx (hρS x hx).1
          (hρS x hx).2.symm
        exact ⟨ω, fun _ => hω⟩
      · exact ⟨0, fun h => (hx h).elim⟩
  choose ω hω using hω
  have h := HasPoles.sum a hω
  refine ⟨_, h.isForm, fun y hy => ?_⟩
  convert h.hasSimpleResidue y hy using 1
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, mul_sub,
    mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  rw [if_pos (show y ∈ S from hy), eq_comm, sub_eq_self, ← Finset.sum_filter]
  by_cases h : ρ y = y
  · rw [← ha y]
    refine Finset.sum_congr (Finset.filter_congr fun x hx => ⟨fun h' => ?_, fun h' => ?_⟩)
      fun _ _ => rfl
    · rw [h', (hρS x hx).2]
    · rw [h', h]
  · refine Finset.sum_eq_zero fun x hx => (h ?_).elim
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    rw [h2, (hρS x h1).2]

end RiemannSurface
