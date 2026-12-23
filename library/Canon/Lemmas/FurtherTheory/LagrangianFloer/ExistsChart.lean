/-
Charts around the common points of two complex Lagrangians.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ChartPart
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CriticalValues
import Canon.Lemmas.FurtherTheory.LagrangianFloer.InjectiveChart
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalPotential
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Charts around the common points of two Lagrangians

Around each common point of two complex Lagrangians in a complex symplectic manifold there is an
`L₀`-chart.

## Main results

* `FurtherTheory.LagrangianFloer.exists_LZeroChart`: the chart.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

section Form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ}

theorem twoFormInChart_eq (x : X) {z : E} {p : X} (h : (chartAt E x).symm z = p) :
    Manifold.twoFormInChart x σ z = (show E [⋀^Fin 2]→L[ℂ] ℂ from σ p).compContinuousLinearMap
      (tangentCoordChange 𝓘(ℂ, E) x p p : E →L[ℂ] E) := by
  subst h
  rfl

/-- A holomorphic symplectic form is closed in the whole domain of each chart. -/
theorem extDeriv_twoFormInChart (hσ : Manifold.IsHolomorphicSymplecticForm σ) (x : X) {z : E}
    (hz : z ∈ (chartAt E x).target) : extDeriv (Manifold.twoFormInChart x σ) z = 0 := by
  set c := chartAt E x with hc
  set y := c.symm z
  set d := chartAt E y with hd
  let τ : E → E := d ∘ c.symm
  have hU : (c.symm.trans d).source ∈ 𝓝 z :=
    (c.symm.trans d).open_source.mem_nhds ⟨hz, mem_chart_source E y⟩
  have hτ : ContDiffOn ℂ ω τ (c.symm.trans d).source := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := y)).comp
      ((contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := x)).mono fun y hy => hy.1) fun y hy => hy.2
  have he : Manifold.twoFormInChart x σ =ᶠ[𝓝 z] fun w =>
      (Manifold.twoFormInChart y σ (τ w)).compContinuousLinearMap (fderiv ℂ τ w) := by
    filter_upwards [hU] with w hw
    have hw1 : w ∈ c.target := hw.1
    have hw2 : c.symm w ∈ d.source := hw.2
    have hcw : c (c.symm w) = w := c.right_inv hw1
    have h1 : fderiv ℂ τ w = tangentCoordChange 𝓘(ℂ, E) x y (c.symm w) := by
      rw [tangentCoordChange_def]
      simp [← hc, ← hd, hcw, τ]
    rw [twoFormInChart_eq x (p := c.symm w) rfl,
      twoFormInChart_eq y (z := τ w) (p := c.symm w) (d.left_inv hw2), h1]
    refine ContinuousAlternatingMap.ext fun v => congrArg (σ (c.symm w)) (funext fun i => ?_)
    exact (tangentCoordChange_comp (I := 𝓘(ℂ, E)) (v := v i)
      ⟨⟨by simpa using c.map_target hw1, by simpa using hw2⟩, by simp⟩).symm
  have hdz : τ z = d y := rfl
  have h1 : extDeriv (fun w =>
      (Manifold.twoFormInChart y σ (τ w)).compContinuousLinearMap (fderiv ℂ τ w)) z =
        (extDeriv (Manifold.twoFormInChart y σ) (τ z)).compContinuousLinearMap (fderiv ℂ τ z) :=
    extDeriv_pullback (r := ω) (((hσ.1.1 y).contDiffAt (by
      rw [hdz]
      simpa using d.open_target.mem_nhds (mem_chart_target E y))).differentiableAt (by simp))
      (hτ.contDiffAt hU) (by simp)
  have h2 : extDeriv (Manifold.twoFormInChart y σ) (τ z) = 0 := by
    rw [hdz]
    simpa using hσ.2 y
  rw [h2] at h1
  rw [extDeriv, he.fderiv_eq]
  exact h1

/-- The form read in a chart, on the derivatives of a map read in this chart. -/
theorem twoFormInChart_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {g : W → X} {b : W}
    (hg : MDifferentiableAt 𝓘(ℂ, W) 𝓘(ℂ, E) g b) (x : X) (hb : g b ∈ (chartAt E x).source)
    (v w : W) : Manifold.twoFormInChart x σ (chartAt E x (g b))
      ![fderiv ℂ (chartAt E x ∘ g) b v, fderiv ℂ (chartAt E x ∘ g) b w] =
        σ (g b) ![mfderiv 𝓘(ℂ, W) 𝓘(ℂ, E) g b v, mfderiv 𝓘(ℂ, W) 𝓘(ℂ, E) g b w] := by
  have h : ∀ u : W, tangentCoordChange 𝓘(ℂ, E) x (g b) (g b) (fderiv ℂ (chartAt E x ∘ g) b u) =
      mfderiv 𝓘(ℂ, W) 𝓘(ℂ, E) g b u := fun u => by
    have hc : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E x) (g b) :=
      mdifferentiableAt_atlas (chart_mem_atlas E x) hb
    have h1 := mfderiv_comp_apply b hc hg u
    rw [mfderiv_eq_fderiv, mfderiv_chartAt_eq_tangentCoordChange hb] at h1
    refine (congrArg (tangentCoordChange 𝓘(ℂ, E) x (g b) (g b)) h1).trans
      ((tangentCoordChange_comp (I := 𝓘(ℂ, E)) ⟨⟨by simp, by simpa using hb⟩, by simp⟩).trans
        (tangentCoordChange_self (I := 𝓘(ℂ, E)) (by simp)))
  rw [twoFormInChart_eq x ((chartAt E x).left_inv hb)]
  refine congrArg (σ (g b)) (funext fun i => ?_)
  fin_cases i
  · exact h v
  · exact h w

end Form

section Lagrangian

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coord n × Coord n) M]
  [IsManifold 𝓘(ℂ, Coord n × Coord n) ω M]
  {σ : (x : M) → TangentSpace 𝓘(ℂ, Coord n × Coord n) x [⋀^Fin 2]→L[ℂ] ℂ}
  {hσ : Manifold.IsHolomorphicSymplecticForm σ} (Λ : SpinLagrangian hσ)

/-- **A complex Lagrangian in a chart** is a Lagrangian germ at each of its points. -/
theorem exists_isLagrangianGerm {x : M} (hx : x ∈ Λ.carrier) :
    ∃ s : Coord n → Coord n × Coord n, IsLagrangianGerm (Manifold.twoFormInChart x σ)
      {z | z ∈ (chartAt (Coord n × Coord n) x).target ∧
        (chartAt (Coord n × Coord n) x).symm z ∈ Λ.carrier}
      (chartAt (Coord n × Coord n) x x) s := by
  set c := chartAt (Coord n × Coord n) x
  let p : Λ.carrier := ⟨x, hx⟩
  set d := chartAt (Coord n) p
  let r : Coord n → Λ.carrier := fun b => d.symm (d p + b)
  let g : Coord n → M := fun b => r b
  have hr0 : r 0 = p := by simp [r, d]
  have hdt : ∀ᶠ b in 𝓝 (0 : Coord n), d p + b ∈ d.target :=
    (continuous_const.add continuous_id).tendsto' 0 (d p) (add_zero _) |>.eventually
      (d.open_target.eventually_mem (mem_chart_target _ p))
  have hr : ∀ᶠ b in 𝓝 (0 : Coord n), ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ω r b := by
    filter_upwards [hdt] with b hb
    exact ((contMDiffOn_chart_symm (I := 𝓘(ℂ, Coord n)) (x := p)).contMDiffAt
      (d.open_target.mem_nhds hb)).comp b (contDiff_const.add contDiff_id).contMDiff.contMDiffAt
  have hval : ContMDiff 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) ω (Subtype.val : Λ.carrier → M) :=
    Λ.isSmoothEmbedding.contMDiff
  have hg : ∀ᶠ b in 𝓝 (0 : Coord n), ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) ω g b :=
    hr.mono fun b hb => hval.contMDiffAt.comp b hb
  have hg0 : g 0 = x := congrArg Subtype.val hr0
  have hgc : ∀ᶠ b in 𝓝 (0 : Coord n), g b ∈ c.source :=
    hg.self_of_nhds.continuousAt.eventually (c.open_source.eventually_mem (by
      rw [hg0]
      exact mem_chart_source _ x))
  have hgd : ∀ b, ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ω r b → ∀ v,
      mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) g b v =
        mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) Subtype.val (r b)
          (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) r b v) := fun b hb v =>
    mfderiv_comp_apply b (hval.contMDiffAt.mdifferentiableAt (by simp))
      (hb.mdifferentiableAt (by simp)) v
  refine ⟨c ∘ g, ?_, congrArg c hg0, ?_, ?_, ?_, ?_⟩
  · have hc : ContMDiffAt 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) ω c (g 0) :=
      (contMDiffOn_chart (I := 𝓘(ℂ, Coord n × Coord n)) (x := x)).contMDiffAt
        (c.open_source.mem_nhds hgc.self_of_nhds)
    exact (hc.comp 0 hg.self_of_nhds).contDiffAt.analyticAt
  · intro u w huw
    have hc : MDifferentiableAt 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) c (g 0) :=
      mdifferentiableAt_atlas (chart_mem_atlas _ x) hgc.self_of_nhds
    have h1 : ∀ u : Coord n, fderiv ℂ (c ∘ g) 0 u =
        mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) c (g 0)
          (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) g 0 u) := fun u => by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp_apply 0 hc (hg.self_of_nhds.mdifferentiableAt (by simp)) u
    have h2 : mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) g 0 u =
        mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) g 0 w :=
      (mdifferentiable_of_mem_atlas (chart_mem_atlas _ x)).mfderiv_injective hgc.self_of_nhds
        ((h1 u).symm.trans (huw.trans (h1 w)))
    have h3 := Λ.isSmoothEmbedding.isImmersion.injective_mfderiv (by simp) (r 0)
      ((hgd 0 hr.self_of_nhds u).symm.trans (h2.trans (hgd 0 hr.self_of_nhds w)))
    have h4 : ∀ u : Coord n, mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) d (r 0)
        (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) r 0 u) = u := fun u => by
      have hd : MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) d (r 0) :=
        mdifferentiableAt_atlas (chart_mem_atlas _ p) (by
          rw [hr0]
          exact mem_chart_source _ p)
      have he : d ∘ r =ᶠ[𝓝 0] fun b => d p + b := hdt.mono fun b hb => d.right_inv hb
      refine (mfderiv_comp_apply 0 hd (hr.self_of_nhds.mdifferentiableAt (by simp)) u).symm.trans ?_
      rw [he.mfderiv_eq, mfderiv_eq_fderiv, show fderiv ℂ (fun b => d p + b) 0 = _ from
        ((hasFDerivAt_id (𝕜 := ℂ) (0 : Coord n)).const_add (d p)).fderiv]
      rfl
    exact (h4 u).symm.trans ((congrArg _ h3).trans (h4 w))
  · filter_upwards [hgc] with b hb
    refine ⟨c.map_source hb, ?_⟩
    rw [comp_apply, c.left_inv hb]
    exact (r b).2
  · have h1 : map (c ∘ g) (𝓝 0) = map c (𝓝[Λ.carrier] x) := by
      have h2 : map r (𝓝 0) = 𝓝 p := by
        have h3 := d.symm.map_nhds_eq (mem_chart_target (Coord n) p)
        rw [d.left_inv (mem_chart_source _ p), ← map_add_left_nhds_zero, map_map] at h3
        exact h3
      rw [nhdsWithin_eq_map_subtype_coe hx, ← h2, map_map, map_map]
      rfl
    rw [h1]
    have h2 : Tendsto c.symm (𝓝[{z | z ∈ c.target ∧ c.symm z ∈ Λ.carrier}] (c x))
        (𝓝[Λ.carrier] x) := by
      have h3 := (c.continuousAt_symm (mem_chart_target _ x)).tendsto
      rw [c.left_inv (mem_chart_source _ x)] at h3
      exact tendsto_nhdsWithin_iff.2 ⟨h3.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z hz => hz.2⟩
    intro t ht
    filter_upwards [h2 ht, self_mem_nhdsWithin] with z hz hz'
    exact (c.right_inv hz'.1) ▸ hz
  · filter_upwards [hgc, hr, hg] with b h1 h2 h3 v w
    exact (twoFormInChart_comp (h3.mdifferentiableAt (by simp)) x h1 v w).trans
      ((congrArg₂ (fun a a' => σ (g b) ![a, a']) (hgd b h2 v) (hgd b h2 w)).trans
        (Λ.isotropic (r b) _ _))

end Lagrangian

variable {n : ℕ} (L : LagrangianPair n)

/-- **Symplectic coordinates around a common point** in which the first Lagrangian is the zero
section and the second the graph of a differential. -/
theorem exists_chart_potential {x : L.ambient} (h₀ : x ∈ L.fst.carrier) (h₁ : x ∈ L.snd.carrier) :
    ∃ (e : OpenPartialHomeomorph L.ambient (Coord n × Coord n)) (f : Coord n → ℂ),
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Coord n × Coord n) ω L.ambient ∧ x ∈ e.source ∧ e x = 0 ∧
      AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ differential f 0 = 0 ∧
      (∀ y ∈ e.source, ∀ v w : TangentSpace 𝓘(ℂ, Coord n × Coord n) y, L.form y ![v, w] =
        canonicalForm (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) e y v)
          (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) e y w)) ∧
      (∀ y ∈ e.source, y ∈ L.fst.carrier ↔ (e y).2 = 0) ∧
      ∀ y ∈ e.source, y ∈ L.snd.carrier ↔ (e y).2 = differential f (e y).1 := by
  set c := chartAt (Coord n × Coord n) x
  have hct : c.target ∈ 𝓝 (c x) := c.open_target.mem_nhds (mem_chart_target _ x)
  obtain ⟨s₀, hs₀⟩ := exists_isLagrangianGerm L.fst h₀
  obtain ⟨s₁, hs₁⟩ := exists_isLagrangianGerm L.snd h₁
  obtain ⟨κ, f, hκ, hκ0, hf, hf0, hdf0, hform, hm₀, hm₁⟩ := exists_localPotential
    (η := Manifold.twoFormInChart x L.form) (x₀ := c x)
    (((L.isSymplectic.1.1 x).contDiffAt (by simpa using hct)).analyticAt)
    (eventually_of_mem hct fun z hz => extDeriv_twoFormInChart L.isSymplectic x hz)
    (fun v hv => L.isSymplectic.1.2 x v fun w => by
      have h1 := hv w
      rw [twoFormInChart_eq x (c.left_inv (mem_chart_source _ x))] at h1
      refine Eq.trans (congrArg (L.form x) (funext fun i => ?_)) h1
      have h2 : ∀ u : Coord n × Coord n,
          tangentCoordChange 𝓘(ℂ, Coord n × Coord n) x x x u = u := fun u =>
        tangentCoordChange_self (I := 𝓘(ℂ, Coord n × Coord n)) (by simp)
      fin_cases i
      · exact (h2 v).symm
      · exact (h2 w).symm) hs₀ hs₁
  have hinj : ∀ a, (∀ u w, Manifold.twoFormInChart x L.form (κ a)
      ![fderiv ℂ κ a u, fderiv ℂ κ a w] = canonicalForm u w) → Injective (fderiv ℂ κ a) :=
    fun a ha => (injective_iff_map_eq_zero _).2 fun u hu => eq_zero_of_canonicalForm fun w => by
      rw [← ha u w, hu, ← twoFormPairing_apply, map_zero]
      rfl
  obtain ⟨i, hi⟩ := exists_equiv_of_injective (hinj 0 hform.self_of_nhds)
  have hκc : ∀ᶠ a in 𝓝 0, κ a ∈ c.target :=
    hκ.continuousAt.eventually (c.open_target.eventually_mem (hκ0 ▸ mem_chart_target _ x))
  obtain ⟨e₀, h0T, hT, he₀, -, -, -⟩ := FarTopology.SkeinFloer.exists_biholomorphism hκ
    (i := i) (hi ▸ hκ.differentiableAt.hasFDerivAt)
    (hκ.eventually_analyticAt.and (hκc.and (hform.and (hm₀.and hm₁))))
  set T := e₀.source
  let Ψ : Coord n × Coord n → L.ambient := c.symm ∘ κ
  have hcΨ : ∀ a ∈ T, c (Ψ a) = κ a := fun a ha => c.right_inv (hT ha).2.1
  have hΨ : ∀ a ∈ T, ContMDiffAt 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) ω Ψ a :=
    fun a ha => ((contMDiffOn_chart_symm (I := 𝓘(ℂ, Coord n × Coord n)) (x := x)).contMDiffAt
      (c.open_target.mem_nhds (hT ha).2.1)).comp a (hT ha).1.contDiffAt.contMDiffAt
  have hΨd : ∀ a ∈ T, fderiv ℂ (c ∘ Ψ) a = fderiv ℂ κ a := fun a ha =>
    (show c ∘ Ψ =ᶠ[𝓝 a] κ from
      eventually_of_mem (e₀.open_source.mem_nhds ha) hcΨ).fderiv_eq
  have hΨf : ∀ a ∈ T, ∀ u w : Coord n × Coord n, L.form (Ψ a)
      ![mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) Ψ a u,
        mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) Ψ a w] = canonicalForm u w :=
    fun a ha u w => by
      rw [← (hT ha).2.2.1 u w, ← hΨd a ha, ← hcΨ a ha]
      exact (twoFormInChart_comp ((hΨ a ha).mdifferentiableAt (by simp)) x
        (c.map_target (hT ha).2.1) u w).symm
  obtain ⟨e, he, heT, heΨ⟩ := exists_chart e₀.open_source (φ := Ψ)
    (fun a ha => (hΨ a ha).contMDiffWithinAt) (fun a ha b hb hab => by
      refine e₀.injOn ha hb ?_
      rw [he₀, ← hcΨ a ha, ← hcΨ b hb, hab])
    fun a ha => (injective_iff_map_eq_zero _).2 fun u hu => eq_zero_of_canonicalForm fun w => by
      rw [← hΨf a ha u w, hu]
      exact (L.form (Ψ a)).map_coord_zero (m := ![0, _]) 0 rfl
  have hΨ0 : Ψ 0 = x := by
    show c.symm (κ 0) = x
    rw [hκ0]
    exact c.left_inv (mem_chart_source _ x)
  have hsymm : ∀ y ∈ e.source, e y ∈ T ∧ Ψ (e y) = y := fun y hy =>
    ⟨heT.subset (e.map_source hy), heΨ ▸ e.left_inv hy⟩
  have h0e : (0 : Coord n × Coord n) ∈ e.target := heT.superset h0T
  have hx : e.symm 0 = x := heΨ ▸ hΨ0
  have hmem : ∀ {y a}, a ∈ T → Ψ a = y → ∀ S : Set L.ambient,
      y ∈ S ↔ κ a ∈ {z | z ∈ c.target ∧ c.symm z ∈ S} := by
    rintro _ a ha rfl S
    exact ⟨fun h => ⟨(hT ha).2.1, h⟩, fun h => h.2⟩
  refine ⟨e, f, he, hx ▸ e.map_target h0e, hx ▸ e.right_inv h0e, hf, hf0, hdf0, fun y hy v w => ?_,
    fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := hsymm y hy
    have h3 : ∀ y', y' = y → ∀ a b : Coord n × Coord n, L.form y' ![a, b] = L.form y ![a, b] := by
      rintro _ rfl a b
      rfl
    have h4 : ∀ v : Coord n × Coord n,
        mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) Ψ (e y)
          (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) e y v) = v := fun v => by
      have h5 : Ψ ∘ e =ᶠ[𝓝 y] id := by
        filter_upwards [e.open_source.mem_nhds hy] with z hz using (hsymm z hz).2
      refine (mfderiv_comp_apply y ((hΨ _ h1).mdifferentiableAt (by simp))
        ((contMDiffAt_of_mem_maximalAtlas he hy).mdifferentiableAt (by simp)) v).symm.trans ?_
      rw [h5.mfderiv_eq, mfderiv_id]
      rfl
    refine Eq.trans ?_ (hΨf (e y) h1 _ _)
    exact (congrArg₂ (fun a b : Coord n × Coord n => L.form y ![a, b]) (h4 v) (h4 w)).symm.trans
      (h3 _ h2 _ _).symm
  · obtain ⟨h1, h2⟩ := hsymm y hy
    exact (hmem h1 h2 _).trans (hT h1).2.2.2.1
  · obtain ⟨h1, h2⟩ := hsymm y hy
    exact (hmem h1 h2 _).trans (hT h1).2.2.2.2

theorem continuousAt_differential {f : Coord n → ℂ} {q : Coord n} (hf : AnalyticAt ℂ f q) :
    ContinuousAt (differential f) q :=
  continuousAt_pi.2 fun _ => hf.fderiv.continuousAt.clm_apply continuousAt_const

theorem fderiv_eq_zero_of_differential {f : Coord n → ℂ} {q : Coord n} (h : differential f q = 0) :
    fderiv ℂ f q = 0 :=
  ContinuousLinearMap.coe_injective ((Pi.basisFun ℂ (Fin n)).ext fun i => by
    simpa [differential] using congrFun h i)

/-- Around a common point of two Lagrangians there is a chart, if the potential vanishes at the
critical points near it. -/
theorem exists_LZeroChart_of_potential {x : L.ambient}
    {e : OpenPartialHomeomorph L.ambient (Coord n × Coord n)} {f : Coord n → ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Coord n × Coord n) ω L.ambient) (hx : x ∈ e.source)
    (hx0 : e x = 0) (hf : AnalyticAt ℂ f 0) (hdf : differential f 0 = 0)
    (hform : ∀ y ∈ e.source, ∀ v w : TangentSpace 𝓘(ℂ, Coord n × Coord n) y, L.form y ![v, w] =
      canonicalForm (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) e y v)
        (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) e y w))
    (h₀ : ∀ y ∈ e.source, y ∈ L.fst.carrier ↔ (e y).2 = 0)
    (h₁ : ∀ y ∈ e.source, y ∈ L.snd.carrier ↔ (e y).2 = differential f (e y).1)
    (hcrit : ∀ᶠ q in 𝓝 0, differential f q = 0 → f q = 0) :
    ∃ c : LZeroChart L, x ∈ c.toChart.source := by
  have h0 : (0 : Coord n × Coord n) ∈ e.target := hx0 ▸ e.map_source hx
  obtain ⟨r, hr, hre⟩ := Metric.isOpen_iff.1 e.open_target 0 h0
  have hd : ∀ᶠ q in 𝓝 (0 : Coord n), differential f q ∈ Metric.ball 0 r :=
    (continuousAt_differential hf).eventually (by
      rw [hdf]
      exact Metric.ball_mem_nhds 0 hr)
  obtain ⟨ε, hε, hεr⟩ := Metric.eventually_nhds_iff_ball.1
    (hd.and (hf.eventually_analyticAt.and (hcrit.and (Metric.ball_mem_nhds (0 : Coord n) hr))))
  set T : Set (Coord n × Coord n) := Metric.ball 0 ε ×ˢ Metric.ball 0 r with hT
  have hTe : T ⊆ e.target := fun a ha => hre (by
    rw [← Prod.mk_zero_zero, ← ball_prod_same]
    exact ⟨(hεr _ ha.1).2.2.2, ha.2⟩)
  obtain ⟨e', he', hsource, htarget, hee'⟩ : ∃ e' ∈ IsManifold.maximalAtlas
      𝓘(ℂ, Coord n × Coord n) ω L.ambient, e'.source ⊆ e.source ∧ e'.target = T ∧ ⇑e' = e := by
    have hS : IsOpen (e.source ∩ e ⁻¹' T) :=
      e.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball)
    refine ⟨e.restr (e.source ∩ e ⁻¹' T), restr_mem_maximalAtlas _ he hS, fun y hy => hy.1, ?_, rfl⟩
    rw [e.restr_target, hS.interior_eq]
    ext a
    refine ⟨fun h => ?_, fun h => ⟨hTe h, e.map_target (hTe h), ?_⟩⟩
    · rw [← e.right_inv h.1]
      exact h.2.2
    · rw [mem_preimage, e.right_inv (hTe h)]
      exact h
  have hzero : ∀ q : Coord n, (q, 0) ∈ e'.target → q ∈ Metric.ball 0 ε := fun q hq => by
    rw [htarget] at hq
    exact hq.1
  let c : LZeroChart L :=
    { iso := e'
      potential := f
      iso_mem_maximalAtlas := he'
      iso_form_eq := fun y hy => by
        rw [hee']
        exact hform y (hsource hy)
      iso_zero_mem := fun a ha => by
        rw [htarget] at ha ⊢
        exact ⟨ha.1, Metric.mem_ball_self hr⟩
      iso_analyticOn := fun q hq => (hεr q (hzero q hq)).2.1
      iso_graph_mem := fun q hq => by
        rw [htarget]
        exact ⟨hzero q hq, (hεr q (hzero q hq)).1⟩
      iso_mem_fst_iff := fun y hy => by
        rw [hee']
        exact h₀ y (hsource hy)
      iso_mem_snd_iff := fun y hy => by
        rw [hee']
        exact h₁ y (hsource hy) }
  have hc : c.toChart = e' := c.toChart_eq_iso fun q hq => (hεr q (hzero q hq)).2.2.1
  have h0' : (0 : Coord n × Coord n) ∈ e'.target := by
    rw [htarget]
    exact ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hr⟩
  have h1 : e'.symm 0 = x := e.injOn (hsource (e'.map_target h0')) hx (by
    rw [← hee', e'.right_inv h0', hee', hx0])
  exact ⟨c, by rw [hc, ← h1]; exact e'.map_target h0'⟩

/-- **Charts exist** around each common point of two Lagrangians. -/
theorem exists_LZeroChart {x : L.ambient} (h₀ : x ∈ L.fst.carrier) (h₁ : x ∈ L.snd.carrier) :
    ∃ c : LZeroChart L, x ∈ c.toChart.source := by
  obtain ⟨e, f, he, hx, hx0, hf, hf0, hdf, hform, hfst, hsnd⟩ := exists_chart_potential L h₀ h₁
  refine exists_LZeroChart_of_potential L he hx hx0 hf hdf hform hfst hsnd ?_
  filter_upwards [eventually_eq_of_fderiv_eq_zero hf] with q hq hdq
  exact (hq (fderiv_eq_zero_of_differential hdq)).trans hf0

end FurtherTheory.LagrangianFloer

end
