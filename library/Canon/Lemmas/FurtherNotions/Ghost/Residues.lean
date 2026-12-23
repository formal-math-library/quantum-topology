/-
Residues of functions against one-forms on a compact Riemann surface with points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Field

/-!
# Residues of functions against one-forms

On a compact Riemann surface with points and coordinates a tuple of Laurent series is, up to power
series, the expansion of a function holomorphic off the points exactly when its residues against the
holomorphic one-forms add up to zero.  Linearly independent one-forms have polar parts dual to them.

## Main results

* `FurtherNotions.Ghost.eq_zero_of_eventually_eq_zero`: the identity theorem for one-forms.
* `FurtherNotions.Ghost.residueSum_eq_zero_of_mem_expansions`: the residue theorem.
* `FurtherNotions.Ghost.mem_sup_of_residueSum_eq_zero`: the duality.
* `FurtherNotions.Ghost.exists_dual_tuples`: the dual polar parts.
-/

open Set Filter Topology FarTopology.ConformalBlocks
open CFT.InsertionData (powerTuples monomialTuples monomialTuples_sup_powerTuples)
open FarTopology.ConformalBlocks.Connection (residueSum monomialAt)
open scoped Manifold ContDiff

namespace FurtherNotions.Ghost

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [ChartedSpace ℂ X] [RiemannSurface X]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [RiemannSurface X] in
/-- A surface has no isolated points. -/
theorem neBot_nhdsNE (x : X) : (𝓝[≠] x).NeBot := by
  have hx := mem_chart_source ℂ x
  refine Tendsto.neBot (f := (chartAt ℂ x).symm) (x := 𝓝[≠] (chartAt ℂ x x))
    (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h := ((chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source hx)).tendsto
    rw [(chartAt ℂ x).left_inv hx] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source hx))] with v hne hv h
    exact hne (show v = chartAt ℂ x x by rw [← (chartAt ℂ x).right_inv hv, h])

/-- **The identity theorem for forms**: a holomorphic form which vanishes next to a point vanishes
on its component. -/
theorem eq_zero_of_eventually_eq_zero (hC : HasRegularCharts X) {θ : CovectorField X}
    (hθ : θ ∈ holomorphicForms X) {x : X} (hx : ∀ᶠ y in 𝓝[≠] x, θ y = 0) {y : X}
    (hy : y ∈ connectedComponent x) : θ y = 0 := by
  have key : ∀ z, (∃ᶠ y in 𝓝[≠] z, θ y = 0) → ∀ᶠ y in 𝓝 z, θ y = 0 := by
    intro z hz
    have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) z
    set φ := chartAt ℂ z
    have hzφ : z ∈ φ.source := mem_chart_source ℂ z
    obtain ⟨g, hg, he⟩ :=
      IsHolomorphicFormOn.exists_analyticAt hθ isOpen_univ hφ ⟨hzφ, mem_univ z⟩
    have hg0 : ∀ᶠ w in 𝓝 (φ z), g w = 0 := by
      refine hg.frequently_zero_iff_eventually_zero.1 ?_
      have h1 : ∃ᶠ y in 𝓝[≠] z, g (φ y) = 0 := by
        refine (hz.and_eventually ((he.and (φ.open_source.mem_nhds hzφ)).filter_mono
          nhdsWithin_le_nhds)).mono fun y hy => ?_
        obtain ⟨v, hv⟩ := hC.exists_eq_one hφ hy.2.2
        have h := hy.2.1 v
        rw [hy.1, hv, mul_one] at h
        exact h.symm
      exact (tendsto_apply_nhdsNE φ hzφ).frequently h1
    filter_upwards [he, (φ.continuousAt hzφ).eventually hg0] with y hy hy0
    ext v
    rw [hy v, hy0, zero_mul]
    rfl
  set Z : Set X := {z | ∀ᶠ y in 𝓝 z, θ y = 0}
  have hZo : IsOpen Z := isOpen_setOfPred_eventually_nhds
  have hZc : IsClosed Z := by
    refine isClosed_of_closure_subset fun z hz => ?_
    by_contra hzZ
    refine hzZ (key z ?_)
    rw [frequently_nhdsWithin_iff]
    refine (mem_closure_iff_frequently.1 hz).mono fun y hy =>
      ⟨Filter.Eventually.self_of_nhds (p := fun y => θ y = 0) hy, fun h => hzZ ?_⟩
    rw [← show y = z from h]
    exact hy
  have := neBot_nhdsNE x
  exact Filter.Eventually.self_of_nhds (p := fun y => θ y = 0)
    (IsClopen.connectedComponent_subset ⟨hZc, hZo⟩ (key x hx.frequently) hy)

variable {ι : Type*} (P : CFT.InsertionData X ι)

/-- A form with the expansion zero at a point vanishes next to it. -/
theorem eventually_eq_zero_of_isFormExpansion {θ : CovectorField X} {i : ι}
    (h : IsFormExpansion θ (P.coord i) 0) : ∀ᶠ y in 𝓝[≠] P.point i, θ y = 0 := by
  obtain ⟨f, hf, he⟩ := h
  have ht := tendsto_apply_nhdsNE (P.coord i) (P.2 i).2.1
  rw [(P.2 i).2.2] at ht
  rw [coord_symm_zero_eq_point P i] at he
  filter_upwards [he, ht.eventually hf] with y hy hf0
  ext v
  rw [hy v, hf0.unique (show HasSum _ (0 : ℂ) by simp), zero_mul]
  rfl

variable [Fintype ι]

/-- **The residue theorem** for a function and a one-form holomorphic off the points. -/
theorem residueSum_eq_zero_of_mem_expansions [CompactSpace X] (hC : HasRegularCharts X)
    {η : CovectorField X} (hη : IsHolomorphicFormOn η (range P.point)ᶜ) {w : ι → LaurentSeries ℂ}
    (hw : ∀ i, IsFormExpansion η (P.coord i) (w i)) {f : ι → LaurentSeries ℂ}
    (hf : f ∈ P.expansions) : residueSum f w = 0 := by
  obtain ⟨F, hF, hFe⟩ := hf
  rw [Connection.residueSum_apply]
  exact sum_coeff_neg_one_eq_zero P hC
    (hη.mul_function hC (finite_range P.point).isClosed.isOpen_compl fun x hx => hF x hx)
    fun i => (hw i).mul_function (hFe i) (zero_mem_coord_target P i)

variable [DecidableEq ι]

/-- **The duality**: a tuple without residues against the holomorphic one-forms is a function up to
power series. -/
theorem mem_sup_of_residueSum_eq_zero [CompactSpace X] (hC : HasRegularCharts X)
    {y : ι → LaurentSeries ℂ} (hy : ∀ θ ∈ holomorphicForms X, ∀ w : ι → LaurentSeries ℂ,
      (∀ i, IsFormExpansion θ (P.coord i) (w i)) → residueSum y w = 0) :
    y ∈ P.expansions ⊔ powerTuples ι := by
  rw [← Submodule.Quotient.mk_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun f => ?_
  set lam : (ι → LaurentSeries ℂ) →ₗ[ℂ] ℂ := f.comp (P.expansions ⊔ powerTuples ι).mkQ
  have hlam : ∀ u ∈ P.expansions ⊔ powerTuples ι, lam u = 0 := fun u hu => by
    simp [lam, (Submodule.Quotient.mk_eq_zero _).2 hu]
  have hlamP : ∀ u ∈ powerTuples ι, lam u = 0 := fun u hu => hlam u (Submodule.mem_sup_right hu)
  obtain ⟨θ, hθ, hw⟩ := exists_isFormExpansion_of_orthogonal P hC (Connection.dualSeries_mem lam)
    fun g hg => by
      have h := Connection.residueSum_dualSeries hlamP g
      rwa [hlam g (Submodule.mem_sup_left hg), Connection.residueSum_apply] at h
  have h := hy θ hθ _ hw
  rwa [Connection.residueSum_dualSeries hlamP] at h

/-- **Dual polar parts**: one-forms which are linearly independent have polar parts dual to
them, when every component holds a point. -/
theorem exists_dual_tuples (hC : HasRegularCharts X)
    (hx : ∀ y, ∃ i, P.point i ∈ connectedComponent y) {g : ℕ} {θ : Fin g → CovectorField X}
    (hθ : ∀ j, θ j ∈ holomorphicForms X) (hli : LinearIndependent ℂ θ)
    {w : Fin g → ι → LaurentSeries ℂ} (hw : ∀ j i, IsFormExpansion (θ j) (P.coord i) (w j i)) :
    ∃ p : Fin g → ι → LaurentSeries ℂ, (∀ i, p i ∈ monomialTuples ι) ∧
      ∀ i j, residueSum (p i) (w j) = if i = j then 1 else 0 := by
  have hw0 : ∀ j, w j ∈ powerTuples ι := fun j i => by
    obtain ⟨d, hd0, hd⟩ := exists_isFormExpansion_of_isHolomorphicFormOn P (i := i) (hθ j)
      isOpen_univ (mem_univ _)
    rw [(hw j i).unique hC (P.2 i).1 (zero_mem_coord_target P i) hd]
    exact hd0
  set T : (ι → LaurentSeries ℂ) →ₗ[ℂ] Fin g → ℂ := LinearMap.pi fun j => residueSum.flip (w j)
  have hT : LinearMap.range T = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    set a : Fin g → ℂ := fun j => f (Pi.single j 1)
    have hfa : ∀ v : Fin g → ℂ, f v = ∑ j, a j * v j := fun v => by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp [a, mul_comm, map_sum]
    have hser : ∀ i, ∑ j, a j • w j i = 0 := fun i => HahnSeries.ext (funext fun k => by
      rw [HahnSeries.coeff_sum]
      rcases lt_or_ge k 0 with hk | hk
      · exact Finset.sum_eq_zero fun j _ => by rw [HahnSeries.coeff_smul, hw0 j i k hk, smul_zero]
      have h := hfa (T (monomialAt i (-1 - k)))
      rw [LinearMap.mem_ker.1 (hle (LinearMap.mem_range_self T _))] at h
      rw [HahnSeries.coeff_zero, h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [HahnSeries.coeff_smul, smul_eq_mul]
      show _ = a j * residueSum _ (w j)
      rw [Connection.residueSum_monomialAt, sub_sub_cancel])
    have hsum : ∑ j, a j • θ j = 0 := funext fun y => by
      obtain ⟨i, hi⟩ := hx y
      refine eq_zero_of_eventually_eq_zero hC
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hθ j)) (x := P.point i)
        (eventually_eq_zero_of_isFormExpansion P ?_)
        (connectedComponent_eq hi ▸ mem_connectedComponent)
      rw [← hser i]
      exact IsFormExpansion.sum fun j _ => (hw j i).smul _
    refine hf (LinearMap.ext fun v => ?_)
    rw [hfa]
    exact Finset.sum_eq_zero fun j _ => by
      rw [Fintype.linearIndependent_iff.1 hli a hsum j, zero_mul]
  choose q hq using fun i => LinearMap.range_eq_top.1 hT (Pi.single i 1)
  choose p hp r hr hpr using fun i => Submodule.mem_sup.1
    ((monomialTuples_sup_powerTuples (ι := ι)).ge (Submodule.mem_top (x := q i)))
  refine ⟨p, hp, fun i j => ?_⟩
  have h := congrFun (hq i) j
  rw [Pi.single_apply] at h
  simp only [eq_comm (a := i), ← h]
  show _ = residueSum (q i) (w j)
  rw [← hpr i, map_add, LinearMap.add_apply,
    Connection.residueSum_eq_zero_of_mem (hr i) (hw0 j), add_zero]

end FurtherNotions.Ghost
