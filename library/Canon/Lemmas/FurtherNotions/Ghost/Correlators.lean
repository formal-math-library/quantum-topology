/-
The ghost vacua of a pointed curve by their correlators.
-/
import Canon.Lemmas.FurtherNotions.Ghost.FormTuples
import Canon.Lemmas.FurtherNotions.Ghost.Frames

/-!
# Ghost vacua and their correlators

On a pointed curve the functions and the one-forms holomorphic off the points are each other's
orthogonal complements under the sum of the residues of products.  So a linear form `e` on the Fock
space of the ghosts vanishes on the images of all these functions and one-forms exactly when, for
every vector `v`, the correlators `⟨e, b(ξ) v⟩ dξ` at the points are the expansions of one one-form
and the correlators `⟨e, c(ξ) v⟩` those of one function.

## Main results

* `FurtherNotions.Ghost.mem_formTuples_iff`, `FurtherNotions.Ghost.mem_expansions_iff`: the duality.
* `FurtherNotions.Ghost.mem_vacua_iff_correlators`: ghost vacua are the forms with global correlators.
-/

noncomputable section

open AlgebraicTopology BordismB FarTopology.ConformalBlocks HahnSeries
open FarTopology.ConformalBlocks.Connection (monomialAt residueSum)
open CFT.InsertionData (powerTuples)
open scoped Manifold ContDiff

namespace FurtherNotions.Ghost

section Functional

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A smooth functional of tuples of series is a sum of residues.** -/
theorem exists_residueSum_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A : (ι → LaurentSeries ℂ) →ₗ[ℂ] Module.End ℂ V} (hA : IsSmoothFamily A)
    (e : Module.Dual ℂ V) (v : V) :
    ∃ w : ι → LaurentSeries ℂ, (∀ i n, (w i).coeff (-1 - n) = e (A (monomialAt i n) v)) ∧
      ∀ f, residueSum f w = e (A f v) := by
  obtain ⟨N, hN⟩ := hA v
  have hbdd : ∀ i, BddBelow (Function.support fun n : ℤ => e (A (monomialAt i (-1 - n)) v)) :=
    fun i => ⟨-1 - N, fun n hn => by
      by_contra h
      refine hn ?_
      change e (A (monomialAt i (-1 - n)) v) = 0
      rw [hN _ fun j k hk => ?_, map_zero]
      rw [monomialAt]
      rcases eq_or_ne j i with rfl | hj
      · rw [Pi.single_eq_same, coeff_single_of_ne (by omega)]
      · rw [Pi.single_eq_of_ne hj, coeff_zero]⟩
  set w : ι → LaurentSeries ℂ := fun i => ofSuppBddBelow _ (hbdd i)
  have hw : ∀ i n, (w i).coeff (-1 - n) = e (A (monomialAt i n) v) := fun i n => by
    change e (A (monomialAt i (-1 - (-1 - n))) v) = _
    rw [sub_sub_cancel]
  refine ⟨w, hw, fun f => ?_⟩
  let T : Module.End ℂ ℂ →ₗ[ℂ] ℂ := LinearMap.applyₗ 1
  let B : (ι → LaurentSeries ℂ) →ₗ[ℂ] Module.End ℂ ℂ :=
    LinearMap.toSpanSingleton ℂ (Module.End ℂ ℂ) 1 ∘ₗ e ∘ₗ (LinearMap.applyₗ v) ∘ₗ A
  have hB : IsSmoothFamily B := fun a => ⟨N, fun f hf => by
    change e (A f v) • a = 0
    rw [hN f hf, map_zero, zero_smul]⟩
  have h := (isSmoothFamily_residueSum (V := ℂ) w).ext hB fun i n => by
    change residueSum w (monomialAt i n) • (1 : Module.End ℂ ℂ) = e (A (monomialAt i n) v) • 1
    rw [residueSum_comm, Connection.residueSum_monomialAt, hw]
  have h1 := congrArg (fun C => C f 1) h
  change residueSum w f • (1 : ℂ) = e (A f v) • (1 : ℂ) at h1
  rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
  rw [residueSum_comm, h1]

end Functional

section Duality

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (P : CFT.InsertionData X ι) (hC : HasRegularCharts X)
  (hs : ∀ e ∈ atlas ℂ X, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
  {κ : Type*} [Fintype κ] {q : κ → ι} (hq : ∀ x, ∃! k, P.point (q k) ∈ connectedComponent x)

include hC hs hq

/-- **One-forms are the tuples orthogonal to the functions.** -/
theorem mem_formTuples_iff {w : ι → LaurentSeries ℂ} :
    w ∈ formTuples P ↔ ∀ f ∈ P.expansions, residueSum f w = 0 := by
  classical
  have key : ∀ u ∈ formTuples P, ∀ f ∈ P.expansions, residueSum f u = 0 :=
    fun u ⟨η, hη, hu⟩ f hf => residueSum_eq_zero_of_mem_expansions P hC hη hu hf
  refine ⟨key w, fun h => ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1
    ((formTuples_sup_eq_top P hC hs fun x => (hq x).exists).ge (Submodule.mem_top (x := w)))
  obtain ⟨u, hu, p, hp, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hz
  have ha : ∀ k, a k = 0 := fun k => by
    have h1 := h _ (indicator_mem_expansions P (P.point (q k)))
    rw [map_add, map_add, key u hu _ (indicator_mem_expansions P _),
      Connection.residueSum_eq_zero_of_mem (fun j n hn => coeff_single_of_ne hn.ne) hp, zero_add,
      zero_add, map_sum, Finset.sum_eq_single k (fun l _ hl => ?_) (by simp), map_smul,
      residueSum_comm, Connection.residueSum_monomialAt] at h1
    · simpa [mem_connectedComponent] using h1
    · rw [map_smul, residueSum_comm, Connection.residueSum_monomialAt,
        if_neg fun hj => hl ((hq (P.point (q k))).unique hj mem_connectedComponent)]
      simp
  have h0 : ∑ k, a k • (monomialAt (q k) (-1) : ι → LaurentSeries ℂ) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      rw [ha]
      exact zero_smul ℂ (monomialAt (q k) (-1) : ι → LaurentSeries ℂ)
  rw [h0, add_zero] at h ⊢
  obtain ⟨η, hη, he⟩ := exists_isFormExpansion_of_orthogonal P hC hp fun g hg => by
    have h1 := h g hg
    rwa [map_add, key u hu g hg, zero_add, Connection.residueSum_apply] at h1
  exact add_mem hu (mem_formTuples_of_mem_holomorphicForms P hη he)

/-- **Functions are the tuples orthogonal to the one-forms.** -/
theorem mem_expansions_iff {f : ι → LaurentSeries ℂ} :
    f ∈ P.expansions ↔ ∀ w ∈ formTuples P, residueSum f w = 0 := by
  classical
  have key : ∀ u ∈ formTuples P, ∀ f ∈ P.expansions, residueSum f u = 0 :=
    fun u ⟨η, hη, hu⟩ f hf => residueSum_eq_zero_of_mem_expansions P hC hη hu hf
  refine ⟨fun hf w hw => key w hw f hf, fun h => ?_⟩
  obtain ⟨g, hg, p, hp, rfl⟩ := Submodule.mem_sup.1 (mem_sup_of_residueSum_eq_zero P hC (y := f)
    fun θ hθ w hw => h w (mem_formTuples_of_mem_holomorphicForms P hθ hw))
  refine add_mem hg ?_
  have hpw : ∀ w ∈ formTuples P ⊔ powerTuples ι, residueSum p w = 0 := fun w hw => by
    obtain ⟨u, hu, r, hr, rfl⟩ := Submodule.mem_sup.1 hw
    have h1 := h u hu
    rw [map_add, LinearMap.add_apply, key u hu g hg, zero_add] at h1
    rw [map_add, h1, zero_add, Connection.residueSum_eq_zero_of_mem hp hr]
  have hcoeff : ∀ i, p i = single 0 ((p i).coeff 0) := fun i => by
    ext n
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [hp i n hn, coeff_single_of_ne hn.ne]
    · rw [coeff_single_same]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨(n - 1).toNat, by omega⟩
      have h1 := hpw _ (monomialAt_mem_formTuples_sup P hC hs i k)
      rw [residueSum_comm, Connection.residueSum_monomialAt] at h1
      rw [coeff_single_of_ne hn.ne', ← h1]
      congr 1
      ring
  have hconst : ∀ i b, P.point b ∈ connectedComponent (P.point i) →
      (p i).coeff 0 = (p b).coeff 0 := fun i b hib => by
    have h1 := hpw _ (monomialAt_sub_mem_formTuples_sup P hC hs hib)
    rw [map_sub, residueSum_comm, residueSum_comm p, Connection.residueSum_monomialAt,
      Connection.residueSum_monomialAt] at h1
    simpa [sub_eq_zero] using h1
  have hsum : p = ∑ k, (p (q k)).coeff 0 • fun j => (single (0 : ℤ)
      (if P.point j ∈ connectedComponent (P.point (q k)) then (1 : ℂ) else 0) :
        LaurentSeries ℂ) := funext fun j => by
    obtain ⟨k₀, hk₀, huniq⟩ := hq (P.point j)
    rw [Finset.sum_apply, Finset.sum_eq_single k₀ (fun k _ hk => ?_) (by simp), Pi.smul_apply,
      if_pos (connectedComponent_eq hk₀ ▸ mem_connectedComponent), hcoeff j, hconst j _ hk₀]
    · ext n
      rw [HahnSeries.coeff_smul, coeff_single, coeff_single]
      split_ifs <;> simp
    · rw [Pi.smul_apply, if_neg fun hj => hk (huniq k ?_)]
      · simp
      · exact connectedComponent_eq hj ▸ mem_connectedComponent
  rw [hsum]
  exact sum_mem fun k _ => Submodule.smul_mem _ _ (indicator_mem_expansions P _)

end Duality

variable {S : MarkedSurface} {m : ℕ} (c : PointedCurve S m)

/-- **Ghost vacua are the linear forms with global correlators.**  A linear form `e` on the Fock
space of the ghosts at the points of a pointed curve is a ghost vacuum exactly when for every
vector `v` the correlators `⟨e, b(ξ) v⟩ dξ = ∑ ⟨e, bₙ v⟩ ξ ^ (-n - 1) dξ` at the points are the
expansions of one one-form, and the correlators `⟨e, c(ξ) v⟩ = ∑ ⟨e, cₙ v⟩ ξ ^ (-n)` those of one
function, holomorphic off the points and meromorphic at them. -/
theorem mem_vacua_iff_correlators (e : Module.Dual ℂ (Fock (PointIndex S m))) :
    letI := c.complexStructure.chartedSpace
    e ∈ vacua c ↔ ∀ v,
      (∃ (η : CovectorField S.surface.carrier) (w : PointIndex S m → LaurentSeries ℂ),
        IsHolomorphicFormOn η (Set.range c.point)ᶜ ∧
          (∀ i, IsFormExpansion η (c.insertion.coord i) (w i)) ∧
            ∀ i n, (w i).coeff (-n - 1) = e (bMode i n v)) ∧
      ∃ f ∈ c.insertion.expansions, ∀ i n, (f i).coeff (-n) = e (cMode i n v) := by
  classical
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  let P : CFT.InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  have hC := c.complexStructure.hasRegularCharts
  have hs := c.complexStructure.contMDiffOn_chart
  obtain ⟨n, q, hq⟩ := exists_componentPoints c
  constructor
  · intro he v
    obtain ⟨w, hw, hwf⟩ := exists_residueSum_eq isSmoothFamily_functionModes e v
    obtain ⟨f, hf, hfw⟩ := exists_residueSum_eq isSmoothFamily_formModes e v
    obtain ⟨η, hη, hηw⟩ := (mem_formTuples_iff P hC hs hq).2 fun g hg => by
      rw [hwf]
      exact he.1 g hg v
    refine ⟨⟨η, w, hη, hηw, fun i n => ?_⟩, f, (mem_expansions_iff P hC hs hq).2 fun u hu => ?_,
      fun i n => ?_⟩
    · rw [← functionMode_monomialAt, ← functionModes_apply, ← hw]
      congr 1
      ring
    · obtain ⟨η', hη', hu'⟩ := hu
      rw [residueSum_comm, hfw]
      exact he.2 η' u hη' hu' v
    · have h := hf i (n - 1)
      rw [formModes_apply, formMode_monomialAt, sub_add_cancel] at h
      rw [← h]
      congr 1
      ring
  · intro h
    refine ⟨fun g hg v => ?_, fun η u hη hu v => ?_⟩
    · obtain ⟨⟨η, w, hη, hηw, hw⟩, -⟩ := h v
      obtain ⟨w', hw', hwf⟩ := exists_residueSum_eq isSmoothFamily_functionModes e v
      have hww : w' = w := funext fun i => HahnSeries.ext (funext fun n => by
        have h1 := hw' i (-1 - n)
        rw [sub_sub_cancel, functionModes_apply, functionMode_monomialAt, ← hw] at h1
        rw [h1]
        congr 1
        ring)
      rw [← functionModes_apply, ← hwf, hww]
      exact (mem_formTuples_iff P hC hs hq).1 ⟨η, hη, hηw⟩ g hg
    · obtain ⟨-, f, hf, hfe⟩ := h v
      obtain ⟨f', hf', hff⟩ := exists_residueSum_eq isSmoothFamily_formModes e v
      have hff' : f' = f := funext fun i => HahnSeries.ext (funext fun n => by
        have h1 := hf' i (-1 - n)
        rw [sub_sub_cancel, formModes_apply, formMode_monomialAt, ← hfe] at h1
        rw [h1]
        congr 1
        ring)
      rw [← formModes_apply, ← hff, hff', residueSum_comm]
      exact (mem_expansions_iff P hC hs hq).1 hf u ⟨η, hη, hu⟩

end FurtherNotions.Ghost
