/-
The index of an operator on a punctured surface as the index of an operator between Banach spaces.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.DecayingFields
import Canon.Lemmas.FloerApplications.Taubes.Surface.SurfaceFredholm

/-!
# The index and Banach spaces

The index of an operator of Cauchy-Riemann type is that of an operator between Banach spaces, after
the product with the exponential of a height of small slope.  So every operator has an index.

## Main results

* `FarFloer.Taubes.exists_sub_mem_surfaceTests`: functions are images up to test functions.
* `FarFloer.Taubes.hasSurfaceIndex_iff_index`: the index.
* `FarFloer.Taubes.exists_hasSurfaceIndex`: every operator has an index.
-/

universe u

open Asymptotics Complex EmbeddedContact Filter Set
open FurtherProofs.InstantonKnot (WeakSpaces)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
  {H : v.Domain → ℝ} {g : v.Domain → ℂ} {r δ : ℝ} {n : ℤ}

/-- Fields decay at a rate. -/
theorem exists_mem_decayingSpace [T1Space v.Domain] (hg : g ∈ surfaceSpace v σ) (hδ : 0 < δ) :
    ∃ r ∈ Ioc 0 δ, g ∈ decayingSpace v σ r := by
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ v.punctures, σ p = 1 →
      g =O[𝓝[≠] p] fun z => Real.exp (-r * (endCoordinate v p (σ p) z).re) := by
    refine (eventually_all_finset _).2 fun p hp => ?_
    by_cases h : σ p = 1
    · obtain ⟨s, hs, h2⟩ := (hg.2.2 p hp).1 h
      filter_upwards [Ioc_mem_nhdsGT hs] with r hr _
      exact h2.trans (isBigO_exp_exp (by simpa [h] using hr.2))
    · exact .of_forall fun _ h' => absurd h' h
  obtain ⟨r, h2, hr⟩ := (h1.and (Ioc_mem_nhdsGT hδ)).exists
  exact ⟨r, hr, hg, h2⟩

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  (hX : IsSurfaceField v σ l X)

/-- Potentials with nondegenerate limits give Fredholm operators. -/
theorem IsSurfacePotential.isFredholm (hT : IsSurfacePotential v σ l T A)
    (hA : ∀ p ∈ v.punctures, IsNondegeneratePotential (A p)) :
    ((testSpace hX).operator (hT.toPotential hX)).IsFredholm :=
  isFredholm_surface hX _ fun p hp => ⟨hT.isSymmetricLoop p hp, hA p hp, hT.tendsto p hp⟩

/-- Operators with weights are Fredholm. -/
theorem IsSurfacePotential.isFredholm_add_height (hT : IsSurfacePotential v σ l T A)
    (hH : IsHeight v σ (fun _ => -r) H)
    (hA : ∀ p ∈ v.punctures, IsNondegeneratePotential fun t => A p t - r • .id ℝ ℂ) :
    ((testSpace hX).operator ((hT.add_height hX hH).toPotential hX)).IsFredholm := by
  refine (hT.add_height hX hH).isFredholm hX fun p hp => ?_
  have h1 : (fun t => A p t + (-r) • .id ℝ ℂ) = fun t => A p t - r • .id ℝ ℂ :=
    funext fun t => (congrArg (A p t + ·) (neg_smul r _)).trans (sub_eq_add_neg _ _).symm
  exact h1 ▸ hA p hp

omit [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- Small shifts of the limits are nondegenerate. -/
theorem IsSurfacePotential.exists_forall_nondegenerate (hT : IsSurfacePotential v σ l T A) :
    ∃ δ > (0 : ℝ), ∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 δ,
      IsNondegeneratePotential fun t => A p t - c • .id ℝ ℂ := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 δ,
      IsNondegeneratePotential fun t => A p t - c • .id ℝ ℂ :=
    (eventually_all_finset _).2 fun p hp => by
      have h2 := hT.isSymmetricLoop p hp
      obtain ⟨ε, hε, h⟩ := exists_nondegenerate_sub h2.contDiff h2.periodic h2.inner_apply
      filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ c hc
      exact h c hc.1.ne' ((abs_of_pos hc.1).trans_le (hc.2.trans hδ.2))
  exact ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and h1).exists

include hX in
/-- **Right-hand sides have compact support**, up to an image. -/
theorem exists_sub_mem_surfaceTests (hT : IsSurfacePotential v σ l T A)
    (hg : g ∈ surfaceSpace v σ) :
    ∃ f ∈ surfaceSpace v σ, g - surfaceOperator v X T f ∈ surfaceTests v := by
  obtain ⟨δ, hδ, hA⟩ := hT.exists_forall_nondegenerate
  obtain ⟨s, hs, hg'⟩ := exists_mem_decayingSpace hg hδ
  have hr : s / 2 ∈ Ioo 0 s := ⟨half_pos hs.1, half_lt_self hs.1⟩
  obtain ⟨H, hH⟩ := exists_isHeight v σ fun _ => -(s / 2)
  let P : WeakSpaces (surfaceTests v) (testSpace hX).fields (testSpace hX).values :=
    { value := (testSpace hX).value.codRestrict _ TestSpace.value_mem
      incl := (testSpace hX).incl
      value_injective := fun f g h => Subtype.ext <| funext fun z =>
        congrArg (fun w : (testSpace hX).values => w.1 z) h
      incl_injective := injective_incl hX
      denseRange_value := TestSpace.denseRange_value }
  obtain ⟨y, hy⟩ := P.surjective_mkQ_value (hT.isFredholm_add_height hX hH fun p hp =>
    hA p hp _ ⟨hr.1, hr.2.le.trans hs.2⟩)
      (Submodule.Quotient.mk ⟨_, (isVanishing_expWeight hH hr.1 hr.2 hg').mem_values hX⟩)
  obtain ⟨x, hx⟩ := (Submodule.Quotient.eq _).1 hy.symm
  have h1 : (fun z => Real.exp (H z) • y.1 z) ∈ surfaceTests v :=
    ⟨(Real.contDiff_exp.contMDiff.comp_contMDiffOn hH.contMDiffOn).smul y.2.1,
      fun p hp => (y.2.2 p hp).mono fun z hz => by simp only [hz, Pi.zero_apply, smul_zero]⟩
  obtain ⟨u, h2, h3, -⟩ := exists_solution_of_fields hX hT
    (fun p hp c hc => hA p hp c ⟨hc.1, hc.2.trans (hr.2.le.trans hs.2)⟩) hH hr.1 (x := x)
    (g := g - fun z => Real.exp (H z) • y.1 z)
    (sub_mem hg (mem_decayingSpace_of_mem_surfaceTests (δ := 0) h1).1) fun z _ => by
      refine (congrArg (fun w : (testSpace hX).values => w.1 z) hx).trans ?_
      exact (congrArg (expWeight H g z - ·) (congrFun (expWeight_exp_smul H y.1) z).symm).trans
        (smul_sub (Real.exp (-H z)) (g z) _).symm
  exact ⟨u, h2, by rwa [h3, sub_sub_cancel]⟩

variable {hX}

/-- **The index of an operator between Banach spaces.** -/
theorem hasSurfaceIndex_iff_index (hT : IsSurfacePotential v σ l T A)
    (hA : ∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 δ, IsNondegeneratePotential fun t => A p t - c • .id ℝ ℂ)
    (hH : IsHeight v σ (fun _ => -r) H) (hr : r ∈ Ioo 0 δ) : HasSurfaceIndex v σ X T n ↔
      ((testSpace hX).operator ((hT.add_height hX hH).toPotential hX)).toLinearMap.index = n := by
  have h1 := hasIndexOn_of_realises (realises_surfaceOperator hX hT hA hH hr.1 hr.2)
    (hT.isFredholm_add_height hX hH fun p hp => hA p hp r ⟨hr.1, hr.2.le⟩)
  rw [hasSurfaceIndex_iff, hasIndexOn_iff_of_le (W := decayingSpace v σ δ) (fun f hf => hf.1)
    (isLinearMap_surfaceOperator (X := X) (T := T) (W := surfaceSpace v σ) fun _ hf => hf.2.1)
    (fun g hg => ?_) fun f hf => mem_decayingSpace hX hT hA (hr.1.trans hr.2) hf]
  · exact ⟨fun ⟨_, h2⟩ => h1.elim fun _ h3 => h3.2.2.symm.trans h2.2.2, fun h2 => h2 ▸ h1⟩
  · obtain ⟨f, hf, h2⟩ := exists_sub_mem_surfaceTests hX hT hg
    have h3 := mem_decayingSpace_of_mem_surfaceTests (σ := σ) (δ := δ) h2
    exact ⟨f, hf, by simpa using sub_mem hg h3.1, h3⟩

include hX in
/-- **Every operator has an index.** -/
theorem exists_hasSurfaceIndex (hT : IsSurfacePotential v σ l T A) :
    ∃ n, HasSurfaceIndex v σ X T n := by
  obtain ⟨δ, hδ, hA⟩ := hT.exists_forall_nondegenerate
  obtain ⟨H, hH⟩ := exists_isHeight v σ fun _ => -(δ / 2)
  exact ⟨_, (hasSurfaceIndex_iff_index (hX := hX) hT hA hH ⟨half_pos hδ, half_lt_self hδ⟩).2 rfl⟩

end FarFloer.Taubes
