/-
The singular points of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Product
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Space

/-!
# Singular points

A point of an orbifold is singular if the projection of the manifold over the orbifold is not
injective near the points over it.

## Main definition

* `FurtherProofs.Orbifold.singularSet I X`: the singular points.

## Main results

* `FurtherProofs.Orbifold.isClosed_singularSet`: they form a closed set.
* `FurtherProofs.Orbifold.singularSet_prod`: cylinders.
* `FurtherProofs.Orbifold.IsFiniteQuotient.singularSet_eq`: quotients by finite groups.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The singular points of an orbifold. -/
def singularSet (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X] [OrbifoldSpace I X] :
    Set X :=
  {x | ∀ W ∈ 𝓝 (lift x : Cover I X), ¬InjOn (proj : Cover I X → X) W}

variable {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]

/-- All points over a singular point are alike. -/
theorem proj_mem_singularSet {u : Cover I X} :
    proj u ∈ singularSet I X ↔ ∀ W ∈ 𝓝 u, ¬InjOn (proj : Cover I X → X) W := by
  have h1 {m : Move I X} {v : Cover I X} (hv : v ∈ (move m).source)
      (h : ∃ W ∈ 𝓝 (move m v), InjOn (proj : Cover I X → X) W) :
      ∃ W ∈ 𝓝 v, InjOn (proj : Cover I X → X) W := by
    obtain ⟨W, hW, hi⟩ := h
    refine ⟨(move m).source ∩ move m ⁻¹' W, Filter.inter_mem ((move m).open_source.mem_nhds hv)
      ((move m).continuousAt hv hW), fun w hw z hz e => (move m).injOn hw.1 hz.1 (hi hw.2 hz.2 ?_)⟩
    rw [proj_move m hw.1, proj_move m hz.1, e]
  have h2 : (∃ W ∈ 𝓝 (lift (proj u) : Cover I X), InjOn (proj : Cover I X → X) W) ↔
      ∃ W ∈ 𝓝 u, InjOn (proj : Cover I X → X) W := by
    constructor
    · rintro ⟨W, hW, hi⟩
      have h3 := (move (base u)).map_source (lift_mem_source u)
      have h4 := (move (base u)).left_inv (lift_mem_source u)
      rw [move_base] at h3 h4
      refine ⟨(move (base u)).target ∩ (move (base u)).symm ⁻¹' W, Filter.inter_mem
        ((move (base u)).open_target.mem_nhds h3) ((move (base u)).continuousAt_symm h3
          (by rwa [h4])), fun w hw z hz e => ?_⟩
      refine (move (base u)).symm.injOn hw.1 hz.1 (hi hw.2 hz.2 ?_)
      rw [← proj_move (base u) ((move (base u)).map_target hw.1),
        ← proj_move (base u) ((move (base u)).map_target hz.1), (move (base u)).right_inv hw.1,
        (move (base u)).right_inv hz.1, e]
    · exact fun h => h1 (lift_mem_source u) (by rwa [move_base])
  have h3 := not_congr h2
  push Not at h3
  exact h3

/-- **The singular points** form a closed set. -/
theorem isClosed_singularSet : IsClosed (singularSet I X) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨y, rfl⟩ : ∃ y : Cover I X, proj y = x := ⟨lift x, proj_lift x⟩
  have h1 := not_forall₂.1 (mt proj_mem_singularSet.2 hx)
  obtain ⟨W, hW, hi⟩ := h1
  obtain ⟨A, hAW, hA, hy⟩ := mem_nhds_iff.1 hW
  refine Filter.mem_of_superset ((isOpenMap_proj A hA).mem_nhds ⟨y, hy, rfl⟩) ?_
  rintro _ ⟨z, hz, rfl⟩ h
  exact proj_mem_singularSet.1 h W (Filter.mem_of_superset (hA.mem_nhds hz) hAW) (not_not.1 hi)

/-- **Cylinders**: the singular points do not depend on the time. -/
theorem singularSet_prod : singularSet (𝓘(ℝ, ℝ).prod I) (ℝ × X) = univ ×ˢ singularSet I X := by
  ext ⟨t, x⟩
  have h1 : (∃ W ∈ 𝓝 (lift (t, x) : Cover (𝓘(ℝ, ℝ).prod I) (ℝ × X)), InjOn
      (proj : Cover (𝓘(ℝ, ℝ).prod I) (ℝ × X) → ℝ × X) W) ↔
      ∃ W ∈ 𝓝 (lift x : Cover I X), InjOn (proj : Cover I X → X) W := by
    constructor
    · rintro ⟨W, hW, hi⟩
      exact ⟨_, (Continuous.prodMk_right (X := ℝ) (Y := Cover I X) t).continuousAt hW,
        fun y hy z hz e => congrArg Prod.snd (hi hy hz (Prod.ext rfl e))⟩
    · rintro ⟨W, hW, hi⟩
      exact ⟨univ ×ˢ W, prod_mem_nhds Filter.univ_mem hW, fun y hy z hz e =>
        Prod.ext (Prod.mk.inj e).1 (hi hy.2 hz.2 (Prod.mk.inj e).2)⟩
  have h2 := not_congr h1
  push Not at h2
  simp only [mem_prod, mem_univ, true_and]
  exact h2

/-- **Quotients by finite groups**: the singular points are those below points with a
stabiliser. -/
theorem IsFiniteQuotient.singularSet_eq [I.Boundaryless] {G : Type} [Group G] [Finite G] {N : Type}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
    [MeasurableSpace N] [BorelSpace N] [MulAction G N] {Y : Type*} [TopologicalSpace Y] {p : N → Y}
    (h : IsFiniteQuotient I G p) :
    letI := h.orbifoldSpace
    singularSet I Y = p '' {y | ∃ g : G, g ≠ 1 ∧ g • y = y} := by
  let _ := h.orbifoldSpace
  have := h.continuousConstSMul
  have h1 (y : N) : p y ∈ singularSet I Y ↔ ∃ g : G, g ≠ 1 ∧ g • y = y := by
    refine (proj_mem_singularSet (I := I) (X := Y) (u := y)).trans ⟨fun h1 => ?_, ?_⟩
    · by_contra h2
      push Not at h2
      obtain ⟨W, hW, hy, -, h3⟩ := exists_isOpen_stabilizer (G := G) y
      refine h1 W (hW.mem_nhds hy) fun (u : N) hu (v : N) hv e => ?_
      obtain ⟨g, rfl⟩ := h.eq_iff.1 e
      obtain rfl : g = 1 := by
        by_contra h4
        exact h2 g h4 (h3 g u hu hv)
      exact (one_smul G u).symm
    · rintro ⟨g, hg, hgy⟩ (W : Set N) hW (hi : InjOn p W)
      have h2 : (g • · : N → N) ⁻¹' W ∈ 𝓝 y :=
        (continuous_const_smul g).continuousAt.preimage_mem_nhds (hgy.symm ▸ hW)
      obtain ⟨(u : N), hu, hu'⟩ := (dense_regular (I := I) (X := Y)).inter_nhds_nonempty
        (Filter.inter_mem hW h2)
      exact hg (hu g (hi hu'.2 hu'.1 (h.eq_iff.2 ⟨g⁻¹, inv_smul_smul g u⟩)))
  ext x
  obtain ⟨y, rfl⟩ := h.surjective x
  rw [h1]
  refine ⟨fun h2 => ⟨y, h2, rfl⟩, ?_⟩
  rintro ⟨z, hz, e⟩
  rwa [← h1, ← e, h1]

end FurtherProofs.Orbifold
