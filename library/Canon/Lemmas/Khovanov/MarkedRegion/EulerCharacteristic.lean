/-
Euler characteristics of curves and of decorated cobordisms over a region of the plane.
-/
import Canon.Khovanov.Mutation.Region
import Canon.Lemmas.Khovanov.MarkedRegion.Curve
import Canon.Lemmas.Khovanov.MarkedRegion.Stack
import Canon.Lemmas.Khovanov.MarkedRegion.Surface
import Canon.Lemmas.Khovanov.MarkedRegion.TangentCone

/-!
# Euler characteristics over a region of the plane

Twice the Euler characteristic of a curve is the number of marked points, so the Euler
characteristic of a surface minus half the number of marked points adds up when surfaces are
stacked.

## Main results

* `Supplements.MarkedRegion.Curve.two_mul_eulerCharacteristic`
* `Supplements.MarkedRegion.DecoratedCobordism.two_mul_eulerCharacteristic_id`
* `Supplements.MarkedRegion.DecoratedCobordism.two_mul_eulerCharacteristic_comp`
* `Supplements.MarkedRegion.DecoratedCobordism.ncard_dots_comp`
-/

open Set Filter AlgebraicTopology BarNatan.EmbeddedCob3
open scoped ContDiff Topology

namespace Supplements.MarkedRegion

variable {R : MarkedRegion} {O₁ O₂ O₃ : R.Curve}

/-- The region has an equation, regular at its zeros, which are the boundary of the region. -/
theorem exists_equation_frontier (R : MarkedRegion) : ∃ u : ℂ → ℝ, ContDiff ℝ ∞ u ∧
    (∀ z, u z = 0 → fderiv ℝ u z ≠ 0) ∧ (∀ z, z ∈ R.carrier ↔ u z ≤ 0) ∧
      ∀ z, z ∈ frontier R.carrier ↔ u z = 0 := by
  obtain ⟨u, hu, hR, h⟩ := R.2.1
  exact ⟨u, hu, h, fun z => by rw [carrier, hR]; rfl,
    fun z => by rw [carrier, hR, frontier_preimage_Iic hu.continuous h]; rfl⟩

/-- Twice the Euler characteristic of a curve is the number of marked points. -/
theorem Curve.two_mul_eulerCharacteristic (O : R.Curve) :
    (∃ N, IsHomologyFinite O.carrier N) ∧
      2 * eulerCharacteristic O.carrier = R.marked.card := by
  obtain ⟨u, hu, hu', hR, hF⟩ := R.exists_equation_frontier
  obtain ⟨h1, h2⟩ := two_mul_eulerCharacteristic_of_curve hu hu' O.isCompact fun p hp => by
    obtain ⟨g, hg, hpg, v, hv, hgv⟩ := O.isNeatAt p hp
    exact ⟨g, hg, ⟨v, fun h => fderiv_eq_zero_of_mem_tangentConeAt (hu.differentiable (by simp) p) h
      (fun q => (hF q).1) (hv ((hF p).2 h)), hgv⟩, hpg.mono fun z hz => by rw [hz, hR]⟩
  have h3 : {z ∈ O.carrier | u z = 0} = R.marked := by
    rw [← O.inter_frontier]
    ext z
    simp [hF]
  exact ⟨h1, by rw [h2, h3, ncard_coe_finset]⟩

/-- The homology of a decorated cobordism is of finite type. -/
theorem DecoratedCobordism.exists_isHomologyFinite (X : DecoratedCobordism O₁ O₂) :
    ∃ N, IsHomologyFinite X.surface N := by
  obtain ⟨u, hu, hu', hR, hF⟩ := R.exists_equation_frontier
  obtain ⟨ε, hε, hX⟩ := X.exists_collar
  have hO : ∀ (O : R.Curve) (p : ℂ × ℝ), p.1 ∈ O.carrier →
      (∀ᶠ q in 𝓝 p, q ∈ X.surface ↔ q.1 ∈ O.carrier ∧ q.2 ∈ Icc (0 : ℝ) 1) →
      ∃ g : ℂ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
        (∃ v : ℂ × ℝ, (u p.1 = 0 → fderiv ℝ u p.1 v.1 = 0) ∧ (p.2 = 0 ∨ p.2 = 1 → v.2 = 0) ∧
          fderiv ℝ g p v ≠ 0) ∧
        ∀ᶠ q in 𝓝 p, q ∈ X.surface ↔ u q.1 ≤ 0 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧ g q = 0 := fun O p hp h => by
    obtain ⟨g, hg, hpg, v, hv, hgv⟩ := O.isNeatAt _ hp
    refine ⟨fun q => g q.1, hg.comp contDiff_fst, ⟨(v, 0), fun h => ?_, fun _ => rfl, ?_⟩, ?_⟩
    · exact fderiv_eq_zero_of_mem_tangentConeAt (hu.differentiable (by simp) _) h
        (fun q => (hF q).1) (hv ((hF _).2 h))
    · change fderiv ℝ (g ∘ Prod.fst) p (v, 0) ≠ 0
      rw [((hg.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst).fderiv]
      simpa using hgv
    · filter_upwards [h, continuousAt_fst.eventually hpg] with q h1 h2
      rw [h1, h2, hR]
      tauto
  refine exists_isHomologyFinite_of_surface hu hu' X.isCompact fun p hp => ?_
  rcases lt_or_ge p.2 ε with h | h
  · refine hO O₁ p (((hX p.1 p.2).1 h).1 hp).1 ?_
    filter_upwards [continuousAt_snd.eventually_lt_const h] with q hq
    exact ⟨fun h => ⟨(((hX q.1 q.2).1 hq).1 h).1, X.snd_mem q h⟩,
      fun h => ((hX q.1 q.2).1 hq).2 ⟨h.1, h.2.1⟩⟩
  rcases lt_or_ge (1 - ε) p.2 with h' | h'
  · refine hO O₂ p (((hX p.1 p.2).2 h').1 hp).1 ?_
    filter_upwards [continuousAt_snd.eventually_const_lt h'] with q hq
    exact ⟨fun h => ⟨(((hX q.1 q.2).2 hq).1 h).1, X.snd_mem q h⟩,
      fun h => ((hX q.1 q.2).2 hq).2 ⟨h.1, h.2.2⟩⟩
  have h01 : p.2 ∈ Ioo (0 : ℝ) 1 := ⟨hε.trans_le h, h'.trans_lt (by linarith)⟩
  obtain ⟨g, hg, hpg, v, hv, hgv⟩ := X.isNeatAt p hp h01
  refine ⟨g, hg, ⟨v, fun h => ?_, fun h => ?_, hgv⟩, ?_⟩
  · have h1 := fderiv_eq_zero_of_mem_tangentConeAt (u := fun q : ℂ × ℝ => u q.1) (p := p)
      ((hu.differentiable (by simp) p.1).comp p differentiableAt_fst) h
      (fun q hq => (hF q.1).1 ((frontier_prod_univ_eq R.carrier).subset hq).1)
      (hv ((frontier_prod_univ_eq R.carrier).superset ⟨(hF _).2 h, trivial⟩))
    change fderiv ℝ (u ∘ Prod.fst) p v = 0 at h1
    rwa [((hu.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst).fderiv] at h1
  · exact absurd h (by rintro (h | h); exacts [h01.1.ne' h, h01.2.ne h])
  · filter_upwards [hpg, continuousAt_snd.eventually (isOpen_Ioo.mem_nhds h01)] with q h1 h2
    rw [h1, mem_prod, hR]
    simp [h2.1.le, h2.2.le]

namespace DecoratedCobordism

/-- Twice the Euler characteristic of the curtain over a curve is the number of marked points. -/
theorem two_mul_eulerCharacteristic_id (O : R.Curve) :
    2 * eulerCharacteristic (id O).surface = R.marked.card := by
  obtain ⟨⟨N, hN⟩, h⟩ := O.two_mul_eulerCharacteristic
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  rw [← h]
  exact congrArg (2 * ·) ((eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.prod O.carrier
    (Icc (0 : ℝ) 1))).trans (hN.prod_of_contractibleSpace (Y := Icc (0 : ℝ) 1)).2)

/-- The Euler characteristic of a stack is the sum of those of the two surfaces, minus half the
number of marked points. -/
theorem two_mul_eulerCharacteristic_comp (X : DecoratedCobordism O₁ O₂)
    (Y : DecoratedCobordism O₂ O₃) : 2 * eulerCharacteristic (X.comp Y).surface =
      2 * eulerCharacteristic X.surface + 2 * eulerCharacteristic Y.surface - R.marked.card := by
  have hv : ∀ {O O' : R.Curve} (S : DecoratedCobordism O O'), IsVertical S.surface ∧
      (∀ z, (z, (0 : ℝ)) ∈ S.surface ↔ z ∈ O.carrier) ∧
        ∀ z, (z, (1 : ℝ)) ∈ S.surface ↔ z ∈ O'.carrier := fun {O O'} S => by
    obtain ⟨ε, hε, h⟩ := S.exists_collar
    have h0 : ∀ z t, 0 ≤ t → t < ε → ((z, t) ∈ S.surface ↔ z ∈ O.carrier) := fun z t ht h' =>
      ((h z t).1 h').trans (and_iff_left ht)
    have h1 : ∀ z t, 1 - ε < t → t ≤ 1 → ((z, t) ∈ S.surface ↔ z ∈ O'.carrier) := fun z t h' ht =>
      ((h z t).2 h').trans (and_iff_left ht)
    exact ⟨⟨ε, hε, fun z t => ⟨fun h h' => (h0 z t h h').trans (h0 z 0 le_rfl hε).symm, fun h h' =>
      (h1 z t h h').trans (h1 z 1 (by linarith) le_rfl).symm⟩⟩, fun z => h0 z 0 le_rfl hε,
      fun z => h1 z 1 (by linarith) le_rfl⟩
  have h : eulerCharacteristic (X.comp Y).surface = eulerCharacteristic Y.surface +
      eulerCharacteristic X.surface - eulerCharacteristic O₂.carrier :=
    eulerCharacteristic_stack Y.snd_mem X.snd_mem (hv Y).1 (hv X).1 (hv Y).2.1 (hv X).2.2
      Y.exists_isHomologyFinite X.exists_isHomologyFinite O₂.two_mul_eulerCharacteristic.1
  linarith [O₂.two_mul_eulerCharacteristic.2]

/-- The number of dots on a stack is the sum of the numbers of dots. -/
theorem ncard_dots_comp (X : DecoratedCobordism O₁ O₂) (Y : DecoratedCobordism O₂ O₃) :
    (X.comp Y).dots.ncard = X.dots.ncard + Y.dots.ncard := by
  have h : (X.comp Y).dots = squeeze 0 '' X.dots ∪ squeeze 1 '' Y.dots :=
    stack_eq_squeeze _ _
  rw [h, ncard_union_eq ?_ (X.finite_dots.image _) (Y.finite_dots.image _),
    ncard_image_of_injective _ (Homeomorph.injective _),
    ncard_image_of_injective _ (Homeomorph.injective _)]
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
  have h1 := (X.dots_subset hp).2.2.2
  have h2 := (Y.dots_subset hq).2.2.1
  have h3 : (q.2 + 1) / 2 = (p.2 + 0) / 2 := congrArg Prod.snd h
  linarith

end DecoratedCobordism

end Supplements.MarkedRegion
