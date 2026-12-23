/-
A fibred tube in an oriented 3-manifold is positive for exactly one of the two orientations.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.PositiveMap

/-!
# The two orientations of a fibred tube

* `FurtherTheory.FibredTube.isPositive_neg_iff`: a fibred tube is positive for exactly one of the
  orientations `o` and `-o`.
* `FurtherTheory.FibredTube.isPositive_iff_isPositiveAt`: the point of the open solid torus at
  which positivity is tested does not matter.
* `FurtherTheory.FibredTube.exists_mirror`: reflecting the disc gives a tube with the same image
  and core, of type `(-p, α)`, which is positive exactly when the first one is not.
-/

open scoped Manifold Topology ComplexConjugate
open Set

namespace FurtherTheory.FibredTube

open Manifold3 Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} (V : S.FibredTube)

/-- The parametrisation of a fibred tube on the open solid torus, extended to `ℂ × S¹`. -/
theorem exists_extension : ∃ ψ : ℂ × Circle → M,
    (∀ x : Metric.closedBall (0 : ℂ) 1 × Circle, ψ ((x.1 : ℂ), x.2) = V.toFun x) ∧
      ContinuousOn ψ (Metric.ball 0 1 ×ˢ univ) ∧ InjOn ψ (Metric.ball 0 1 ×ˢ univ) := by
  classical
  let ψ : ℂ × Circle → M := fun a =>
    if h : a.1 ∈ Metric.closedBall (0 : ℂ) 1 then V.toFun (⟨a.1, h⟩, a.2) else V.centre
  have hψ : ∀ x : Metric.closedBall (0 : ℂ) 1 × Circle, ψ ((x.1 : ℂ), x.2) = V.toFun x :=
    fun x => dif_pos x.1.2
  refine ⟨ψ, hψ, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (Metric.ball (0 : ℂ) 1 ×ˢ univ).domRestrict ψ =
        fun a : (Metric.ball (0 : ℂ) 1 ×ˢ univ : Set (ℂ × Circle)) =>
          V.toFun (⟨a.1.1, Metric.ball_subset_closedBall a.2.1⟩, a.1.2) :=
      funext fun a => hψ (⟨a.1.1, Metric.ball_subset_closedBall a.2.1⟩, a.1.2)
    rw [this]
    exact V.isClosedEmbedding.continuous.comp (by fun_prop)
  · rintro ⟨z, w⟩ ⟨hz, -⟩ ⟨z', w'⟩ ⟨hz', -⟩ h
    have h1 := hψ (⟨z, Metric.ball_subset_closedBall hz⟩, w)
    have h2 := hψ (⟨z', Metric.ball_subset_closedBall hz'⟩, w')
    have h3 := Prod.ext_iff.1 (V.isClosedEmbedding.injective (h1.symm.trans (h.trans h2)))
    exact Prod.ext (congrArg Subtype.val h3.1) h3.2

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The two orientations.**  A fibred tube is positive for exactly one of the orientations `o`
and `-o` of the manifold. -/
theorem isPositive_neg_iff : V.IsPositive (-o) ↔ ¬V.IsPositive o := by
  obtain ⟨ψ, hψ, hc, hi⟩ := exists_extension V
  rw [V.isPositive_iff_isPositiveAt fun x _ => hψ x, V.isPositive_iff_isPositiveAt fun x _ => hψ x]
  exact isPositiveAt_neg_iff_not (Metric.isOpen_ball.prod isOpen_univ) hc hi (by simp)

/-- Positivity may be tested at any point of the open solid torus, for any map `ψ` that is the
parametrisation there. -/
theorem isPositive_iff_isPositiveAt {ψ : ℂ × Circle → M}
    (hψ : ∀ x : Metric.closedBall (0 : ℂ) 1 × Circle, ‖(x.1 : ℂ)‖ < 1 →
      ψ ((x.1 : ℂ), x.2) = V.toFun x) {a : ℂ × Circle} (ha : ‖a.1‖ < 1) :
    V.IsPositive o ↔ IsPositiveAt o ψ a := by
  obtain ⟨ψ', hψ', hc, hi⟩ := exists_extension V
  have he : EqOn ψ ψ' (Metric.ball 0 1 ×ˢ univ) := fun b hb => by
    have hb' : ‖b.1‖ < 1 := by simpa using hb.1
    exact (hψ (⟨b.1, by simpa using hb'.le⟩, b.2) hb').trans
      (hψ' (⟨b.1, by simpa using hb'.le⟩, b.2)).symm
  rw [V.isPositive_iff_isPositiveAt hψ]
  exact isPositiveAt_iff_of_isPreconnected (Metric.isOpen_ball.prod isOpen_univ) (hc.congr he)
    (hi.congr he.symm) ((convex_ball (0 : ℂ) 1).isPreconnected.prod isPreconnected_univ) Subset.rfl
    (by simp) (by simpa using ha)

/-- **Reflection of the disc.**  Composed with `(z, w) ↦ (conj z, w)` a fibred tube of type
`(p, α)` is one of type `(-p, α)` with the same image and the same core; one of the two is
positive. -/
theorem exists_mirror : ∃ W : S.FibredTube, range W.toFun = range V.toFun ∧ W.core = V.core ∧
    W.p = -V.p ∧ W.α = V.α ∧
    ∀ o : Manifold.Orientation (𝓡 3) M, W.IsPositive o ↔ ¬V.IsPositive o := by
  have hball : ∀ z : Metric.closedBall (0 : ℂ) 1, conj (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun z => mem_closedBall_zero_iff.2
      ((RCLike.norm_conj _).trans_le (mem_closedBall_zero_iff.1 z.2))
  let c : Metric.closedBall (0 : ℂ) 1 × Circle ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle :=
    { toFun := fun x => (⟨conj (x.1 : ℂ), hball x.1⟩, x.2)
      invFun := fun x => (⟨conj (x.1 : ℂ), hball x.1⟩, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hc : ∀ x, ((c x).1 : ℂ) = conj (x.1 : ℂ) ∧ (c x).2 = x.2 := fun x => ⟨rfl, rfl⟩
  have hrange : range (V.toFun ∘ c) = range V.toFun := c.surjective.range_comp _
  have hcore : (V.toFun ∘ c) '' {x | (x.1 : ℂ) = 0} = V.toFun '' {x | (x.1 : ℂ) = 0} := by
    rw [image_comp]
    congr 1
    ext x
    constructor
    · rintro ⟨y, (hy : (y.1 : ℂ) = 0), rfl⟩
      exact (hc y).1.trans (by rw [hy, map_zero])
    · exact fun (hx : (x.1 : ℂ) = 0) => ⟨c x, (hc x).1.trans (by rw [hx, map_zero]),
        c.apply_symm_apply x⟩
  let W : S.FibredTube :=
    { toFun := V.toFun ∘ c
      p := -V.p
      α := V.α
      isClosedEmbedding := V.isClosedEmbedding.comp c.isClosedEmbedding
      isCoprime := V.isCoprime.neg_left
      α_pos := V.α_pos
      comap_fibres := by
        ext x y
        have h : S.fibres (V.toFun (c x)) (V.toFun (c y)) ↔
            fibredSolidTorus V.p (V.α : ℤ) (c x) (c y) := by
          rw [← V.comap_fibres]; rfl
        refine h.trans (exists_congr fun θ => ?_)
        rw [(hc x).1, (hc y).1, (hc x).2, (hc y).2]
        refine and_congr_left' ?_
        rw [← (starRingEnd ℂ).injective.eq_iff, map_mul, RCLike.conj_conj, RCLike.conj_conj,
          ← Circle.coe_inv_eq_conj, zpow_neg]
      mem_range_of_rel := fun x y h hx => by
        rw [hrange] at hx ⊢
        exact V.mem_range_of_rel x y h hx
      range_mem_nhdsSet := by
        rw [hrange, hcore]
        exact V.range_mem_nhdsSet }
  refine ⟨W, hrange, hcore, rfl, rfl, fun o => ?_⟩
  obtain ⟨ψ, hψ, -, -⟩ := exists_extension V
  rw [← isPositive_neg_iff, V.isPositive_iff_isPositiveAt fun x _ => hψ x,
    isPositiveAt_neg_iff_conj, W.isPositive_iff_isPositiveAt (ψ := fun p => ψ (conj p.1, p.2))
      fun x _ => hψ (c x), show conjTorus (0, 1) = (0, 1) from Prod.ext (map_zero _) rfl]
  rfl

end FurtherTheory.FibredTube
