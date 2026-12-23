/-
The nodal Riemann surface of the branches of a curve.
-/
import Canon.Lemmas.GromovWitten.PointSurface.BranchMap
import Canon.Lemmas.GromovWitten.PointSurface.Orders
import Canon.Lemmas.StableMappingClass.Moduli.Maps.DisjointUnion

/-!
# The surface of the branches of a curve

The branches of a complex curve with nodes are the places of the function fields of its components.
These places form compact Riemann surfaces, on which the elements of the fields are exactly the
meromorphic functions.  So the disjoint union of these surfaces, with the pairs of branches at the
nodes, is the nodal Riemann surface of the complex points of the curve.

## Main results

* `CurveField.Complex.exists_element_of_meromorphicOn`: meromorphic functions are elements.
* `GromovWitten.IsBranchMap.exists_isPointSurface`: the surface of the branches.
* `GromovWitten.exists_isPointSurface`: the complex points of a curve with nodes.
-/

open CategoryTheory AlgebraicGeometry Filter Function Set StableMappingClass.Moduli
open AlgebraicGeometry.Scheme.ValuedPoints (evalOrZero)
open StatementNotions.SchemePoints (pointsIn)
open CurveField CurveField.Complex AlgebraicSet
open scoped Manifold Topology

noncomputable section

namespace StableMappingClass.Moduli

variable {ι : Type*} {X : ι → Type*} [∀ v, TopologicalSpace (X v)] [∀ v, ChartedSpace ℂ (X v)]
  [∀ v, RiemannSurface (X v)]

attribute [local instance] sigmaChartedSpace riemannSurface_sigma

/-- A function on a disjoint union is meromorphic at a point when it is so on the summand. -/
theorem meromorphicAt_sigmaMk_iff {f : (Σ v, X v) → ℂ} {v : ι} {x : X v} :
    RiemannSurface.MeromorphicAt f ⟨v, x⟩ ↔
      RiemannSurface.MeromorphicAt (fun y => f ⟨v, y⟩) x := by
  unfold RiemannSurface.MeromorphicAt
  rw [chartAt_sigmaMk_apply]
  rfl

/-- A function on a disjoint union is holomorphic at a point when it is so on the summand. -/
theorem mdifferentiableAt_sigmaMk_iff {f : (Σ v, X v) → ℂ} {v : ι} {x : X v} :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f ⟨v, x⟩ ↔ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => f ⟨v, y⟩) x := by
  refine ⟨fun h => h.comp x (mdifferentiable_sigmaMk v x), fun h =>
    mdifferentiableAt_of_comp_symm ?_⟩
  rw [chartAt_sigmaMk_apply]
  change DifferentiableAt ℂ ((fun y => f ⟨v, y⟩) ∘ (chartAt ℂ x).symm) _
  simpa [chartAt_self_eq, differentiableWithinAt_univ] using ((mdifferentiableAt_iff _ _).1 h).2

end StableMappingClass.Moduli

namespace CurveField.Complex

variable {K : Type*} [Field K] [Algebra ℂ K] [IsCurveField ℂ K]

/-- A meromorphic function on the surface of a field is an element of it, which is regular with the
same value where the function is holomorphic. -/
theorem exists_element_of_meromorphicOn {f : Surface K → ℂ}
    (hf : RiemannSurface.MeromorphicOn f univ) :
    ∃ h : K, ∀ x : Surface K, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x →
      h ∈ x.place.ring ∧ value x h = f x := by
  obtain ⟨F, hFf, hF, hd⟩ := hf.exists_eventuallyEq
  obtain ⟨h, hh⟩ := exists_eventuallyEq_value hF hf.finite_setOf_order_neg.toFinset
    fun x hx => hd x (by simpa using hx)
  refine ⟨h, fun x hx => ?_⟩
  have h1 : f =ᶠ[𝓝[≠] x] fun y => value y h := by
    have := mem_codiscrete.1 hFf x
    rw [disjoint_principal_right, compl_compl] at this
    filter_upwards [this, hh x] with y hy hy'
    exact hy.symm.trans hy'
  have hm : h ∈ x.place.ring := by
    rcases eq_or_ne h 0 with rfl | h0
    · exact zero_mem _
    · exact mem_ring_of_ord_nonneg _ (ord_nonneg_of_tendsto h0
        ((RiemannSurface.tendsto_comp_chartAt_symm hx).congr'
          ((tendsto_chartAt_symm_punctured x).eventually h1)))
  exact ⟨hm, (((hx.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (mdifferentiableAt_value hm).continuousAt).1 h1).eq_of_nhds).symm⟩

end CurveField.Complex

namespace GromovWitten

variable {X : Over (Spec (CommRingCat.of ℂ))}

/-- A compact Riemann surface becomes a nodal one by the pairs of points with the same image, if at
most two points have the same image and these pairs are finitely many. -/
theorem exists_isPointSurface_of_encard {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] {q : S → analyticPoints X} (hs : Surjective q)
    (h2 : ∀ p, (q ⁻¹' {p}).encard ≤ 2) (hf : {p | (q ⁻¹' {p}).encard = 2}.Finite)
    (he : ∀ {U : X.left.Opens} (s : Γ(X.left, U)), ∃ F : S → ℂ,
      RiemannSurface.MeromorphicOn F univ ∧
        ∀ x, q x ∈ pointsIn U → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x ∧ F x = evalOrZero s (q x))
    (hn : ∀ {U : X.left.Opens} {F : S → ℂ}, RiemannSurface.MeromorphicOn F univ →
      (∀ x, q x ∈ pointsIn U → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x) →
      (∀ x y, q x ∈ pointsIn U → q x = q y → F x = F y) →
      ∃ s : Γ(X.left, U), ∀ x, q x ∈ pointsIn U → F x = evalOrZero s (q x)) :
    ∃ (N : NodalCurve 0) (q : N.carrier → analyticPoints X), IsPointSurface N q := by
  obtain ⟨m, ⟨e⟩⟩ := finite_iff_exists_equiv_fin.1 hf.to_subtype
  choose b b' hne hb using fun i : Fin m => encard_eq_two.1 (e.symm i).2
  have h1 (i : Fin m) : q (b i) = e.symm i := (hb i).ge (.inl rfl)
  have h1' (i : Fin m) : q (b' i) = e.symm i := (hb i).ge (.inr rfl)
  refine ⟨{ carrier := S, nodes := m, node := fun i => (b i, b' i), mark := fun i => i.elim0,
            injective_branch := ?_, injective_mark := fun i => i.elim0,
            mark_ne_branch := fun i => i.elim0 }, q, hs, fun {x y} => ⟨fun hxy => ?_, ?_⟩, he, hn⟩
  · have h3 (p : Fin m × Bool) : q (if p.2 then b' p.1 else b p.1) = e.symm p.1 := by
      split_ifs
      exacts [h1' _, h1 _]
    rintro ⟨i, ε⟩ ⟨j, δ⟩ hij
    obtain rfl : i = j := e.symm.injective (Subtype.ext ((h3 (i, ε)).symm.trans
      ((congrArg q hij).trans (h3 (j, δ)))))
    cases ε <;> cases δ
    · rfl
    · exact absurd hij (hne i)
    · exact absurd hij.symm (hne i)
    · rfl
  · refine or_iff_not_imp_left.2 fun hne' => ?_
    have h3 : ({x, y} : Set S) = q ⁻¹' {q x} := (toFinite _).eq_of_subset_of_encard_le
      (by rintro z (rfl | rfl); exacts [rfl, hxy.symm]) ((h2 _).trans (encard_pair hne').ge)
    have hm : (q ⁻¹' {q x}).encard = 2 := h3 ▸ encard_pair hne'
    have h4 := h3.trans ((congrArg (fun p => q ⁻¹' {p.1}) (e.symm_apply_apply ⟨q x, hm⟩)).symm.trans
      (hb (e ⟨q x, hm⟩)))
    exact ⟨e ⟨q x, hm⟩, Sym2.eq_iff.2 (pair_eq_pair_iff.1 h4.symm)⟩
  · rintro (rfl | ⟨i, hi⟩)
    · rfl
    · rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(h1 i).trans (h1' i).symm, (h1' i).trans (h1 i).symm]

attribute [local instance] sigmaChartedSpace riemannSurface_sigma

/-- **The surface of the branches** of a curve is that of its complex points. -/
theorem IsBranchMap.exists_isPointSurface {ι : Type} [Finite ι] {K : ι → Type} [∀ k, Field (K k)]
    [∀ k, Algebra ℂ (K k)] [∀ k, IsCurveField ℂ (K k)]
    {q : (Σ k, Surface (K k)) → analyticPoints X} (hq : IsBranchMap q) :
    ∃ (N : NodalCurve 0) (q : N.carrier → analyticPoints X), IsPointSurface N q := by
  refine exists_isPointSurface_of_encard hq.surjective hq.encard_le hq.finite_nodes
    (fun {U} s => ?_) fun {U F} hF hd hn => ?_
  · obtain ⟨z, hz⟩ := hq.exists_element s
    refine ⟨fun b => value b.2 (z b.1), ?_, ?_⟩
    · rintro ⟨k, x⟩ -
      exact meromorphicAt_sigmaMk_iff.2 (meromorphicAt_value (z k) x)
    · rintro ⟨k, x⟩ hx
      exact ⟨mdifferentiableAt_sigmaMk_iff.2 (mdifferentiableAt_value (hz ⟨k, x⟩ hx).1),
        (hz ⟨k, x⟩ hx).2⟩
  · choose z hz using fun k => exists_element_of_meromorphicOn
      (f := fun y : Surface (K k) => F ⟨k, y⟩) fun x _ =>
        meromorphicAt_sigmaMk_iff.1 (hF ⟨k, x⟩ trivial)
    have hz' (x : Σ k, Surface (K k)) (hx : q x ∈ pointsIn U) :=
      hz x.1 x.2 (mdifferentiableAt_sigmaMk_iff.1 (hd x hx))
    obtain ⟨s, hs⟩ := hq.exists_section (U := U) (z := z) (fun x hx => (hz' x hx).1)
      fun x y hx hxy => (hz' x hx).2.trans ((hn x y hx hxy).trans (hz' y (hxy ▸ hx)).2.symm)
    exact ⟨s, fun x hx => (hz' x hx).2.symm.trans (hs x hx)⟩

/-- **The normalisation of a curve with nodes**: the complex points of a proper curve with at most
nodes are a nodal Riemann surface. -/
theorem exists_isPointSurface [IsProper X.hom]
    (hX : ∀ x, FurtherNotions.StableMap.HasAxesChart X.hom x) :
    ∃ (N : NodalCurve 0) (q : N.carrier → analyticPoints X), IsPointSurface N q := by
  obtain ⟨ι, _, K, _, _, _, q, hq⟩ := exists_isBranchMap hX
  exact hq.exists_isPointSurface

end GromovWitten

end
