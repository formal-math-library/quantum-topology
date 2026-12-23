/-
The signed crossing matrix of a Heegaard diagram presents the first homology of the manifold.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.CircleClasses

/-!
# The crossing matrix presents the first homology

For a Heegaard diagram with a cell code the heights in bands about the lower circles orient the
code, and with the resulting local signs the degree of the dual map of the band of a lower circle
along an upper circle is the signed number of their crossings.  So the abelianised fundamental
group of the manifold is the cokernel of the signed crossing matrix, and has as many elements as
the absolute value of its determinant, if that is not zero.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, proof of
Corollary 1.2.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BDC

/-- A second parametrisation of an embedded circle multiplies all degrees by `1`, or all by
`-1`. -/
theorem exists_units_degree_comp {X : Type*} [TopologicalSpace X] (a f : C(Circle, X))
    (ha : IsEmbedding a) (hf : IsEmbedding f) (h : range a = range f) :
    ∃ ε : ℤˣ, ∀ u : C(X, Circle),
      Circle.degree (u.comp a) = (ε : ℤ) * Circle.degree (u.comp f) := by
  choose k hk using fun z => h.subset (mem_range_self z)
  choose l hl using fun z => h.symm.subset (mem_range_self z)
  let K : C(Circle, Circle) :=
    ⟨k, by rw [hf.continuous_iff, show f ∘ k = a from funext hk]; exact a.continuous⟩
  let L : C(Circle, Circle) :=
    ⟨l, by rw [ha.continuous_iff, show a ∘ l = f from funext hl]; exact f.continuous⟩
  have hKL : K.comp L = ContinuousMap.id Circle :=
    ContinuousMap.ext fun z => hf.injective ((hk (l z)).trans (hl z))
  have h1 : Circle.degree K * Circle.degree L = 1 := by
    rw [← Circle.degree_comp, hKL, Circle.degree_id]
  refine ⟨Units.mkOfMulEqOne _ _ h1, fun u => ?_⟩
  rw [show u.comp a = (u.comp f).comp K from ContinuousMap.ext fun z => congrArg u (hk z).symm,
    Circle.degree_comp, mul_comm]
  rfl

/-- A map to the circle with degree `1` or `-1` along a curve can be turned to degree `1`. -/
theorem exists_degree_eq_one {X : Type*} [TopologicalSpace X] {ι : Type*} [DecidableEq ι]
    (c : ι → C(Circle, X)) (u : C(X, Circle)) (i : ι) (ε : ℤˣ)
    (h : ∀ k, Circle.degree (u.comp (c k)) = if i = k then (ε : ℤ) else 0) :
    ∃ v : C(X, Circle), ∀ k, Circle.degree (v.comp (c k)) = if i = k then 1 else 0 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨u, by simpa using h⟩
  · refine ⟨u⁻¹, fun k => ?_⟩
    have h2 := Bruschlinsky.degree_cls (c k) u⁻¹
    rw [Bruschlinsky.cls_inv, map_neg, Bruschlinsky.degree_cls, h k] at h2
    rw [← h2]
    split_ifs <;> simp

/-- Disjoint smooth circles with connected complement have maps to the circle whose degrees along
any parametrisations of them form the identity matrix. -/
theorem exists_dual_circleMaps {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (o : Canon.ManifoldOrientation (𝓡 2) X) {n : ℕ} {f : Fin n → Circle → X}
    (hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (f i))
    (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (hconn : IsPreconnected (⋃ i, range (f i))ᶜ) (a : Fin n → C(Circle, X))
    (ha : ∀ i, IsEmbedding (a i)) (har : ∀ i, range (a i) = range (f i)) :
    ∃ v : Fin n → C(X, Circle),
      ∀ i k, Circle.degree ((v i).comp (a k)) = if i = k then 1 else 0 := by
  suffices h : ∀ i, ∃ v : C(X, Circle),
      ∀ k, Circle.degree (v.comp (a k)) = if i = k then 1 else 0 from Classical.skolem.1 h
  intro i
  obtain ⟨u, hu, hone⟩ := Diag.exists_circleMap_degree_eq_one o hf hd hconn i
  choose ε hε using fun k => exists_units_degree_comp (a k)
    ⟨f k, (hf k).isEmbedding.continuous⟩ (ha k) (hf k).isEmbedding (har k)
  refine exists_degree_eq_one a u i (ε i) fun k => ?_
  rw [hε]
  rcases eq_or_ne i k with rfl | hne
  · rw [hone, mul_one, if_pos rfl]
  · rw [if_neg hne, Circle.degree_eq_zero_of_ne_neg_one fun z hz => ?_, mul_zero]
    have := congrArg (fun z : Circle => (z : ℂ)) ((hu k hne.symm z).symm.trans hz)
    norm_num at this

end FurtherProofs.RationalSurgery.FloerAnalysis.BDC
