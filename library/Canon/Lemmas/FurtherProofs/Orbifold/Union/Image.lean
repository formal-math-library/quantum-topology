/-
Unions of orbifolds, and their images under local homeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TrivialAlgebra
import Canon.Lemmas.FurtherProofs.Orbifold.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Agree

/-!
# Unions and images of orbifolds

A space which is covered by parts of two orbifolds is an orbifold, if the parts look the same where
they meet.

Let a map from an open part of an orbifold be a local homeomorphism, such that points with the same
value have isomorphic neighbourhoods over the values.  If two open parts on which the map is
injective have the whole space as their image, then the space is an orbifold, and the map is a local
diffeomorphism.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.exists_union`: unions of two orbifolds.
* `FurtherProofs.Orbifold.MetricFrame.exists_image`: images of orbifolds.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ}
  {X Z : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [TopologicalSpace Z]

/-- **Unions of orbifolds.**  The space is covered by parts of two orbifolds, which look the same
where both parts meet. -/
theorem MetricFrame.exists_union [I.Boundaryless] [T2Space X] [T4Space Z] {X' : Type*}
    [TopologicalSpace X'] [OrbifoldSpace I X'] {T : MetricFrame I X n} {T' : MetricFrame I X' n}
    {a : OpenPartialHomeomorph X Z} {a' : OpenPartialHomeomorph X' Z} (ha : a.source.Nonempty)
    (ha' : a'.source.Nonempty) (hZ : a.target ∪ a'.target = univ)
    (h : T'.IsPositive T (a'.trans a.symm)) :
    ∃ (_ : OrbifoldSpace I Z) (T₀ : MetricFrame I Z n),
      T.IsPositive T₀ a ∧ T'.IsPositive T₀ a' := by
  obtain ⟨O₀, T₀, F₀, h1, h2⟩ := QuaternionBundle.exists_agreesAlong_of_nonempty ha ha' hZ
    (QuaternionBundle.agreesAlong_trivial h)
  exact ⟨O₀, T₀, h1.isPositive, h2.isPositive⟩

/-- **Images of orbifolds.** -/
theorem MetricFrame.exists_image [I.Boundaryless] [T2Space X] [T4Space Z] (T : MetricFrame I X n)
    {q : X → Z} {O U U' : Set X} (hU : IsOpen U) (hU' : IsOpen U') (hne : U.Nonempty)
    (hne' : U'.Nonempty) (hUO : U ⊆ O) (hUO' : U' ⊆ O) (hqU : InjOn q U) (hqU' : InjOn q U')
    (hZ : q '' U ∪ q '' U' = univ)
    (hq : ∀ x ∈ O, ∃ j : OpenPartialHomeomorph X Z, x ∈ j.source ∧ j =ᶠ[𝓝 x] q)
    (h : ∀ x ∈ O, ∀ y ∈ O, q x = q y → ∃ j : OpenPartialHomeomorph X X,
      x ∈ j.source ∧ j x = y ∧ q ∘ j =ᶠ[𝓝 x] q ∧ T.IsPositive T j) :
    ∃ _ : OrbifoldSpace I Z, ∀ x ∈ O, IsLocalDiffeomorphAt I I q x := by
  have : Nonempty X := ⟨hne.some⟩
  obtain ⟨a, rfl, ha⟩ := MetricBundle.exists_openPartialHomeomorph hU hqU fun x hx => hq x (hUO hx)
  obtain ⟨a', rfl, ha'⟩ :=
    MetricBundle.exists_openPartialHomeomorph hU' hqU' fun x hx => hq x (hUO' hx)
  obtain rfl : ⇑a = q := funext ha
  have h1 : T.IsPositive T (a'.trans a.symm) := .of_forall fun x hx => by
    have h2 : a (a.symm (a' x)) = a' x := a.right_inv hx.2
    obtain ⟨j, hxj, hj, hj', hp⟩ := h x (hUO' hx.1) _ (hUO (a.map_target hx.2))
      ((ha' x).symm.trans h2.symm)
    refine ⟨j, hxj, ?_, hp⟩
    filter_upwards [(j.continuousAt hxj).eventually_mem (a.open_source.mem_nhds
      (hj ▸ a.map_target hx.2)), hj'] with y hy hy'
    exact (a.left_inv hy).symm.trans (congrArg a.symm (hy'.trans (ha' y).symm))
  obtain ⟨O₀, T₀, h2, h3⟩ := exists_union hne hne'
    (by rwa [← a.image_source_eq_target, ← a'.image_source_eq_target, funext ha']) h1
  have h4 {x : X} (hx : x ∈ a.source ∪ a'.source) : IsLocalDiffeomorphAt I I a x :=
    hx.elim (fun hx => (h2 x hx).choose_spec.1.isLocalDiffeomorphAt) fun hx =>
      (h3 x hx).choose_spec.1.isLocalDiffeomorphAt.congr_of_eventuallyEq
        (.of_forall fun y => (ha' y).symm)
  refine ⟨O₀, fun x hx => ?_⟩
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ a.source ∪ a'.source, a y = a x := by
    obtain ⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩ := hZ.ge (mem_univ (a x))
    exacts [⟨y, .inl hy, hyx⟩, ⟨y, .inr hy, hyx⟩]
  obtain ⟨j, hxj, rfl, hj', hp⟩ := h x hx y (union_subset hUO hUO' hy) hyx.symm
  obtain ⟨e, he, -⟩ := hp x hxj
  exact (he.isLocalDiffeomorphAt.comp (h4 hy)).congr_of_eventuallyEq hj'.symm

end FurtherProofs.Orbifold
