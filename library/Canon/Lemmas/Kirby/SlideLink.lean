/-
The link obtained from a link by sliding one component over another along a band.
-/
import Canon.Lemmas.Kirby.BandSumDirection
import Canon.Knot.Tube
import Canon.Knot.IntFramed
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Knot.TubeTransfer

/-!
# Sliding a component of a link over another one

Let `L` be a link in a 3-manifold, `ε` a choice of orientations of its components and `T` a tube of
the reoriented link `L.reorient ε`.  Let `i ≠ j` be two components, and let `b` be a chart of a
band that joins the component `i` of the reoriented link to the parallel `T.parallel j` of the
component `j`: the line `x = 0` of the chart runs along the component `i` and the line `x = 1`
runs backwards along the parallel.  If the band misses the other components, replacing the
component `i` of `L` by the band sum gives a new link.

## Main definitions and results

* `Knot.Link.replaceComponent`: the link with one component replaced by a knot that misses the
  other components.
* `Knot.Tube.parallel_ne`: the parallel of a component with respect to a tube of the whole link
  misses the link.
* `Knot.Tube.reorientFalse`: a tube of `L` as a tube of `L.reorient fun _ => false`.
* `Kirby.slideLink`: the link in which the component `i` has been replaced by its band sum with
  the parallel of the component `j`.
* `Kirby.slideLink_of_ne`, `Kirby.slideLink_component`: its components.
* `Kirby.isBandSum_slideLink`, `Kirby.slideLink_codirected_left`,
  `Kirby.slideLink_codirected_right`: the new component is a band sum that runs along both knots
  in their own direction.
-/

open scoped Manifold ContDiff
open Real

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The components of a link after the `i`-th one has been replaced by the knot `K`. -/
noncomputable def replaceFun (L : Link I M n) (i : Fin n) (K : Link I M 1) (k : Fin n) : ℝ → M :=
  if k = i then K 0 else L k

/-- The replaced component is the new knot. -/
theorem replaceFun_self (L : Link I M n) (i : Fin n) (K : Link I M 1) :
    replaceFun L i K i = K 0 := if_pos rfl

/-- The other components are not changed. -/
theorem replaceFun_of_ne (L : Link I M n) {i k : Fin n} (K : Link I M 1) (hk : k ≠ i) :
    replaceFun L i K k = L k := if_neg hk

/-- The link obtained from `L` by replacing its `i`-th component by the knot `K`, which does not
meet the other components of `L`. -/
noncomputable def replaceComponent (L : Link I M n) (i : Fin n) (K : Link I M 1)
    (h : ∀ k, k ≠ i → ∀ s t, K 0 s ≠ L k t) : Link I M n where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun := replaceFun L i K
  contMDiff' k := by
    rcases eq_or_ne k i with rfl | hk
    · rw [replaceFun_self]
      exact K.contMDiff 0
    · rw [replaceFun_of_ne L K hk]
      exact L.contMDiff k
  periodic' k := by
    rcases eq_or_ne k i with rfl | hk
    · rw [replaceFun_self]
      exact K.periodic 0
    · rw [replaceFun_of_ne L K hk]
      exact L.periodic k
  mfderiv_ne_zero' k t := by
    rcases eq_or_ne k i with rfl | hk
    · rw [replaceFun_self]
      exact K.mfderiv_ne_zero 0 t
    · rw [replaceFun_of_ne L K hk]
      exact L.mfderiv_ne_zero k t
  injective' k l s t hst := by
    rcases eq_or_ne k i with rfl | hk <;> rcases eq_or_ne l k with rfl | hl
    · rw [replaceFun_self] at hst
      exact ⟨rfl, (K.injective hst).2⟩
    · rw [replaceFun_self, replaceFun_of_ne L K hl] at hst
      exact absurd hst (h l hl s t)
    · rw [replaceFun_of_ne L K hk] at hst
      exact ⟨rfl, (L.injective hst).2⟩
    · rcases eq_or_ne l i with rfl | hli
      · rw [replaceFun_of_ne L K hk, replaceFun_self] at hst
        exact absurd hst.symm (h k hk t s)
      · rw [replaceFun_of_ne L K hk, replaceFun_of_ne L K hli] at hst
        exact L.injective hst

/-- The replaced component is the new knot. -/
theorem replaceComponent_self (L : Link I M n) (i : Fin n) (K : Link I M 1)
    (h : ∀ k, k ≠ i → ∀ s t, K 0 s ≠ L k t) : L.replaceComponent i K h i = K 0 :=
  replaceFun_self L i K

/-- The other components are not changed. -/
theorem replaceComponent_of_ne (L : Link I M n) {i k : Fin n} (K : Link I M 1)
    (h : ∀ k, k ≠ i → ∀ s t, K 0 s ≠ L k t) (hk : k ≠ i) : L.replaceComponent i K h k = L k :=
  replaceFun_of_ne L K hk

/-- The replaced component, as a knot, is the new knot. -/
theorem component_replaceComponent (L : Link I M n) (i : Fin n) (K : Link I M 1)
    (h : ∀ k, k ≠ i → ∀ s t, K 0 s ≠ L k t) : (L.replaceComponent i K h).component i = K := by
  refine Link.ext fun l t => ?_
  have hl : l = 0 := Subsingleton.elim _ _
  subst hl
  exact congrFun (replaceComponent_self L i K h) t

/-- Reorienting a link by `δ` and then by `δ` combined with `ε` is reorienting it by `ε`. -/
theorem reorient_reorient_xor (L : Link I M n) (δ ε : Fin n → Bool) :
    (L.reorient δ).reorient (fun k => xor (δ k) (ε k)) = L.reorient ε := by
  rw [reorient_reorient]
  congr 1
  funext k
  cases δ k <;> cases ε k <;> rfl

/-- Reorienting a link by `δ` and then by the opposite of `δ` combined with `ε` gives the reverse
of the link reoriented by `ε`. -/
theorem reorient_reorient_not_xor (L : Link I M n) (δ ε : Fin n → Bool) :
    (L.reorient δ).reorient (fun k => !xor (δ k) (ε k)) = (L.reorient ε).reverse := by
  rw [reorient_reorient, reverse, reorient_reorient]
  congr 1
  funext k
  cases δ k <;> cases ε k <;> rfl

/-- A component of the reverse of a link, as a knot, is the reverse of that component. -/
theorem component_reverse (L : Link I M n) (i : Fin n) :
    L.reverse.component i = (L.component i).reverse :=
  Link.ext fun _ _ => rfl

/-- A component that a reorientation keeps is, as a knot, the component of the link. -/
theorem component_reorient_of_eq_false (L : Link I M n) {ε : Fin n → Bool} {i : Fin n}
    (h : ε i = false) : (L.reorient ε).component i = L.component i :=
  Link.ext fun _ t => by
    change L i (flip (ε i) t) = L i t
    rw [h, flip_false]

/-- A component that a reorientation reverses is, as a knot, the reverse of the component of the
link. -/
theorem component_reorient_of_eq_true (L : Link I M n) {ε : Fin n → Bool} {i : Fin n}
    (h : ε i = true) : (L.reorient ε).component i = (L.component i).reverse :=
  Link.ext fun _ t => by
    change L i (flip (ε i) t) = L i (flip true t)
    rw [h]

end Link

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The parallel of a component with respect to a tube of the whole link does not meet the
link. -/
theorem parallel_ne (T : Tube L) (j k : Fin n) (s t : ℝ) : T.parallel j 0 s ≠ L k t := by
  intro h
  have h1 : T j (s, 1) = T k (t, 0) := h.trans (T.core k t).symm
  exact one_ne_zero (T.injective h1).2.1

/-- A tube of a link, as a tube of the same link with the orientations of all components kept:
`L.reorient fun _ => false` has the same components as `L`. -/
def reorientFalse (T : Tube L) : Tube (L.reorient fun _ => false) where
  toFun := T.toFun
  contMDiff' := T.contMDiff'
  periodic' := T.periodic'
  mfderiv_injective' := T.mfderiv_injective'
  injective' := T.injective'
  core' := T.core'

/-- The solid tori of the tube `T.reorientFalse` are those of `T`. -/
theorem reorientFalse_apply (T : Tube L) (i : Fin n) (p : ℝ × ℂ) : T.reorientFalse i p = T i p :=
  rfl

/-- The parallels with respect to the tube of the reversed link are the reversed parallels. -/
theorem parallel_rev (T : Tube L) (j : Fin n) : T.rev.parallel j = (T.parallel j).reverse :=
  Link.ext fun _ t => by
    change T j (-t, (starRingEnd ℂ) 1) = T j (-t, 1)
    rw [map_one]

/-- A component of the reversed link and its parallel with respect to the tube `T.rev` form the
reverse of the link formed by the component and its parallel with respect to `T`. -/
theorem corePair_rev (T : Tube L) (j : Fin n) : T.rev.corePair j = (T.corePair j).reverse :=
  Link.ext fun l t => by
    change T j (-t, (starRingEnd ℂ) ((l : ℕ) : ℂ)) = T j (-t, ((l : ℕ) : ℂ))
    rw [map_natCast]

/-- The open solid tori of the tube `T.rev` of the reversed link are those of `T`. -/
theorem rev_image_ball (T : Tube L) (j : Fin n) :
    T.rev j '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1) = T j '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1) := by
  ext x
  constructor
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    refine ⟨(-t, (starRingEnd ℂ) w), ⟨Set.mem_univ _, ?_⟩, rfl⟩
    rw [mem_ball_zero_iff] at hw ⊢
    rwa [RCLike.norm_conj]
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    refine ⟨(-t, (starRingEnd ℂ) w), ⟨Set.mem_univ _, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff] at hw ⊢
      rwa [RCLike.norm_conj]
    · change T j (- -t, (starRingEnd ℂ) ((starRingEnd ℂ) w)) = T j (t, w)
      rw [neg_neg, Complex.conj_conj]

end Tube

end Knot

namespace Kirby

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- A component of a link and the parallel of a component with respect to a tube of the whole
link have disjoint images. -/
theorem disjoint_component_parallel {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (i j : Fin n) :
    Disjoint (L.component i).carrier (T.parallel j).carrier := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [carrier_knot] at hx hx'
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, ht⟩ := hx'
  exact T.parallel_ne j i t s ht

section Slide

variable (L : Knot.Link (𝓡 3) M n) (ε : Fin n → Bool) (T : Knot.Tube (L.reorient ε))
  (i j : Fin n) (b : ℝ × ℝ → M) (c : ℝ)
  (hb : IsBand b ((L.reorient ε).component i) (T.parallel j))
  (h₀ : ∀ y, b (0, y) = (L.reorient ε) i (π * y)) (h₁ : ∀ y, b (1, y) = T j (c - π * y, 1))
  (hmiss : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, ∀ k, k ≠ i → b p ∉ Set.range (L k))

/-- The band sum of the component `i` of the reoriented link `L.reorient ε` with the parallel of
the component `j`, read off the chart `b` of the band. -/
noncomputable def slideKnot : Knot.Link (𝓡 3) M 1 :=
  bandSumKnot b ((L.reorient ε).component i) (T.parallel j) c hb
    (disjoint_component_parallel T i j) h₀ h₁

/-- A point of a component of the link is a point of the same component of the reoriented
link. -/
theorem exists_reorient_eq (k : Fin n) (t : ℝ) : ∃ s, (L.reorient ε) k s = L k t :=
  ⟨Knot.Link.flip (ε k) t, congrArg (L k) (Knot.Link.flip_flip (ε k) t)⟩

include hmiss in
/-- The band sum does not meet the components of the link other than the `i`-th one. -/
theorem slideKnot_ne (k : Fin n) (hk : k ≠ i) (s t : ℝ) :
    slideKnot L ε T i j b c hb h₀ h₁ 0 s ≠ L k t := by
  intro h
  have hsum := isBandSum_bandSumKnot hb (disjoint_component_parallel T i j) h₀ h₁
  have hmem : slideKnot L ε T i j b c hb h₀ h₁ 0 s ∈
      ((L.reorient ε).component i).carrier ∪ b '' Set.Icc (0 : ℝ × ℝ) 1 ∪
        (T.parallel j).carrier :=
    hsum.2.2.1 (knot_mem_carrier _ s)
  rw [h] at hmem
  rcases hmem with (hmem | hmem) | hmem
  · rw [carrier_knot] at hmem
    obtain ⟨u, hu⟩ := hmem
    obtain ⟨v, hv⟩ := exists_reorient_eq L ε k t
    have h2 : (L.reorient ε) i u = (L.reorient ε) k v := hu.trans hv.symm
    exact hk ((L.reorient ε).injective h2).1.symm
  · obtain ⟨p, hp, hpe⟩ := hmem
    exact hmiss p hp k hk ⟨t, hpe.symm⟩
  · rw [carrier_knot] at hmem
    obtain ⟨u, hu⟩ := hmem
    obtain ⟨v, hv⟩ := exists_reorient_eq L ε k t
    exact T.parallel_ne j k u v (hu.trans hv.symm)

/-- The link obtained from `L` by sliding the component `i` over the component `j` along the band
with chart `b`: the component `i` is replaced by the band sum of the component `i` of
`L.reorient ε` with the parallel of the component `j` with respect to the tube `T`; the other
components are those of `L`. -/
noncomputable def slideLink : Knot.Link (𝓡 3) M n :=
  L.replaceComponent i (slideKnot L ε T i j b c hb h₀ h₁)
    (slideKnot_ne L ε T i j b c hb h₀ h₁ hmiss)

/-- The components other than the `i`-th one are not changed by the slide. -/
theorem slideLink_of_ne {k : Fin n} (hk : k ≠ i) :
    slideLink L ε T i j b c hb h₀ h₁ hmiss k = L k :=
  Knot.Link.replaceComponent_of_ne L _ _ hk

/-- The new `i`-th component is the band sum. -/
theorem slideLink_component :
    (slideLink L ε T i j b c hb h₀ h₁ hmiss).component i = slideKnot L ε T i j b c hb h₀ h₁ :=
  Knot.Link.component_replaceComponent L i _ _

/-- The new `i`-th component is a band sum of the component `i` of the reoriented link and the
parallel of the component `j`, along the band with chart `b`. -/
theorem isBandSum_slideLink :
    IsBandSum b ((L.reorient ε).component i) (T.parallel j)
      ((slideLink L ε T i j b c hb h₀ h₁ hmiss).component i) := by
  rw [slideLink_component]
  exact isBandSum_bandSumKnot hb (disjoint_component_parallel T i j) h₀ h₁

/-- At every common point of the new component and the component `i` of the reoriented link
their velocities are positively proportional. -/
theorem slideLink_codirected_left (s t : ℝ)
    (hst : (slideLink L ε T i j b c hb h₀ h₁ hmiss).component i 0 s =
      (L.reorient ε).component i 0 t) :
    ∃ r : ℝ, 0 < r ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((slideLink L ε T i j b c hb h₀ h₁ hmiss).component i 0) s (1 : ℝ) =
        r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((L.reorient ε).component i 0) t (1 : ℝ) := by
  rw [slideLink_component] at hst ⊢
  exact bandSumKnot_codirected_left hb (disjoint_component_parallel T i j) h₀ h₁ s t hst

/-- At every common point of the new component and the parallel of the component `j` their
velocities are positively proportional. -/
theorem slideLink_codirected_right (s t : ℝ)
    (hst : (slideLink L ε T i j b c hb h₀ h₁ hmiss).component i 0 s = T.parallel j 0 t) :
    ∃ r : ℝ, 0 < r ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((slideLink L ε T i j b c hb h₀ h₁ hmiss).component i 0) s (1 : ℝ) =
        r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.parallel j 0) t (1 : ℝ) := by
  rw [slideLink_component] at hst ⊢
  exact bandSumKnot_codirected_right hb (disjoint_component_parallel T i j) h₀ h₁ s t hst

end Slide

end Kirby
