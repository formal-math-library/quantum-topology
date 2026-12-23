/-
The restriction of a bifold bundle to some of the charts of an atlas.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Extension

/-!
# Restriction of bundles to some charts

A bifold bundle restricts to each set of charts which covers.  Every bundle over the given charts is
such a restriction, where the other charts have convex domains.

## Main definitions

* `InstantonWeb.BifoldBundle.part`: the restriction.

## Main results

* `InstantonWeb.exists_part_eq`: every bundle over the given charts is a restriction.
-/

open scoped Manifold ContDiff Topology
open Set Filter FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- A bundle is given by its changes of frames. -/
theorem BifoldBundle.eq_of_transition_eq {P Q : BifoldBundle A}
    (h : P.transition = Q.transition) : P = Q := by
  cases P
  cases Q
  subst h
  rfl

/-- The change of frames between two points through a third. -/
theorem BifoldBundle.star_transition_mul (Q : BifoldBundle A) {i j l : A.Index}
    {x y z : Coord n} (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y)
    (hz : A.IsRegularPoint l z) (e : A.chart i x = A.chart l z) (e' : A.chart j y = A.chart l z) :
    star (Q.transition j l y z) * Q.transition i l x z = Q.transition i j x y := by
  rw [← Q.transition_comp i j l x y z hx hy hz (e.trans e'.symm) e', ← mul_assoc,
    (Q.isRotation j l y z hy hz e').1, one_mul]

/-- The bundle with changes of frames `t` which agree with those of `Q` between regular points. -/
def BifoldBundle.withTransition (Q : BifoldBundle A)
    (t : A.Index → A.Index → Coord n → Coord n → End3)
    (h : ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
      t i j x y = Q.transition i j x y) : BifoldBundle A where
  transition := t
  isRotation i j x y hx hy e := h i j x y hx hy e ▸ Q.isRotation i j x y hx hy e
  transition_self i x hx := (h i i x x hx hx rfl).trans (Q.transition_self i x hx)
  transition_comp i j l x y z hx hy hz e e' := by
    rw [h i j x y hx hy e, h j l y z hy hz e', h i l x z hx hz (e.trans e')]
    exact Q.transition_comp i j l x y z hx hy hz e e'
  exists_extension i j U ψ hψ := by
    obtain ⟨k, hk, he⟩ := Q.exists_extension i j U ψ hψ
    refine ⟨k, hk, fun r hr hf => (he r hr hf).trans (h i j r (ψ r) ⟨hψ.2.1 hr, hf⟩
      ⟨hψ.2.2.1 hr, (isFree_iff_of_isLift hψ hr).2 hf⟩ (hψ.2.2.2.2 r hr).symm).symm⟩
  nontrivial_action i x hx s hs h1 hsx hst U k hU hxU hk he := by
    refine Q.nontrivial_action i x hx s hs h1 hsx hst U k hU hxU hk fun r hr hrf => ?_
    have hl := GaugeAnalysis.isLift_signAct i hs
    exact (he r hr hrf).trans (h i i r _ hrf
      ⟨hl.2.2.1 hrf.1, (isFree_iff_of_isLift hl hrf.1).2 hrf.2⟩ (hl.2.2.2.2 r hrf.1).symm)

variable {ι : Type} {κ : ι → A.Index} (hκ : A.Covers κ)

/-- The restriction of a bundle to the charts `κ j`. -/
def BifoldBundle.part (Q : BifoldBundle A) : BifoldBundle (A.part hκ) where
  transition j k := Q.transition (κ j) (κ k)
  isRotation j k := Q.isRotation (κ j) (κ k)
  transition_self j := Q.transition_self (κ j)
  transition_comp j k l := Q.transition_comp (κ j) (κ k) (κ l)
  exists_extension j k := Q.exists_extension (κ j) (κ k)
  nontrivial_action j := Q.nontrivial_action (κ j)

/-- **Every bundle over charts which cover is the restriction of a bundle over all charts**, where
the other charts have convex domains. -/
theorem exists_part_eq (hi : κ.Injective) (hA : ∀ i ∉ range κ, Convex ℝ (A.domain i))
    (P : BifoldBundle (A.part hκ)) : ∃ Q : BifoldBundle A, Q.part hκ = P := by
  obtain ⟨Q, hQ⟩ := exists_bundle_of_part hi hA P
  let t : ι → A.Index → Coord n → Coord n → End3 := fun j =>
    Function.extend κ (P.transition j) (Q.transition (κ j))
  refine ⟨Q.withTransition (Function.extend κ t Q.transition) fun i i' x y hx hy e => ?_, ?_⟩
  · by_cases h : i ∈ range κ
    · obtain ⟨j, rfl⟩ := h
      rw [hi.extend_apply]
      by_cases h' : i' ∈ range κ
      · obtain ⟨k, rfl⟩ := h'
        rw [show t j (κ k) = _ from hi.extend_apply _ _ k, hQ j k x y hx hy e]
      · rw [show t j i' = _ from Function.extend_apply' _ _ _ h']
    · rw [Function.extend_apply' _ _ _ h]
  · refine BifoldBundle.eq_of_transition_eq (funext fun j => funext fun k => ?_)
    exact (congrFun (hi.extend_apply t _ j) (κ k)).trans (hi.extend_apply _ _ k)

end InstantonWeb
