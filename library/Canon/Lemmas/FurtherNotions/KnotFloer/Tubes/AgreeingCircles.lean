/-
Lemmas only: circles that agree near the upper circles of a diagram.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Parity.TriangleParity
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments

/-!
# Circles that agree near a set

Two families of circles may agree near the circles of a third family.  Then they have the same
common points with it, with the same signs.

## Main definitions

* `FurtherNotions.KnotFloer.AgreeNear U b b'`: the circles `b` and `b'` agree near the set `U`.

## Main results

* `FurtherNotions.KnotFloer.AgreeNear.crosses`: the second family crosses the third if the first does.
* `FurtherNotions.KnotFloer.AgreeNear.torus_inter_eq`: the same tuples of common points.
* `FurtherNotions.KnotFloer.AgreeNear.torusSign_eq`: the same signs.
-/

open Set Filter FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.MaslovParity
  HeegaardFloer.ClassMaslov Manifold3
open scoped Topology

namespace FurtherNotions.KnotFloer

variable {S : Type*} {n : ℕ} {U : Set S} {a b b' : Fin n → Circle → S}

/-- Where a circle of one of the families `b` and `b'` meets `U`, the circles of the two families
agree near the parameter. -/
def AgreeNear (U : Set S) (b b' : Fin n → Circle → S) : Prop :=
  ∀ i t, b i t ∈ U ∨ b' i t ∈ U → b' i =ᶠ[𝓝 t] b i

namespace AgreeNear

/-- The relation is symmetric. -/
theorem symm (h : AgreeNear U b b') : AgreeNear U b' b := fun i t ht => (h i t ht.symm).symm

variable [TopologicalSpace S]

/-- The tuples of common points with a family in `U` stay. -/
private theorem mem_torus (h : AgreeNear (circleSet a) b b') {x : SymmetricProductSpace S n}
    (ha : x ∈ torus (range ∘ a)) (hb : x ∈ torus (range ∘ b)) : x ∈ torus (range ∘ b') := by
  obtain ⟨p, hp, rfl⟩ := hb
  obtain ⟨p', hp', he⟩ := ha
  obtain ⟨ρ, hρ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p' p).1 he
  refine ⟨p, fun i => ?_, rfl⟩
  obtain ⟨t, ht⟩ := hp i
  have hi : p i ∈ circleSet a := mem_iUnion.2 ⟨ρ i, by rw [hρ]; exact hp' _⟩
  exact ⟨t, ((h i t (Or.inl (ht ▸ hi))).eq_of_nhds).trans ht⟩

/-- **The same tuples of common points.** -/
theorem torus_inter_eq (h : AgreeNear (circleSet a) b b') :
    torus (range ∘ b') ∩ torus (range ∘ a) = torus (range ∘ b) ∩ torus (range ∘ a) := by
  ext x
  exact ⟨fun hx => ⟨h.symm.mem_torus hx.2 hx.1, hx.2⟩, fun hx => ⟨h.mem_torus hx.2 hx.1, hx.2⟩⟩

variable [ChartedSpace ℂ S]

/-- The velocities agree. -/
private theorem velocity_eq {c c' : Circle → S} {t : Circle} (h : c' =ᶠ[𝓝 t] c) :
    velocity c' t = velocity c t := by
  have hc : Tendsto (fun θ : ℝ => t * Circle.exp θ) (𝓝 0) (𝓝 t) := by
    have : Continuous fun θ : ℝ => t * Circle.exp θ := by fun_prop
    simpa using this.tendsto 0
  refine EventuallyEq.deriv_eq ((hc.eventually h).mono fun θ hθ => ?_)
  simp only [hθ, h.eq_of_nhds]

/-- **The second family crosses the third** if the first does. -/
theorem crosses (h : AgreeNear (circleSet a) b b') (hx : Crosses b a) : Crosses b' a := by
  intro i j s t hst
  have hs := h i s (Or.inr (hst ▸ mem_iUnion.2 ⟨j, t, rfl⟩))
  rw [velocity_eq hs]
  exact hx i j s t (hs.eq_of_nhds ▸ hst)

/-- **The same signs.** -/
theorem torusSign_eq (h : AgreeNear (circleSet a) b b') (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hb' : IsCurveFamily b') {x : SymmetricProductSpace S n}
    (hx : x ∈ torus (range ∘ b) ∩ torus (range ∘ a)) : torusSign b' a x = torusSign b a x := by
  obtain ⟨σ, τ, ρ, hP⟩ := exists_isParameters hx.1 hx.2
  have hs : ∀ j, b' j =ᶠ[𝓝 (σ j)] b j := fun j => h j _ (Or.inl (mem_iUnion.2 ⟨ρ.symm j, τ _, by
    have := congrFun hP.2 (ρ.symm j)
    rwa [Function.comp_apply, Equiv.apply_symm_apply] at this⟩))
  have hP' : IsParameters b' a x σ τ ρ := by
    have e : (fun j => b' j (σ j)) = fun j => b j (σ j) := funext fun j => (hs j).eq_of_nhds
    exact ⟨e ▸ hP.1, e ▸ hP.2⟩
  rw [hP'.torusSign_eq hb' ha, hP.torusSign_eq hb ha, cornerSign, cornerSign]
  simp only [velocity_eq (hs _)]

end AgreeNear

end FurtherNotions.KnotFloer
