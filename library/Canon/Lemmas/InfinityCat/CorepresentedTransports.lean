import Canon.Lemmas.InfinityCat.FibreTransports

/-!
# Transport from a strongly initial point

Let `W` be a left fibration over a quasicategory with a strongly initial point `c` in the fibre
over `u`.  Every point of a fibre is transported from `c` along exactly one class, so a map out of
`W` over the base is bijective on the components of a fibre as soon as the same holds for the
image of `c`.

## Main results

* `InfinityCat.exists_transports_of_isStronglyInitial`,
  `InfinityCat.eq_of_transports_of_isStronglyInitial`: existence and uniqueness of the class.
* `InfinityCat.bijective_mapπ₀_overFibreMap_of_isStronglyInitial`: the criterion.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace InfinityCat

variable {B : SSet.{u}} {W W' : Over B} {u v : B _⦋0⦌}
  {c : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌}
  (hc : IsStronglyInitial ((pullback.fst _ _ : _ ⟶ W.left).app _ c))

include hc

/-- A strongly initial point is transported to every point. -/
theorem exists_transports_of_isStronglyInitial
    (x : (pullback W.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌) :
    ∃ a : hoObj u ⟶ hoObj v, Transports a c x := by
  obtain ⟨ε⟩ := hc.nonempty_edge ((pullback.fst _ _ : _ ⟶ W.left).app _ x)
  exact ⟨_, Transports.of_edge ((ε.map W.hom).ofEq (hom_app_fst c) (hom_app_fst x)) ε rfl⟩

variable [Quasicategory B] (hW : leftFibrations W.hom)

include hW

/-- A strongly initial point is transported to a point along one class only. -/
theorem eq_of_transports_of_isStronglyInitial
    {x : (pullback W.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌} {a a' : hoObj u ⟶ hoObj v}
    (h : Transports a c x) (h' : Transports a' c x) : a = a' := by
  obtain ⟨ε, e, he, rfl⟩ := h
  obtain ⟨ε', e', he', rfl⟩ := h'
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  have key : ∀ {s t : B _⦋0⦌} {s' t' : W.left _⦋0⦌} (_ : W.hom.app _ s' = s)
      (_ : W.hom.app _ t' = t) (ε ε' : Edge s' t') (e e' : Edge s t),
      W.hom.app _ ε.edge = e.edge → W.hom.app _ ε'.edge = e'.edge →
      edgeClass ε = edgeClass ε' → edgeClass e = edgeClass e' := by
    intro s t s' t' hs ht ε ε' e e' he he' hεε'
    subst hs ht
    obtain rfl : e = ε.map W.hom := Edge.ext he.symm
    obtain rfl : e' = ε'.map W.hom := Edge.ext he'.symm
    exact congrArg (hoFunctor.map W.hom).toFunctor.map hεε'
  exact key (hom_app_fst c) (hom_app_fst x) ε ε' e e' he he' (hc.hom_eq _ _)

/-- **Bijectivity from a strongly initial point.** A map is bijective on the components over `v`
as soon as every point over `v` of its target receives exactly one class from the image of the
strongly initial point. -/
theorem bijective_mapπ₀_overFibreMap_of_isStronglyInitial (hW' : leftFibrations W'.hom)
    (f : W ⟶ W')
    (hex : ∀ y : (pullback W'.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌,
      ∃ a : hoObj u ⟶ hoObj v, Transports a ((overFibreMap f u).app _ c) y)
    (huniq : ∀ (a a' : hoObj u ⟶ hoObj v) (y : (pullback W'.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌),
      Transports a ((overFibreMap f u).app _ c) y →
      Transports a' ((overFibreMap f u).app _ c) y → a = a') :
    Function.Bijective (SSet.mapπ₀ (overFibreMap f v)) := by
  constructor
  · intro q q'
    obtain ⟨x, rfl⟩ := π₀.mk_surjective q
    obtain ⟨x', rfl⟩ := π₀.mk_surjective q'
    intro h
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    obtain ⟨a, ha⟩ := exists_transports_of_isStronglyInitial hc x
    obtain ⟨a', ha'⟩ := exists_transports_of_isStronglyInitial hc x'
    obtain rfl := huniq a a' _ ((ha.map f).congr hW' rfl h) (ha'.map f)
    exact ha.π₀_mk_eq hW ha'
  · intro q
    obtain ⟨y, rfl⟩ := π₀.mk_surjective q
    obtain ⟨a, ha⟩ := hex y
    obtain ⟨x, hx⟩ := Transports.exists_right hW a c
    exact ⟨π₀.mk x, (SSet.mapπ₀_mk _ _).trans ((hx.map f).π₀_mk_eq hW' ha)⟩

end InfinityCat

end
