/-
Nearby stable maps have nearby fibres: reduction to disjoint triples of points.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Moebius
import Canon.Lemmas.GromovWitten.VirtualClass.RegularValue

/-!
# Fibres of nearby stable maps

Let the domain of a stable map `f`, marked by the fibres over three points `q i`, be near that of
another one.  Then the domains marked by the fibres over three other points `q' i` are near each
other, too.  A third triple of points reduces this to triples without common points.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.FollowsFibres`

## Main results

* `GromovWitten.FixedMaps.StableMap.followsFibres_of_disjoint`: the reduction.
-/

open Function Set OnePoint Filter Topology

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {g n d : ℕ}

/-- Stable maps near `f` over the points `q i` are near `f` over the points `q' i`, and over all
triples of points near `q'`. -/
def FollowsFibres (f : StableMap g n d) (q q' : Fin 3 → OnePoint ℂ) : Prop :=
  ∀ ⦃C C' : StableNodalCurve g (n + 3 * d)⦄, IsFibreCurve f q C → IsFibreCurve f q' C' →
    ∀ O' : Set (StableNodalCurve.Moduli g (n + 3 * d)), IsOpen O' →
      StableNodalCurve.Moduli.mk C' ∈ O' →
        ∃ O : Set (StableNodalCurve.Moduli g (n + 3 * d)), IsOpen O ∧
          StableNodalCurve.Moduli.mk C ∈ O ∧ ∀ᶠ p in 𝓝 q', ∀ f₁ C₁, IsFibreCurve f₁ q C₁ →
            StableNodalCurve.Moduli.mk C₁ ∈ O →
              ∃ C₁', IsFibreCurve f₁ p C₁' ∧ StableNodalCurve.Moduli.mk C₁' ∈ O'

variable {f : StableMap g n d} {q q' q'' : Fin 3 → OnePoint ℂ}

/-- The property passes through a third triple over which the map has a fibre curve. -/
theorem FollowsFibres.trans (h : FollowsFibres f q q'') (h' : FollowsFibres f q'' q')
    {C'' : StableNodalCurve g (n + 3 * d)} (hC'' : IsFibreCurve f q'' C'') :
    FollowsFibres f q q' := by
  intro C C' hC hC' O' hO' hCO
  obtain ⟨O'', hO'', hCO'', hev'⟩ := h' hC'' hC' O' hO' hCO
  obtain ⟨O, hO, hCO, hev⟩ := h hC hC'' O'' hO'' hCO''
  refine ⟨O, hO, hCO, hev'.mono fun p hp f₁ C₁ h₁ hC₁ => ?_⟩
  obtain ⟨C₁'', h₁'', hC₁''⟩ := hev.self_of_nhds f₁ C₁ h₁ hC₁
  exact hp f₁ C₁'' h₁'' hC₁''

/-- The points `∞`, `0` and `1` of the sphere. -/
def standardTriple : Fin 3 → OnePoint ℂ :=
  ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ)]

/-- **Reduction to triples without common points**: all triples are joined by a third one. -/
theorem followsFibres_of_disjoint (hd : 0 < d) (H : ∀ (f : StableMap g n d)
      (p p' : Fin 3 → OnePoint ℂ), Injective p → Injective p' → Disjoint (range p) (range p') →
        FollowsFibres f p p') (hq : Injective q) (hq' : Injective q') : FollowsFibres f q q' := by
  obtain ⟨q'', hq'', h⟩ := f.exists_three_isRegularValue ((finite_range q).union (finite_range q'))
  obtain ⟨C'', hC''⟩ := f.exists_isFibreCurve hd hq'' fun i => (h i).1
  have h₁ := H f q q'' hq hq'' (disjoint_right.2 (forall_mem_range.2 fun i h' => (h i).2 (.inl h')))
  exact h₁.trans (H f q'' q' hq'' hq' (disjoint_left.2 (forall_mem_range.2 fun i h' =>
    (h i).2 (.inr h')))) hC''

end GromovWitten.FixedMaps.StableMap
