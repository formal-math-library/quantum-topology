/-
A one-handle between pointed diagrams and the band of its two new circles.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Carrier
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.BandSwap
import Canon.Lemmas.FloerAnalysis.ISO.DualDiagram

/-!
# One-handles of pointed diagrams

A one-handle takes a diagram with one basepoint to a diagram of the next genus: a diffeomorphism
carries the surface less finitely many points of the region of the basepoint onto the surface less
a compact piece, with the circles and the basepoint, and a new lower and a new upper circle lie in
the piece.  When the new circles are the core and the wave of a band that misses everything else,
they are so with their parts exchanged after half a turn, so all statements about one-handles with
bands are symmetric in the two families.

## Main definitions

* `FloerTheory.AbsoluteGrading.IsPointedHandle E E' f P K a b`: one-handles.
* `FloerTheory.AbsoluteGrading.IsTranslateBand E' a b G`: the band of the new circles.

## Main results

* `FloerTheory.AbsoluteGrading.IsPointedHandle.dual`: the interchanged one-handle.
* `FloerTheory.AbsoluteGrading.IsTranslateBand.exists_dual`: the band of the interchanged circles.
-/

open scoped Manifold ContDiff Real
open Set Function FloerAnalysis HeegaardFloer
open FloerAnalysis.Isotopy (IsBand wave)

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- The diagram `E'` is `E` with a one-handle: the map `f` carries the surface of `E` less the
points `P` of the region of the basepoint onto that of `E'` less the piece `K`, and `a`, `b` are
the circles in the piece. -/
structure IsPointedHandle (E E' : PointedDiagram)
    (f : OpenPartialHomeomorph E.Surface E'.Surface) (P : Set E.Surface) (K : Set E'.Surface)
    (a b : Fin E'.d) : Prop where
  /-- There is one basepoint. -/
  k_eq : E.k = 1
  /-- There is one basepoint after the handle. -/
  k_eq' : E'.k = 1
  /-- There is one more circle in each family. -/
  d_eq : E'.d = E.d + 1
  /-- The map carries the surface less the points onto the surface less the piece. -/
  isCarrier : IsCarrier f P K
  /-- The points are in the region of the basepoint. -/
  mem_region : ∀ x ∈ P, ∀ m,
    x ∈ connectedComponentIn (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper)ᶜ (E.w m)
  /-- The basepoint is none of the points. -/
  notMem_w : ∀ m, E.w m ∉ P
  /-- The basepoint is carried to the basepoint. -/
  map_w : f '' range E.w = range E'.w
  /-- The new lower circle is in the piece. -/
  lower_subset : range (E'.lower a) ⊆ K
  /-- The new upper circle is in the piece. -/
  upper_subset : range (E'.upper b) ⊆ K
  /-- The lower circles are the carried ones and the new one. -/
  range_lower : range (range ∘ E'.lower) =
    insert (range (E'.lower a)) (range fun i => range (f ∘ E.lower i))
  /-- The upper circles are the carried ones and the new one. -/
  range_upper : range (range ∘ E'.upper) =
    insert (range (E'.upper b)) (range fun i => range (f ∘ E.upper i))

/-- Interchanging the families keeps one-handles. -/
theorem IsPointedHandle.dual {E E' : PointedDiagram}
    {f : OpenPartialHomeomorph E.Surface E'.Surface} {P : Set E.Surface} {K : Set E'.Surface}
    {a b : Fin E'.d} (h : IsPointedHandle E E' f P K a b) :
    IsPointedHandle (Duality.dual E) (Duality.dual E') f P K b a where
  k_eq := h.k_eq
  k_eq' := h.k_eq'
  d_eq := h.d_eq
  isCarrier := h.isCarrier
  mem_region x hx m := by
    rw [union_comm]
    exact h.mem_region x hx m
  notMem_w := h.notMem_w
  map_w := h.map_w
  lower_subset := h.upper_subset
  upper_subset := h.lower_subset
  range_lower := h.range_upper
  range_upper := h.range_lower

/-- The lower circle `a` and the upper circle `b` are the core and the wave `sin / 4` of a band
that misses the basepoints and all other circles. -/
structure IsTranslateBand (E' : PointedDiagram) (a b : Fin E'.d) (G : ℝ × ℝ → E'.Surface) :
    Prop where
  /-- It is a band. -/
  isBand : IsBand G
  /-- It misses the basepoints and the other circles. -/
  notMem : ∀ p : ℝ × ℝ, |p.2| < 1 →
    G p ∉ range E'.w ∪ (otherCircles E'.lower ∅ a ∪ otherCircles E'.upper ∅ b)
  /-- The lower circle is the core. -/
  range_core : range (E'.lower a) = range fun s => G (s, 0)
  /-- The upper circle is the wave. -/
  range_wave : range (E'.upper b) = range fun s => G (s, wave (1 / 4, 0) s)

/-- **The band of the interchanged circles**: half a turn exchanges core and wave. -/
theorem IsTranslateBand.exists_dual {E' : PointedDiagram} {a b : Fin E'.d}
    {G : ℝ × ℝ → E'.Surface} (h : IsTranslateBand E' a b G) :
    ∃ G', IsTranslateBand (Duality.dual E') b a G' := by
  obtain ⟨e, -, hfix, hcore, hwave⟩ := exists_bandSwap h.isBand (v := (1 / 4, 0)) (by norm_num)
  have hshift : ∀ φ : ℝ → E'.Surface, (range fun s => φ (s + π)) = range φ := fun φ =>
    (Equiv.addRight π).surjective.range_comp φ
  refine ⟨e ∘ G, ?_, fun p hp hmem => ?_, ?_, ?_⟩
  · exact
      { contMDiff := e.contMDiff.comp h.isBand.contMDiff
        periodic := fun s t => congrArg e (h.isBand.periodic s t)
        isLocalDiffeomorphAt := fun p hp =>
          IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) E'.Surface (h.isBand.isLocalDiffeomorphAt p hp)
          (e.isLocalDiffeomorph _)
        injective := fun p q hp hq hpq => h.isBand.injective p q hp hq (e.injective hpq) }
  · rw [union_comm (otherCircles (Duality.dual E').lower ∅ b)] at hmem
    by_cases hq : ∃ q : ℝ × ℝ, |q.2| < 1 ∧ G q = e (G p)
    · obtain ⟨q, hq, hqe⟩ := hq
      exact h.notMem q hq (hqe ▸ hmem)
    · push Not at hq
      exact hq p hp (e.injective (hfix _ hq)).symm
  · exact h.range_wave.trans
      ((hshift fun s => G (s, wave (1 / 4, 0) s)).symm.trans (congrArg range (funext fun s =>
        (hcore s).symm)))
  · exact h.range_core.trans
      ((hshift fun s => G (s, (0 : ℝ))).symm.trans (congrArg range (funext fun s =>
        (hwave s).symm)))

end FloerTheory.AbsoluteGrading

end
