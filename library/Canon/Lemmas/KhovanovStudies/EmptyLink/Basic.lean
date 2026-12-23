/-
The empty link under maps, cabling and vertical framing.
-/
import Canon.Lasagna.Cable
import Canon.Lasagna.KhovanovRozanskyTheory
import Canon.Lemmas.Lasagna.EmptyLink

/-!
# The empty link under maps, cabling and vertical framing

The empty link is the only link that maps to or from the empty link; it is the cable without
strands; and it is the vertically framed copy of exactly the links without components.

## Main results

* `KhovanovStudies.EmptyLink.isMappedTo_empty_left_iff`,
  `KhovanovStudies.EmptyLink.isMappedTo_empty_right_iff`.
* `KhovanovStudies.EmptyLink.cable_eq_empty_iff`.
* `KhovanovStudies.EmptyLink.isVerticalLink_eq_empty_iff`.
-/

open scoped Manifold ContDiff
open Metric Lasagna

noncomputable section

namespace KhovanovStudies.EmptyLink

section maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [T2Space M']

/-- A link is empty exactly if it has no tangent vectors. -/
theorem eq_empty_iff_tangents_eq_empty (L : OrientedFramedLink I M) :
    L = OrientedFramedLink.empty I M ↔ L.tangents = ∅ :=
  L.eq_empty_iff_carrier_eq_empty.trans Set.image_eq_empty

/-- A map carries the empty link to the empty link and to no other link. -/
theorem isMappedTo_empty_left_iff (f : M → M') (L : OrientedFramedLink I' M') :
    (OrientedFramedLink.empty I M).IsMappedTo f L ↔ L = OrientedFramedLink.empty I' M' := by
  constructor
  · rintro ⟨h, -⟩
    refine (eq_empty_iff_tangents_eq_empty L).2 ?_
    rw [← h]
    exact Set.image_empty _
  · rintro rfl
    exact ⟨Set.image_empty _, Set.image_empty _⟩

/-- Only the empty link is carried to the empty link. -/
theorem isMappedTo_empty_right_iff (f : M → M') (L : OrientedFramedLink I M) :
    L.IsMappedTo f (OrientedFramedLink.empty I' M') ↔ L = OrientedFramedLink.empty I M :=
  ⟨fun h => (eq_empty_iff_tangents_eq_empty L).2 (Set.image_eq_empty.1 h.1),
    fun h => h ▸ (isMappedTo_empty_left_iff f _).2 rfl⟩

end maps

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- A cable is empty exactly if it has no strands. -/
theorem cable_eq_empty_iff (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    cable T k = OrientedFramedLink.empty (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      k = 0 := by
  rw [eq_empty_iff_tangents_eq_empty]
  constructor
  · intro h
    have hs : IsEmpty (Strand k) := ⟨fun a => Set.eq_empty_iff_forall_notMem.1 h
      ⟨strandCurve T a 0, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T a) 0 (1 : ℝ)⟩
      ⟨a, 0, 1, one_pos, rfl⟩⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · by_contra hi
      exact hs.elim ⟨i, .inl ⟨0, Nat.pos_of_ne_zero hi⟩⟩
    · by_contra hi
      exact hs.elim ⟨i, .inr ⟨0, Nat.pos_of_ne_zero hi⟩⟩
  · rintro rfl
    have : IsEmpty (Strand (0 : (Fin m → ℕ) × (Fin m → ℕ))) :=
      ⟨fun a => a.2.elim (fun j : Fin 0 => j.elim0) fun j : Fin 0 => j.elim0⟩
    exact Set.eq_empty_iff_forall_notMem.2 fun v hv => isEmptyElim hv.choose

/-- A vertically framed copy of a link of `ℝ³` is the empty link exactly if the link has no
components. -/
theorem isVerticalLink_eq_empty_iff {n : ℕ} {K : SphereLink}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hK : IsVerticalLink K L) :
    K = OrientedFramedLink.empty (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔ n = 0 := by
  rw [eq_empty_iff_tangents_eq_empty, hK.1]
  constructor
  · intro h
    by_contra hn
    exact Set.eq_empty_iff_forall_notMem.1 h _ ⟨⟨0, Nat.pos_of_ne_zero hn⟩, 0, 1, one_pos, rfl⟩
  · rintro rfl
    exact Set.eq_empty_iff_forall_notMem.2 fun v ⟨i, _⟩ => i.elim0

end KhovanovStudies.EmptyLink

end
