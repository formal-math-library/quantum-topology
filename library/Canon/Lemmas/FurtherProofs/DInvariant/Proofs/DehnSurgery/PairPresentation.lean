import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.SolidTorusWinding
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.SphereFramingLinking
import Canon.Manifold3.SurgeryMap
import Canon.WRT.LinkTrace

/-!
# Tubes carried by a surgery map

A surgery map `g : Y → M` identifies the complement of the surgery link in `Y` with an open part
of the result `M`.  A tube of another link of `Y` which lies off the surgery link is carried by
`g` to a tube in `M`; this file builds that tube and decides when it is zero-framed.

## Main results

* `FurtherProofs.DInvariant.Knot.Tube.isZeroFramed_iff_corePair`,
  `FurtherProofs.DInvariant.Knot.Tube.hasFraming_iff_corePair`: in the 3-sphere the framing of a
  tube is read from the linking numbers of the components with their parallels.
* `FurtherProofs.DInvariant.Manifold3.IsSurgeryMap.exists_tube`: the image under a surgery map of
  a tube off the surgery link is a tube. -/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Knot.Tube

open _root_.Knot _root_.Knot.Tube

open FurtherProofs.DInvariant

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {m n : ℕ}
  {L : Link (𝓡 3) M n}

/-- A component of a link with its parallel with respect to the tube of a sublink is that
component with its parallel with respect to the tube. -/
theorem corePair_sublink (T : Tube L) (f : Fin m ↪ Fin n) (j : Fin m) :
    (T.sublink f).corePair j = T.corePair (f j) := rfl

section Sphere

variable {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A tube of a link of the 3-sphere is zero-framed exactly when each component has linking
number `0` with its parallel. -/
theorem isZeroFramed_iff_corePair (T : Tube L) :
    T.IsZeroFramed ↔ ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = 0 :=
  forall_congr' fun i => T.abelianization_parallel_eq_one_iff i (T.parallelLoop i) fun _ => rfl

/-- For a tube of a link of the 3-sphere which preserves the standard orientation, the framing
of a component is its linking number with its parallel. -/
theorem hasFraming_iff_corePair (T : Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (i : Fin n) (k : ℤ) :
    T.HasFraming i k ↔ (T.corePair i).sphereLinkingNumber 0 1 = k :=
  T.abelianization_eq_meridian_zpow_iff_of_frameDet_pos i
    ((preservesOrientation_sphere_iff T).1 hT i (0, 0)) (T.parallelLoop i) (T.meridianLoop i)
    (fun _ => rfl) (fun _ => rfl) k

end Sphere

end FurtherProofs.DInvariant.Knot.Tube

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

open FurtherProofs.DInvariant

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n}
  {T : Knot.Tube L} {p q : Fin n → ℤ} {oM : Manifold.Orientation (𝓡 3) M} {g : Y → M}

/-- **The image of a tube under a surgery map.**  A tube `T₀` of a link of `Y`, all of whose
points lie off the surgery link, is carried by a surgery map `g` to a tube of a link of the
result: the parametrizations of the new tube are those of `T₀` followed by `g`. -/
theorem IsSurgeryMap.exists_tube (hg : IsSurgeryMap oY T p q oM g) {k : ℕ}
    {K₀ : Knot.Link (𝓡 3) Y k} (T₀ : Knot.Tube K₀) (hT₀ : ∀ i x, T₀ i x ∈ L.complement) :
    ∃ (K₁ : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K₁), ∀ i x, TK i x = g (T₀ i x) := by
  obtain ⟨_, -, h, r, s, he, hes, ⟨oU, -, heo⟩, -⟩ := hg
  exact ⟨_, (T₀.restrict L.complement
      (fun i t => by
        rw [← T₀.core]
        exact hT₀ i _)
      hT₀).map (fun y : L.complement => g y) hes he.injective
      fun y => (SurgeryData.bijective_mfderiv_of_preservesAt (heo y)).injective,
    fun i x => rfl⟩

end FurtherProofs.DInvariant.Manifold3
