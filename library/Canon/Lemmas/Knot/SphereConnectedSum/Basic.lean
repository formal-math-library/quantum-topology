/-
First properties of the connected sum relation of knots of the 3-sphere.
-/
import Canon.Knot.SphereConnectedSum
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Knot.ConnectedSumAssoc
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.Knot.ConnectedSumUnique
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# The connected sum relation in the 3-sphere

The relation `Knot.IsSphereConnectedSum` is the connected sum relation of `ℝ³` read on isotopy
classes of knots of the 3-sphere.  This file transfers the first properties of the connected sum
of knots of `ℝ³` to it: invariance under isotopy, commutativity, existence, uniqueness up to
isotopy, the unknot as a unit and associativity.
-/

open scoped Manifold
open Metric

namespace Knot

variable {K₁ K₂ K₃ K K' K₁' K₂' A : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The images in the 3-sphere of three knots of `ℝ³` in the connected sum relation are in the
connected sum relation of the 3-sphere. -/
theorem IsConnectedSum.toSphere {k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum k₁ k₂ k) : IsSphereConnectedSum k₁.toSphere k₂.toSphere k.toSphere :=
  ⟨k₁, k₂, k, Link.IsotopicB.refl _, Link.IsotopicB.refl _, Link.IsotopicB.refl _, h⟩

/-- The connected sum relation of the 3-sphere only depends on the isotopy classes of the three
knots. -/
theorem IsSphereConnectedSum.congr (h : IsSphereConnectedSum K₁ K₂ K) (h₁ : K₁.IsotopicB K₁')
    (h₂ : K₂.IsotopicB K₂') (h₃ : K.IsotopicB K') : IsSphereConnectedSum K₁' K₂' K' := by
  obtain ⟨k₁, k₂, k, i₁, i₂, i, hs⟩ := h
  exact ⟨k₁, k₂, k, h₁.symm.trans i₁, h₂.symm.trans i₂, h₃.symm.trans i, hs⟩

/-- The two summands of a connected sum in the 3-sphere may be exchanged. -/
theorem IsSphereConnectedSum.comm (h : IsSphereConnectedSum K₁ K₂ K) :
    IsSphereConnectedSum K₂ K₁ K := by
  obtain ⟨k₁, k₂, k, i₁, i₂, i, hs⟩ := h
  exact ⟨k₂, k₁, k, i₂, i₁, i, hs.comm⟩

/-- Any two knots of the 3-sphere have a connected sum. -/
theorem exists_isSphereConnectedSum
    (K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ K, IsSphereConnectedSum K₁ K₂ K := by
  obtain ⟨k₁, i₁⟩ := K₁.exists_isotopic_toSphere
  obtain ⟨k₂, i₂⟩ := K₂.exists_isotopic_toSphere
  obtain ⟨k, hs⟩ := exists_isConnectedSum k₁ k₂
  exact ⟨k.toSphere, k₁, k₂, k, i₁, i₂, Link.IsotopicB.refl _, hs⟩

/-- Two connected sums of the same two knots of the 3-sphere are isotopic. -/
theorem IsSphereConnectedSum.isotopic (h : IsSphereConnectedSum K₁ K₂ K)
    (h' : IsSphereConnectedSum K₁ K₂ K') : K.IsotopicB K' := by
  obtain ⟨k₁, k₂, k, i₁, i₂, i, hs⟩ := h
  obtain ⟨k₁', k₂', k', i₁', i₂', i', hs'⟩ := h'
  have hk : k.IsotopicB k' := hs.isotopic_of_isotopic hs'
    (Link.isotopic_toSphere_iff.1 (i₁.symm.trans i₁'))
    (Link.isotopic_toSphere_iff.1 (i₂.symm.trans i₂'))
  exact i.trans ((Link.isotopic_toSphere_iff.2 hk).trans i'.symm)

/-- Once one connected sum `K` of two knots of the 3-sphere is known, their connected sums are
the knots isotopic to `K`. -/
theorem IsSphereConnectedSum.iff_isotopic (h : IsSphereConnectedSum K₁ K₂ K) :
    IsSphereConnectedSum K₁ K₂ K' ↔ K.IsotopicB K' :=
  ⟨h.isotopic, fun hi => h.congr (Link.IsotopicB.refl K₁) (Link.IsotopicB.refl K₂) hi⟩

/-- Every knot of the 3-sphere is a connected sum of itself and the unknot. -/
theorem isSphereConnectedSum_unknot_right
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsSphereConnectedSum K unknot.toSphere K := by
  obtain ⟨k, i⟩ := K.exists_isotopic_toSphere
  exact ⟨k, unknot, k, i, Link.IsotopicB.refl _, i, isConnectedSum_unknot_right k⟩

/-- Every knot of the 3-sphere is a connected sum of the unknot and itself. -/
theorem isSphereConnectedSum_unknot_left
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsSphereConnectedSum unknot.toSphere K K :=
  (isSphereConnectedSum_unknot_right K).comm

/-- The connected sum of knots of the 3-sphere is associative: a sum of a sum of `K₁` and `K₂`
with `K₃` is a sum of `K₁` with a sum of `K₂` and `K₃`. -/
theorem IsSphereConnectedSum.assoc (h₁ : IsSphereConnectedSum K₁ K₂ A)
    (h₂ : IsSphereConnectedSum A K₃ K) :
    ∃ B, IsSphereConnectedSum K₂ K₃ B ∧ IsSphereConnectedSum K₁ B K := by
  obtain ⟨k₁, k₂, a, i₁, i₂, ia, hs⟩ := h₁
  obtain ⟨a', k₃, k, ia', i₃, i, hs'⟩ := h₂
  have haa : a.IsotopicB a' := Link.isotopic_toSphere_iff.1 (ia.symm.trans ia')
  obtain ⟨b, hb, hk⟩ :=
    hs.assoc (hs'.congr haa.symm (Link.IsotopicB.refl k₃) (Link.IsotopicB.refl k))
  exact ⟨b.toSphere, ⟨k₂, k₃, b, i₂, i₃, Link.IsotopicB.refl _, hb⟩,
    ⟨k₁, b, k, i₁, Link.IsotopicB.refl _, i, hk⟩⟩

end Knot
