import Canon.Bridge.Proofs.Slope.MirrorBranches
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.LinkPoly.ColoredJonesRatio
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror
import Canon.Lemmas.Slope.ClusterSlopes
import Canon.Slope.JonesSlope
import Canon.StandardForms.KnotEncodings.Proofs.Encodings

/-!
# The slope conjecture from its inclusion for smooth knots

The statement of the slope conjecture has three parts: every tame knot has a diagram, the upper
Jones slopes of every knot are boundary slopes, and this inclusion is equivalent, for all knots
together, to the inclusion for the lower Jones slopes.  The first and the third part are proved
here, so the whole statement is equivalent to the inclusion for the upper Jones slopes of smooth
knots.

## Main results

* `FurtherProofs.exists_isDiagramOfSphere_of_isTame`: every tame knot has a diagram.
* `FurtherProofs.forall_jonesSlopes_iff_forall_lowerJonesSlopes`: the two inclusions are
  equivalent.
* `FurtherProofs.slope_conjecture_iff`: the slope conjecture is the inclusion for the upper Jones
  slopes of smooth knots.
-/

noncomputable section

open scoped Manifold
open Diagram LinkPoly

namespace FurtherProofs

/-! ### Mirror images -/

/-- The extreme degrees for the mirror code are those for the code, exchanged and with the opposite
signs. -/
theorem qDegree_coloredJonesRatio_mirror (D : PD) (o : D.Orientation)
    (o' : D.mirror.Orientation) (h : o'.out = o.out) (n : ℕ) :
    maxQDegree (coloredJonesRatio D.mirror o' n) = -minQDegree (coloredJonesRatio D o n) ∧
      minQDegree (coloredJonesRatio D.mirror o' n) = -maxQDegree (coloredJonesRatio D o n) := by
  have hm : coloredJones D.mirror o' n = LaurentPolynomial.invert (coloredJones D o n) :=
    coloredJonesSum_unit_T_mirror D o o' h n
  have h0' : coloredJones D.mirror o' n = 0 ↔ coloredJones D o n = 0 := by
    rw [hm, EmbeddingLike.map_eq_zero_iff]
  have hz : ∀ {E : PD} (u : E.Orientation), (n = 0 ∨ coloredJones E u n = 0) →
      coloredJonesRatio E u n = 0 := by
    rintro E u (rfl | hE)
    · exact coloredJonesRatio_zero E u
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact coloredJonesRatio_zero E u
      · exact not_not.1 fun hne => (coloredJonesRatio_ne_zero_iff E u hn).1 hne hE
  by_cases hn : n = 0 ∨ coloredJones D o n = 0
  · rw [hz o hn, hz o' (hn.imp_right h0'.2)]
    simp [maxQDegree, minQDegree]
  · obtain ⟨hn, h0⟩ := not_or.1 hn
    have hn := Nat.one_le_iff_ne_zero.2 hn
    have hi : LaurentPolynomial.invert (coloredJones D.mirror o' n) = coloredJones D o n := by
      rw [hm, LaurentPolynomial.involutive_invert]
    rw [maxQDegree_coloredJonesRatio _ _ hn (mt h0'.1 h0), minQDegree_coloredJonesRatio _ _ hn h0,
      minQDegree_coloredJonesRatio _ _ hn (mt h0'.1 h0), maxQDegree_coloredJonesRatio _ _ hn h0,
      maxQDegree_toRatFunc_eq, minQDegree_toRatFunc_eq, minQDegree_toRatFunc_eq,
      maxQDegree_toRatFunc_eq, Canon.maxQDegree, Canon.minQDegree, Canon.minQDegree,
      Canon.maxQDegree, hi, hm]
    constructor <;> ring

/-- The Jones slopes of the mirror image are the negatives of the lower Jones slopes of the knot,
and the other way round. -/
theorem jonesSlopes_mirror (D : PD) (o : D.Orientation) (o' : D.mirror.Orientation)
    (h : o'.out = o.out) :
    Slope.jonesSlopes D.mirror o' = {x | -x ∈ Slope.lowerJonesSlopes D o} ∧
      Slope.lowerJonesSlopes D.mirror o' = {x | -x ∈ Slope.jonesSlopes D o} := by
  have e : Slope.jonesSlopes D.mirror o' =
      Slope.clusterSlopes fun n => -((minQDegree (coloredJonesRatio D o n) : ℚ) : ℝ) := by
    refine congrArg Slope.clusterSlopes (funext fun n => ?_)
    rw [(qDegree_coloredJonesRatio_mirror D o o' h n).1, Rat.cast_neg]
  have e' : Slope.lowerJonesSlopes D.mirror o' =
      Slope.clusterSlopes fun n => -((maxQDegree (coloredJonesRatio D o n) : ℚ) : ℝ) := by
    refine congrArg Slope.clusterSlopes (funext fun n => ?_)
    rw [(qDegree_coloredJonesRatio_mirror D o o' h n).2, Rat.cast_neg]
  rw [e, e', Slope.clusterSlopes_neg, Slope.clusterSlopes_neg]
  exact ⟨rfl, rfl⟩

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The boundary slopes of the mirror image are the negatives of those of the knot. -/
theorem isBoundarySlope_sphereMirror {a b : ℤ}
    (h : Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b) :
    Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K.sphereMirror (-a) b := by
  obtain ⟨hab, p, q, hpq, he, T, S, hS⟩ := h
  rw [Knot.Link.sphereMirror_eq_reflected]
  obtain ⟨T', e, hT'⟩ := Knot.Tube.IsSlopeSurface.exists_mapDiffeo_of_reverses
    Braid.reflectDiffeomorph Braid.reflectDiffeomorph_reverses hS
  exact ⟨by simpa using hab, -p, q, hpq.neg_left, by linear_combination -he, T', e '' S, hT'⟩

/-- Let `s` and `s'` attach sets of real numbers to codes, such that `s'` for a code consists of
the negatives of `s` for the mirror code.  If `s` gives boundary slopes for the mirror image of `K`,
then `s'` gives boundary slopes for `K`. -/
theorem exists_isBoundarySlope_of_sphereMirror {s s' : ∀ D : PD, D.Orientation → Set ℝ}
    (hs : ∀ (D : PD) (o : D.Orientation) (o' : D.mirror.Orientation), o'.out = o.out →
      s D.mirror o' = {x | -x ∈ s' D o})
    (h : ∀ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K.sphereMirror →
      ∀ x ∈ s D o, ∃ a b : ℤ, b ≠ 0 ∧ x = a / b ∧
        Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K.sphereMirror a b)
    (D : PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o K) {x : ℝ} (hx : x ∈ s' D o) :
    ∃ a b : ℤ, b ≠ 0 ∧ x = a / b ∧
      Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b := by
  have hK := LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq K
  obtain ⟨a, b, hb, hab, hs⟩ := h _ _
    (Knot.isDiagramOfSphere_mirror_of_sphereMirror (K := K.sphereMirror) (hK.symm ▸ hD)) (-x)
    (by rw [hs D o _ rfl]; simpa using hx)
  exact ⟨-a, b, hb, by rw [← neg_neg x, hab]; push_cast; ring, hK ▸ isBoundarySlope_sphereMirror hs⟩

/-! ### The parts of the slope conjecture -/

/-- Every tame knot is ambient isotopic to a smooth knot that has a diagram. -/
theorem exists_isDiagramOfSphere_of_isTame
    {C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hC : Knot.IsTame C) :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : PD) (o : D.Orientation), Knot.AmbientIsotopic K.carrier C ∧ D.IsDiagramOfSphere o K := by
  obtain ⟨K, hK⟩ := StandardForms.KnotEncodings.exists_orientationPreservingEquivalent_carrier hC
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOfSphere_link K
  exact ⟨K, D, o,
    (StandardForms.KnotEncodings.ambientIsotopic_of_orientationPreservingEquivalent hK).symm, hD⟩

/-- The upper Jones slopes of all smooth knots are boundary slopes if and only if the lower ones
are: pass to the mirror images. -/
theorem forall_jonesSlopes_iff_forall_lowerJonesSlopes :
    (∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
      ∀ x ∈ Slope.jonesSlopes D o, ∃ a b : ℤ, b ≠ 0 ∧ x = a / b ∧
        Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b) ↔
    ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
      ∀ x ∈ Slope.lowerJonesSlopes D o, ∃ a b : ℤ, b ≠ 0 ∧ x = a / b ∧
        Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b :=
  ⟨fun h K D o hD _ => exists_isBoundarySlope_of_sphereMirror
      (fun D o o' h => (jonesSlopes_mirror D o o' h).1) (h K.sphereMirror) D o hD,
    fun h K D o hD _ => exists_isBoundarySlope_of_sphereMirror
      (fun D o o' h => (jonesSlopes_mirror D o o' h).2) (h K.sphereMirror) D o hD⟩

/-- A statement on the smooth knots that are ambient isotopic to tame knots is one on all smooth
knots. -/
theorem forall_isTame_iff
    {P : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 →
      ∀ D : PD, D.Orientation → Prop} :
    (∀ C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Knot.IsTame C →
      ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (D : PD) (o : D.Orientation),
        Knot.AmbientIsotopic K.carrier C → D.IsDiagramOfSphere o K → P K D o) ↔
    ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K → P K D o :=
  ⟨fun h K D o => h K.carrier (StandardForms.KnotEncodings.isTame_carrier K) K D o (.refl _),
    fun h _ _ K D o _ => h K D o⟩

/-- **What the slope conjecture comes down to.**  The slope conjecture, with its three parts, holds
if and only if every upper Jones slope of every smooth knot of the 3-sphere is a boundary slope. -/
theorem slope_conjecture_iff :
    ((∀ C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Knot.IsTame C →
      (∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
          (D : PD) (o : D.Orientation),
          Knot.AmbientIsotopic K.carrier C ∧ D.IsDiagramOfSphere o K) ∧
      ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (D : PD) (o : D.Orientation),
        Knot.AmbientIsotopic K.carrier C → D.IsDiagramOfSphere o K →
        ∀ x ∈ Slope.jonesSlopes D o, ∃ a b : ℤ, b ≠ 0 ∧ x = a / b ∧
          Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b) ∧
    ((∀ C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Knot.IsTame C →
      ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (D : PD) (o : D.Orientation),
        Knot.AmbientIsotopic K.carrier C → D.IsDiagramOfSphere o K →
        ∀ x ∈ Slope.jonesSlopes D o, ∃ a b : ℤ, b ≠ 0 ∧ x = a / b ∧
          Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b) ↔
      ∀ C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Knot.IsTame C →
      ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (D : PD) (o : D.Orientation),
        Knot.AmbientIsotopic K.carrier C → D.IsDiagramOfSphere o K →
        ∀ x ∈ Slope.lowerJonesSlopes D o, ∃ a b : ℤ, b ≠ 0 ∧ x = a / b ∧
          Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b)) ↔
    ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
      ∀ x ∈ Slope.jonesSlopes D o, ∃ a b : ℤ, b ≠ 0 ∧ x = a / b ∧
        Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b := by
  rw [forall_isTame_iff (P := fun K D o => ∀ x ∈ Slope.jonesSlopes D o, ∃ a b : ℤ, b ≠ 0 ∧
      x = a / b ∧ Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b),
    forall_isTame_iff (P := fun K D o => ∀ x ∈ Slope.lowerJonesSlopes D o, ∃ a b : ℤ, b ≠ 0 ∧
      x = a / b ∧ Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b)]
  refine ⟨fun h K D o => (h.1 K.carrier (StandardForms.KnotEncodings.isTame_carrier K)).2 K D o
    (.refl _), fun h => ⟨fun C hC => ⟨exists_isDiagramOfSphere_of_isTame hC,
      fun K D o _ => h K D o⟩, forall_jonesSlopes_iff_forall_lowerJonesSlopes⟩⟩

end FurtherProofs

end
