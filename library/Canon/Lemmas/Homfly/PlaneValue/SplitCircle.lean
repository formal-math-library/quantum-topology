/-
The value of links of three-space with a trivial circle split off.
-/
import Canon.Knot.SplitUnion
import Canon.Lemmas.Homfly.PlaneValue.Basic
import Canon.Lemmas.Knot.SkeinTripleSphere
import Canon.Lemmas.Knot.SplitUnknot
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.SkeinInduction.KinkBall

/-!
# A split trivial circle

A trivial circle split off from a link, the empty one included, multiplies its value by
`(v⁻¹ - v) / z`.

## Main results

* `Homfly.linkValue_splitUnknot`: for a split union with the unknot.
* `Homfly.linkValue_insert_circle`: for the unit circle in a cube the link avoids.
-/

noncomputable section

namespace Homfly

open scoped Manifold ContDiff

variable {R : Type*} [CommRing R] (v : Rˣ) {z : R} (hz : IsUnit z) {n : ℕ}

/-- The value satisfies the skein relation. -/
theorem linkValue_skeinTriple {m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {K0 : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : Knot.IsSkeinTriple (Manifold.Orientation.euclidean 3) Kp Km K0) :
    (↑v⁻¹ : R) * linkValue v hz Kp - (v : R) * linkValue v hz Km = z * linkValue v hz K0 := by
  simpa [linkValue] using congrArg (exists_linkValue v hz).choose
    (SkeinModule.Over.mk_skein (Manifold.Orientation.euclidean 3) R v z h)

/-- The value of the unknot. -/
theorem mul_linkValue_unknot : z * linkValue v hz Knot.unknot = (↑v⁻¹ : R) - v := by
  have h := congrArg (exists_linkValue v hz).choose (SkeinModule.Over.mk_trivialKnot
    (Manifold.Orientation.euclidean 3) R v z (Knot.unlink 0) Knot.isTrivialKnot_unknot)
  simp only [map_sub, map_smul, smul_eq_mul] at h
  rw [(exists_linkValue v hz).choose_spec, mul_one, mul_one] at h
  exact h.symm

/-- The value of the trivial link with two components. -/
theorem mul_linkValue_unlink_two :
    z * linkValue v hz (Knot.unlink 2) = ((↑v⁻¹ : R) - v) * linkValue v hz Knot.unknot := by
  obtain ⟨Kp, Km, K0, hT, hp, hm, h0⟩ := Knot.exists_isSkeinTriple_unlink_ball 0
  rw [← linkValue_eq_of_equivalent v hz rfl h0.equivalent, ← linkValue_skeinTriple v hz hT,
    linkValue_eq_of_equivalent v hz rfl hp.equivalent,
    linkValue_eq_of_equivalent v hz rfl hm.equivalent, Knot.unlink_one_eq_unknot]
  ring

/-- A linear form on the skein module of three-space is its value on the empty link times the
value of links. -/
theorem apply_mk_eq_mul_linkValue
    (Φ : SkeinModule.Over (Manifold.Orientation.euclidean 3) R v z →ₗ[R] R) {m : ℕ}
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    Φ (SkeinModule.Over.mk (Manifold.Orientation.euclidean 3) R v z K) =
      Φ (SkeinModule.Over.mk (Manifold.Orientation.euclidean 3) R v z (Knot.unlink 0)) *
        linkValue v hz K := by
  obtain ⟨z', hz'⟩ := hz.exists_right_inv
  obtain ⟨P, hP⟩ := exists_isHomflyPolynomial_of_isUnit v⁻¹ hz
  obtain ⟨b, hb⟩ := SkeinModule.Over.exists_basis_euclidean z' hz' hP
  have h : Φ = Φ (SkeinModule.Over.mk (Manifold.Orientation.euclidean 3) R v z (Knot.unlink 0)) •
      (exists_linkValue v hz).choose := b.ext fun i => by
    rw [Subsingleton.elim i 0, hb, LinearMap.smul_apply, (exists_linkValue v hz).choose_spec,
      smul_eq_mul, mul_one]
  exact (LinearMap.congr_fun h _).trans (by simp [linkValue])

/-- **A split unknot.** A split union with the unknot has `(v⁻¹ - v) / z` times the value. -/
theorem linkValue_splitUnknot {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    (h : K.IsSplitUnion Knot.unknot L) :
    z * linkValue v hz L = ((↑v⁻¹ : R) - v) * linkValue v hz K := by
  have hex : ∀ (m : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1), K.IsSplitUnion Knot.unknot L := by
    intro m K
    obtain ⟨M, hKM, hM⟩ := K.exists_isotopic_forall_mem_closedBall 0 one_pos
    obtain ⟨U, hU, hUb⟩ := Knot.unknot.exists_isotopic_forall_mem_closedBall
      (EuclideanSpace.single (0 : Fin 3) (3 : ℝ)) one_pos
    have hd := Knot.Link.disjoint_closedBall_of_lt_norm
      (c := EuclideanSpace.single (0 : Fin 3) (3 : ℝ)) (R := 1) (r := 1) (by norm_num)
    refine ⟨M.append U fun i j s t e => Set.disjoint_left.1 hd (hM i s) (e ▸ hUb j t), _, 0,
      EuclideanSpace.single (0 : Fin 3) (3 : ℝ), 1, 1, Knot.Link.IsotopicB.refl _, hd,
      ⟨?_, fun i t => ?_⟩, ?_, fun j t => ?_⟩
    · rw [Knot.Link.sublink_castAddEmb_append]; exact hKM.symm
    · rw [Knot.Link.append_castAdd]; exact hM i t
    · rw [Knot.Link.sublink_natAddEmb_append]; exact hU.symm
    · rw [Knot.Link.append_natAdd]; exact hUb j t
  choose S hS using hex
  have hS' : ∀ {m : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
      {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)}, K.IsSplitUnion Knot.unknot L →
      linkValue v hz L = linkValue v hz (S m K) := fun h =>
    linkValue_eq_of_equivalent v hz rfl (h.equivalent (hS _ _) (Knot.Link.Equivalent.refl _))
  have hempty : ∀ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0,
      linkValue v hz (S 0 K) = linkValue v hz Knot.unknot := fun K => by
    refine (hS' ⟨Knot.unknot, EuclideanSpace.single (0 : Fin 3) (5 : ℝ), 0, 1, 1,
      Knot.Link.IsotopicB.refl _, ?_, ⟨Knot.Link.isotopic_of_zero _ _, fun i => i.elim0⟩, ?_,
      fun j t => ?_⟩).symm
    · exact (Knot.Link.disjoint_closedBall_of_lt_norm (by norm_num)).symm
    · exact Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun j t => by
        rw [Subsingleton.elim j 0]; rfl)
    · simp [Subsingleton.elim j 0, Knot.unknot, Knot.unknotCurve, EuclideanSpace.norm_eq,
        Fin.sum_univ_three]
  have hknot : ∀ T : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, T.IsotopicB Knot.unknot →
      linkValue v hz (S 1 T) = linkValue v hz (Knot.unlink 2) := fun T hT => by
    refine (hS' ⟨Knot.unlink 2, 0, EuclideanSpace.single (0 : Fin 3) (3 : ℝ), 1, 1,
      Knot.Link.IsotopicB.refl _, ?_, ⟨?_, fun i t => ?_⟩, ?_, fun j t => ?_⟩).symm
    · exact Knot.Link.disjoint_closedBall_of_lt_norm (by norm_num)
    · refine .trans (.of_eq ?_) hT.symm
      exact Knot.Link.ext fun i t => by
        rw [Subsingleton.elim i 0, ← Knot.unlink_one_eq_unknot]; rfl
    · simp [Subsingleton.elim i 0, Knot.unlink, Knot.unlinkCurve, EuclideanSpace.norm_eq,
        Fin.sum_univ_three]
    · refine .trans (.of_eq ?_)
        (Knot.Link.translate_isotopic Knot.unknot (EuclideanSpace.single (0 : Fin 3) (3 : ℝ)))
      refine Knot.Link.ext fun j t => ?_
      rw [Subsingleton.elim j 0]
      show Knot.unlink 2 (1 : Fin 2) t = _
      ext k
      fin_cases k <;>
        simp [Knot.Link.translate, Knot.unlink, Knot.unknot, Knot.unlinkCurve, Knot.unknotCurve,
          add_comm]
    · simp [Subsingleton.elim j 0, Knot.unlink, Knot.unlinkCurve, EuclideanSpace.norm_eq,
        dist_eq_norm, Fin.sum_univ_three]
  obtain ⟨Φ, hΦ⟩ := SkeinModule.Over.exists_lift (Manifold.Orientation.euclidean 3) R v z
    (fun m K => linkValue v hz (S m K))
    (fun m K K' he => linkValue_eq_of_equivalent v hz rfl ((hS m K).equivalent (hS m K') he))
    (fun m k Kp Km K0 hT => by
      obtain ⟨Lp, Lm, L0, hL, hp, hm, h0⟩ := hT.exists_append_unknot
      simpa [hS' hp, hS' hm, hS' h0] using linkValue_skeinTriple v hz hL)
    (fun K T hT => by
      simp only [smul_eq_mul]
      rw [hempty, hknot T hT.isotopic_unknot, mul_linkValue_unlink_two]
      ring)
  have hm := apply_mk_eq_mul_linkValue v hz Φ K
  rw [hΦ, hΦ, hempty] at hm
  rw [hS' h, hm, ← mul_assoc, mul_linkValue_unknot]

/-- **A circle in a cube.** The unit circle added in the standard cube to a link that avoids the
cube multiplies the value by `(v⁻¹ - v) / z`. -/
theorem linkValue_insert_circle (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1))
    (h : ∀ i t, K' i.castSucc t = K i t) (h0 : ∀ t, K' (Fin.last n) t = Knot.unknot 0 t)
    (hout : ∀ i t, K i t ∉ Skein.standardBall) :
    z * linkValue v hz K' = ((↑v⁻¹ : R) - v) * linkValue v hz K :=
  linkValue_splitUnknot v hz
    (Knot.Link.isSplitUnion_of_unknot_in_standardBall hout h fun t => h0 t)

end Homfly
