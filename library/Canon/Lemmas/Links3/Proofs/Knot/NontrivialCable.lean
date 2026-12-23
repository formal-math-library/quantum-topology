/-
Non-trivial cables in two forms.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.IteratedTorusKnot
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Other.Proofs.Lemmas.Knot.Tube.Sign
import Canon.Published3.Knot.NontrivialCable

/-!
# Non-trivial cables in two forms

`Canon.Knot.IsNontrivialCable` is about knots of space. It reads the cable off a solid torus about
the companion and forgets in which direction the cable runs. `Published3.IsNontrivialCable` is about
oriented knots of the 3-sphere. For knots of space that represent `K` and `C`, the first holds
exactly when `C` or its reverse is a non-trivial cable of `K`.

## Main results

* `Published3.Links.NontrivialCable.preservesOrientation_of_solidTorus`
* `Published3.Links.NontrivialCable.isNontrivialCable_iff`
-/

noncomputable section

open Set Metric Knot
open scoped Manifold ContDiff

namespace Published3.Links.NontrivialCable

variable {K K₀ C C₀ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p q : ℤ}

/-- A solid torus and its reflection in the disc do not both preserve orientation. -/
theorem not_isOrientationPreservingTube_conj {T : Tube K}
    (h : Canon.IsOrientationPreservingTube T.solidTorus) :
    ¬ Canon.IsOrientationPreservingTube T.conj.solidTorus := fun h' => by
  obtain ⟨f, hf, he, ho⟩ := h
  obtain ⟨f', hf', he', ho'⟩ := h'
  let G : C(Circle × ℂ, Circle × ℂ) := ⟨fun x => (x.1, (starRingEnd ℂ) x.2), by fun_prop⟩
  have hG : ∀ z w, (G (z, w)).2 = 0 ↔ w = 0 := fun z w => by simp [G]
  have hfG : ∀ z w, ‖w‖ ≤ 1 → f (G (z, w)) = f' (z, w) := fun z w hw =>
    (he (z, ⟨(starRingEnd ℂ) w, by simpa using hw⟩)).symm.trans
      (he' (z, ⟨w, by simpa using hw⟩))
  have hΦ : (ContinuousMap.snd.comp (Canon.transitionTorusMap G one_ne_zero hG)).Homotopic
      (Canon.torusCharacter 0 (-1)) := by
    convert ContinuousMap.Homotopic.refl _ using 1
    refine ContinuousMap.ext fun x => Circle.ext ?_
    simp [Canon.transitionTorusMap, Canon.torusCharacter, G,
      Canon.Manifold.CollaredDisc.coe_direction, ← Circle.coe_inv_eq_conj, Circle.norm_coe]
  have := Canon.eq_of_orientation hf hf' ho ho' one_pos hfG hG (θ := 0) (a := 1)
    (fun z => by simp [G]) (.inl rfl) (.inr rfl) hΦ
  omega

/-- A tube whose solid torus preserves orientation preserves orientation. -/
theorem preservesOrientation_of_solidTorus {T : Tube K}
    (h : Canon.IsOrientationPreservingTube T.solidTorus) :
    T.PreservesOrientation (Manifold.sphereOrientation 3) := by
  obtain ⟨T', ho, hT'⟩ := T.exists_preservesOrientation_eq
  have hext : ∀ R : Tube K, T' 0 = R 0 → T' = R := fun R h => by
    cases T'
    cases R
    simp only [Tube.mk.injEq]
    exact funext fun i => Subsingleton.elim 0 i ▸ h
  rcases hT' 0 with h0 | h0
  · exact hext T h0 ▸ ho
  · obtain rfl := hext T.conj h0
    exact absurd (T.conj.isOrientationPreservingTube_solidTorus ho)
      (not_isOrientationPreservingTube_conj h)

/-- A cable of a knot is a cable of every isotopic knot. -/
theorem isCable_of_isotopic (h : IsCable p q K₀ C) (hK : K₀.IsotopicB K) : IsCable p q K C := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hK.exists_diffeomorph_family_sphere
  obtain ⟨T, hz, ho, C₀, hC₀, hiso⟩ := h
  obtain rfl : K₀.mapDiffeo (ψ 1) = K := Link.ext hψ1
  refine ⟨T.mapDiffeo (ψ 1), (T.isZeroFramed_mapDiffeo_iff _).2 hz,
    ho.mapDiffeo ((Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 1),
    C₀.mapDiffeo (ψ 1), fun t => ?_, hiso.trans ?_⟩
  · rw [Link.mapDiffeo_apply, hC₀ t]
    rfl
  · exact Link.isotopic_of_smoothAmbientIsotopic ⟨inferInstance, inferInstance, ψ, hψ, hψ0, rfl⟩

/-- A cable of a knot, run backwards, is a cable of the knot run backwards. -/
theorem isCable_reverse (h : IsCable p q K C) : IsCable p q K.reverse C.reverse := by
  obtain ⟨T, hz, ho, C₀, hC₀, hiso⟩ := h
  refine ⟨T.rev, T.isZeroFramed_rev_iff.2 hz, fun i => Tube.rev_preserves (ho i), C₀.reverse,
    fun t => ?_, hiso.reverse⟩
  rw [Link.reverse_apply, hC₀ (-t), Tube.rev_apply, ← Complex.exp_conj]
  simp

/-- Up to its direction, whether a knot is a cable can be read off the images of the two knots. -/
theorem isCable_or_reverse_of_carrier (h : IsCable p q K₀ C₀)
    (hK : AmbientIsotopic K.carrier K₀.carrier) (hC : AmbientIsotopic C.carrier C₀.carrier) :
    IsCable p q K C ∨ IsCable p q K C.reverse := by
  have key : ∀ {J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}, IsCable p q K J →
      AmbientIsotopic C.carrier J.carrier → IsCable p q K C ∨ IsCable p q K C.reverse :=
    fun ⟨T, hz, ho, J', hJ', hi⟩ hJ =>
      (Link.isotopicB_or_reverse_of_ambientIsotopic_carrier hJ).imp
        (fun e => ⟨T, hz, ho, J', hJ', e.trans hi⟩) fun e => ⟨T, hz, ho, J', hJ', e.trans hi⟩
  rcases Link.isotopicB_or_reverse_of_ambientIsotopic_carrier hK with e | e
  · exact key (isCable_of_isotopic h e.symm) hC
  · exact key (K.reverse_reverse ▸ isCable_reverse (isCable_of_isotopic h e.symm))
      (by rwa [Link.carrier_reverse])

variable {k c : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A cable of knots of space is a cable of the knots of the 3-sphere that they represent, up to its
direction. -/
theorem isCable_iff (hK : K.IsotopicB k.toSphere) (hC : C.IsotopicB c.toSphere) :
    Canon.Knot.IsCable p q k.toPeriodOneKnot c.toPeriodOneKnot ↔
      IsCable p q K C ∨ IsCable p q K C.reverse := by
  constructor
  · rintro ⟨hpq, τ, L, ho, hf, hs, hcore, hL, hiso⟩
    obtain ⟨K₀, T, rfl⟩ := SharedLemmasB.exists_tube_solidTorus_eq hs
    refine isCable_or_reverse_of_carrier (K₀ := K₀) (C₀ := T.torusKnot 0 p q 1 one_ne_zero hpq)
      ⟨T, SharedLemmasB.isZeroFramed_of_isSeifertFramed hf, preservesOrientation_of_solidTorus ho, _,
        fun t => by rw [Tube.torusKnot_apply, one_mul], .refl _⟩ ?_ ?_
    · have h : K₀.carrier = k.toSphere.carrier :=
        T.tubeCore_solidTorus.symm.trans (hcore.trans (Link.sphereImage_toPeriodOne k))
      exact h ▸ ambientIsotopic_of_areAmbientIsotopic hK.areAmbientIsotopic_carrier
    · have h := (T.torusKnot_isotopic 0 p q one_ne_zero (z' := 1 / 2) (by norm_num)
        hpq).areAmbientIsotopic_carrier
      rw [← T.image_cablePattern_solidTorus hpq, ← hL] at h
      have h' := ambientIsotopic_of_areAmbientIsotopic hC.areAmbientIsotopic_carrier
      rw [← Link.sphereImage_toPeriodOne] at h'
      exact (h'.trans (ambientIsotopic_of_areAmbientIsotopic
        hiso.areAmbientIsotopic_sphereImage)).trans (ambientIsotopic_of_areAmbientIsotopic h).symm
  · rintro (h | h)
    · exact h.toOther hK hC
    · have hr : C.reverse.IsotopicB c.reverse.toSphere := Link.toSphere_reverse c ▸ hC.reverse
      obtain ⟨hpq, τ, L, ho, hf, hs, hcore, hL, hiso⟩ := h.toOther hK hr
      exact ⟨hpq, τ, L, ho, hf, hs, hcore, hL,
        ((Link.unorientedEquivalent_iff_isIsotopicUnoriented_toPeriodOne hC hr).1
          C.unorientedEquivalent_reverse).trans hiso⟩

/-- The non-trivial cables of knots of space are those of the knots of the 3-sphere that they
represent, with either direction. -/
theorem isNontrivialCable_iff (hK : K.IsotopicB k.toSphere) (hC : C.IsotopicB c.toSphere) :
    Canon.Knot.IsNontrivialCable p q k.toPeriodOneKnot c.toPeriodOneKnot ↔
      IsNontrivialCable p q K C ∨ IsNontrivialCable p q K C.reverse := by
  rw [Canon.Knot.IsNontrivialCable, isCable_iff hK hC, IsNontrivialCable, IsNontrivialCable,
    ← or_and_right, and_comm]

end Published3.Links.NontrivialCable
