/-
Cables read off tame solid tori, and cables along smooth tubes.
-/
import Canon.Bridge.Proofs.Manifold.LocalDegree
import Canon.Knot.CableCurve
import Canon.Lemmas.SharedLemmasB.Proofs.IteratedTorusKnot
import Canon.Lemmas.Topology.LocalDegreeTransport
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.OrientedSphereHomeomorph
import Canon.Other.Proofs.Lemmas.Knot.Tube.TameUniqueness

/-!
# Cables read off tame solid tori

`Canon.IsCable p q A B` reads a cable off a solid torus of the 3-sphere that is only continuous,
and compares subsets up to ambient isotopy.  `Knot.Tube.IsCableCurve` is the smooth cable of a
knot along a tube.  Two solid tori about one core that preserve orientation and have the preferred
longitude differ by a homeomorphism of the sphere isotopic to the identity, up to the reversal of
both factors of the solid torus; the curve of type `(p, q)` is its own reversal.  So the two
notions of a cable agree, up to isotopy and up to the direction of the cable, which a subset does
not have.

## Main results

* `Published2.Links.Cable.areAmbientIsotopic_image`: a pattern that is its own reversal has
  ambient isotopic images in any two such solid tori about one core.
* `Published2.Links.Cable.isCable_carrier_iff`: the two notions for images of smooth knots.
* `Published2.Links.Cable.isCable_iff`: the two notions for arbitrary subsets.
-/

noncomputable section

open Set Metric Topology Filter Knot
open scoped Manifold ContDiff

namespace Published2.Links.Cable

open Canon Canon.SphereThree

variable {τ τ' : SolidTorus → SphereThree} {p q : ℤ}

/-- A continuous injective map of the cylinder to the sphere is, in the coordinates of space,
continuous near every point that does not go to the pole. -/
theorem eventually_continuousAt {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : f (circlePlane v) ≠ northPole) :
    ∀ᶠ u in 𝓝 v, ContinuousAt (fun u => ofSphereThree (f (circlePlane u))) u := by
  have hD : IsOpen {u : EuclideanSpace ℝ (Fin 3) | f (circlePlane u) ≠ northPole} :=
    isOpen_ne_fun (hf.continuous.comp circlePlane.continuous) continuous_const
  have hc : ContinuousOn (fun u => ofSphereThree (f (circlePlane u)))
      {u : EuclideanSpace ℝ (Fin 3) | f (circlePlane u) ≠ northPole} :=
    continuousOn_ofSphereThree.comp (hf.continuous.comp circlePlane.continuous).continuousOn
      fun _ hu => hu
  filter_upwards [hD.mem_nhds hv] with u hu using hc.continuousAt (hD.mem_nhds hu)

/-- Two embeddings of the cylinder leave a point of the open solid torus that neither carries to
the pole. -/
theorem exists_ne_northPole {f f' : Circle × ℂ → SphereThree} (hf : f.Injective)
    (hf' : f'.Injective) : ∃ v : EuclideanSpace ℝ (Fin 3), ‖(circlePlane v).2‖ < 1 ∧
      f (circlePlane v) ≠ northPole ∧ f' (circlePlane v) ≠ northPole := by
  by_contra! h
  have key : ∀ s : ℝ, |s| < 1 →
      f (1, (s : ℂ)) = northPole ∨ f' (1, (s : ℂ)) = northPole := fun s hs => by
    have e : circlePlane !₂[0, s, 0] = (1, (s : ℂ)) :=
      Prod.ext (by simp [circlePlane]) (Complex.ext (by simp [circlePlane]) (by simp [circlePlane]))
    have h' := h !₂[0, s, 0] (by rw [e]; simpa using hs)
    rw [e] at h'
    exact or_iff_not_imp_left.2 h'
  have hne : ∀ {g : Circle × ℂ → SphereThree} {s t : ℝ}, g.Injective →
      g (1, (s : ℂ)) = northPole → g (1, (t : ℂ)) = northPole → s = t := fun hg hs ht =>
    Complex.ofReal_injective (congrArg Prod.snd (hg (hs.trans ht.symm)))
  rcases key 0 (by norm_num) with h0 | h0 <;>
    rcases key (1 / 2) (by norm_num [abs_lt]) with h1 | h1 <;>
    rcases key (-1 / 2) (by norm_num [abs_lt]) with h2 | h2
  all_goals first
    | exact absurd (hne hf h0 h1) (by norm_num)
    | exact absurd (hne hf h0 h2) (by norm_num)
    | exact absurd (hne hf h1 h2) (by norm_num)
    | exact absurd (hne hf' h0 h1) (by norm_num)
    | exact absurd (hne hf' h0 h2) (by norm_num)
    | exact absurd (hne hf' h1 h2) (by norm_num)

/-- A homeomorphism of the sphere that carries one orientation-preserving solid torus to another
is isotopic to the identity. -/
theorem areIsotopic_refl (ho : IsOrientationPreservingTube τ)
    (ho' : IsOrientationPreservingTube τ') (H : SphereThree ≃ₜ SphereThree)
    (hH : ∀ x, H (τ x) = τ' x) : AreIsotopic (Homeomorph.refl SphereThree) H := by
  obtain ⟨f, hf, hfτ, hfo⟩ := ho
  obtain ⟨f', hf', hfτ', hfo'⟩ := ho'
  obtain ⟨v, hv, hN, hN'⟩ := exists_ne_northPole hf.injective hf'.injective
  have hHf : ∀ u : EuclideanSpace ℝ (Fin 3), ‖(circlePlane u).2‖ < 1 →
      H (f (circlePlane u)) = f' (circlePlane u) := fun u hu => by
    have h := hH ((circlePlane u).1, ⟨(circlePlane u).2, mem_closedBall_zero_iff.2 hu.le⟩)
    rwa [hfτ, hfτ'] at h
  have hto : toSphereThree (ofSphereThree (f (circlePlane v))) = f (circlePlane v) :=
    toSphereThree_ofSphereThree hN
  have h1 := Bridge.preservingAt_of_otherPreservingAt (eventually_continuousAt hf hN) (hfo v hN)
  have h2 := Bridge.preservingAt_of_otherPreservingAt (eventually_continuousAt hf' hN')
    (hfo' v hN')
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {u | f (circlePlane u) ≠ northPole} ∩ ball v Real.pi
  have hUo : IsOpen U := (isOpen_ne_fun (hf.continuous.comp circlePlane.continuous)
    continuous_const).inter isOpen_ball
  have hU : v ∈ U := ⟨hN, mem_ball_self Real.pi_pos⟩
  have hUc : ContinuousOn (fun u => ofSphereThree (f (circlePlane u))) U :=
    continuousOn_ofSphereThree.comp (hf.continuous.comp circlePlane.continuous).continuousOn
      fun _ hu => hu.1
  have hUi : InjOn (fun u => ofSphereThree (f (circlePlane u))) U := fun a ha b hb e => by
    have e' := congrArg toSphereThree e
    rw [toSphereThree_ofSphereThree ha.1, toSphereThree_ofSphereThree hb.1] at e'
    exact injOn_circlePlane v ha.2 hb.2 (hf.injective e')
  have hev : (fun u => ofSphereThree (f' (circlePlane u))) =ᶠ[𝓝 v]
      (fun x => ofSphereThree (H (toSphereThree x))) ∘
        fun u => ofSphereThree (f (circlePlane u)) := by
    have hlt : IsOpen {u : EuclideanSpace ℝ (Fin 3) | ‖(circlePlane u).2‖ < 1} :=
      isOpen_lt circlePlane.continuous.snd.norm continuous_const
    filter_upwards [hUo.mem_nhds hU, hlt.mem_nhds hv] with u hu hu'
    simp only [Function.comp_apply]
    rw [toSphereThree_ofSphereThree hu.1, hHf u hu']
  refine areIsotopic_refl_of_isOrientationPreservingAt H (a := ofSphereThree (f (circlePlane v)))
    (by rwa [hto, hHf v hv]) (Bridge.otherPreservingAt_of_preservingAt ?_)
  exact (h2.congr hev).of_comp_right h1 hUo hUc hUi hU


variable {K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A point of the solid torus with both coordinates reversed. -/
def reversed (x : SolidTorus) : SolidTorus :=
  (x.1⁻¹, ⟨(starRingEnd ℂ) x.2, mem_closedBall_zero_iff.2
    ((Complex.norm_conj _).trans_le (mem_closedBall_zero_iff.1 x.2.2))⟩)

/-- The curve of type `(p, q)` in the solid torus is its own reversal. -/
theorem reversed_image_cablePattern (p q : ℤ) :
    reversed '' cablePattern p q = cablePattern p q := by
  have key : ∀ z, reversed (halfwayMap (Canon.torusCurve p q z)) =
      halfwayMap (Canon.torusCurve p q z⁻¹) :=
    fun z => by
      refine Prod.ext (by simp [reversed, halfwayMap, Canon.torusCurve]) (Subtype.ext ?_)
      have h : (starRingEnd ℂ) ((z ^ p : Circle) : ℂ) = ((z⁻¹ ^ p : Circle) : ℂ) := by
        rw [inv_zpow, Circle.coe_inv_eq_conj]
      simp only [reversed, halfwayMap, Canon.torusCurve, ContinuousMap.coe_mk,
        midpoint_eq_smul_add, zero_add, ← h]
      simp [Complex.conj_ofNat]
  ext x
  constructor
  · rintro ⟨_, ⟨_, ⟨z, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨z⁻¹, rfl⟩, (key z).symm⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨z⁻¹, rfl⟩, rfl⟩, by rw [key, inv_inv]⟩

/-- A pattern that is its own reversal has ambient isotopic images in any solid torus that
preserves orientation and has the preferred longitude, and in the solid torus of a smooth tube of
this kind about the same knot. -/
theorem areAmbientIsotopic_image (T : Tube K) (h0 : T.IsZeroFramed)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (ho : IsOrientationPreservingTube τ) (hS : IsSeifertFramed τ)
    (hK : tubeCore τ = K.carrier) {P : Set SolidTorus} (hP : reversed '' P = P) :
    AreAmbientIsotopic (τ '' P) (T.solidTorus '' P) := by
  have hτ : IsTube τ := ho.isTube
  have hT' := T.isSeifertFramedTube_sphere h0 hT
  obtain ⟨R, hR, hR', e, he⟩ := hτ.exists_exteriorHomeomorph_smooth ho hS hK hT'
  obtain ⟨H, hH, -⟩ := hτ.exists_fill hR' e he
  have hRo : IsOrientationPreservingTube (closedUnitTube R) := by
    rcases hR with rfl | rfl
    · exact hT'.1.isOrientationPreservingTube_restrict
    · exact hT'.1.comp_tubeReversal.isOrientationPreservingTube_restrict
  refine ⟨H, areIsotopic_refl ho hRo H hH, ?_⟩
  rw [← image_comp, show H ∘ τ = closedUnitTube R from funext hH]
  rcases hR with rfl | rfl
  · rfl
  · conv_rhs => rw [← hP, ← image_comp]
    rfl

/-- Only coprime parameters have a cable along a tube. -/
theorem isCoprime_of_isCableCurve {T : Tube K}
    (hC : T.IsCableCurve (Manifold.sphereOrientation 3) p q C) : IsCoprime p q := by
  by_contra h
  exact T.not_torus_of_not_isCoprime 0 1 h C fun t => by rw [hC.2.2 t, one_mul]

/-- The image of the curve of type `(p, q)` in the solid torus of a tube is ambient isotopic to
the cable along the tube. -/
theorem areAmbientIsotopic_isCableCurve {T : Tube K}
    (hC : T.IsCableCurve (Manifold.sphereOrientation 3) p q C) :
    AreAmbientIsotopic (T.solidTorus '' cablePattern p q) C.carrier := by
  have hpq := isCoprime_of_isCableCurve hC
  have h := (T.torusKnot_isotopic 0 p q (z := 1 / 2) (z' := 1) (by norm_num) one_ne_zero
    hpq).areAmbientIsotopic_carrier
  rw [← T.image_cablePattern_solidTorus hpq] at h
  have e : T.torusKnot 0 p q 1 one_ne_zero hpq = C := by
    refine Link.ext fun i t => ?_
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [Tube.torusKnot_apply, hC.2.2 t, one_mul]
  rwa [e] at h

/-- A cable read off a solid torus about the image of a smooth knot is, up to ambient isotopy, the
image of the cable along any tube of the knot that preserves orientation and has the preferred
longitude. -/
theorem isCable_iff_areAmbientIsotopic {T : Tube K} {B : Set SphereThree}
    (hC : T.IsCableCurve (Manifold.sphereOrientation 3) p q C) :
    Canon.IsCable p q K.carrier B ↔ AreAmbientIsotopic C.carrier B := by
  constructor
  · rintro ⟨-, τ, ho, hS, hK, hB⟩
    have h := areAmbientIsotopic_image T hC.1 hC.2.1 ho hS hK (reversed_image_cablePattern p q)
    exact ((areAmbientIsotopic_isCableCurve hC).symm.trans h.symm).trans hB
  · intro h
    exact ⟨isCoprime_of_isCableCurve hC, T.solidTorus,
      T.isOrientationPreservingTube_solidTorus hC.2.1, T.isSeifertFramed_solidTorus hC.1 hC.2.1,
      T.tubeCore_solidTorus, (areAmbientIsotopic_isCableCurve hC).trans h⟩

/-- A cable read off a solid torus is, for images of smooth knots, isotopic to the cable along a
smooth tube, once the direction of the knot is chosen. -/
theorem isCable_carrier_iff :
    Canon.IsCable p q K.carrier C.carrier ↔
      ∃ (T : Tube K) (C' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
        T.IsCableCurve (Manifold.sphereOrientation 3) p q C' ∧
          (C.IsotopicB C' ∨ C.reverse.IsotopicB C') := by
  constructor
  · intro h
    obtain ⟨T, h0, hT, -⟩ :=
      Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (subset_univ _)
    have hC' : T.IsCableCurve (Manifold.sphereOrientation 3) p q
        (T.torusKnot 0 p q 1 one_ne_zero h.1) :=
      ⟨h0, hT, fun t => by rw [Tube.torusKnot_apply, one_mul]⟩
    exact ⟨T, _, hC', Link.isotopicB_or_reverse_of_ambientIsotopic_carrier
      (ambientIsotopic_of_areAmbientIsotopic ((isCable_iff_areAmbientIsotopic hC').1 h).symm)⟩
  · rintro ⟨T, C', hC', h⟩
    refine (isCable_iff_areAmbientIsotopic hC').2 ?_
    rcases h with h | h
    · exact h.areAmbientIsotopic_carrier.symm
    · have := h.areAmbientIsotopic_carrier.symm
      rwa [Link.carrier_reverse] at this

/-- A subset is a cable of another, read off a solid torus, exactly when the two are ambient
isotopic to the images of a smooth knot and of its cable along a smooth tube. -/
theorem isCable_iff {A B : Set SphereThree} :
    Canon.IsCable p q A B ↔
      ∃ (K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K),
        T.IsCableCurve (Manifold.sphereOrientation 3) p q C ∧
          AreAmbientIsotopic K.carrier A ∧ AreAmbientIsotopic C.carrier B := by
  constructor
  · rintro ⟨hpq, τ, ho, hS, rfl, hB⟩
    obtain ⟨ρ, hρ, hs, hρo, ⟨Φ, hΦ, hΦc⟩, -⟩ := ho.isTube.exists_smooth ho
    obtain ⟨K, T', rfl⟩ := SharedLemmasB.exists_tube_solidTorus_eq hs
    obtain ⟨T, h0, hT, -⟩ :=
      Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (subset_univ _)
    have hC : T.IsCableCurve (Manifold.sphereOrientation 3) p q
        (T.torusKnot 0 p q 1 one_ne_zero hpq) :=
      ⟨h0, hT, fun t => by rw [Tube.torusKnot_apply, one_mul]⟩
    have hcore : Φ '' tubeCore τ = K.carrier := by
      rw [← T'.tubeCore_solidTorus, tubeCore, tubeCore, ← range_comp]
      exact congrArg range (funext hΦc)
    refine ⟨K, _, T, hC, AreAmbientIsotopic.symm ⟨Φ, hΦ, hcore⟩, ?_⟩
    refine (isCable_iff_areAmbientIsotopic hC).1 ⟨hpq, Φ ∘ τ,
      ho.homeomorph_comp hΦ.isOrientationPreservingEmbedding, hS.homeomorph_comp Φ,
      (tubeCore_homeomorph_comp τ Φ).trans hcore, ?_⟩
    rw [image_comp]
    exact AreAmbientIsotopic.trans (AreAmbientIsotopic.symm ⟨Φ, hΦ, rfl⟩) hB
  · rintro ⟨K, C, T, hC, ⟨Φ, hΦ, rfl⟩, hB⟩
    refine ⟨isCoprime_of_isCableCurve hC, Φ ∘ T.solidTorus,
      (T.isOrientationPreservingTube_solidTorus hC.2.1).homeomorph_comp
        hΦ.isOrientationPreservingEmbedding,
      (T.isSeifertFramed_solidTorus hC.1 hC.2.1).homeomorph_comp Φ,
      (tubeCore_homeomorph_comp _ Φ).trans (by rw [T.tubeCore_solidTorus]), ?_⟩
    rw [image_comp]
    exact (AreAmbientIsotopic.symm ⟨Φ, hΦ, rfl⟩).trans
      ((areAmbientIsotopic_isCableCurve hC).trans hB)

end Published2.Links.Cable
