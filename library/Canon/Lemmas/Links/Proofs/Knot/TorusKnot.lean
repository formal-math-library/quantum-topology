import Canon.Bridge.Proofs.Knot.Families.TorusKnot
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Bridge.Proofs.Knot.TorusKnotTypes
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.Mirror
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.Links.Proofs.Knot.LinkOperations
import Canon.Topology.ThreeManifold.KnotComplement.Classes

/-!
# Torus knots of space and torus knots of the 3-sphere

Torus knots are defined twice in the library.  `IsTorusKnot` is a condition on a map of the circle
into the 3-sphere: its image can be moved by a topological ambient isotopy onto a simple closed
curve of the Clifford torus.  `Canon.Link.IsTorusKnot` is a condition on a smooth link of `ℝ³`: up
to a smooth isotopy and the direction, it is one of the standard curves of coprime type `(p, q)` on
a torus of revolution.  The two agree on the smooth knots of `ℝ³`, read in the 3-sphere by the
inverse stereographic projection, and every torus knot of the 3-sphere is ambient isotopic to one
of `ℝ³`.

## Main results

* `Published.Links.TorusKnot.isTorusKnot_linkEquiv_iff`: the two notions agree for the links
  of `ℝ³`.
* `Published.Links.TorusKnot.isTorusKnot_iff_exists_sphereImage`: the torus knots of the 3-sphere
  in terms of those of `ℝ³`.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold
open Published.Links.Knot

namespace Published.Links.TorusKnot

/-- The mirror of the 3-sphere carries the curve of type `(p, q)` on the Clifford torus to the curve
of type `(-p, q)`. -/
theorem sphereMirror_image_range_cliffordCurve (p q : ℤ) :
    _root_.Knot.sphereMirror '' range (_root_.Knot.cliffordCurve p q) =
      range (_root_.Knot.cliffordCurve (-p) q) := by
  rw [← range_comp]
  refine congrArg range (funext fun z => ?_)
  obtain ⟨h0, h1, h2, h3⟩ := _root_.Knot.sphereMirror_apply (_root_.Knot.cliffordCurve p q z)
  apply _root_.Knot.sphere_ext_apply
  · exact h0
  · exact h1
  · refine h2.trans ?_
    simp [_root_.Knot.cliffordCurve, _root_.Knot.cliffordMap]
  · refine h3.trans ?_
    simp [_root_.Knot.cliffordCurve, _root_.Knot.cliffordMap]

/-- A subset of the 3-sphere is a torus knot `Knot.IsTorusKnot` exactly when it is ambient isotopic
to the image of a smooth torus knot `T(p, q)` with coprime `p` and `q`. -/
theorem isTorusKnot_iff_exists_torusKnot {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    _root_.Knot.IsTorusKnot A ↔ ∃ (p q : ℤ) (h : Int.gcd p q = 1),
      _root_.Knot.AmbientIsotopic A (_root_.Knot.torusKnot p q h).carrier := by
  constructor
  · rintro ⟨γ, hγ, hsub, hiso⟩
    -- it is enough to find a homeomorphism, as the mirror keeps the class of torus knots
    suffices h : ∃ (p q : ℤ) (h : Int.gcd p q = 1),
        _root_.Knot.CoarseEquivalent (range γ) (_root_.Knot.torusKnot p q h).carrier by
      obtain ⟨p, q, h, hc⟩ := h
      rcases _root_.Knot.ambientIsotopic_or_sphereMirror_of_coarseEquivalent hc with h' | h'
      · exact ⟨p, q, h, hiso.trans h'⟩
      · refine ⟨-p, q, by rwa [Int.neg_gcd], hiso.trans ?_⟩
        rwa [_root_.Knot.carrier_torusKnot_eq_range_cliffordCurve,
          sphereMirror_image_range_cliffordCurve,
          ← _root_.Knot.carrier_torusKnot_eq_range_cliffordCurve] at h'
    have hex : ∀ z, ∃ x : Circle × Circle, _root_.Knot.cliffordMap x.1 x.2 = γ z := fun z =>
      let ⟨u, v, h⟩ := _root_.Knot.exists_cliffordMap_eq _ (hsub (mem_range_self z))
      ⟨(u, v), h⟩
    choose δ hδ using hex
    have hδe : IsEmbedding δ := by
      refine IsEmbedding.of_comp ?_ _root_.Knot.isEmbedding_cliffordMap.continuous ?_
      · exact _root_.Knot.isEmbedding_cliffordMap.continuous_iff.2
          (by simpa [Function.comp_def, hδ] using hγ.continuous)
      · simpa [Function.comp_def, hδ] using hγ
    have hrange : range γ =
        (fun x : Circle × Circle => _root_.Knot.cliffordMap x.1 x.2) '' range δ := by
      rw [← range_comp]
      exact congrArg range (funext fun z => (hδ z).symm)
    rw [hrange]
    by_cases hnull : (⟨δ, hδe.continuous⟩ : C(Circle, Circle × Circle)).Nullhomotopic
    · -- a curve that is null-homotopic on the torus is an unknot, and so is `T(1, 1)`
      have h1 := _root_.Knot.isUnknotInSphere_iff.1
        (_root_.Knot.isUnknotInSphere_image_cliffordMap_of_nullhomotopic hδe hnull)
      have h2 := _root_.Knot.isUnknotInSphere_iff.1
        (_root_.Knot.Link.isotopicB_unknot_toSphere_iff_isUnknotInSphere.1
          (_root_.Knot.torusKnot_isotopic_unknot_of_dvd 1 1 (by decide) (by simp)))
      exact ⟨1, 1, by decide, (h1.symm.trans h2).coarseEquivalent⟩
    · obtain ⟨p, q, hpq, hpq'⟩ := Canon.exists_areAmbientIsotopic_torusCurve
        ⟨⟨δ, hδe.continuous⟩, hδe, rfl, hnull⟩
      obtain ⟨Φ, hΦ⟩ := Manifold3.exists_homeomorph_image_cliffordMap hpq'.ambientIsotopic
      refine ⟨p, q, Int.isCoprime_iff_gcd_eq_one.1 hpq, Φ, hΦ.trans ?_⟩
      rw [_root_.Knot.carrier_torusKnot_eq_range_cliffordCurve, ← range_comp]
      rfl
  · rintro ⟨p, q, h, hA⟩
    refine ⟨_root_.Knot.cliffordCurve p q,
      _root_.Knot.isEmbedding_cliffordCurve (Int.isCoprime_iff_gcd_eq_one.2 h), ?_,
      _root_.Knot.carrier_torusKnot_eq_range_cliffordCurve p q h ▸ hA⟩
    rintro _ ⟨z, rfl⟩
    exact (_root_.Knot.cliffordMap_sq_fst _ _).trans (_root_.Knot.cliffordMap_sq_snd _ _).symm

/-- A smooth knot of `ℝ³` is a torus knot `Canon.Link.IsTorusKnot`, in the form of period one,
exactly when its image in the 3-sphere is a torus knot `Knot.IsTorusKnot`. -/
theorem isTorusKnot_toPeriodOne_iff
    {K : _root_.Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    K.toPeriodOne.IsTorusKnot ↔ _root_.Knot.IsTorusKnot K.toSphere.carrier := by
  rw [isTorusKnot_iff_exists_torusKnot]
  constructor
  · rintro ⟨p, q, hpq, hK⟩
    have h : Int.gcd q p = 1 := Int.isCoprime_iff_gcd_eq_one.1 hpq.symm
    obtain ⟨k, hk, hk'⟩ := _root_.Knot.exists_torusKnot_eq_toSphere h
    refine ⟨q, p, h, ?_⟩
    rw [← hk]
    exact (_root_.Knot.Link.unorientedEquivalent_toSphere_iff.2
      (_root_.Knot.Link.isIsotopicUnoriented_toPeriodOne_iff.1
        (hK.trans hk'.symm.isIsotopicUnoriented))).ambientIsotopic_carrier
  · rintro ⟨p, q, h, hK⟩
    obtain ⟨k, hk, hk'⟩ := _root_.Knot.exists_torusKnot_eq_toSphere h
    refine ⟨q, p, (Int.isCoprime_iff_gcd_eq_one.2 h).symm, ?_⟩
    rw [← hk] at hK
    refine Canon.Link.IsIsotopicUnoriented.trans
      (_root_.Knot.Link.isIsotopicUnoriented_toPeriodOne_iff.2 ?_) hk'.isIsotopicUnoriented
    exact _root_.Knot.Link.unorientedEquivalent_iff.2
      (_root_.Knot.Link.isotopicB_or_reverse_of_ambientIsotopic_carrier_toSphere hK)

/-- The map of the circle given by a knot of the 3-sphere is a torus knot `IsTorusKnot` exactly when
the image of the knot is a torus knot `Knot.IsTorusKnot`. -/
theorem isTorusKnot_toCircle_iff
    {K : _root_.Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    IsTorusKnot (K.toCircle 0) ↔ _root_.Knot.IsTorusKnot K.carrier := by
  have hc : range (K.toCircle 0) = K.carrier :=
    (K.carrier_eq_iUnion_range_toCircle.trans (iSup_unique _)).symm
  rw [IsTorusKnot, hc]
  exact ⟨fun h => h.2.2, fun h => ⟨(K.contMDiff_toCircle 0).continuous, K.injective_toCircle 0, h⟩⟩

/-- The torus knots `Canon.Link.IsTorusKnot` are the torus knots `IsTorusKnot`: under the bijection
`linkEquiv` of the two kinds of link of `ℝ³`, a link is a torus knot of the first kind exactly when
it has one component and the map of the circle into the 3-sphere that this component gives, by the
inverse stereographic projection, is a torus knot of the second kind. -/
theorem isTorusKnot_linkEquiv_iff (L : Σ n : ℕ,
    _root_.Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Canon.Link.IsTorusKnot (linkEquiv L) ↔
      ∃ K : _root_.Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        L = ⟨1, K⟩ ∧ IsTorusKnot (K.toSphere.toCircle 0) := by
  simp only [isTorusKnot_toCircle_iff, ← isTorusKnot_toPeriodOne_iff]
  constructor
  · intro h
    obtain ⟨n, L⟩ := L
    obtain ⟨p, q, hpq, _, e, _⟩ := id h
    obtain rfl : n = 1 := (Fin.equiv_iff_eq.1 ⟨e⟩).trans (Int.isCoprime_iff_gcd_eq_one.1 hpq)
    exact ⟨L, rfl, h⟩
  · rintro ⟨K, rfl, hK⟩
    exact hK

/-- The torus knots `IsTorusKnot` in terms of `Canon.Link.IsTorusKnot`: a map of the circle into the
3-sphere is a torus knot exactly when it is a simple closed curve whose image is ambient isotopic
to the image of a smooth torus knot of `ℝ³` under the inverse stereographic projection. -/
theorem isTorusKnot_iff_exists_sphereImage
    {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    IsTorusKnot f ↔ Continuous f ∧ Function.Injective f ∧
      ∃ M : Canon.Link, M.IsTorusKnot ∧ _root_.Knot.AmbientIsotopic (range f) M.sphereImage := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    obtain ⟨p, q, h, hf⟩ := isTorusKnot_iff_exists_torusKnot.1 h
    obtain ⟨k, hk, hk'⟩ := _root_.Knot.exists_torusKnot_eq_toSphere h
    refine ⟨k.toPeriodOne, ⟨q, p, (Int.isCoprime_iff_gcd_eq_one.2 h).symm,
      hk'.isIsotopicUnoriented⟩, ?_⟩
    rwa [_root_.Knot.Link.sphereImage_toPeriodOne, hk]
  · rintro ⟨M, hM, hf⟩
    obtain ⟨K, hK⟩ := linkEquiv.surjective M
    rw [← hK] at hM hf
    obtain ⟨K, rfl, hK'⟩ := (isTorusKnot_linkEquiv_iff K).1 hM
    obtain ⟨γ, h1, h2, h3⟩ := isTorusKnot_toCircle_iff.1 hK'
    refine ⟨γ, h1, h2, hf.trans ?_⟩
    rwa [show (linkEquiv ⟨1, K⟩).sphereImage = K.toSphere.carrier from
      _root_.Knot.Link.sphereImage_toPeriodOne K]

end Published.Links.TorusKnot
