/-
Surgery on an unknotted component of framing `±1`.
-/
import Canon.Lemmas.Links2.Proofs.Kirby.FramedLinkMoves
import Canon.Published2.KirbyMoves.BlowUp

/-!
# Surgery on an unknot and blow-downs

The proofs on surgery remove an unknotted component of framing `±1` from a framed link of `ℝ³` whose
framings are vector fields.  In the position `Canon.SpatialFramedLink.IsUnitCircleSurgery` this
component is the unit circle of the horizontal plane, and the strands through the disc that it
bounds are twisted in the cylinder over the disc; `Canon.SpatialFramedLink.IsUnknotSurgery` allows
an isotopy before and after.  Officially this is `Published2.KirbyMoves.IsBlowDown`, for framed
links of the 3-sphere whose framings are integers.

## Main results

* `Published2.Links.KirbyMoves.isUnknotSurgery_iff_isBlowDown`: surgery on an unknot is a blow-down.
* `Published2.Links.KirbyMoves.isBlowDown_iff_exists_isUnitCircleSurgery`: the blow-downs are the
  surgeries on the unit circle, up to isotopy.
-/

open scoped Manifold ContDiff
open Canon Metric
open Published2.Links.SpatialFramedLink (sphereLink)

noncomputable section

namespace Published2.Links.KirbyMoves

open Published2.KirbyMoves

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : E4) 1

/-! ### The link before a blow-down may be moved -/

/-- The half turn `(y₀, y₁, y₂, y₃) ↦ (y₀, -y₁, y₂, -y₃)`, the conjugation of both complex
coordinates. -/
private def halfTurn : E4 ≃ₗᵢ[ℝ] E4 :=
  InnerProductGeometry.coordRotation 1 3 (by decide) Real.pi

private theorem halfTurn_apply (y : E4) : halfTurn y = !₂[y 0, -y 1, y 2, -y 3] := by
  ext i
  rw [halfTurn, InnerProductGeometry.coordRotation_apply]
  fin_cases i <;> simp

/-- The half turn commutes with full twists. -/
private theorem fullTwist_halfTurn (a : ℤ) (y : E4) :
    Kirby.fullTwist a (halfTurn y) = halfTurn (Kirby.fullTwist a y) := by
  have h : Real.cos (a * Complex.arg ⟨y 2, -y 3⟩) = Real.cos (a * Complex.arg ⟨y 2, y 3⟩) ∧
      Real.sin (a * Complex.arg ⟨y 2, -y 3⟩) = -Real.sin (a * Complex.arg ⟨y 2, y 3⟩) := by
    rw [show (⟨y 2, -y 3⟩ : ℂ) = starRingEnd ℂ ⟨y 2, y 3⟩ from rfl, Complex.arg_conj]
    split_ifs with h'
    · rw [h', Real.sin_int_mul_pi, neg_zero]
      exact ⟨rfl, rfl⟩
    · rw [mul_neg, Real.cos_neg, Real.sin_neg]
      exact ⟨rfl, rfl⟩
  rw [halfTurn_apply, halfTurn_apply]
  ext i
  fin_cases i <;> simp [Kirby.fullTwist, h.1, h.2]
  ring

/-- A diffeomorphism of the sphere that preserves its orientation, commutes with full twists and
runs the great circle `z₂ = 0` backwards, or the identity. -/
private theorem exists_flip (b : Bool) : ∃ Φ : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3,
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
      (∀ (x : S3) (t : ℝ), (x : E4) = !₂[Real.cos (Knot.Link.flip b t),
        Real.sin (Knot.Link.flip b t), 0, 0] → (Φ x : E4) = !₂[Real.cos t, Real.sin t, 0, 0]) ∧
      ∀ (a : ℤ) (x y : S3), (y : E4) = Kirby.fullTwist a x →
        (Φ y : E4) = Kirby.fullTwist a (Φ x) := by
  cases b
  · exact ⟨Diffeomorph.refl _ _ _, fun x => Manifold.Orientation.preservesAt_id _ x,
      fun _ _ h => h, fun _ _ _ h => h⟩
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  refine ⟨{ toEquiv := Manifold.sphereEquiv halfTurn
            contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 3) halfTurn).of_le le_top
            contMDiff_invFun :=
              (Manifold.contMDiff_sphereEquiv (n := 3) halfTurn.symm).of_le le_top }, ?_,
    fun x t h => ?_, fun a x y h => ?_⟩
  · refine (Manifold.preserves_sphereEquiv_iff 3 halfTurn).2 ?_
    let q := InnerProductGeometry.coordRotation (1 : Fin 4) 3 (by decide) (Real.pi / 2)
    have h : (halfTurn.toLinearEquiv : E4 →ₗ[ℝ] E4) =
        (q.toLinearEquiv : E4 →ₗ[ℝ] E4).comp (q.toLinearEquiv : E4 →ₗ[ℝ] E4) := by
      refine LinearMap.ext fun y => ?_
      change halfTurn y = q (q y)
      rw [halfTurn_apply]
      ext i
      rw [InnerProductGeometry.coordRotation_apply]
      fin_cases i <;> simp [q, InnerProductGeometry.coordRotation_apply]
    rw [h, LinearMap.det_comp]
    exact mul_self_pos.2 (LinearEquiv.isUnit_det' _).ne_zero
  · change halfTurn x = _
    rw [h, halfTurn_apply]
    simp [Knot.Link.flip]
  · change halfTurn y = Kirby.fullTwist a (halfTurn x)
    rw [h, fullTwist_halfTurn]

/-- The link on which a blow-down is performed may be moved by an isotopy. -/
theorem isBlowDown_of_isotopicB_left {k m n : ℕ} {L₁ : Knot.IntFramedLink (𝓡 3) S3 k}
    {L : Knot.IntFramedLink (𝓡 3) S3 m} {L' : Knot.IntFramedLink (𝓡 3) S3 n}
    (h₁ : L₁.IsotopicB L) (h : IsBlowDown L L') : IsBlowDown L₁ L' := by
  obtain ⟨e, ε, hiso, hf⟩ := h₁
  obtain ⟨N, ⟨j, ι, ψ, hι, hj, hψ, hU, hN⟩, hL'⟩ := h
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := hiso.exists_diffeomorph_family_sphere
  obtain ⟨Φ, hΦ, hΦU, hΦt⟩ := exists_flip (ε j)
  have hφe (i : Fin m) (t : ℝ) : φ 1 (L₁.toLink (e i) t) = L.toLink i (Knot.Link.flip (ε i) t) := by
    rw [← hφ1]
    exact congrArg (fun t => φ 1 (L₁.toLink (e i) t)) (Knot.Link.flip_flip _ t).symm
  refine ⟨⟨(N.toLink.mapDiffeo Φ).reorient fun i => ε (ι i), N.framing⟩,
    ⟨e j, ι.trans e.toEmbedding, (φ 1).trans (ψ.trans Φ), ?_, by rwa [← hf],
      (Manifold.Orientation.preserves_of_diffeomorph_family _ φ hφ hφ0 1).diffeomorph_trans
        (hψ.diffeomorph_trans hΦ), fun t => ?_, fun i => ⟨fun t => ?_, ?_⟩⟩, .trans ?_ hL'⟩
  · ext x
    obtain ⟨i, rfl⟩ := e.surjective x
    have := Set.ext_iff.1 hι i
    simpa using this
  · exact hΦU _ t ((congrArg (fun x => (ψ x : E4)) (hφe j t)).trans (hU _))
  · exact hΦt _ _ _ (((hN i).1 _).trans
      (congrArg₂ (fun c x => Kirby.fullTwist (-c) (ψ x)) (hf j) (hφe (ι i) t).symm))
  · rw [← hf]
    refine (hN i).2.trans ?_
    rw [hf, ← hiso.sphereLinkingNumber_eq, Knot.Link.sphereLinkingNumber_reorient,
      Knot.Link.sphereLinkingNumber_sublink, mul_pow, mul_pow]
    cases ε (ι i) <;> cases ε j <;> simp
  · exact .symm ⟨Equiv.refl _, fun i => ε (ι i),
      (Knot.Link.isotopicB_mapDiffeo_sphere N.toLink Φ hΦ).symm.reorient _, fun _ => rfl⟩

/-- The result of a blow-down may be moved by an isotopy. -/
theorem isBlowDown_of_isotopicB_right {k m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 m}
    {L' : Knot.IntFramedLink (𝓡 3) S3 n} {L'' : Knot.IntFramedLink (𝓡 3) S3 k}
    (h : IsBlowDown L L') (h' : L'.IsotopicB L'') : IsBlowDown L L'' := by
  obtain rfl : k = n := by simpa using Fintype.card_congr h'.choose
  obtain ⟨N, hN, hL'⟩ := h
  exact ⟨N, hN, hL'.trans h'⟩

/-! ### Surgery on an unknot -/

/-- **Surgery on an unknot is a blow-down.**  Surgery on an unknotted component of framing `±1` in
the proofs agrees with the official `Published2.KirbyMoves.IsBlowDown`, for all framed links `F` and
`G`. -/
theorem isUnknotSurgery_iff_isBlowDown {F G : SpatialFramedLink} :
    F.IsUnknotSurgery G ↔ IsBlowDown (sphereLink F) (sphereLink G) := by
  rw [isUnknotSurgery_iff]
  constructor
  · rintro ⟨m, n, L, L', hF, h, hG⟩
    exact isBlowDown_of_isotopicB_left hF (isBlowDown_of_isotopicB_right ⟨L', h, .refl _⟩ hG)
  · rintro ⟨N, h, hG⟩
    exact ⟨_, _, _, N, .refl _, h, hG⟩

/-- **Surgery on the unit circle is a blow-down** of the framed links of the 3-sphere. -/
theorem isBlowDown_of_isUnitCircleSurgery {A B : SpatialFramedLink} (h : A.IsUnitCircleSurgery B) :
    IsBlowDown (sphereLink A) (sphereLink B) :=
  isUnknotSurgery_iff_isBlowDown.1
    ⟨A, B, (SpatialFramedLink.isIsotopic_refl A).isIsotopicUnoriented, h,
      (SpatialFramedLink.isIsotopic_refl B).isIsotopicUnoriented⟩

/-- **The blow-downs are the surgeries on the unit circle.**  A framed link `L'` of the 3-sphere
arises from the framed link `L` by a blow-down exactly when the two are isotopic to framed links of
`ℝ³` of which the second is the surgery on the unit circle of the first: this surgery is the special
case of a blow-down in which the removed component lies on the unit circle. -/
theorem isBlowDown_iff_exists_isUnitCircleSurgery {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 m}
    {L' : Knot.IntFramedLink (𝓡 3) S3 n} :
    IsBlowDown L L' ↔ ∃ A B : SpatialFramedLink, L.IsotopicB (sphereLink A) ∧
      A.IsUnitCircleSurgery B ∧ (sphereLink B).IsotopicB L' := by
  constructor
  · rintro ⟨N, h, hN⟩
    obtain ⟨A, B, a, b, hAB, hA, hB⟩ := h.exists_isUnitCircleSurgery
    exact ⟨A, B, Kirby.isotopicB_numbering hA (Equiv.refl _), hAB,
      (Kirby.isotopicB_numbering hB (Equiv.refl _)).symm.trans hN⟩
  · rintro ⟨A, B, hA, hAB, hB⟩
    exact isBlowDown_of_isotopicB_left hA
      (isBlowDown_of_isotopicB_right (isBlowDown_of_isUnitCircleSurgery hAB) hB)

end Published2.Links.KirbyMoves
