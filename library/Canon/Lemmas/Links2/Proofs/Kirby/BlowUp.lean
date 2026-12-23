/-
Blow-ups of framed links.
-/
import Canon.Bridge.Proofs.Kirby.BlowUp
import Canon.Bridge.Proofs.Kirby.SphereDiffeo
import Canon.Lemmas.Links2.Proofs.Knot.SpatialFramedLink
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryExamples
import Canon.Published2.KirbyMoves.BlowUp

/-!
# Blow-ups

The proofs on surgery add an unknotted component of framing `±1` to a framed link of `ℝ³` whose
framings are vector fields.  In the position `Canon.SpatialFramedLink.IsUnitCircleAdded` this
component is the unit circle of the horizontal plane, and the others lie outside the ball of radius
two; `Canon.SpatialFramedLink.IsBlowUp` allows an isotopy before and after.  Officially this is
`Published2.KirbyMoves.IsBlowUp`, for framed links of the 3-sphere whose framings are integers.

## Main results

* `Published2.Links.KirbyMoves.isBlowUp_iff`: the two notions of a blow-up agree.
* `Published2.Links.KirbyMoves.isBlowUp_iff_exists_isUnitCircleAdded`,
  `Published2.Links.KirbyMoves.isUnitCircleAdded_iff`: adding the unit circle is the special case of
  a blow-up in this position, and up to isotopy every blow-up is of this kind.
-/

open scoped Manifold ContDiff
open Canon Function Metric Real Set
open Published2.Links.SpatialFramedLink (sphereLink)

noncomputable section

namespace Published2.Links.KirbyMoves

open Published2.KirbyMoves

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The link on which a blow-up is performed may be moved by an isotopy. -/
theorem isBlowUp_of_isotopicB_left {k m n : ℕ} {L₁ : Knot.IntFramedLink (𝓡 3) S3 k}
    {L : Knot.IntFramedLink (𝓡 3) S3 m} {L' : Knot.IntFramedLink (𝓡 3) S3 n}
    (h₁ : L₁.IsotopicB L) (h : IsBlowUp L L') : IsBlowUp L₁ L' := by
  obtain ⟨e, ε, hiso, hf⟩ := h₁
  obtain ⟨N, ⟨j, ι, hι, hsub, hfr, hj, d, hd, hinj, himm, hb, hmiss⟩, hL'⟩ := h
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := hiso.symm.exists_diffeomorph_family_sphere
  have hφo := Manifold.Orientation.preserves_of_diffeomorph_family (Manifold.sphereOrientation 3) φ
    hφ hφ0 1
  have hjι (i : Fin m) : ι i ≠ j := (hι ▸ mem_range_self i : ι i ∈ ({j}ᶜ : Set _))
  let δ : Fin n → Bool := extend ι ε fun _ => false
  have hδ (i : Fin m) : δ (ι i) = ε i := ι.injective.extend_apply _ _ _
  have hδj : δ j = false := extend_apply' _ _ _ fun ⟨i, hi⟩ => hjι i hi
  refine ⟨⟨(N.toLink.mapDiffeo (φ 1)).reorient δ, N.framing⟩,
    ⟨j, e.symm.toEmbedding.trans ι, ?_, Knot.Link.ext fun a t => ?_, fun a => ?_, hj, φ 1 ∘ d,
      (φ 1).contMDiff.comp hd, (φ 1).injective.comp_injOn hinj, fun w hw => ?_,
      fun t => ?_, ?_⟩, .trans ?_ hL'⟩
  · rw [← hι]
    exact e.symm.surjective.range_comp ι
  · obtain ⟨i, rfl⟩ := e.surjective a
    change φ 1 (N.toLink (ι (e.symm (e i))) (Knot.Link.flip (δ (ι (e.symm (e i)))) t)) = _
    rw [e.symm_apply_apply, hδ]
    refine (congrArg (fun K : Knot.Link (𝓡 3) S3 m => φ 1 (K i (Knot.Link.flip (ε i) t)))
      hsub).trans ((hφ1 _ _).trans ?_)
    exact congrArg (L₁.toLink (e i)) (Knot.Link.flip_flip _ t)
  · exact (hfr _).trans ((hf _).trans (congrArg L₁.framing (e.apply_symm_apply a)))
  · rw [mfderiv_comp w ((φ 1).mdifferentiable (by simp) _) (hd.mdifferentiable (by simp) w)]
    exact ((φ 1).mfderivToContinuousLinearEquiv (by simp) (d w)).injective.comp (himm w hw)
  · change φ 1 (d _) = φ 1 (N.toLink j (Knot.Link.flip (δ j) t))
    rw [hb, hδj]
    rfl
  · rintro i hi t ⟨w, hw, hwt⟩
    exact hmiss i hi _ ⟨w, hw, (φ 1).injective hwt⟩
  · exact .symm ⟨Equiv.refl _, δ,
      (Knot.Link.isotopicB_mapDiffeo_sphere N.toLink (φ 1) hφo).symm.reorient _, fun _ => rfl⟩

/-- The result of a blow-up may be moved by an isotopy. -/
theorem isBlowUp_of_isotopicB_right {k m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 m}
    {L' : Knot.IntFramedLink (𝓡 3) S3 n} {L'' : Knot.IntFramedLink (𝓡 3) S3 k}
    (h : IsBlowUp L L') (h' : L'.IsotopicB L'') : IsBlowUp L L'' := by
  obtain rfl : k = n := by simpa using Fintype.card_congr h'.choose
  obtain ⟨N, hN, hL'⟩ := h
  exact ⟨N, hN, hL'.trans h'⟩

variable {A B F G : SpatialFramedLink}

/-- The framing number of a component depends only on its curve and its field. -/
private theorem framingNumber_eq {i : Fin A.numComponents} {j : Fin B.numComponents}
    (hc : B.curve j = A.curve i) (hf : B.framing j = A.framing i) :
    B.framingNumber j = A.framingNumber i := by
  have h : B.pushOff j = A.pushOff i := by
    funext ε t
    rw [Canon.SpatialFramedLink.pushOff, Canon.SpatialFramedLink.pushOff, hc, hf]
  rw [Canon.SpatialFramedLink.framingNumber, Canon.SpatialFramedLink.framingNumber, hc, h]

/-- **Adding the unit circle is a blow-up** of the framed links of the 3-sphere. -/
theorem isBlowUp_of_isUnitCircleAdded (h : A.IsUnitCircleAdded B) :
    IsBlowUp (sphereLink A) (sphereLink B) := by
  obtain ⟨e, hrange, hf, hkeep⟩ := h
  obtain ⟨B', eB, hBB', hcirc, hrest, hnum⟩ := B.exists_isIsotopicUnoriented_curve (e none)
    Canon.SurgeryExamples.contDiff_horizontalCircle HopfPair.periodic_horizontalCircle
    SurgeryExamples.deriv_horizontalCircle_ne_zero
    (fun _ _ => SurgeryExamples.horizontalCircle_eq_imp)
    (SurgeryExamples.range_horizontalCircle.trans hrange.symm)
  have hcurve (i : Fin A.numComponents) : B'.curve (eB (e (some i))) = A.curve i :=
    (hrest _ fun h => Option.some_ne_none i (e.injective h)).trans (hkeep i).1
  refine ⟨(Knot.IntFramedLink.ofPeriodOne B' eB).toSphere, (Kirby.isBlowUp_toSphere_iff
    (Knot.IntFramedLink.ofPeriodOne A (Equiv.refl _)) (Knot.IntFramedLink.ofPeriodOne B' eB)).2
    ⟨e none, Embedding.some.trans e.toEmbedding, ?_,
      Knot.Link.ext fun i t => congrFun (hcurve i) _, fun i => ?_, ?_, Kirby.flatDisc 0,
      Kirby.contMDiff_flatDisc 0, (Kirby.flatDisc_injective 0).injOn,
      fun w _ => Kirby.mfderiv_flatDisc_injective 0 w, fun t => ?_, ?_⟩,
    (Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere eB (Equiv.refl _)).1 hBB'.symm⟩
  · ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    cases y <;> simp
  · exact (hnum _).trans (framingNumber_eq (hkeep i).1 (hkeep i).2.1)
  · change B'.framingNumber (eB (e none)) = 1 ∨ B'.framingNumber (eB (e none)) = -1
    rwa [hnum]
  · change _ = B'.curve (eB (e none)) _
    rw [hcirc, Kirby.flatDisc_exp, Knot.xyCircle, zero_add, HopfPair.horizontalCircle,
      mul_inv_cancel_left₀ two_pi_pos.ne']
  · rintro j hj t ⟨w, hw, hwt⟩
    obtain ⟨y | i, rfl⟩ := e.surjective j
    · exact hj rfl
    have h2 : Kirby.flatDisc 0 w = A.curve i ((2 * π)⁻¹ * t) := hwt.trans (congrFun (hcurve i) _)
    have h3 := (hkeep i).2.2 ((2 * π)⁻¹ * t)
    have h4 : ‖Kirby.flatDisc 0 w‖ = ‖w‖ := by
      rw [Kirby.flatDisc_apply, zero_add, EuclideanSpace.norm_eq, Fin.sum_univ_three,
        Complex.norm_def, Complex.normSq_apply]
      simp [← sq]
    rw [← h2, h4] at h3
    linarith [mem_closedBall_zero_iff.1 hw]

/-- **Blow-ups agree.**  The blow-ups of the proofs agree with the official
`Published2.KirbyMoves.IsBlowUp`, for all framed links `F` and `G`. -/
theorem isBlowUp_iff : F.IsBlowUp G ↔ IsBlowUp (sphereLink F) (sphereLink G) := by
  constructor
  · rintro ⟨A, B, hA, hAB, hB⟩
    exact isBlowUp_of_isotopicB_left (SpatialFramedLink.isIsotopicUnoriented_iff.1 hA)
      (isBlowUp_of_isotopicB_right (isBlowUp_of_isUnitCircleAdded hAB)
        (SpatialFramedLink.isIsotopicUnoriented_iff.1 hB))
  · rintro ⟨N, h, hG⟩
    exact h.isBlowUp_ofPeriodOne (a := Equiv.refl _) (b := Equiv.refl _) (.refl _) hG

/-- **The blow-ups are the additions of the unit circle.**  A framed link `L'` of the 3-sphere
arises from the framed link `L` by a blow-up exactly when the two are isotopic to framed links of
`ℝ³` of which the second is the first with the unit circle added. -/
theorem isBlowUp_iff_exists_isUnitCircleAdded {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 m}
    {L' : Knot.IntFramedLink (𝓡 3) S3 n} :
    IsBlowUp L L' ↔ ∃ A B : SpatialFramedLink, L.IsotopicB (sphereLink A) ∧
      A.IsUnitCircleAdded B ∧ (sphereLink B).IsotopicB L' := by
  constructor
  · intro h
    obtain ⟨F, hF⟩ := SpatialFramedLink.exists_isotopicB_sphereLink L
    obtain ⟨G, hG⟩ := SpatialFramedLink.exists_isotopicB_sphereLink L'
    obtain ⟨A, B, hA, hAB, hB⟩ :=
      isBlowUp_iff.2 (isBlowUp_of_isotopicB_left hF.symm (isBlowUp_of_isotopicB_right h hG))
    exact ⟨A, B, hF.trans (SpatialFramedLink.isIsotopicUnoriented_iff.1 hA), hAB,
      (SpatialFramedLink.isIsotopicUnoriented_iff.1 hB).trans hG.symm⟩
  · rintro ⟨A, B, hA, hAB, hB⟩
    exact isBlowUp_of_isotopicB_left hA
      (isBlowUp_of_isotopicB_right (isBlowUp_of_isUnitCircleAdded hAB) hB)

/-- **Adding the unit circle is the special case of a blow-up** in which the new component lies on
the unit circle of the horizontal plane, while the others lie outside the ball of radius two and
keep their curves and fields. -/
theorem isUnitCircleAdded_iff : A.IsUnitCircleAdded B ↔
    (∃ e : Option (Fin A.numComponents) ≃ Fin B.numComponents,
      range (B.curve (e none)) = horizontalUnitCircle ∧
        ∀ k, B.curve (e (some k)) = A.curve k ∧ B.framing (e (some k)) = A.framing k ∧
          ∀ t, 2 < ‖A.curve k t‖) ∧
      IsBlowUp (sphereLink A) (sphereLink B) := by
  refine ⟨fun h => ⟨h.imp fun e h => ⟨h.1, h.2.2⟩, isBlowUp_of_isUnitCircleAdded h⟩, ?_⟩
  rintro ⟨⟨e, hrange, hkeep⟩, N, ⟨j, ι, hι, -, hfr, hj, -⟩, f, -, -, hf⟩
  refine ⟨e, hrange, ?_, hkeep⟩
  obtain ⟨e', hn, hs⟩ := Kirby.exists_optionEquiv_of_range_eq hι
  have h : ∑ k, B.framingNumber k = ∑ k, N.framing k :=
    (Fintype.sum_congr _ _ hf).trans (f.sum_comp N.framing)
  rw [← e.sum_comp, ← e'.sum_comp, Fintype.sum_option, Fintype.sum_option,
    Fintype.sum_congr _ _ fun k => framingNumber_eq (hkeep k).1 (hkeep k).2.1,
    Fintype.sum_congr _ _ fun k => (congrArg N.framing (hs k)).trans (hfr k), hn] at h
  rwa [show B.framingNumber (e none) = N.framing j from add_right_cancel h]

end Published2.Links.KirbyMoves
