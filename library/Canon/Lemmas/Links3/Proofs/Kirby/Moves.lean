import Canon.Bridge.Proofs.Kirby.HandleSlide

/-!
# Kirby moves of framed links with a vector field and of framed links with integers

Some proofs use Kirby moves between framed links of `ℝ³` that carry a vector field
(`Canon.SpatialFramedLink.IsKirbyMove`, `Canon.SpatialFramedLink.IsHandleSlide`). These moves are
taken up to isotopy. The official moves (`Kirby.IsMove`, `Kirby.IsHandleSlide`) are between framed
links of the sphere that carry integers, and isotopy is a separate step. Two framed links of the
first kind are joined by one move of the first kind exactly when the framed links of the sphere
that they give are joined by an isotopy, one official move and another isotopy.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Real Set

namespace Published3.Links.Kirby

open _root_.Kirby Canon.SpatialFramedLink

/-- The framed links with `n` components in the sphere, with integers as framings. -/
abbrev SphereLink (n : ℕ) : Type :=
  Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n

/-- The framed link of the sphere that a framed link of `ℝ³` with a vector field gives: the
components are numbered by `a` and the framings are the framing numbers. -/
abbrev sphereLink {n : ℕ} (F : Canon.SpatialFramedLink) (a : Fin n ≃ Fin F.numComponents) :
    SphereLink n :=
  (Knot.IntFramedLink.ofPeriodOne F a).toSphere

variable {m n p q : ℕ} {F G : Canon.SpatialFramedLink}

/-- Two framed links of the sphere are related by `R` up to isotopy: the first is isotopic to a
framed link in relation `R` with one that is isotopic to the second. -/
def UpToIsotopy (R : SphereLink m → SphereLink n → Prop) (K : SphereLink m) (K' : SphereLink n) :
    Prop :=
  ∃ L L', K.IsotopicB L ∧ R L L' ∧ L'.IsotopicB K'

/-- Framed links related up to isotopy through framed links whose numbers of components are written
in another way. -/
theorem upToIsotopy_of_isotopicB {R : ∀ {p q : ℕ}, SphereLink p → SphereLink q → Prop}
    {K : SphereLink m} {K' : SphereLink n} {L : SphereLink p} {L' : SphereLink q}
    (h : K.IsotopicB L) (hR : R L L') (h' : L'.IsotopicB K') : UpToIsotopy R K K' := by
  obtain rfl : p = m := Fin.equiv_iff_eq.1 ⟨h.choose⟩
  obtain rfl : n = q := Fin.equiv_iff_eq.1 ⟨h'.choose⟩
  exact ⟨L, L', h, hR, h'⟩

/-- Isotopy of framed links of `ℝ³` is isotopy of the framed links of the sphere. -/
theorem isotopicB_sphereLink_iff (a : Fin m ≃ Fin F.numComponents)
    (b : Fin n ≃ Fin G.numComponents) :
    (sphereLink F a).IsotopicB (sphereLink G b) ↔ F.IsIsotopicUnoriented G :=
  (Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere a b).symm

/-- **Handle slides.** A framed link of `ℝ³` arises from another by a handle slide exactly when, in
the sphere and up to isotopy, it does so by an official handle slide. -/
theorem isHandleSlide_agreement (a : Fin m ≃ Fin F.numComponents)
    (b : Fin n ≃ Fin G.numComponents) :
    F.IsHandleSlide G ↔ UpToIsotopy IsHandleSlide (sphereLink F a) (sphereLink G b) := by
  classical
  constructor
  · rintro ⟨A, B, hFA, ⟨eB, i₀, j₀, ε, φ, hAB⟩, hBG⟩
    obtain ⟨L, eA, D, c, d, M, f, r, r', hc, hd, ha, hva, hb, hvb, hM, hAL, hBM, -, -⟩ :=
      hAB.exists_sumLink_via
    obtain ⟨N, M', g, f', hLN, hMM', hmove⟩ :=
      exists_isHandleSlide_of_isSumLink hM hc hd ha hva hb hvb
    have hAL' : A.IsIsotopicUnoriented L := ⟨r, eA, hAL⟩
    have hBM' : B.IsIsotopicUnoriented M := ⟨r', _, hBM⟩
    exact upToIsotopy_of_isotopicB
      ((isotopicB_sphereLink_iff a g).2 ((hFA.trans hAL').trans hLN)) hmove
      ((isotopicB_sphereLink_iff f' b).2 ((hMM'.symm.trans hBM'.symm).trans hBG))
  · rintro ⟨L, L', hFL, ⟨e, i, j, hs⟩, hLG⟩
    obtain ⟨δ, A, B, a', b', -, hA, hAf, hB, hBf, w, φ, hAB, -⟩ := hs.exists_isOrientedBandSlide
    have hLA : L.IsotopicB (sphereLink A a') :=
      ⟨Equiv.refl _, Function.update (fun _ => false) i δ, hA, fun k => (hAf k).symm⟩
    have hLB : L'.IsotopicB (sphereLink B b') :=
      Knot.IntFramedLink.isotopicB_of_toLink hB fun k => (hBf k).symm
    exact ⟨A, B, (isotopicB_sphereLink_iff a a').1 (hFL.trans hLA), ⟨_, _, _, w, φ, hAB⟩,
      (isotopicB_sphereLink_iff b' b).1 (hLB.symm.trans hLG)⟩

/-- The points of the standard unknot, read in period one, are the horizontal unit circle. -/
theorem range_unknot_toPeriodOne :
    range (Knot.unknot.toPeriodOne.curve (0 : Fin 1)) = Canon.horizontalUnitCircle := by
  have hs : Function.Surjective fun t : ℝ => 2 * π * t := fun y =>
    ⟨y / (2 * π), mul_div_cancel₀ y (by positivity)⟩
  refine (hs.range_comp Knot.unknotCurve).trans ?_
  rw [Knot.unknotCurve_eq_xyCircle, Knot.range_xyCircle]
  simp only [sub_zero]
  rfl

/-- The flat unit disc at the origin keeps lengths. -/
theorem norm_flatDisc_zero (w : ℂ) : ‖flatDisc 0 w‖ = ‖w‖ := by
  rw [flatDisc_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three, Complex.norm_eq_sqrt_sq_add_sq]
  simp

/-- A framed link of `ℝ³` to which the horizontal unit circle is added with framing `±1`, away from
it, gives up to isotopy an official insertion of a split unknot. -/
theorem exists_isBlowUp_of_isUnitCircleAdded {A B : Canon.SpatialFramedLink}
    (h : IsUnitCircleAdded A B) :
    ∃ B' : Canon.SpatialFramedLink, B.IsIsotopicUnoriented B' ∧
      IsBlowUp (sphereLink A (Equiv.refl _)) (sphereLink B' (Equiv.refl _)) := by
  obtain ⟨e, hrange, hf, hkeep⟩ := h
  let U := Knot.unknot.toPeriodOne
  obtain ⟨B', eB, hBB', hcirc, hrest, hnum⟩ := B.exists_isIsotopicUnoriented_curve (e none)
    (γ := U.curve (0 : Fin 1)) (U.smooth _) (U.periodic _) (U.deriv_ne_zero _)
    (fun s t h => (U.eq_imp _ _ s t h).2) (range_unknot_toPeriodOne.trans hrange.symm)
  have hcurve : ∀ i, B'.curve (eB (e (some i))) = A.curve i := fun i =>
    (hrest _ fun h => Option.some_ne_none i (e.injective h)).trans (hkeep i).1
  have hpush : ∀ i, B.pushOff (e (some i)) = A.pushOff i := fun i => funext fun ε => funext fun t =>
    by simp only [Canon.SpatialFramedLink.pushOff, (hkeep i).1, (hkeep i).2.1]
  refine ⟨B', hBB', (isBlowUp_toSphere_iff _ _).2 ⟨eB (e none),
    (Function.Embedding.some.trans e.toEmbedding).trans eB.toEmbedding,
    ?_, Knot.Link.ext fun i t => congrFun (hcurve i) _, fun i => ?_, ?_, flatDisc 0,
    contMDiff_flatDisc 0, (flatDisc_injective 0).injOn, fun w _ => mfderiv_flatDisc_injective 0 w,
    fun t => ?_, fun j hj t => ?_⟩⟩
  · ext x
    obtain ⟨y, rfl⟩ := (e.trans eB).surjective x
    cases y <;> simp
  · refine (hnum (e (some i))).trans (?_ : _ = A.framingNumber i)
    rw [Canon.SpatialFramedLink.framingNumber, (hkeep i).1, hpush i,
      Canon.SpatialFramedLink.framingNumber]
  · have := hnum (e none)
    exact hf.imp this.trans this.trans
  · rw [flatDisc_exp, ← Knot.unknotCurve_eq_xyCircle]
    refine Eq.trans ?_ (congrFun hcirc _).symm
    exact congrArg Knot.unknotCurve (mul_inv_cancel_left₀ (by positivity) t).symm
  · rintro ⟨w, hw, hwt⟩
    obtain ⟨y, rfl⟩ := (e.trans eB).surjective j
    cases y with
    | none => exact hj rfl
    | some i =>
      have h := (hkeep i).2.2 ((2 * π)⁻¹ * t)
      rw [← hcurve i] at h
      have h' := norm_flatDisc_zero w
      rw [hwt] at h'
      have := mem_closedBall_zero_iff.1 hw
      exact absurd (h.trans_eq h') (by linarith)

/-- **Blow-ups.** A framed link of `ℝ³` arises from another by a blow-up exactly when, in the
sphere and up to isotopy, it does so by the official insertion of a split unknot with framing
`±1`. -/
theorem isBlowUp_agreement (a : Fin m ≃ Fin F.numComponents) (b : Fin n ≃ Fin G.numComponents) :
    F.IsBlowUp G ↔ UpToIsotopy IsBlowUp (sphereLink F a) (sphereLink G b) := by
  constructor
  · rintro ⟨A, B, hFA, hAB, hBG⟩
    obtain ⟨B', hBB', h⟩ := exists_isBlowUp_of_isUnitCircleAdded hAB
    exact upToIsotopy_of_isotopicB ((isotopicB_sphereLink_iff a _).2 hFA) h
      ((isotopicB_sphereLink_iff _ b).2 (hBB'.symm.trans hBG))
  · rintro ⟨L, L', hFL, h, hLG⟩
    exact h.isBlowUp_ofPeriodOne hFL.symm hLG

/-- **Kirby moves.** A framed link of `ℝ³` arises from another by a Kirby move exactly when, in the
sphere and up to isotopy, it does so by an official Kirby move. -/
theorem isKirbyMove_agreement (a : Fin m ≃ Fin F.numComponents) (b : Fin n ≃ Fin G.numComponents) :
    F.IsKirbyMove G ↔ UpToIsotopy IsMove (sphereLink F a) (sphereLink G b) := by
  constructor
  · rintro (h | h | h)
    · obtain ⟨L, L', h₁, h₂, h₃⟩ := (isBlowUp_agreement a b).1 h
      exact ⟨L, L', h₁, .inl (.inl h₂), h₃⟩
    · obtain ⟨L, L', h₁, h₂, h₃⟩ := (isBlowUp_agreement b a).1 h
      exact ⟨L', L, h₃.symm, .inl (.inr h₂), h₁.symm⟩
    · obtain ⟨L, L', h₁, h₂, h₃⟩ := (isHandleSlide_agreement a b).1 h
      exact ⟨L, L', h₁, .inr h₂, h₃⟩
  · rintro ⟨L, L', h₁, (h | h) | h, h₃⟩
    · exact .inl ((isBlowUp_agreement a b).2 ⟨L, L', h₁, h, h₃⟩)
    · exact .inr (.inl ((isBlowUp_agreement b a).2 ⟨L', L, h₃.symm, h, h₁.symm⟩))
    · exact .inr (.inr ((isHandleSlide_agreement a b).2 ⟨L, L', h₁, h, h₃⟩))

end Published3.Links.Kirby
