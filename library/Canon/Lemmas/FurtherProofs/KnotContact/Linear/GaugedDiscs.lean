/-
Linearised equations of discs are gauged by invariant complex frames.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.PlaneDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FrameAlgebra
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugeLimit
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Gauged
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Velocities

/-!
# Gauged discs

In an invariant complex frame that is real along its boundary condition the linearised equation of a
disc tends at the ends to those of the cylinders there.  The global frame of the cone over a link is
such a frame.

## Main results

* `KnotContact.IsDisc.exists_isGaugedBy`: the linearised equation of a disc is gauged.
* `KnotContact.IsDisc.exists_isGaugedBy_linkField`: it is gauged by the global frame.
* `KnotContact.LinkField.range_linkFrame`: the tangent spaces of the cone over the link.
* `KnotContact.IsCylindrical.inverse_complexFrame_radial`: the direction of the symplectisation.
-/

open Set
open scoped ContDiff
open FloerAnalysis (CR.realSubspace)

noncomputable section

namespace KnotContact

variable {k : ℕ} {x : Fin k → ℝ} {T : FramedTarget} {L : Set Phase} {u : ℂ → Phase}

/-- Whether the frames are complex does not depend on the boundary condition. -/
theorem FramedTarget.IsComplex.congr {T₁ : FramedTarget} (h : T.IsComplex) (ha : T₁.acs = T.acs)
    (hf : T₁.frame = T.frame) : T₁.IsComplex := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨ha ▸ h1, ha ▸ h2, hf ▸ h3, hf ▸ h4, ha ▸ hf ▸ h5⟩

theorem FramedTarget.IsInvariant.congr {T₁ : FramedTarget} (h : T.IsInvariant)
    (ha : T₁.acs = T.acs) (hf : T₁.frame = T.frame) : T₁.IsInvariant :=
  fun a y hy hy' => ⟨ha ▸ (h a y hy hy').1, hf ▸ (h a y hy hy').2⟩

/-- Near an end a disc is smooth in the coordinate of the strip. -/
theorem IsDisc.exists_contDiffOn_exp {J : Phase → Phase →L[ℝ] Phase} {top : ℂ → Phase}
    {ends : Fin k → ℂ → Phase} (hu : IsDisc L J x u top ends) (a : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ R, (∀ w ∈ endStrip, R ≤ σ * w.re → (a + Complex.exp w : ℂ) ∈ puncturedHalf x) ∧
      ContDiffOn ℝ ∞ (fun w => u (a + Complex.exp w)) {w ∈ endStrip | R ≤ σ * w.re} := by
  obtain ⟨R, hR⟩ := exists_mem_puncturedHalf x a hσ
  exact ⟨R, hR, hu.contDiffOn.comp (contDiff_const.add Complex.contDiff_exp).contDiffOn
    fun w hw => hR w hw.1 hw.2⟩

section Gauge

variable {T₁ : FramedTarget} {U : Option (Fin k) → ℂ → Phase} {κ : Option (Fin k) → ℝ} {r : Vec}

/-- **The gauge of a disc.**  An invariant complex frame that is real along the boundary condition
gauges the linearised equation of a disc. -/
theorem IsDisc.exists_isGaugedBy (hu : IsDisc L T.acs x u (U none) fun i => U (some i))
    (hT : T.IsComplex) (hT₁ : T₁.IsComplex) (h : T.acs = T₁.acs) (hi : T.IsInvariant)
    (hi₁ : T₁.IsInvariant) (hU : ∀ e, IsCylinderMap (U e) (κ e))
    (hUT : ∀ e w, fderiv ℝ (U e) w 1 + T₁.acs (U e w) (fderiv ℝ (U e) w Complex.I) = 0)
    (hb : ∀ s : ℝ, (∀ i, s ≠ x i) →
      range (T.boundary (u s)) = T₁.frame (u s) '' CR.realSubspace 3) :
    ∃ Φ, (T.problem x u r).IsGaugedBy Φ (fun e => T₁.endTerm (U e)) ∧
      ∀ z ∈ puncturedHalf x, gaugePotential Φ (T.potential u) z = T₁.potential u z := by
  obtain ⟨Φ, hΦs, hΦ⟩ := FramedTarget.exists_gauge hT hT₁ h hu.contDiffOn hu.fibre_ne_zero
  have hlim (a σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : Option (Fin k))
      (ha : IsAsymptoticToCylinder u a σ (U e)) :
      (∃ G : ℝ → Vec →L[ℂ] Vec, ContDiffOn ℝ ∞ G (Icc 0 Real.pi) ∧
        (∀ θ ∈ Icc 0 Real.pi, Function.Bijective (G θ)) ∧
          IsExpDecaying σ fun w => Φ (a + Complex.exp w) - G w.im) ∧
      IsExpDecaying σ fun w => (starRingEnd ℂ) (Complex.exp w) •
        gaugePotential Φ (T.potential u) (a + Complex.exp w) - T₁.endTerm (U e) w.im := by
    obtain ⟨R, hR, hus⟩ := hu.exists_contDiffOn_exp a (σ := σ)
      (by rcases hσ with rfl | rfl <;> simp)
    refine ⟨FramedTarget.exists_gauge_limit hT hT₁ h hi hi₁ (hU e) hσ hus ha (N := R)
      fun w hw hw' => ⟨hu.fibre_ne_zero _ (hR w hw hw'.le), (hΦ _ (hR w hw hw'.le)).2.1⟩, ?_⟩
    exact (FramedTarget.isExpDecaying_potential hT₁ hi₁ (hU e) (hUT e) hσ hus ha).congr (R := R)
      fun w hw hw' => by rw [(hΦ _ (hR w hw hw'.le)).2.2]
  have htop := hlim 0 1 (.inl rfl) none hu.asymptotic_top
  simp only [Complex.ofReal_zero, zero_add] at htop
  refine ⟨Φ, ⟨hu.strictMono.injective, hT.contDiffOn_potential hu.contDiffOn hu.fibre_ne_zero, hΦs,
    fun z hz => (hΦ z hz).1, fun s hs => ?_, fun e => FramedTarget.contDiffOn_endTerm hT₁ (hU e),
    fun i => (hlim _ _ (.inr rfl) _ (hu.asymptotic i)).1, htop.1,
    fun i => (hlim _ _ (.inr rfl) _ (hu.asymptotic i)).2, htop.2⟩, fun z hz => (hΦ z hz).2.2.symm⟩
  have hs' : (s : ℂ) ∈ puncturedHalf x := ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩
  have h1 := hT.isInvertible (hu.fibre_ne_zero _ hs')
  change range ((T.frame (u s)).inverse ∘ T.boundary (u s)) = _
  rw [range_comp, hb s hs, image_image]
  refine image_congr fun ζ _ => ?_
  rw [(hΦ _ hs').2.1, h1.inverse_apply_self]

end Gauge

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- The real vectors of the complex frame that a real frame gives. -/
theorem image_complexify {N : Phase → (Fin 3 → ℝ) →L[ℝ] Phase} {y : Phase} :
    complexify J N y '' CR.realSubspace 3 = range (N y) := by
  ext v
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨fun i => (ζ i).re, ?_⟩
    rw [← complexify_ofReal (J := J)]
    exact congrArg _ (funext fun i => Complex.ext rfl (hζ i).symm)
  · rintro ⟨e, rfl⟩
    exact ⟨fun i => (e i : ℂ), fun i => Complex.ofReal_im _, complexify_ofReal e⟩

/-- The real vectors of the global frame. -/
theorem LinkField.image_realSubspace (V : LinkField K p) (y : Phase) :
    (V.target J).frame y '' CR.realSubspace 3 = range (V.frame y) :=
  image_complexify

/-- The tangent spaces of the cone over the link are spanned by the global frame. -/
theorem LinkField.range_linkFrame (V : LinkField K p) {y : Phase}
    (hy : y ∈ conormalCone K ∪ fibreCone p) : range (linkFrame K p y) = range (V.frame y) := by
  obtain ⟨A, hA, h⟩ := V.exists_linkFrame_eq hy
  have hs : Function.Surjective A := (LinearMap.equivOfDetNeZero A.toLinearMap hA.ne).surjective
  rw [h, ContinuousLinearMap.coe_comp, hs.range_comp]

/-- **The gauge by the global frame** of the cone over a link. -/
theorem IsDisc.exists_isGaugedBy_linkField {top : LinkChord K p} {c : Fin k → LinkChord K p}
    {b : Fin k → Bool} {r : Vec} (hT : T.frame = complexFrame T.acs) (hJ : IsCylindrical T.acs)
    (hL : L ⊆ conormalCone K ∪ fibreCone p) (hb : ∀ y ∈ L, T.boundary y = linkFrame K p y)
    (hu : IsDisc L T.acs x u (top.cylinder false) fun i => (c i).cylinder (b i))
    (V : LinkField K p) :
    ∃ Φ, (T.problem x u r).IsGaugedBy Φ (fun e => (V.target T.acs).endTerm
        (e.elim (top.cylinder false) fun i => (c i).cylinder (b i))) ∧
      ∀ z ∈ puncturedHalf x,
        gaugePotential Φ (T.potential u) z = (V.target T.acs).potential u z := by
  let U (e : Option (Fin k)) : ℂ → Phase :=
    e.elim (top.cylinder false) fun i => (c i).cylinder (b i)
  have hU : ∀ e, ∃ κ, IsCylinderMap (U e) κ := fun e => by
    cases e
    exacts [⟨_, top.isCylinderMap false⟩, ⟨_, (c _).isCylinderMap (b _)⟩]
  choose κ hU using hU
  refine hu.exists_isGaugedBy (T₁ := V.target T.acs) (U := U)
    ((isComplex_linkTarget (K := K) (p := p) hJ).congr rfl hT)
    (V.isComplex_target hJ.contDiffOn fun _ => hJ.isTamed) rfl
    ((isInvariant_linkTarget (K := K) (p := p) hJ).congr rfl hT) (V.isInvariant_target hJ) hU
    (fun e w => ?_) fun s hs => ?_
  · cases e
    exacts [top.fderiv_cylinder hJ false w, (c _).fderiv_cylinder hJ (b _) w]
  · rw [hb _ (hu.boundary s hs), V.range_linkFrame (hL (hu.boundary s hs)), V.image_realSubspace]

/-- The direction of the symplectisation in the complex frame. -/
theorem IsCylindrical.inverse_complexFrame_radial (hJ : IsCylindrical J) {y : Phase} (hy : y.2 ≠ 0)
    (hi : (complexFrame J y).IsInvertible) :
    (complexFrame J y).inverse (0, y.2) = fun i => -((‖y.2‖⁻¹ * y.2 i : ℝ) * Complex.I) := by
  have h1 : horizontalFrame (fun i => -(‖y.2‖⁻¹ * y.2 i)) = -J y (0, y.2) := by
    rw [hJ.apply_radial y hy, horizontalFrame_apply]
    refine Prod.ext ?_ (by simp)
    ext i
    simp [toSpace_apply]
  rw [hi.inverse_apply_eq, complexFrame_eq, complexify_apply]
  simp only [Complex.neg_re, Complex.neg_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, neg_zero]
  rw [h1, map_neg, hJ.apply_apply y hy, neg_neg]
  exact (add_eq_right.2 (map_zero _)).symm

end KnotContact

end
