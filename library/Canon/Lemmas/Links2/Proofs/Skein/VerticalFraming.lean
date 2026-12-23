/-
The vertical version of a framed link of space and the vertical framing.
-/
import Canon.Bridge.Proofs.Skein.SameImage
import Canon.Lemmas.Skein.VerticalBandData
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Framing
import Canon.Skein.VerticalFraming

/-!
# The vertical framing of a link

A link of space whose projection to the plane is an immersion has a vertical framing.  It may be
given by the curves of the link with a vertical vector of constant length along them, or by bands
swept out by short vertical segments centred on the curves.  The curves with their vectors thicken
to the bands.

## Main results

* `Published2.Links.Skein.linkClass_eq_of_isVerticalFramingOf`,
  `Published2.Links.Skein.exists_isVerticalFramingOf`: curves of a thickened surface with a vertical
  vector of constant length along them.
* `Published2.Links.Skein.linkClass_verticalVersion_eq_iff`: the vertical version of a framed link
  of space.
-/

open Function Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Skein

open _root_.Skein _root_.Skein.OtherBridge

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The width of a vertical band is vertical. -/
theorem coreWidth_verticalBand {n : ℕ} {γ : Fin n → ℝ → F} {h : Fin n → ℝ → ℝ} {r : ℝ}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (hh : ∀ i, ContDiff ℝ ∞ (h i)) (i : Fin n) (s : ℝ) :
    coreWidth (I := I.prod 𝓘(ℝ, ℝ)) (fun i => verticalBand (γ i) (h i) r) i s =
      ((0, r) : E × ℝ) := by
  rw [coreWidth, mfderiv_verticalBand r ((hγ i).mdifferentiableAt (by simp))
    ((hh i).differentiable (by simp) _)]
  refine Prod.ext ?_ ?_
  · exact (mfderiv 𝓘(ℝ, ℝ) I (γ i) s).map_zero
  · show deriv (h i) s * 0 + r * 1 = r
    ring

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F]

/-- A framed link of `F × ℝ`, given by curves with a vertical vector of constant length along them,
thickens to its curves with their vertical framing. -/
theorem linkClass_eq_of_isVerticalFramingOf {V : Canon.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hint : IsInterior V) {c : ℝ} (hc : c ≠ 0) (hV : ∀ j t, framingVec V j t = ((0, c) : E × ℝ))
    {U : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hU : U.IsVerticalFramingOf V.image) :
    linkClass V = Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) U := by
  obtain ⟨n, γ, h, r, hr, hb, hset, himg⟩ := hU
  obtain ⟨hγ, hh, -⟩ := IsBandFamily.of_verticalBand (r := fun _ => r) hb
  rw [← germClass_eq_of_isBandFamily hb U hset]
  refine linkClass_eq_germClass_of_image hint hb.isBandGerm ?_ fun i =>
    ⟨SignType.sign c, ?_, fun s j t _ u hu => ?_⟩
  · rw [himg]
    ext x
    simp [verticalBand]
  · rcases hc.lt_or_gt with h | h <;> simp [h]
  · have hli := (injective_mfderiv_iff_linearIndependent (I := I.prod 𝓘(ℝ, ℝ))
      (fun i => verticalBand (γ i) (h i) r) i s).1 (hb.2.2.1 i s 0 (by simp))
    rw [coreWidth_verticalBand hγ hh] at hli ⊢
    rw [hV]
    -- the vectors between the two vertical ones are multiples of the second
    obtain ⟨d, hd, e⟩ : ∃ d : ℝ, d ≠ 0 ∧ (1 - u) • ((0, c) : E × ℝ) +
        u • ((SignType.sign c : ℝ) • ((0, r) : E × ℝ)) = d • ((0, r) : E × ℝ) := by
      refine ⟨((1 - u) * c + u * (SignType.sign c * r)) / r, div_ne_zero ?_ hr.ne', ?_⟩
      · rcases hc.lt_or_gt with h | h
        · have : (1 - u) * c + u * (SignType.sign c * r) < 0 := by
            simp only [h, sign_neg, SignType.coe_neg, SignType.coe_one]
            rcases hu.1.eq_or_lt with rfl | h0
            · simpa using h
            · nlinarith [mul_pos h0 hr, mul_nonneg (sub_nonneg.2 hu.2) (neg_pos.2 h).le]
          exact this.ne
        · have : 0 < (1 - u) * c + u * (SignType.sign c * r) := by
            simp only [h, sign_pos, SignType.coe_one]
            rcases hu.1.eq_or_lt with rfl | h0
            · simpa using h
            · nlinarith [mul_pos h0 hr, mul_nonneg (sub_nonneg.2 hu.2) h.le]
          exact this.ne'
      · refine Prod.ext (by simp) ?_
        show (1 - u) * c + u * (SignType.sign c * r) =
          ((1 - u) * c + u * (SignType.sign c * r)) / r * r
        field_simp
    rw [e]
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    rw [smul_smul] at hxy
    obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 hli x _ hxy
    exact ⟨hx, (mul_eq_zero.1 hy).resolve_right hd⟩

omit [FiniteDimensional ℝ E] in
/-- A framed link of `F × ℝ`, given by curves with a vertical vector of constant length along them,
has a vertical framing. -/
theorem exists_isVerticalFramingOf {V : Canon.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hint : IsInterior V) {c : ℝ} (hc : c ≠ 0)
    (hV : ∀ j t, framingVec V j t = ((0, c) : E × ℝ)) :
    ∃ U : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), U.IsVerticalFramingOf V.image := by
  have hsm := fun i => V.isFramedLinkBand.contMDiff_proj i
  have hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => (V.band i t).proj.1 := fun i => (hsm i).fst
  have hh : ∀ i, ContDiff ℝ ∞ fun t => (V.band i t).proj.2 := fun i =>
    contMDiff_iff_contDiff.1 (hsm i).snd
  have himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (fun t => (V.band i t).proj.1) t ≠ 0 := fun i t h0 => by
    let v : E × ℝ := Canon.curveVelocity (I.prod 𝓘(ℝ, ℝ)) (fun u => (V.band i u).proj) t
    have hli : LinearIndependent ℝ ![v, framingVec V i t] := V.isFramedLinkBand.independent i t
    have hv : v = (0, v.2) := by
      refine Prod.ext ?_ rfl
      have e := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := 𝓘(ℝ, ℝ))
        ((hγ i).mdifferentiableAt (x := t) (by simp))
        ((hh i).contMDiff.mdifferentiableAt (x := t) (by simp))
      have e1 : v.1 = (mfderiv 𝓘(ℝ, ℝ) I (fun t => (V.band i t).proj.1) t (1 : ℝ) : E) :=
        congrArg Prod.fst (DFunLike.congr_fun e (1 : ℝ))
      rw [e1, h0]
      rfl
    rw [hv, hV] at hli
    exact hc (LinearIndependent.pair_iff.1 hli c (-v.2)
      (Prod.ext (by simp) (by simp [mul_comm]))).1
  have hgerm : IsBandGerm (I.prod 𝓘(ℝ, ℝ)) fun i =>
      verticalBand (fun t => (V.band i t).proj.1) (fun t => (V.band i t).proj.2) 1 := by
    refine ⟨fun i => contMDiff_verticalBand (hγ i) (hh i) 1, fun i s t => ?_, fun i s =>
      mfderiv_verticalBand_injective one_ne_zero ((hγ i).mdifferentiableAt (by simp))
        ((hh i).differentiable (by simp) _) (himm i s), fun i j s s' h => ?_, fun i s => ?_⟩
    · simp [verticalBand, V.isFramedLinkBand.periodic i s]
    · exact V.isFramedLinkBand.injective i j s s' (by simpa [verticalBand] using h)
    · simpa [verticalBand] using hint _ (V.proj_band_mem_image i s)
  obtain ⟨r, hr, h⟩ := exists_pos_forall_isBandFamily hgerm
  have e : thinBand r (fun i => verticalBand (fun t => (V.band i t).proj.1)
      (fun t => (V.band i t).proj.2) 1) = fun i => verticalBand (fun t => (V.band i t).proj.1)
        (fun t => (V.band i t).proj.2) r := by
    funext i p
    simp [thinBand, widthAffine, verticalBand]
  have hb := h r hr le_rfl
  rw [e] at hb
  refine ⟨⟨_, _, _, hb, rfl⟩, _, _, _, r, hr, hb, rfl, ?_⟩
  ext x
  simp [Canon.FramedLink.mem_image]

end Surface

/-- The horizontal part of a vector of space. -/
def horizontal : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p 0, p 1]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp }

/-- Space as the product of the plane and the line of heights. -/
def planeHeight (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) × ℝ := (horizontal p, p 2)

/-- The splitting of space is its own differential. -/
theorem hasMFDerivAt_planeHeight (p : EuclideanSpace ℝ (Fin 3)) :
    HasMFDerivAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeHeight p
      (horizontal.prod (EuclideanSpace.proj (2 : Fin 3))) :=
  horizontal.hasMFDerivAt.prodMk (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasMFDerivAt

/-- The splitting of space is smooth. -/
theorem contMDiff_planeHeight : ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ planeHeight :=
  horizontal.contMDiff.prodMk (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contMDiff

/-- The splitting of space is injective. -/
theorem planeHeight_injective : Injective planeHeight := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  ext i
  fin_cases i
  · simpa [planeHeight, horizontal] using congrArg (· 0) h1
  · simpa [planeHeight, horizontal] using congrArg (· 1) h1
  · exact h2

/-- The splitting of space is an immersion. -/
theorem injective_mfderiv_planeHeight (p : EuclideanSpace ℝ (Fin 3)) :
    Injective (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeHeight p) := by
  rw [(hasMFDerivAt_planeHeight p).mfderiv]
  exact planeHeight_injective

variable {L : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
  (h : ∀ i t, deriv ((Canon.Skein.WritheForm.toSpatial L).toLink.shadow i) t ≠ 0) {c : ℝ}
  (hc : c ≠ 0)

/-- The vertical version of a framed link of space, in the product of the plane and the line. -/
def verticalVersionLink :
    Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  (Canon.Skein.SpaceBracket.verticalVersion h hc).map contMDiff_planeHeight planeHeight_injective
    injective_mfderiv_planeHeight

/-- The vertical version has the curves of the link. -/
theorem image_verticalVersionLink :
    (verticalVersionLink h hc).image = planeHeight '' L.image := by
  rw [verticalVersionLink, Canon.FramedLink.image_map,
    Canon.Skein.SpaceBracket.image_verticalVersion]

/-- The vertical version has a vertical vector of constant length along it. -/
theorem framingVec_verticalVersionLink (j t) :
    framingVec (verticalVersionLink h hc) j t = ((0, c) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
  refine (DFunLike.congr_fun (hasMFDerivAt_planeHeight _).mfderiv _).trans (Prod.ext ?_ ?_)
  · show horizontal (c • Canon.Skein.vertical) = 0
    ext i
    fin_cases i <;> simp [horizontal, Canon.Skein.vertical]
  · show (c • Canon.Skein.vertical) 2 = c
    simp [Canon.Skein.vertical]

/-- **The vertical version of a link is the link with its vertical framing.**  Let `L` be a framed
link of space whose projection to the plane is an immersion.  Its vertical version, the curves of
`L` with a vertical vector of constant length along them, thickens to bands which are isotopic to a
framed link `U` of the product of the plane and the line if and only if `U` is isotopic to the link
underlying `L` with its vertical framing. -/
theorem linkClass_verticalVersion_eq_iff
    (U : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    linkClass (verticalVersionLink h hc) = Quotient.mk (FramedLink.isotopySetoid _ _) U ↔
      ∃ U' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ),
        U'.IsVerticalFramingOf (planeHeight '' L.image) ∧ U'.IsotopicB U := by
  have hint : IsInterior (verticalVersionLink h hc) := fun _ _ =>
    BoundarylessManifold.isInteriorPoint
  have hV := framingVec_verticalVersionLink h hc
  have key := fun U' => linkClass_eq_of_isVerticalFramingOf (U := U') hint hc hV
  obtain ⟨U₀, hU₀⟩ := exists_isVerticalFramingOf hint hc hV
  rw [image_verticalVersionLink] at hU₀ key
  refine ⟨fun e => ⟨U₀, hU₀, Quotient.exact ((key U₀ hU₀).symm.trans e)⟩, ?_⟩
  rintro ⟨U', hU', hiso⟩
  exact (key U' hU').trans (Quotient.sound hiso)

end Published2.Links.Skein
