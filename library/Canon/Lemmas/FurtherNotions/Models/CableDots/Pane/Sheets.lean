/-
The surfaces of the equations of a pane.
-/
import Canon.Lemmas.FurtherNotions.Models.CableDots.Pane.Profiles

/-!
# Sheets in a pane

The zeros between the levels `0` and `2` of a regular equation on the slice of a pane are a surface
of the shell, oriented by the equation and framed by a field nowhere tangent to them.  The field
`(0, I)` may be turned in the plane of itself and the gradient.

## Main definitions and results

* `FoamCat.KirbyColour.paneSheet`, `paneCarrier`, `paneFrames`, `paneNormal`: the sheets.
* `FoamCat.KirbyColour.IsPaneSheet`: the equations.
* `FoamCat.KirbyColour.exists_paneSurface`: the surface.
* `FoamCat.KirbyColour.HasPane`: surfaces made of a shape and a sheet.
* `FoamCat.KirbyColour.turnedField`: the turned field.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace FoamCat.KirbyColour

open Lasagna.LevelSheet (Slice lift proj levelFrames normalVec)

/-- The zeros of `G` between the levels `0` and `2`. -/
def paneSheet (G : Slice → ℝ) : Set Slice := {q | G q = 0 ∧ 0 ≤ paneWindow q}

/-- An equation whose zeros between the levels `0` and `2` are a sheet across the pane. -/
structure IsPaneSheet (G : Slice → ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ G
  /-- Its zeros are regular. -/
  regular : ∀ q, G q = 0 → fderiv ℝ G q ≠ 0
  /-- The zeros in the pane are bounded. -/
  bounded : ∃ C, ∀ q ∈ paneSheet G, |q.2| ≤ C
  /-- The zero set crosses the two edges. -/
  transverse : ∀ q, G q = 0 → paneWindow q = 0 →
    ∃ v, fderiv ℝ G q v = 0 ∧ fderiv ℝ paneWindow q v ≠ 0

/-- The vectors of `N` are nowhere tangent to the sheet of `G`. -/
def IsPaneField (G : Slice → ℝ) (N : Slice → ℂ × ℂ) : Prop :=
  ∀ q ∈ paneSheet G, ∀ v, fderiv ℝ G q v = 0 → N q ≠ lift v

/-- The open box of a pair in the coordinates of a pane: heights below `h` in absolute value,
places up to a third of half the gap beyond the pair. -/
def paneBox (j : ℕ) (h : ℝ) : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ ∈ Ioo (1 : ℝ) (7 / 4) ∧ |paneHeight p.1| < h ∧ |pairPlace j p.2.re| < 8}

/-- The point of the slice at the height `v`, the place `u` and the angle `t`. -/
def panePoint (j : ℕ) (v u t : ℝ) : Slice :=
  (paneBase (1 + v / 6) t, pairMiddle j + pairHalf j * u / 6)

theorem isOpen_paneBox (j : ℕ) (h : ℝ) : IsOpen (paneBox j h) :=
  (isOpen_Ioo.preimage continuous_fst.norm).inter
    ((isOpen_lt (contDiff_paneHeight.continuous.comp continuous_fst).abs continuous_const).inter
      (isOpen_lt ((contDiff_pairPlace j).continuous.comp
        (Complex.continuous_re.comp continuous_snd)).abs continuous_const))

/-- The weight of the turn about the middle of a pane of the pair `j`. -/
def turnWeight (j : ℕ) (q : Slice) : ℝ :=
  heightCutoff (paneHeight q.1) * heightCutoff (pairPlace j q.2)

/-- The field `(0, I)`, turned by `θ` half turns about the middle towards the gradient. -/
def turnedField (j : ℕ) (θ : ℝ) (G : Slice → ℝ) (q : Slice) : ℂ × ℂ :=
  Real.cos (θ * Real.pi * turnWeight j q) • normalVec +
    Real.sin (θ * Real.pi * turnWeight j q) • lift (Lasagna.LevelSheet.gradient G q)

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L) (i : Fin n)

/-- The points of a sheet in the pane. -/
def paneCarrier (G : Slice → ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  paneMap T i '' (lift '' paneSheet G)

/-- The positive bases of a sheet in the pane. -/
def paneFrames (G : Slice → ℝ) :
    Set (TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ×
      TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
  Prod.map (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (paneMap T i))
    (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (paneMap T i)) '' levelFrames G (paneSheet G)

/-- The framing vectors of a sheet with the field `N`. -/
def paneNormal (G : Slice → ℝ) (N : Slice → ℂ × ℂ) :
    Set (TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
  (fun q => tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (paneMap T i) ⟨lift q, N q⟩) '' paneSheet G

/-- The surface `S` consists of the shape `R` and of the sheet of `G` with the field `N`. -/
structure HasPane (S : Lasagna.Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))) (R : Lasagna.Shape n)
    (G : Slice → ℝ) (N : Slice → ℂ × ℂ) : Prop where
  carrier_eq : S.carrier = Lasagna.Shape.carrier T.toSphere R ∪ paneCarrier T i G
  frames_eq : S.frames = Lasagna.Shape.frames T.toSphere R ∪ paneFrames T i G
  normal_eq : S.normal = Lasagna.Shape.normal T.toSphere R ∪ paneNormal T i G N

variable {T i}

/-- The tangent map of a map `f` of `ℂ²` into `ℝ⁴` at a vector, by its value and differential.
Stated for a variable `f`, so that the kernel never unfolds the map. -/
theorem tangentMap_eq_of_fderiv (f : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (x v : ℂ × ℂ)
    {y w : EuclideanSpace ℝ (Fin 4)} (hy : f x = y) (hw : fderiv ℝ f x v = w) :
    tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) f ⟨x, v⟩ =
      (⟨y, w⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) := by
  subst hy hw
  simp only [tangentMap, mfderiv_eq_fderiv]
  rfl

theorem lift_mem_radialDomain {q : Slice} (hq : 0 ≤ paneWindow q) :
    lift q ∈ Lasagna.radialDomain := by
  obtain ⟨h1, h2⟩ := paneWindow_nonneg_iff.1 hq
  exact ⟨fun h => by rw [show q.1 = 0 from h, norm_zero] at h1; norm_num at h1,
    show ‖q.1‖ < 2 by linarith⟩

theorem contDiffAt_paneMap {p : ℂ × ℂ} (hp : p ∈ Lasagna.radialDomain) :
    ContDiffAt ℝ ∞ (paneMap T i) p :=
  Lasagna.TwistModel.contDiffAt_sheetMap (.inr rfl) contDiff_id hp

theorem bijective_fderiv_paneMap {p : ℂ × ℂ} (hp : p ∈ Lasagna.radialDomain) :
    Bijective (fderiv ℝ (paneMap T i) p) :=
  Lasagna.TwistModel.bijective_fderiv_sheetMap (.inr rfl) contDiff_id
    (fun z => by simp [fderiv_id, ContinuousLinearMap.det]) hp

theorem injOn_paneMap : InjOn (paneMap T i) Lasagna.radialDomain :=
  Lasagna.TwistModel.injOn_sheetMap (.inr rfl) injective_id

theorem norm_paneMap {p : ℂ × ℂ} (hp : ‖p.1‖ ≤ 2) : ‖paneMap T i p‖ = 2 - ‖p.1‖ :=
  Lasagna.TwistModel.norm_sheetMap (.inr rfl) hp

/-- A point of a sheet is in the shell. -/
theorem norm_mem_of_mem_paneCarrier {G : Slice → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ paneCarrier T i G) : ‖x‖ ∈ Icc (1 / 4 : ℝ) 1 := by
  obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hx
  obtain ⟨h1, h2⟩ := paneWindow_nonneg_iff.1 hq.2
  rw [norm_paneMap (show ‖(lift q).1‖ ≤ 2 from (lift_mem_radialDomain hq.2).2.le)]
  have e : (lift q).1 = q.1 := rfl
  rw [e]
  constructor <;> linarith

theorem IsPaneSheet.isCompact {G : Slice → ℝ} (hG : IsPaneSheet G) :
    IsCompact (paneSheet G) := by
  obtain ⟨C, hC⟩ := hG.bounded
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_eq hG.contDiff.continuous continuous_const).inter
      (isClosed_le continuous_const contDiff_paneWindow.continuous))
    ((((isCompact_closedBall (0 : ℂ) (7 / 4)).prod
      (isCompact_Icc (a := -C) (b := C))).isBounded).subset fun q hq =>
      ⟨mem_closedBall_zero_iff.2 (paneWindow_nonneg_iff.1 hq.2).2, abs_le.1 (hC q hq)⟩)

/-- **The surface of a sheet**, framed by the images of `N`. -/
theorem exists_paneSurface {G : Slice → ℝ} {N : Slice → ℂ × ℂ} (hG : IsPaneSheet G)
    (hN : ContDiff ℝ ∞ N) (hNt : IsPaneField G N) :
    ∃ S : Lasagna.Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
      S.carrier = paneCarrier T i G ∧
      S.boundary = paneMap T i '' (lift '' {q | G q = 0 ∧ paneWindow q = 0}) ∧
      S.frames = paneFrames T i G ∧ S.normal = paneNormal T i G N := by
  obtain ⟨S₀, hc₀, hb₀, hf₀, -⟩ := Lasagna.LevelSheet.exists_levelSurface hG.contDiff
    contDiff_paneWindow hG.regular hG.isCompact hG.transverse
  obtain ⟨S₁, hc₁, hb₁, hf₁, hn₁⟩ := S₀.exists_field (N := N ∘ proj)
    (hN.comp proj.contDiff) fun p hp hmem => by
      rw [hf₀] at hp
      obtain ⟨q, u, v, hq, -, hu, hv, -, rfl⟩ := hp
      obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 hmem
      refine hNt q hq (x • u + y • v) (by rw [map_add, map_smul, map_smul, hu, hv]; simp) ?_
      rw [map_add, map_smul, map_smul]
      exact (congrArg N (Lasagna.LevelSheet.proj_lift q)).symm.trans hxy.symm
  have hcar : S₁.carrier = lift '' paneSheet G := hc₁.trans hc₀
  have hsub : S₁.carrier ⊆ Lasagna.radialDomain := by
    rw [hcar]
    rintro _ ⟨q, hq, rfl⟩
    exact lift_mem_radialDomain hq.2
  have hopen := Lasagna.isOpen_radialDomain
  obtain ⟨S, hcS, hbS, hfS, hnS⟩ := S₁.exists_image hopen.uniqueMDiffOn hsub
    (fun p hp => ((contDiffAt_paneMap (T := T) (i := i) hp).contMDiffAt).contMDiffWithinAt)
    (injOn_paneMap.mono hsub) fun p hp => by
      rw [mfderivWithin_of_isOpen hopen (hsub hp), mfderiv_eq_fderiv]
      exact (bijective_fderiv_paneMap (hsub hp)).1
  have htm : ∀ v : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ), v.proj ∈ Lasagna.radialDomain →
      tangentMapWithin 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (paneMap T i) Lasagna.radialDomain v =
        tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (paneMap T i) v := fun v hv =>
    tangentMapWithin_eq_tangentMap (hopen.uniqueMDiffWithinAt hv)
      ((contDiffAt_paneMap hv).differentiableAt (by simp)).mdifferentiableAt
  refine ⟨S, by rw [hcS, hcar, paneCarrier], by rw [hbS, hb₁, hb₀], ?_, ?_⟩
  · rw [hfS, hf₁, hf₀, paneFrames]
    refine image_congr fun p hp => ?_
    obtain ⟨q, u, v, hq, -, -, -, -, rfl⟩ := hp
    exact Prod.ext (htm _ (lift_mem_radialDomain hq.2)) (htm _ (lift_mem_radialDomain hq.2))
  · rw [hnS, hn₁, hc₀, image_image, image_image, paneNormal]
    refine image_congr fun q hq => ?_
    rw [htm _ (lift_mem_radialDomain hq.2)]
    simp only [comp_apply, Lasagna.LevelSheet.proj_lift]

/-- Turned fields are nowhere tangent to regular sheets. -/
theorem isPaneField_turnedField (j : ℕ) (θ : ℝ) {G : Slice → ℝ} (hG : IsPaneSheet G) :
    IsPaneField G (turnedField j θ G) := by
  intro q hq v hv e
  have h2 := congrArg Lasagna.LevelSheet.height e
  rw [turnedField] at h2 e
  simp only [map_add, map_smul, Lasagna.LevelSheet.height_lift] at h2
  have hn : Lasagna.LevelSheet.height normalVec = 1 := by
    simp [Lasagna.LevelSheet.height, normalVec]
  rw [hn] at h2
  simp only [smul_eq_mul, mul_zero, mul_one, add_zero] at h2
  have hs : Real.sin (θ * Real.pi * turnWeight j q) ≠ 0 := fun h0 => by
    have h1 := Real.sin_sq_add_cos_sq (θ * Real.pi * turnWeight j q)
    rw [h0, h2] at h1
    norm_num at h1
  have e' := congrArg proj e
  rw [h2, zero_smul, zero_add, map_smul, Lasagna.LevelSheet.proj_lift,
    Lasagna.LevelSheet.proj_lift] at e'
  rw [← e', map_smul, smul_eq_mul, mul_eq_zero] at hv
  exact (Lasagna.LevelSheet.fderiv_gradient_pos (hG.regular q hq.1)).ne'
    (hv.resolve_left hs)

/-- Turned fields are smooth. -/
theorem contDiff_turnedField (j : ℕ) (θ : ℝ) {G : Slice → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (turnedField j θ G) := by
  have hw : ContDiff ℝ ∞ fun q => θ * Real.pi * turnWeight j q :=
    contDiff_const.mul (((contDiff_heightCutoff.comp (contDiff_paneHeight.comp contDiff_fst))).mul
      (contDiff_heightCutoff.comp ((contDiff_pairPlace j).comp contDiff_snd)))
  have hd : ∀ v, ContDiff ℝ ∞ fun q => fderiv ℝ G q v := fun v =>
    (hG.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hg : ContDiff ℝ ∞ (Lasagna.LevelSheet.gradient G) :=
    (Complex.equivRealProdCLM.symm.contDiff.comp ((hd _).prodMk (hd _))).prodMk (hd _)
  exact (hw.cos.smul contDiff_const).add (hw.sin.smul (lift.contDiff.comp hg))

end FoamCat.KirbyColour

end
