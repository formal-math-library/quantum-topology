/-
Level sheets drawn in the radial coordinates of a tube.
-/
import Canon.Lemmas.Lasagna.SurfaceField
import Canon.Lemmas.Lasagna.TwoHandle.ChartExists.RadialTube
import Canon.Lemmas.Lasagna.TwoHandle.Twist.LevelFamily
import Canon.Lemmas.Lasagna.UnitBall.Image

/-!
# Sheets in the radial coordinates of a tube

Coordinates `Φ` of the disc and a direction `d` give coordinates `(w, z)` of the cone over a
solid torus: the radius is `2 - ‖w‖`, and the angle of `w` runs against `d`.  Zero sets in the
slice `Im z = 0` between `‖w‖ = 1` and `‖w‖ = 3/2` are surfaces of the shell of the unit ball
outside the half ball; any transverse vectors may serve as their framing.

## Main definitions and results

* `Lasagna.TwistModel.sheetMap T i d Φ`: the coordinates.
* `Lasagna.TwistModel.window G`: the piece of the zero set in the shell.
* `Lasagna.TwistModel.IsSheet G`, `Lasagna.TwistModel.IsTransverse G N`: the data.
* `Lasagna.TwistModel.exists_sheetSurface`: the surface.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

/-- The plane with the angle running against `d`. -/
def spin (d : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (1 : ℂ) + ((-d) • Complex.imCLM).smulRight Complex.I

theorem spin_apply (d : ℝ) (w : ℂ) : spin d w = ⟨w.re, -d * w.im⟩ := by
  apply Complex.ext <;> simp [spin]

variable {d : ℝ}

theorem norm_spin (hd : d = 1 ∨ d = -1) (w : ℂ) : ‖spin d w‖ = ‖w‖ := by
  rw [spin_apply, Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
  rcases hd with rfl | rfl <;> simp

theorem spin_spin (hd : d = 1 ∨ d = -1) (w : ℂ) : spin d (spin d w) = w := by
  rw [spin_apply, spin_apply]
  rcases hd with rfl | rfl <;> apply Complex.ext <;> simp

theorem spin_bijective (hd : d = 1 ∨ d = -1) : Bijective (spin d) :=
  Involutive.bijective fun w => spin_spin hd w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The coordinates of the cone over the `i`-th solid torus given by `d` and `Φ`. -/
def sheetMap (T : Knot.Tube L) (i : Fin m) (d : ℝ) (Φ : ℂ → ℂ) (p : ℂ × ℂ) :
    EuclideanSpace ℝ (Fin 4) :=
  radialTube T i (spin d p.1, Φ p.2)

variable {T : Knot.Tube L} {i : Fin m} {Φ : ℂ → ℂ}

theorem spin_mem_radialDomain (hd : d = 1 ∨ d = -1) {p : ℂ × ℂ} (hp : p ∈ radialDomain) (z : ℂ) :
    (spin d p.1, z) ∈ radialDomain :=
  ⟨fun h => hp.1 ((spin_bijective hd).1 (h.trans (map_zero _).symm)),
    show ‖spin d p.1‖ < 2 from (norm_spin hd _).trans_lt hp.2⟩

theorem contDiffAt_sheetMap (hd : d = 1 ∨ d = -1) (hΦ : ContDiff ℝ ∞ Φ) {p : ℂ × ℂ}
    (hp : p ∈ radialDomain) : ContDiffAt ℝ ∞ (sheetMap T i d Φ) p :=
  (contDiffAt_radialTube (spin_mem_radialDomain hd hp (Φ p.2))).comp
    (f := fun p : ℂ × ℂ => (spin d p.1, Φ p.2)) p
    (((spin d).contDiff.comp contDiff_fst).prodMk (hΦ.comp contDiff_snd)).contDiffAt

/-- The differential of the coordinates. -/
theorem fderiv_sheetMap (hd : d = 1 ∨ d = -1) (hΦ : ContDiff ℝ ∞ Φ) {p : ℂ × ℂ}
    (hp : p ∈ radialDomain) (v : ℂ × ℂ) :
    fderiv ℝ (sheetMap T i d Φ) p v =
      fderiv ℝ (radialTube T i) (spin d p.1, Φ p.2) (spin d v.1, fderiv ℝ Φ p.2 v.2) := by
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => (spin d p.1, Φ p.2))
      (((spin d).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
        ((fderiv ℝ Φ p.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) p :=
    ((spin d).hasFDerivAt.comp p hasFDerivAt_fst).prodMk
      ((hΦ.differentiable (by simp) _).hasFDerivAt.comp p hasFDerivAt_snd)
  have h2 : HasFDerivAt (sheetMap T i d Φ) _ p :=
    ((contDiffAt_radialTube (T := T) (i := i)
      (spin_mem_radialDomain hd hp (Φ p.2))).differentiableAt (by simp)).hasFDerivAt.comp p h1
  rw [h2.fderiv]
  rfl

theorem bijective_fderiv_sheetMap (hd : d = 1 ∨ d = -1) (hΦ : ContDiff ℝ ∞ Φ)
    (hΦd : ∀ z, (fderiv ℝ Φ z).det ≠ 0) {p : ℂ × ℂ} (hp : p ∈ radialDomain) :
    Bijective (fderiv ℝ (sheetMap T i d Φ) p) := by
  have h := bijective_fderiv_radialTube (T := T) (i := i) (spin_mem_radialDomain hd hp (Φ p.2))
  have hb : Bijective (fderiv ℝ Φ p.2) :=
    ((fderiv ℝ Φ p.2).toContinuousLinearEquivOfDetNeZero (hΦd _)).bijective
  rw [show (fderiv ℝ (sheetMap T i d Φ) p : ℂ × ℂ → _) =
    fderiv ℝ (radialTube T i) (spin d p.1, Φ p.2) ∘ Prod.map (spin d) (fderiv ℝ Φ p.2) from
      funext (fderiv_sheetMap hd hΦ hp)]
  exact h.comp ((spin_bijective hd).prodMap hb)

theorem injOn_sheetMap (hd : d = 1 ∨ d = -1) (hΦi : Injective Φ) :
    InjOn (sheetMap T i d Φ) radialDomain := fun p hp q hq h => by
  obtain ⟨-, h'⟩ := (radialTube_eq_iff T i (spin_mem_radialDomain hd hp (Φ p.2))
    (spin_mem_radialDomain hd hq (Φ q.2))).1 h
  exact Prod.ext ((spin_bijective hd).1 (congrArg Prod.fst h')) (hΦi (congrArg Prod.snd h'))

theorem norm_sheetMap (hd : d = 1 ∨ d = -1) {p : ℂ × ℂ} (hp : ‖p.1‖ ≤ 2) :
    ‖sheetMap T i d Φ p‖ = 2 - ‖p.1‖ := by
  have h : ‖(spin d p.1, Φ p.2).1‖ ≤ 2 := (norm_spin hd p.1).trans_le hp
  rw [sheetMap, norm_radialTube T i h, norm_spin hd]

/-- The function whose sign tells the points between `‖w‖ = 1` and `‖w‖ = 3/2`. -/
def windowFun (q : Slice) : ℝ := (‖q.1‖ ^ 2 - 1) * (9 / 4 - ‖q.1‖ ^ 2)

theorem contDiff_windowFun : ContDiff ℝ ∞ windowFun :=
  (((contDiff_norm_sq ℝ).comp contDiff_fst).sub contDiff_const).mul
    (contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst))

theorem windowFun_nonneg_iff {q : Slice} :
    0 ≤ windowFun q ↔ ‖q.1‖ ∈ Icc (1 : ℝ) (3 / 2) := by
  have h := norm_nonneg q.1
  refine ⟨fun h0 => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => mul_nonneg (by nlinarith) (by nlinarith)⟩
  · by_contra hc
    have h1 : ‖q.1‖ ^ 2 < 1 := by nlinarith [not_le.1 hc]
    exact absurd h0 (not_le.2 (mul_neg_of_neg_of_pos (by linarith) (by linarith)))
  · by_contra hc
    have h1 : 9 / 4 < ‖q.1‖ ^ 2 := by nlinarith [not_le.1 hc]
    exact absurd h0 (not_le.2 (mul_neg_of_pos_of_neg (by linarith) (by linarith)))

/-- The part of the zero set in the shell. -/
def window (G : Slice → ℝ) : Set Slice := {q | G q = 0 ∧ 0 ≤ windowFun q}

theorem lift_mem_radialDomain {G : Slice → ℝ} {q : Slice} (hq : q ∈ window G) :
    lift q ∈ radialDomain := by
  obtain ⟨h1, h2⟩ := windowFun_nonneg_iff.1 hq.2
  exact ⟨fun h => by rw [show q.1 = 0 from h, norm_zero] at h1; norm_num at h1,
    show ‖q.1‖ < 2 by linarith⟩

/-- A function on the slice whose zero set is a sheet of the shell. -/
structure IsSheet (G : Slice → ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ G
  /-- Its zeros are regular. -/
  regular : ∀ q, G q = 0 → fderiv ℝ G q ≠ 0
  /-- The zeros in the shell are bounded. -/
  bounded : ∃ C, ∀ q ∈ window G, |q.2| ≤ C
  /-- The zero set crosses the two spheres. -/
  transverse : ∀ q, G q = 0 → windowFun q = 0 →
    ∃ v, fderiv ℝ G q v = 0 ∧ fderiv ℝ windowFun q v ≠ 0

/-- The vectors of `N` are nowhere tangent to the sheet. -/
def IsTransverse (G : Slice → ℝ) (N : Slice → ℂ × ℂ) : Prop :=
  ∀ q ∈ window G, ∀ v, fderiv ℝ G q v = 0 → N q ≠ lift v

theorem IsSheet.isCompact_window {G : Slice → ℝ} (hG : IsSheet G) : IsCompact (window G) := by
  obtain ⟨C, hC⟩ := hG.bounded
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_eq hG.contDiff.continuous continuous_const).inter
      (isClosed_le continuous_const contDiff_windowFun.continuous))
    ((((isCompact_closedBall (0 : ℂ) (3 / 2)).prod
      (isCompact_Icc (a := -C) (b := C))).isBounded).subset fun q hq =>
      ⟨mem_closedBall_zero_iff.2 (windowFun_nonneg_iff.1 hq.2).2, abs_le.1 (hC q hq)⟩)

/-- **The surface of a sheet**, framed by the images of `N`. -/
theorem exists_sheetSurface {G : Slice → ℝ} {N : Slice → ℂ × ℂ} (hd : d = 1 ∨ d = -1)
    (hΦ : ContDiff ℝ ∞ Φ) (hΦi : Injective Φ) (hΦd : ∀ z, (fderiv ℝ Φ z).det ≠ 0)
    (hG : IsSheet G) (hN : ContDiff ℝ ∞ N) (hNt : IsTransverse G N) :
    ∃ S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
      S.carrier = sheetMap T i d Φ '' (lift '' window G) ∧
      S.boundary = sheetMap T i d Φ '' (lift '' {q | G q = 0 ∧ windowFun q = 0}) ∧
      S.frames = Prod.map (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T i d Φ))
        (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T i d Φ)) '' levelFrames G (window G) ∧
      S.normal = (fun q => tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T i d Φ)
        ⟨lift q, N q⟩) '' window G := by
  obtain ⟨S₀, hc₀, hb₀, hf₀, -⟩ :=
    exists_levelSurface hG.contDiff contDiff_windowFun hG.regular hG.isCompact_window hG.transverse
  obtain ⟨S₁, hc₁, hb₁, hf₁, hn₁⟩ := S₀.exists_field (N := N ∘ proj)
    (hN.comp proj.contDiff) fun p hp hmem => by
      rw [hf₀] at hp
      obtain ⟨q, u, v, hq, -, hu, hv, -, rfl⟩ := hp
      obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 hmem
      refine hNt q hq (x • u + y • v) (by rw [map_add, map_smul, map_smul, hu, hv]; simp) ?_
      rw [map_add, map_smul, map_smul]
      exact (congrArg N (proj_lift q)).symm.trans hxy.symm
  have hcar : S₁.carrier = lift '' window G := hc₁.trans hc₀
  have hsub : S₁.carrier ⊆ radialDomain := by
    rw [hcar]
    rintro _ ⟨q, hq, rfl⟩
    exact lift_mem_radialDomain hq
  have hs : UniqueMDiffOn 𝓘(ℝ, ℂ × ℂ) radialDomain :=
    isOpen_radialDomain.uniqueMDiffOn
  have hmd : ∀ p ∈ radialDomain, MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T i d Φ) p :=
    fun p hp => ((contDiffAt_sheetMap hd hΦ hp).differentiableAt (by simp)).mdifferentiableAt
  obtain ⟨S, hcS, hbS, hfS, hnS⟩ := S₁.exists_image hs hsub
    (fun p hp => ((contDiffAt_sheetMap (T := T) (i := i) hd hΦ hp).contMDiffAt).contMDiffWithinAt)
    ((injOn_sheetMap hd hΦi).mono hsub) fun p hp => by
      rw [mfderivWithin_of_isOpen isOpen_radialDomain (hsub hp), mfderiv_eq_fderiv]
      exact (bijective_fderiv_sheetMap hd hΦ hΦd (hsub hp)).1
  have htm : ∀ v : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ), v.proj ∈ radialDomain →
      tangentMapWithin 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T i d Φ) radialDomain v =
        tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T i d Φ) v := fun v hv =>
    tangentMapWithin_eq_tangentMap (isOpen_radialDomain.uniqueMDiffWithinAt hv) (hmd _ hv)
  refine ⟨S, by rw [hcS, hcar], by rw [hbS, hb₁, hb₀], ?_, ?_⟩
  · rw [hfS, hf₁, hf₀]
    refine image_congr fun p hp => ?_
    obtain ⟨q, u, v, hq, -, -, -, -, rfl⟩ := hp
    exact Prod.ext (htm _ (lift_mem_radialDomain hq)) (htm _ (lift_mem_radialDomain hq))
  · rw [hnS, hn₁, hc₀, image_image, image_image]
    refine image_congr fun q hq => ?_
    rw [htm _ (lift_mem_radialDomain hq)]
    simp only [comp_apply, proj_lift]

end Lasagna.TwistModel

end
