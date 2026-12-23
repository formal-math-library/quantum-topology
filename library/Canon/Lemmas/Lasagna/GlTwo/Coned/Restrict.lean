/-
Frames, twists and setups pulled back along maps of parameters.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.ToReading

/-!
# Setups along maps of parameters

A smooth map of parameters pulls back views, frames, twists and setups, and the map of space-time
of a setup depends on the parameter only through the frame, the twists, the width and the radii
there.

## Main definitions and results

* `BallView.comap`, `BallFrame.comap`, `Twist.comap`, `ConeSetup.comap`: the pullbacks.
* `ConeSetup.coneMap_eq_of_eq`: equal width and radii at a parameter give equal maps there.
* `ConeSetup.coneMap_comap`: the map of a pulled back setup.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {φ : P' → P}

/-- The twist pulled back along a map of parameters. -/
def Twist.comap (T : Twist P) (hφ : ContDiff ℝ ∞ φ) : Twist P' where
  aim p := T.aim (φ p)
  aim_contDiff' := T.aim_contDiff'.comp hφ
  scale p := T.scale (φ p)
  scale_contDiff' := T.scale_contDiff'.comp hφ
  scale_pos' p := T.scale_pos' (φ p)

/-- A pulled back twist fits what the twist fits over the image parameter. -/
theorem Twist.fits_comap {T : Twist P} (hφ : ContDiff ℝ ∞ φ) {p : P'} {C : Set S3}
    (h : T.Fits (φ p) C) : (T.comap hφ).Fits p C :=
  h

/-- The view pulled back along a map of parameters. -/
def BallView.comap (V : BallView P) (hφ : ContDiff ℝ ∞ φ) : BallView P' where
  toFun q := V.toFun (φ q.1, q.2)
  contDiff' := V.contDiff'.comp ((hφ.comp contDiff_fst).prodMk contDiff_snd)
  output p := V.output (φ p)
  output_preserves' p := V.output_preserves' (φ p)
  output_contMDiff' := V.output_contMDiff'.comp
    ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  output_symm_contMDiff' := V.output_symm_contMDiff'.comp
    ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  top' p := V.top' (φ p)
  injective_horizontal' p := V.injective_horizontal' (φ p)
  norm_lt' p := V.norm_lt' (φ p)
  bijective' p := V.bijective' (φ p)
  place x := V.place (φ x.1, x.2)
  place_contDiffOn' := V.place_contDiffOn'.comp
    ((hφ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ hx => ⟨mem_univ _, hx.2⟩
  place_spec' p := V.place_spec' (φ p)
  place_apply' p := V.place_apply' (φ p)
  far' p₀ W hW := by
    obtain ⟨U, hU, R, h⟩ := V.far' (φ p₀) W hW
    exact ⟨φ ⁻¹' U, hφ.continuous.continuousAt hU, R, fun p hp => h (φ p) hp⟩

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T}

theorem BallFrame.symm_mem_source (F : BallFrame P D) (i : ι) {x : P × E4}
    (hx : x ∈ (F.chart i).target) : (x.1, F.coordInv i x) ∈ (F.chart i).source := by
  have e : ((x.1, F.coordInv i x) : P × E4) = (F.chart i).symm x :=
    Prod.ext (F.chart_symm_fst i hx).symm rfl
  exact e ▸ (F.chart i).map_target hx

/-- The coordinates of a ball over a map of parameters. -/
def BallFrame.chartComap (F : BallFrame P D) (hφ : ContDiff ℝ ∞ φ) (i : ι) :
    OpenPartialHomeomorph (P' × E4) (P' × E4) where
  toFun x := (x.1, F.coord i (φ x.1, x.2))
  invFun x := (x.1, F.coordInv i (φ x.1, x.2))
  source := (fun x => (φ x.1, x.2)) ⁻¹' (F.chart i).source
  target := (fun x => (φ x.1, x.2)) ⁻¹' (F.chart i).target
  map_source' _ hx := F.mem_target i hx
  map_target' _ hx := F.symm_mem_source i hx
  left_inv' _ hx := Prod.ext rfl (F.coordInv_coord i hx)
  right_inv' _ hx := Prod.ext rfl (F.coord_coordInv i hx)
  open_source := (F.chart i).open_source.preimage
    ((hφ.continuous.comp continuous_fst).prodMk continuous_snd)
  open_target := (F.chart i).open_target.preimage
    ((hφ.continuous.comp continuous_fst).prodMk continuous_snd)
  continuousOn_toFun _ hx := (continuousAt_fst.prodMk
    ((F.contDiffAt_coord i hx).continuousAt.comp (f := fun x : P' × E4 => (φ x.1, x.2))
      ((hφ.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt)).continuousWithinAt
  continuousOn_invFun _ hx := (continuousAt_fst.prodMk
    ((F.contDiffAt_coordInv i hx).continuousAt.comp (f := fun x : P' × E4 => (φ x.1, x.2))
      ((hφ.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt)).continuousWithinAt

/-- The frame pulled back along a map of parameters. -/
def BallFrame.comap (F : BallFrame P D) (hφ : ContDiff ℝ ∞ φ) : BallFrame P' D where
  view := F.view.comap hφ
  chart := F.chartComap hφ
  chart_contDiffOn' i x hx := (contDiffAt_fst.prodMk ((F.contDiffAt_coord i hx).comp x
    (f := fun x : P' × E4 => (φ x.1, x.2))
      ((hφ.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)).contDiffWithinAt
  chart_symm_contDiffOn' i x hx := (contDiffAt_fst.prodMk ((F.contDiffAt_coordInv i hx).comp x
    (f := fun x : P' × E4 => (φ x.1, x.2))
      ((hφ.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)).contDiffWithinAt
  chart_fst' _ _ _ := rfl
  mem_source' i p := F.mem_source' i (φ p)
  image_ball' i p := F.image_ball' i (φ p)
  sphereCoord i p := F.sphereCoord i (φ p)
  sphereCoord_preserves' i p := F.sphereCoord_preserves' i (φ p)
  sphereCoord_contMDiff' i := (F.sphereCoord_contMDiff' i).comp
    ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  sphereCoord_symm_contMDiff' i := (F.sphereCoord_symm_contMDiff' i).comp
    ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  chart_sphere' i p := F.chart_sphere' i (φ p)
  positive' i p := F.positive' i (φ p)

theorem BallFrame.place_comap (F : BallFrame P D) (hφ : ContDiff ℝ ∞ φ) (i : ι) (p : P') :
    (F.comap hφ).place i p = F.place i (φ p) :=
  rfl

theorem BallFrame.coneDir_comap (F : BallFrame P D) (hφ : ContDiff ℝ ∞ φ) (i : ι) (p : P') :
    (F.comap hφ).coneDir i p = F.coneDir i (φ p) :=
  rfl

theorem BallFrame.chartMap_comap (F : BallFrame P D) (hφ : ContDiff ℝ ∞ φ) (i : ι) (p : P')
    (v : E4) : (F.comap hφ).chartMap i (p, v) = F.chartMap i (φ p, v) :=
  rfl

theorem BallFrame.coneMapLinear_comap (F : BallFrame P D) (hφ : ContDiff ℝ ∞ φ) (i : ι) (p : P') :
    (F.comap hφ).coneMapLinear i p = F.coneMapLinear i (φ p) :=
  rfl

theorem ConeSetup.offset_comap (F : BallFrame P D) (hφ : ContDiff ℝ ∞ φ) (i : ι) (p : P')
    (z : R3 × ℝ) : offset (F.comap hφ) i (p, z) = offset F i (φ p, z) :=
  rfl

omit [Finite ι] in
/-- Radii pull back. -/
theorem IsStraightRadius.comap {G : P × E4 → E4} {O : Set (P × E4)} {ρ : P → ℝ}
    (h : IsStraightRadius G O ρ) (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O)
    (hφ : ContDiff ℝ ∞ φ) :
    IsStraightRadius (fun x => G (φ x.1, x.2)) ((fun x => (φ x.1, x.2)) ⁻¹' O) (ρ ∘ φ) := by
  have hd : ∀ p v, ‖v‖ ≤ ρ (φ p) → ∀ w,
      fderiv ℝ (fun x : P' × E4 => G (φ x.1, x.2)) (p, v) (0, w) =
        fderiv ℝ G (φ p, v) (0, w) := fun p v hv w => by
    have h1 : DifferentiableAt ℝ (fun x : P' × E4 => G (φ x.1, x.2)) (p, v) :=
      ((hG.contDiffAt (hO.mem_nhds (h.mem _ v hv))).comp (p, v)
        (f := fun x : P' × E4 => (φ x.1, x.2))
        ((hφ.comp contDiff_fst).prodMk contDiff_snd).contDiffAt).differentiableAt (by simp)
    have h2 := h1.hasFDerivAt.comp v (hasFDerivAt_prodMk_right (𝕜 := ℝ) p v)
    have h3 : HasFDerivAt (fun x => G (φ p, x))
        ((fderiv ℝ G (φ p, v)).comp (ContinuousLinearMap.inr ℝ P E4)) v :=
      h.hasFDerivAt_slice hO hG hv
    exact congrArg (fun L : E4 →L[ℝ] E4 => L w) (h2.unique h3)
  have hlin : ∀ p w,
      linearPart (fun x : P' × E4 => G (φ x.1, x.2)) p w = linearPart G (φ p) w := fun p w =>
    hd p 0 (by rw [norm_zero]; exact (h.pos _).le) w
  refine ⟨fun p => h.pos _, h.contDiff.comp hφ, fun p v hv => h.mem _ v hv,
    fun p v hv => by rw [hlin]; exact h.small _ v hv, fun p => ?_⟩
  obtain ⟨m, hm, hA, hn⟩ := h.near (φ p)
  exact ⟨m, hm, fun w => by rw [hlin]; exact hA w, fun v hv w => by
    rw [hd p v hv, hlin]; exact hn v hv w⟩

namespace ConeSetup

variable {F : BallFrame P D} {Tw : ι → Twist P} (X : ConeSetup F Tw) (hφ : ContDiff ℝ ∞ φ)

/-- The setup pulled back along a map of parameters. -/
def comap : ConeSetup (F.comap hφ) fun i => (Tw i).comap hφ where
  width := X.width ∘ φ
  isWidth' :=
    ⟨fun _ => X.isWidth'.pos _, X.isWidth'.contDiff.comp hφ,
      fun i p => X.isWidth'.mem i (φ p), fun i j p => X.isWidth'.apart i j (φ p)⟩
  radius i := X.radius i ∘ φ
  isRadius' i := (X.isRadius' i).comap (F.isOpen_chartDom i) (F.contDiffOn_chartMap i) hφ

variable {hφ}

omit X in
theorem collapse_comap {w' : P' → ℝ} {w : P → ℝ} (hw' : IsCollarWidth (F.comap hφ) w')
    (hw : IsCollarWidth F w) {p : P'} (h : w' p = w (φ p)) (y : E4) :
    collapse (F.comap hφ) w' (p, y) = collapse F w (φ p, y) := by
  have hdom : ∀ i, (p, y) ∈ collarDom (F.comap hφ) w' i ↔ (φ p, y) ∈ collarDom F w i := fun i => by
    show _ ∧ _ ↔ _ ∧ _
    rw [h]
    rfl
  have hpush : ∀ v, radialPush w' (p, v) = radialPush w (φ p, v) := fun v => by
    simp only [radialPush, h]
  by_cases hc : ∃ i, (φ p, y) ∈ collarDom F w i
  · obtain ⟨i, hi⟩ := hc
    rw [hw'.collapse_eq ((hdom i).2 hi), hw.collapse_eq hi, hpush]
    rfl
  · rw [collapse, collapse, dif_neg hc, dif_neg (fun ⟨i, hi⟩ => hc ⟨i, (hdom i).1 hi⟩)]

/-- **Equal width and radii at a parameter give equal maps there.** -/
theorem coneMap_eq_of_eq (X' : ConeSetup (F.comap hφ) fun i => (Tw i).comap hφ) {p : P'}
    (hw : X'.width p = X.width (φ p)) (hr : ∀ i, X'.radius i p = X.radius i (φ p)) (z : R3 × ℝ) :
    X'.coneMap (p, z) = X.coneMap (φ p, z) := by
  have hnear : ∀ i, X'.IsNear i (p, z) ↔ X.IsNear i (φ p, z) := fun i => by
    show _ < X'.radius i p ↔ _
    rw [hr]
    rfl
  have hspin : ∀ i v, spin ((Tw i).comap hφ) (X'.radius i) (p, v) =
      spin (Tw i) (X.radius i) (φ p, v) := fun i v => by
    simp only [spin, spinStage, spinTime, sphereWise, hr]
    rfl
  have hs : ∀ i, X'.straightMap i (p, z) = X.straightMap i (φ p, z) := fun i => by
    simp only [straightMap, straight, straightWeight, hr, hspin, offset_comap,
      BallFrame.linearPart_chartMap, BallFrame.chartMap_comap, BallFrame.coneMapLinear_comap]
  have hb : X'.bent (p, z) = X.bent (φ p, z) := by
    by_cases h : ∃ i, X.IsNear i (φ p, z)
    · obtain ⟨i, hi⟩ := h
      rw [X'.bent_of_near ((hnear i).2 hi), X.bent_of_near hi, hs]
      rfl
    · rw [bent, bent, dif_neg h, dif_neg (fun ⟨i, hi⟩ => h ⟨i, (hnear i).1 hi⟩)]
      rfl
  rw [coneMap, coneMap, hb]
  exact collapse_comap X'.isWidth' X.isWidth' hw _

theorem coneMap_comap (p : P') (z : R3 × ℝ) :
    (X.comap hφ).coneMap (p, z) = X.coneMap (φ p, z) :=
  X.coneMap_eq_of_eq _ rfl (fun _ => rfl) z

end ConeSetup

end Lasagna.GlTwo

end
