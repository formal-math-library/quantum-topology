/-
The sections of readings of rectangles and the framed strips of gauges along them.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Space
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Strip
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Gauged
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.MovedDecay
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.MovedGauge
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.MovedSlice
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Ends
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSectionDecay

/-!
# Gauged readings

The section of a reading of a smooth rectangle is smooth, bounded below the radius and decays, at
the height of the chart family and moved to that of the rectangle.  So a gauge along it is the
gauge of a gauged reading, and along any gauged reading the linearisation at the moved section in
the frame is the operator at the parameter one of a framed strip with the ends of the framed
quadruple, and the linearisation at the reading is that one moved.

## Main definitions

* `FloerTheory.RectangleSigns.IsDecayingSection`: smooth bounded sections that decay.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleSpace.isDecayingSection`: the sections of readings.
* `FloerTheory.RectangleSigns.IsRectangleGauge.isGaugedReading`: gauged readings.
* `FloerTheory.RectangleSigns.IsGaugedReading.framed`: the framed strip of a gauged reading.
* `FloerTheory.RectangleSigns.IsGaugedReading.eq_one_or`,
  `FloerTheory.RectangleSigns.IsGaugedReading.mul_relSign`: the laws of its value.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h H ρ : ℝ} {g : ℝ → ℝ}

/-- A section that is smooth off the punctures, bounded below `ρ` and decays in the ends. -/
structure IsDecayingSection (hh : 1 / 5 ≤ h) (ρ : ℝ) (ξ : RectangleW d hh) : Prop where
  smooth : ContDiffOn ℝ ∞ (Punctured.rep ξ) (rectangleStrip h)
  norm_le : ∃ r < ρ, ∀ p, ‖Punctured.rep ξ p‖ ≤ r
  decay : ∃ K κ, 0 < κ ∧ Punctured.HasPuncturedDecay ({0, h} : Finset ℝ) K κ (Punctured.rep ξ)

/-- Such sections are of class `C¹` on the open strip. -/
theorem IsDecayingSection.contDiffOn_open {hh : 1 / 5 ≤ h} {ξ : RectangleW d hh}
    (hξ : IsDecayingSection hh ρ ξ) : ContDiffOn ℝ 1 (Punctured.rep ξ) openStrip :=
  (hξ.smooth.of_le (by simp)).mono fun _ hp => openStrip_subset_rectangleStrip h hp

/-- A move keeps decaying sections. -/
theorem IsDecayingSection.move {hH : 1 / 5 ≤ H} {η : RectangleW d hH}
    (hη : IsDecayingSection hH ρ η) (hg : IsHeightMove h H g) (hh : 1 / 5 ≤ h) :
    IsDecayingSection hh ρ (moveSections hg hh hH η) := by
  obtain ⟨r, hr, hle⟩ := hη.norm_le
  obtain ⟨K, κ, hκ, hd⟩ := hη.decay
  obtain ⟨K', -, hd'⟩ := hg.exists_hasPuncturedDecay hh hκ hd
  refine ⟨?_, ⟨r, hr, fun p => ?_⟩, K', κ, hκ, ?_⟩
  · rw [rep_moveSections]
    exact hη.smooth.comp hg.contDiff_movePoint.contDiffOn hg.mapsTo_rectangleStrip
  · rw [rep_moveSections]
    exact hle _
  · rw [rep_moveSections]
    exact hd'

/-- The angles of a framed quadruple at four vertices are generic. -/
theorem FramedQuadruple.isGenericEnds_angles {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}
    (F : FramedQuadruple (d := d) Ta Tb Tc Td) {x y z v : X} (hx : x ∈ Ta ∩ Tb) (hy : y ∈ Tb ∩ Tc)
    (hz : z ∈ Tc ∩ Td) (hv : v ∈ Ta ∩ Td) (k : ℤ) : IsGenericEnds (F.angles x y z v k) := by
  intro i
  fin_cases i
  · exact F.abc.ab.isGeneric x hx
  · exact F.abc.bc.isGeneric y hy
  · exact F.acd.bc.isGeneric z hz
  · exact isGeneric_shiftEnd k (F.acd.ac.isGeneric v hv)

section Multi

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v M)
  {h : ℝ} {hh : 1 / 5 ≤ h} {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ} {δ : ℝ}
  {ξ : RectangleW D.d hh}
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))}

include Δ hij hjl hlo hio hP hJ hS in
/-- **The section of a reading** in a chart family with the vertices of the space is a decaying
one. -/
theorem IsRectangleSpace.isDecayingSection
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hq : q ∈ M)
    (hr : IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o) J q hh Φ Ψ δ ξ)
    (hH : 1 / 5 ≤ h + δ) :
    ∃ (V : Set ((ℝ × ℝ) × (Fin D.d → ℂ)))
      (W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)) (ρ R : ℝ),
      IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V W ρ R ∧
      |δ| < bandRadius h ∧ IsDecayingSection hh ρ ξ := by
  obtain ⟨x', y', z', v', V, W, ρ, R, hsm, hc, hqh, hδ, hs, -⟩ := hr
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hS.vertices_eq hq hsm
  refine ⟨V, W, ρ, R, hc, hδ, ?_⟩
  set g := isHeightMove_band hh hδ
  obtain ⟨R', hc'⟩ := (isHeightMove_bandBack hh hδ).exists_isRectangleChart (by linarith) hc
  set η := (moveSections g hh hH).symm ξ
  have hsec : IsRectangleSection (h + δ) (moveChart (bandBack h δ) Φ) ρ (Punctured.rep η) q.2 := by
    rw [rep_moveSections_symm]
    exact isRectangleSection_moveChart hh hδ hs
  have hsm' := hsm
  rw [hqh] at hsm'
  obtain ⟨hsmooth, hdec⟩ :=
    Δ.exists_hasPuncturedDecay_rectangle hij hjl hlo hio hP hJ hsm' hc' hsec
  have key : IsDecayingSection hh ρ (moveSections g hh hH η) :=
    IsDecayingSection.move ⟨hsmooth, hsec.exists_norm_rep_le hc.radius_pos, hdec⟩ g hh
  rwa [(moveSections g hh hH).apply_symm_apply] at key

variable {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
  (hc : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V W ρ R)
  (hξ : IsDecayingSection hh ρ ξ)
  {k : ℤ} {G : ℝ × ℝ → RealLinearMaps D.d}

include hP hJ hc hξ in
/-- The moved section and the framed strip of a gauge along it. -/
theorem exists_gauged_strip (hF : F.ExtendsLocally) (hδ : |δ| < bandRadius h) (hH : 1 / 5 ≤ h + δ)
    (hG : IsRectangleGauge F (h + δ) (moveChart (bandBack h δ) Φ) x y z v k
      (Punctured.rep ξ ∘ movePoint (bandBack h δ)) G) :
    ∃ R', IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (h + δ) x y z v
        (moveChart (bandBack h δ) Φ) (moveChart (bandBack h δ) Ψ)
        ((fun q => (movePoint (bandBack h δ) q.1, q.2)) ⁻¹' V)
        ((fun q => (movePoint (bandBack h δ) q.1, q.2)) ⁻¹' W) ρ R' ∧
      IsDecayingSection hH ρ ((moveSections (isHeightMove_band hh hδ) hh hH).symm ξ) ∧
      Punctured.IsFramedStrip ({0, h + δ} : Finset ℝ)
        (gaugedStructure J (h + δ) (moveChart (bandBack h δ) Φ)
          (Punctured.rep ξ ∘ movePoint (bandBack h δ)) G)
        (gaugedTerm J (h + δ) (moveChart (bandBack h δ) Φ)
          (Punctured.rep ξ ∘ movePoint (bandBack h δ)) G)
        (F.angles x y z v k 3) (F.angles x y z v k 0) (cornerEnds (h + δ) (F.angles x y z v k)) ∧
      IsInvertibleGauge (h + δ) G := by
  have hb := isHeightMove_bandBack hh hδ
  obtain ⟨R', hc'⟩ := hb.exists_isRectangleChart (by linarith) hc
  set η := (moveSections (isHeightMove_band hh hδ) hh hH).symm ξ with hη
  have hη' : IsDecayingSection hH ρ η := by
    have hm := hξ.move hb hH
    have e : Punctured.rep η = Punctured.rep (moveSections hb hH hh ξ) := by
      rw [rep_moveSections_symm, rep_moveSections]
      rfl
    exact ⟨e ▸ hm.smooth, e ▸ hm.norm_le, e ▸ hm.decay⟩
  have hrep : Punctured.rep ξ ∘ movePoint (bandBack h δ) = Punctured.rep η := by
    rw [hη, rep_moveSections_symm]
    rfl
  obtain ⟨r, hr, hle⟩ := hη'.norm_le
  obtain ⟨K, κ, hκ, hd⟩ := hη'.decay
  rw [hrep] at hG ⊢
  obtain ⟨hK, hG₁, hG₂⟩ := hG.isFramedStrip Δ hP hJ hc' hF hr hle hη'.smooth
    (fun p hp he m => Punctured.rep_mem_edge η he m) hκ hd hH
  exact ⟨R', hc', hη', hK, hG₁, hG₂, fun p hp =>
    (hG.frame p (openStrip_subset_rectangleStrip _ hp)).1⟩

include hP hJ hc hξ in
/-- **A gauge along the section of a reading gives a gauged reading.** -/
theorem IsRectangleGauge.isGaugedReading (hF : F.ExtendsLocally) (hδ : |δ| < bandRadius h)
    (hH : 1 / 5 ≤ h + δ)
    (hG : IsRectangleGauge F h Φ x y z v k (Punctured.rep ξ) G) :
    IsGaugedReading F x y z v hh Φ δ ξ k fun p => G (movePoint (bandBack h δ) p) := by
  obtain ⟨r, hr, hle⟩ := hξ.norm_le
  have hG' := hG.comp_move (isHeightMove_bandBack hh hδ) (by linarith : (0 : ℝ) < h + δ) hc
    fun p _ => mem_ball_zero_iff.2 ((hle p).trans_lt hr)
  obtain ⟨-, -, -, -, hI⟩ := exists_gauged_strip Δ hP hJ hc hξ hF hδ hH hG'
  exact ⟨hδ, hH, hG', hI⟩

variable (hG : IsGaugedReading F x y z v hh Φ δ ξ k G)

include Δ hP hJ hS hc hξ hG in
/-- **The framed strip of a gauged reading**, the linearisation in its frame, and the
linearisation at the reading as that one moved. -/
theorem IsGaugedReading.framed (hF : F.ExtendsLocally) :
    let Φ' := moveChart (bandBack h δ) Φ
    let f := Punctured.rep ξ ∘ movePoint (bandBack h δ)
    Punctured.IsFramedStrip ({0, h + δ} : Finset ℝ) (gaugedStructure J (h + δ) Φ' f G)
        (gaugedTerm J (h + δ) Φ' f G) (F.angles x y z v k 3) (F.angles x y z v k 0)
        (cornerEnds (h + δ) (F.angles x y z v k)) ∧
      IsUnscaled J (h + δ) Φ' f G ∧
      gaugeOperator hG.le_height hG.invertible (sliceLinearization J hG.le_height Φ' 0
          ((moveSections (isHeightMove_band hh hG.abs_lt) hh hG.le_height).symm ξ)) =
        rectangleFramedMap hG.le_height (gaugedStructure J (h + δ) Φ' f G)
          (gaugedTerm J (h + δ) Φ' f G) 1 ∧
      sliceLinearization J hh Φ δ ξ = moveOperator (isHeightMove_band hh hG.abs_lt) hh hG.le_height
        (sliceLinearization J hG.le_height Φ' 0
          ((moveSections (isHeightMove_band hh hG.abs_lt) hh hG.le_height).symm ξ)) := by
  have hδ := hG.abs_lt
  have hH := hG.le_height
  intro Φ' f
  obtain ⟨R', hc', hη, hK, -⟩ := exists_gauged_strip Δ hP hJ hc hξ hF hδ hH hG.gauge
  obtain ⟨R₀, hab⟩ := hS.coeff x y z v h hh Φ Ψ V W ρ R hc
  obtain ⟨R₁, hab'⟩ := hS.coeff x y z v (h + δ) hH _ _ _ _ ρ R' hc'
  have hU : ∀ {h δ : ℝ}, |δ| < bandRadius h → ((0, δ) : EuclideanSpace ℝ (Fin 0) × ℝ) ∈
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h) :=
    fun hδ => ⟨mem_univ _, _root_.abs_lt.1 hδ⟩
  have h0 : ((0, 0) : EuclideanSpace ℝ (Fin 0) × ℝ) ∈
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius (h + δ)) (bandRadius (h + δ)) :=
    hU (by rw [abs_zero]; exact bandRadius_pos (by linarith))
  have hrep : f = Punctured.rep ((moveSections (isHeightMove_band hh hδ) hh hH).symm ξ) := by
    rw [rep_moveSections_symm]
    rfl
  have hone : IsUnscaled J (h + δ) Φ' f G := fun p hp =>
    stripStructure_one Δ hJ (by linarith) (openStrip_subset_rectangleStrip _ hp)
  refine ⟨hK, hone, ?_, sliceLinearization_eq_moveOperator hδ hH hc.isOpen_source hc.contMDiffOn
    hc.subset_source hab hab' (hU hδ) h0 hξ.norm_le⟩
  simp only [Φ', f] at hrep hone ⊢
  rw [hrep] at hK hone ⊢
  exact gaugeOperator_sliceLinearization hab' h0 hη.norm_le hη.contDiffOn_open hG.invertible hK hone

/-- A border read at the height of the rectangle and back. -/
theorem moveBorder_bandBack (hδ : |δ| < bandRadius h) (hH : 1 / 5 ≤ h + δ)
    (b : RectangleBorder d hh) :
    moveBorder (isHeightMove_band hh hδ) hh hH (moveBorder (isHeightMove_bandBack hh hδ) hH hh b) =
      b := by
  set g := isHeightMove_band hh hδ
  set g' := isHeightMove_bandBack hh hδ
  rw [moveBorder_comp]
  have hid : ∀ t, bandBack h δ (t + δ * rectangleBandWeight h t) = t := g.invFun_apply
  have hW : ∀ η : RectangleW d hh, moveSections (g.comp g') hh hh η = η := fun η => by
    refine Subtype.ext ?_
    rw [coe_moveSections, moveJets_eq_self (g.comp g') hid]
  have hE : ∀ η : RectangleE d h, moveTarget (g.comp g') hh hh η = η :=
    moveTarget_eq_self (g.comp g') hid
  show (⟨b.m, b.n, fun j => moveFields (g.comp g') hh hh (b.ψ j),
    fun u => b.Q ((moveSections (g.comp g') hh hh).symm u), b.M⟩ : RectangleBorder d hh) = b
  have h₁ : (fun j => moveFields (g.comp g') hh hh (b.ψ j)) = b.ψ := funext fun j => by
    rw [coe_moveFields]
    exact hE _
  have h₂ : (fun u => b.Q ((moveSections (g.comp g') hh hh).symm u)) = b.Q := funext fun u =>
    congrArg b.Q ((moveSections (g.comp g') hh hh).injective (by
      rw [ContinuousLinearEquiv.apply_symm_apply, hW]))
  rw [h₁, h₂]
  rfl

include Δ hP hJ hS hc hξ hG in
/-- Framings of the linearisation at a reading read at the height of the rectangle. -/
theorem IsGaugedReading.isFraming_moved (hF : F.ExtendsLocally) {b : RectangleBorder D.d hh}
    (hb : IsRectangleFraming b (sliceLinearization J hh Φ δ ξ)) :
    IsRectangleFraming (moveBorder (isHeightMove_bandBack hh hG.abs_lt) hG.le_height hh b)
      (sliceLinearization J hG.le_height (moveChart (bandBack h δ) Φ) 0
        ((moveSections (isHeightMove_band hh hG.abs_lt) hh hG.le_height).symm ξ)) := by
  rw [← isRectangleFraming_moveBorder (isHeightMove_band hh hG.abs_lt) hh hG.le_height,
    moveBorder_bandBack hG.abs_lt hG.le_height, ← (hG.framed Δ hP hJ hS hc hξ hF).2.2.2]
  exact hb

variable {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  (hsgn : IsRectangleSignSystem (F.angles x y z v k) (sgn (F.angles x y z v k)))
  (hφ : IsGenericEnds (F.angles x y z v k))

include Δ hP hJ hS hc hξ hG hsgn hφ in
/-- **The value of a gauged reading at a framing** is `1` or `-1`. -/
theorem IsGaugedReading.eq_one_or (hF : F.ExtendsLocally) {b : RectangleBorder D.d hh}
    (hb : IsRectangleFraming b (sliceLinearization J hh Φ δ ξ)) :
    gaugedBandSign J sgn hG b = 1 ∨ gaugedBandSign J sgn hG b = -1 :=
  gaugedSign_eq_one_or (hsgn.1 _ hG.le_height) hφ (hG.framed Δ hP hJ hS hc hξ hF).1 hG.invertible
    (hG.framed Δ hP hJ hS hc hξ hF).2.2.1 (hG.isFraming_moved Δ hP hJ hS hc hξ hF hb)

include Δ hP hJ hS hc hξ hG hsgn hφ in
/-- **The values at two framings differ by their relative sign.** -/
theorem IsGaugedReading.mul_relSign (hF : F.ExtendsLocally) {b b' : RectangleBorder D.d hh}
    (hb : IsRectangleFraming b (sliceLinearization J hh Φ δ ξ))
    (hb' : IsRectangleFraming b' (sliceLinearization J hh Φ δ ξ)) :
    gaugedBandSign J sgn hG b' = gaugedBandSign J sgn hG b *
      relSign (sliceLinearization J hh Φ δ ξ)
        ((⊤ : Submodule ℝ (RectangleW D.d hh)) : Set (RectangleW D.d hh))
        (⊤ : Submodule ℝ (RectangleE D.d h)) (boundedForms (RectangleW D.d hh)) b b' := by
  obtain ⟨hK, -, hD, he⟩ := hG.framed Δ hP hJ hS hc hξ hF
  have hm := gaugedSign_mul_relSign (hsgn.1 _ hG.le_height) hφ hK hG.invertible hD
    (hG.isFraming_moved Δ hP hJ hS hc hξ hF hb) (hG.isFraming_moved Δ hP hJ hS hc hξ hF hb')
  rw [he]
  refine hm.trans (congrArg (gaugedBandSign J sgn hG b * ·) ?_)
  rw [← relSign_moveBorder (isHeightMove_band hh hG.abs_lt) hh hG.le_height,
    moveBorder_bandBack hG.abs_lt hG.le_height, moveBorder_bandBack hG.abs_lt hG.le_height]

end Multi

end FloerTheory.RectangleSigns

end
