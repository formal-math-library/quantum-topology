/-
The gauge along a rectangle cut and glued with a cut disc at the first end.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Readings
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.GluedBand
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.PiecesFirst
import Canon.Lemmas.FloerAnalysis.GLUB.GluedChart

/-!
# The gauge of a cut section glued at the first end

A gauge of the moved rectangle, exact at its first end, and one of the disc, exact at the end where
they meet, give a gauge along the moved glued section: the first is followed by the turns of the
disc, so that the two are one field where the pieces meet.  So that section has a gauged reading.

## Main results

* `FloerTheory.RectangleSigns.fibreDeriv_eq_of_agree`: the pieces where they meet.
* `FloerTheory.RectangleSigns.eqOn_turned_gauge_overlap`: the gauges where they meet.
* `FloerTheory.RectangleSigns.exists_gaugedReading_glueStart`: the gauged reading.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge FloerAnalysis.GLUB

noncomputable section

namespace FloerTheory.RectangleSigns

section Overlap

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {R t t' : ℝ} {s : ℝ} {w : Fin d → ℂ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **Families that agree beyond a time** have one fibre derivative where they meet. -/
theorem fibreDeriv_eq_of_agree (hA : AgreeBeyond R Φ₂ Φ₁ V₂ V₁) (hV₂ : IsOpen V₂)
    (hV₁ : IsOpen V₁)
    (hs₁ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ₁ V₁)
    (ht : R < t) (ht' : t' < -R) (hw : ((s, t'), w) ∈ V₁) :
    fibreDeriv Φ₂ ((s, t), w) = fibreDeriv Φ₁ ((s, t'), w) := by
  have e : ((s, t) : ℝ × ℝ) + (0, t' - t) = (s, t') := by simp
  have hw₂ : ((s, t), w) ∈ V₂ := (hA s t t' w ht ht').1.2 hw
  have hev : Φ₂ =ᶠ[𝓝 (((s, t) : ℝ × ℝ), w)] fun q => Φ₁ (q.1 + (0, t' - t), q.2) := by
    filter_upwards [hV₂.mem_nhds hw₂, (continuous_snd.comp continuous_fst).continuousAt.eventually
      ((eventually_gt_nhds ht).and (eventually_lt_nhds (show t < t - t' - R by linarith)))]
      with q hq hqt
    obtain ⟨⟨a, b⟩, v⟩ := q
    simp only [Function.comp_apply] at hqt
    simpa using (hA a b (b + (t' - t)) v hqt.1 (by linarith [hqt.2])).2 hq
  have hd : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ₁
      ((((s, t) : ℝ × ℝ), w).1 + (0, t' - t), w) := by
    rw [e]
    exact (hs₁.contMDiffAt (hV₁.mem_nhds hw)).mdifferentiableAt (by simp)
  have key := fibreDeriv_congr_translate hd hev
  rwa [e] at key

variable {Ta Tb Tc Td : Set X} {F : FramedQuadruple (d := d) Ta Tb Tc Td} {x y z v : X}
  {M H : ℝ} {k₁ k₂ : ℤ} {G₁ G₂ : ℝ × ℝ → RealLinearMaps d}

/-- **The gauges where the pieces meet**: the exact gauge of the rectangle followed by the turns of
the disc is that of the disc. -/
theorem eqOn_turned_gauge_overlap (hM : 0 < M)
    (hfib : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M →
      fibreDeriv Φ₂ ((s, t), 0) = fibreDeriv Φ₁ ((s, t'), 0))
    (hinv : ∀ p ∈ rectangleStrip H, (fibreDeriv Φ₁ (p, 0)).IsInvertible) (hH : 0 < H)
    (hend₁ : ∀ p ∈ rectangleStrip H, p.2 ≤ -M → fibreDeriv Φ₁ (p, 0) * G₁ p =
      F.endFrames x y z v 0 * TR.endRotation (F.angles x y z v k₁ 0) p.1)
    (hend₂ : ∀ p ∈ strip, M ≤ p.2 → fibreDeriv Φ₂ (p, 0) * G₂ p =
      F.endFrames x y z v 0 * TR.endRotation ((F.shifted k₂).angles x y z v k₁ 0) p.1) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M →
      G₂ (s, t) = G₁ (s, t') * rotationField d (-k₂) (s, t') := by
  intro s hs t t' ht ht'
  have hp : ((s, t') : ℝ × ℝ) ∈ rectangleStrip H :=
    ⟨⟨hs, mem_univ _⟩, fun hne => by
      rcases hne with e | e <;> have := congrArg Prod.snd e <;> simp at this <;> linarith⟩
  refine (isUnit_of_isInvertible (hinv _ hp)).mul_left_cancel ?_
  rw [← mul_assoc, hend₁ _ hp ht', ← hfib s hs t t' ht ht',
    hend₂ _ (show ((s, t) : ℝ × ℝ) ∈ strip from ⟨hs, mem_univ _⟩) ht, mul_assoc]
  congr 1
  rw [FramedQuadruple.angles_shifted, rotationField, zeroRotation, ← endRotation_add]
  congr 1
  funext i
  simp [FramedQuadruple.angles, shiftEnd]
  split_ifs <;> ring

end Overlap

section Reading

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {x y z v w : SymmetricProductSpace D.Surface D.d}
  {h c₀ ρ RT T R M : ℝ} {hh : 1 / 5 ≤ h} (hc : |c₀| < bandRadius h) (hH : 1 / 5 ≤ h + c₀)
  {ΦT Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {ΨT : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {VT V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {WT : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  (hcT : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h w y z v ΦT ΨT VT WT ρ RT)
  {ξT : RectangleW D.d hh} (hξT : IsDecayingSection hh ρ ξT) {f₁ f₂ : ℝ × ℝ → Fin D.d → ℂ}
  (hrep : Punctured.rep ξT = glueStart T f₁ f₂)
  (hΦ : IsGluedChart T R (fun q => ΦT (q.1 + (0, -(2 * T)), q.2)) Φ₂ Φ₁ V₂ V₁)
  (hR : 0 ≤ R) (hRM : R ≤ M) (hM : 1 ≤ M) (hMT : M < T)
  (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M → f₂ (s, t) = f₁ (s, t'))
  (hV₁ : ∀ p ∈ rectangleStrip h, (p, f₁ p) ∈ V₁ ∧ (p, (0 : Fin D.d → ℂ)) ∈ V₁)
  (hV₂ : ∀ p ∈ strip, (p, f₂ p) ∈ V₂ ∧ (p, (0 : Fin D.d → ℂ)) ∈ V₂)
  {k₁ k₂ : ℤ} {G₁ G₂ : ℝ × ℝ → RealLinearMaps D.d}
  (h₁ : IsRectangleGauge (F.shifted k₂) (h + c₀) (moveChart (bandBack h c₀) Φ₁) x y z v
    (k₁ + k₂) (f₁ ∘ movePoint (bandBack h c₀)) G₁)
  (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M → G₂ (s, t) = G₁ (s, t'))
  (hs₂ : ContDiffOn ℝ ∞ G₂ strip)
  (hu₂ : ∀ p ∈ strip, IsUnit (G₂ p) ∧ G₂ p * Gauge.mulI D.d = chartI Φ₂ (p, f₂ p) * G₂ p)
  (he₀ : ∀ t, fibreDeriv Φ₂ ((0, t), f₂ (0, t)) * G₂ (0, t) =
    (F.edgeFrame 1 (Φ₂ ((0, t), f₂ (0, t)))).restrictScalars ℝ)
  (he₁ : ∀ t, fibreDeriv Φ₂ ((1, t), f₂ (1, t)) * G₂ (1, t) =
    (F.edgeFrame 0 (Φ₂ ((1, t), f₂ (1, t)))).restrictScalars ℝ)
  (hend : ∀ p ∈ strip, p.2 ≤ -M → fibreDeriv Φ₂ (p, 0) * G₂ p =
    F.endFrames w y z v 0 * TR.endRotation (F.angles w y z v (k₁ + k₂) 0) p.1)
include Δ hP hJ hc hH hF hcT hξT hrep hΦ hR hRM hM hMT hf hV₁ hV₂ h₁ hG hs₂ hu₂ he₀ he₁ hend

/-- **The gauged reading of the glued cut section.** -/
theorem exists_gaugedReading_glueStart :
    IsGaugedReading F w y z v hh ΦT c₀ ξT (k₁ + k₂) (glueStart T G₁ G₂) := by
  have hh0 : 0 < h + c₀ := by linarith
  have hg := isHeightMove_bandBack hh hc
  have e : Punctured.rep ξT ∘ movePoint (bandBack h c₀) =
      glueStart T (f₁ ∘ movePoint (bandBack h c₀)) f₂ := by
    rw [hrep, glueStart_comp_band hh hc (by linarith)]
  have hgauge : IsRectangleGauge F (h + c₀) (moveChart (bandBack h c₀) ΦT) w y z v (k₁ + k₂)
      (Punctured.rep ξT ∘ movePoint (bandBack h c₀)) (glueStart T G₁ G₂) := by
    rw [e]
    refine isRectangleGauge_glueStart (hΦ.moveBand_start hh hc hR (hRM.trans hMT.le)) hh0 hRM hM
      hMT (fun s hs t t' ht ht' => (hf s hs t t' ht ht').trans ?_) hG (fun p hp => ?_) hV₂ h₁
      (F.frames_shifted k₂ x y z v).1 (fun m hm => ?_) hs₂ hu₂ he₀ he₁ hend
    · simp [movePoint, bandBack_of_le hh hc (show t' ≤ 1 / 20 by linarith)]
    · exact hV₁ _ (hg.mapsTo_rectangleStrip hp)
    · rw [FramedQuadruple.angles_shifted]
      fin_cases m <;> first | exact absurd rfl hm | exact ⟨rfl, rfl⟩
  obtain ⟨-, -, -, -, hI⟩ := exists_gauged_strip Δ hP hJ hcT hξT hF hc hH hgauge
  exact ⟨hc, hH, hgauge, hI⟩

end Reading

end FloerTheory.RectangleSigns

end
