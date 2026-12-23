/-
The gauge and the column along a cut section glued at the last end.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Exact
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.HeightReading
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.FirstGauge
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.GluedColumn

/-!
# The gauge of a cut section glued at the last end

Along a section that vanishes late a gauged reading may be exact at both infinite ends.  That of a
rectangle meets the gauge of a disc where the pieces agree and gives with it a gauged reading of
the glued section.  A column that vanishes late still does after the move by the band, and is zero
late in every gauge.

## Main results

* `FloerTheory.RectangleSigns.exists_exact_gaugedReading`: the exact reading of the rectangle.
* `FloerTheory.RectangleSigns.eq_gauge_overlap`: the gauges where the pieces meet.
* `FloerTheory.RectangleSigns.exists_gaugedReading_glueEnd`: the gauged reading.
* `FloerTheory.RectangleSigns.moveFields_bandBack_eq_zero`: a column that is zero late, moved.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.IndexBridge FloerAnalysis.GLUB

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

section Chart

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {V₁ V₂ V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {T R R' : ℝ}

/-- A family glued at a time is glued at every later one. -/
theorem IsGluedChart.mono (hΦ : IsGluedChart T R Φ Φ₁ Φ₂ V₁ V₂) (hR : R ≤ R') :
    IsGluedChart T R' Φ Φ₁ Φ₂ V₁ V₂ where
  isOpen_main := hΦ.isOpen_main
  isOpen_moved := hΦ.isOpen_moved
  contMDiffOn_main := hΦ.contMDiffOn_main
  contMDiffOn_moved := hΦ.contMDiffOn_moved
  main q hq hlt := hΦ.main q hq (by linarith)
  moved q hlt hq := hΦ.moved q (hR.trans_lt hlt) hq

/-- Beyond the band the moved family has the fibre derivative of the family. -/
theorem fibreDeriv_moveChart_eq {h c₀ : ℝ} (hh : 1 / 5 ≤ h) (hc : |c₀| < bandRadius h)
    (hV : IsOpen V)
    (hs : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V) {q : (ℝ × ℝ) × (Fin d → ℂ)}
    (hq : q ∈ V) (ht : 3 * h < |q.1.2|) :
    fibreDeriv (moveChart (bandBack h c₀) Φ) q = fibreDeriv Φ q := by
  have e : q.1 + ((0 : ℝ), (0 : ℝ)) = q.1 := by simp
  have hd : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
      (q.1 + (0, 0), q.2) := by
    rw [e]
    exact (hs.contMDiffAt (hV.mem_nhds hq)).mdifferentiableAt (by simp)
  have hev : moveChart (bandBack h c₀) Φ =ᶠ[𝓝 q] fun a => Φ (a.1 + (0, 0), a.2) := by
    filter_upwards [(continuous_abs.comp (continuous_snd.comp
      (continuous_fst (X := ℝ × ℝ) (Y := Fin d → ℂ)))).continuousAt.eventually
        (eventually_gt_nhds (show 3 * h < |q.1.2| from ht))] with a ha
    have hfix : bandBack h c₀ a.1.2 = a.1.2 := by
      rcases lt_abs.1 (show 3 * h < |a.1.2| from ha) with h' | h'
      · exact bandBack_of_ge hh hc h'.le
      · exact bandBack_of_le hh hc (by linarith)
    simp [moveChart, movePoint, hfix, ← Prod.zero_eq_mk]
  have key := fibreDeriv_congr_translate hd hev
  rwa [e] at key

end Chart

section Column

variable {H : ℝ} {hH : 1 / 5 ≤ H} {G G' : ℝ × ℝ → RealLinearMaps d}

/-- A gauge reads as zero where a right-hand side is zero. -/
theorem gaugeFields_symm_eq_zero (hG : IsInvertibleGauge H G) {f : RectangleE d H}
    {P : ℝ × ℝ → Prop}
    (hf : ∀ᵐ x ∂puncturedMeasure ({0, H} : Finset ℝ), P x → f x = 0) :
    ∀ᵐ x ∂puncturedMeasure ({0, H} : Finset ℝ), P x → ((gaugeFields hH hG).symm f) x = 0 := by
  filter_upwards [coeFn_gaugeFields hH hG ((gaugeFields hH hG).symm f), hf,
    Punctured.ae_mem_interior ({0, H} : Finset ℝ)] with x h₁ h₂ hx hP
  rw [ContinuousLinearEquiv.apply_symm_apply, h₂ hP] at h₁
  have hu := hG.isUnit x (Punctured.interior_strip_eq_openStrip ▸ hx)
  have hc := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu)
    (((gaugeFields hH hG).symm f) x)
  rw [mul_apply_eq_comp, ← h₁, map_zero, one_apply_eq_self] at hc
  exact hc.symm

/-- A column that is zero late is zero late after the move by the band. -/
theorem moveFields_bandBack_eq_zero {h c₀ w₁ : ℝ} (hh : 1 / 5 ≤ h) (hc : |c₀| < bandRadius h)
    (hH : 1 / 5 ≤ h + c₀) {colb : RectangleE d h}
    (hcol : ∀ᵐ e ∂puncturedMeasure ({0, h} : Finset ℝ), w₁ < |e.2| → colb e = 0) :
    ∀ᵐ e ∂puncturedMeasure ({0, h + c₀} : Finset ℝ), max w₁ (3 * h) < |e.2| →
      moveFields (isHeightMove_bandBack hh hc) hH hh colb e = 0 := by
  rw [coe_moveFields]
  filter_upwards [coeFn_moveTarget (isHeightMove_bandBack hh hc) hH hh colb,
    ae_movePoint (isHeightMove_bandBack hh hc) hH hh hcol] with e h₁ h₂ he
  have hfix : bandBack h c₀ e.2 = e.2 := by
    rcases lt_abs.1 ((le_max_right _ _).trans_lt he) with h' | h'
    · exact bandBack_of_ge hh hc h'.le
    · exact bandBack_of_le hh hc (by linarith)
  rw [h₁, h₂ (by simpa [movePoint, hfix] using (le_max_left _ _).trans_lt he), smul_zero]

end Column

section Overlap

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {G₁ G₂ : ℝ × ℝ → RealLinearMaps d} {M : ℝ}
  {e : RealLinearMaps d} {r : ℝ → RealLinearMaps d}

/-- **The gauges where the pieces meet**: two that have the same exact value there are one. -/
theorem eq_gauge_overlap {s t t' : ℝ}
    (hfib : fibreDeriv Φ₁ ((s, t), 0) = fibreDeriv Φ₂ ((s, t'), 0))
    (hu : (fibreDeriv Φ₂ ((s, t'), 0)).IsInvertible)
    (h₁ : fibreDeriv Φ₁ ((s, t), 0) * G₁ (s, t) = e * r s)
    (h₂ : fibreDeriv Φ₂ ((s, t'), 0) * G₂ (s, t') = e * r s) : G₁ (s, t) = G₂ (s, t') :=
  (isUnit_of_isInvertible hu).mul_left_cancel (by rw [h₂, ← h₁, hfib])

end Overlap

section Reading

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {x y z v w : SymmetricProductSpace D.Surface D.d}
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {h c₀ ρ R : ℝ} {hh : 1 / 5 ≤ h} (hc₀ : |c₀| < bandRadius h) (hH : 1 / 5 ≤ h + c₀)

include Δ hP hJ hF hc₀ hH in
/-- **The exact reading of a section that vanishes late.** -/
theorem exists_exact_gaugedReading
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
    (hc : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V W ρ R)
    {ξ : RectangleW D.d hh} (hξ : IsDecayingSection hh ρ ξ) {N₀ : ℝ}
    (hzero : ∀ p, N₀ ≤ |p.2| → Punctured.rep ξ p = 0) :
    ∃ (k : ℤ) (G : ℝ × ℝ → RealLinearMaps D.d) (M : ℝ),
      IsGaugedReading F x y z v hh Φ c₀ ξ k G ∧ N₀ ≤ M ∧ R < M ∧ 3 * h < M ∧ h + c₀ + 1 ≤ M ∧
      (∀ p ∈ strip, p.2 ≤ -M → fibreDeriv Φ (p, 0) * G p =
        F.endFrames x y z v 0 * TR.endRotation (F.angles x y z v k 0) p.1) ∧
      ∀ p ∈ strip, M ≤ p.2 → fibreDeriv Φ (p, 0) * G p =
        F.endFrames x y z v 3 * TR.endRotation (F.angles x y z v k 3) p.1 := by
  have hb := isHeightMove_bandBack hh hc₀
  obtain ⟨R', hc'⟩ := hb.exists_isRectangleChart (by linarith) hc
  set η := (moveSections (isHeightMove_band hh hc₀) hh hH).symm ξ with hη
  have hrep : Punctured.rep ξ ∘ movePoint (bandBack h c₀) = Punctured.rep η := by
    rw [hη, rep_moveSections_symm]
    rfl
  have hη' : IsDecayingSection hH ρ η := by
    have hm := hξ.move hb hH
    have e : Punctured.rep η = Punctured.rep (moveSections hb hH hh ξ) := by
      rw [rep_moveSections, ← hrep]
      rfl
    exact ⟨e ▸ hm.smooth, e ▸ hm.norm_le, e ▸ hm.decay⟩
  obtain ⟨r, hr, hle⟩ := hη'.norm_le
  obtain ⟨K, κ, hκ, hd⟩ := hη'.decay
  have hfix : ∀ t : ℝ, 3 * h ≤ |t| → bandBack h c₀ t = t := fun t ht => by
    rcases le_abs.1 ht with h' | h'
    · exact bandBack_of_ge hh hc₀ h'
    · exact bandBack_of_le hh hc₀ (by linarith)
  obtain ⟨k, G, M, hG, hNM, -, hHM, he₀, he₃⟩ := exists_exact_rectangleGauge hF hc' hr hle
    hη'.smooth (fun p _ he m => Punctured.rep_mem_edge η he m) hκ hd (N := max N₀ (3 * h))
    fun p _ hp => by
      rw [← hrep, Function.comp_apply, movePoint, hfix _ ((le_max_right _ _).trans hp)]
      exact hzero _ ((le_max_left _ _).trans hp)
  obtain ⟨-, -, -, -, hI⟩ := exists_gauged_strip Δ hP hJ hc hξ hF hc₀ hH (hrep ▸ hG)
  have hM : ∀ p ∈ strip, max (max M R + 1) (3 * h + 1) ≤ |p.2| →
      p ∈ rectangleStrip (h + c₀) ∧
        fibreDeriv (moveChart (bandBack h c₀) Φ) (p, 0) = fibreDeriv Φ (p, 0) := fun p hp ht => by
    have ht' : 3 * h + 1 ≤ |p.2| := (le_max_right _ _).trans ht
    have hp' : ∀ H : ℝ, 0 ≤ H → H + 1 ≤ |p.2| → p ∈ rectangleStrip H := fun H h0 hH' =>
      ⟨hp, fun hne => by
        rcases hne with e | e <;> have := congrArg Prod.snd e <;> simp at this <;>
          simp [this, abs_of_nonneg h0] at hH' <;> linarith⟩
    have hpM : max M R + 1 ≤ |p.2| := (le_max_left _ _).trans ht
    refine ⟨hp' _ (by linarith) (by linarith [le_max_left M R]),
      fibreDeriv_moveChart_eq hh hc₀ hc.isOpen_source hc.contMDiffOn ?_
        (show 3 * h < |p.2| by linarith)⟩
    exact hc.subset_source ⟨hp' h (by linarith) (by linarith), mem_ball_self hc.radius_pos⟩
  refine ⟨k, G, max (max M R + 1) (3 * h + 1), ⟨hc₀, hH, hrep ▸ hG, hI⟩, ?_, ?_, ?_, ?_,
    fun p hp ht => ?_, fun p hp ht => ?_⟩
  · linarith [le_max_left N₀ (3 * h), le_max_left (max M R + 1) (3 * h + 1), le_max_left M R]
  · linarith [le_max_left (max M R + 1) (3 * h + 1), le_max_right M R]
  · linarith [le_max_right (max M R + 1) (3 * h + 1)]
  · linarith [le_max_left (max M R + 1) (3 * h + 1), le_max_left M R]
  · obtain ⟨hp', hfib⟩ := hM p hp (by linarith [neg_le_abs p.2])
    rw [← hfib]
    exact he₀ p hp' (by linarith [le_max_left (max M R + 1) (3 * h + 1), le_max_left M R])
  · obtain ⟨hp', hfib⟩ := hM p hp (ht.trans (le_abs_self _))
    rw [← hfib]
    exact he₃ p hp' (by linarith [le_max_left (max M R + 1) (3 * h + 1), le_max_left M R])

include Δ hP hJ hF hc₀ hH in
/-- **The gauged reading of the glued cut section.** -/
theorem exists_gaugedReading_glueEnd {T M : ℝ}
    {ΦT Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {ΨT : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {VT V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {WT : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {RT : ℝ}
    (hcT : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z w ΦT ΨT VT WT ρ RT)
    (hΦ : IsGluedChart T R ΦT Φ₁ Φ₂ V₁ V₂) {ξT ξ₁ : RectangleW D.d hh}
    (hξT : IsDecayingSection hh ρ ξT) {f₂ : ℝ × ℝ → Fin D.d → ℂ}
    (hrep : Punctured.rep ξT = glueEnd T (Punctured.rep ξ₁) f₂) (hRM : R ≤ M) (hM : 3 * h ≤ M)
    (hHM : h + c₀ + 1 ≤ M) (hMT : M < T)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M →
      Punctured.rep ξ₁ (s, t) = f₂ (s, t'))
    (hV₁ : ∀ p ∈ rectangleStrip h, (p, Punctured.rep ξ₁ p) ∈ V₁ ∧ (p, (0 : Fin D.d → ℂ)) ∈ V₁)
    (hV₂ : ∀ p ∈ strip, (p, f₂ p) ∈ V₂ ∧ (p, (0 : Fin D.d → ℂ)) ∈ V₂)
    {k₁ k₂ : ℤ} {G₁ G₂ : ℝ × ℝ → RealLinearMaps D.d}
    (h₁ : IsGaugedReading F x y z v hh Φ₁ c₀ ξ₁ k₁ G₁)
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M → G₁ (s, t) = G₂ (s, t'))
    (hs₂ : ContDiffOn ℝ ∞ G₂ strip)
    (hu₂ : ∀ p ∈ strip, IsUnit (G₂ p) ∧ G₂ p * Gauge.mulI D.d = chartI Φ₂ (p, f₂ p) * G₂ p)
    (he₀ : ∀ t, fibreDeriv Φ₂ ((0, t), f₂ (0, t)) * G₂ (0, t) =
      (F.edgeFrame 3 (Φ₂ ((0, t), f₂ (0, t)))).restrictScalars ℝ)
    (he₁ : ∀ t, fibreDeriv Φ₂ ((1, t), f₂ (1, t)) * G₂ (1, t) =
      (F.edgeFrame 0 (Φ₂ ((1, t), f₂ (1, t)))).restrictScalars ℝ)
    (hend : ∀ p ∈ strip, M ≤ p.2 → fibreDeriv Φ₂ (p, 0) * G₂ p =
      F.endFrames x y z w 3 * TR.endRotation (F.angles x y z w k₂ 3) p.1) :
    IsGaugedReading F x y z w hh ΦT c₀ ξT k₂ (glueEnd T G₁ G₂) := by
  have hg := isHeightMove_bandBack hh hc₀
  have e : Punctured.rep ξT ∘ movePoint (bandBack h c₀) =
      glueEnd T (Punctured.rep ξ₁ ∘ movePoint (bandBack h c₀)) f₂ := by
    rw [hrep, glueEnd_comp_band hh hc₀ (by linarith)]
  have hgauge : IsRectangleGauge F (h + c₀) (moveChart (bandBack h c₀) ΦT) x y z w k₂
      (Punctured.rep ξT ∘ movePoint (bandBack h c₀)) (glueEnd T G₁ G₂) := by
    rw [e]
    refine isRectangleGauge_glueEnd ((hΦ.mono hRM).moveBand hh hc₀ hM hMT.le) (by linarith) le_rfl
      hHM hMT (fun s hs t t' ht ht' => Eq.trans ?_ (hf s hs t t' ht ht')) hG (fun p hp => ?_) hV₂
      h₁.gauge hs₂ hu₂ he₀ he₁ hend
    · simp [movePoint, bandBack_of_ge hh hc₀ (show 3 * h ≤ t by linarith)]
    · exact hV₁ _ (hg.mapsTo_rectangleStrip hp)
  obtain ⟨-, -, -, -, hI⟩ := exists_gauged_strip Δ hP hJ hcT hξT hF hc₀ hH hgauge
  exact ⟨hc₀, hH, hgauge, hI⟩

end Reading

end FloerTheory.RectangleSigns

end
