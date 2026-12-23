/-
Frames along maps of the plane that are constant off a disc.
-/
import Canon.Lemmas.Analysis.Calculus.EndomorphismProduct
import Canon.Lemmas.FloerAnalysis.GLUA.DiscCoordinates
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic

/-!
# Frames along maps of the plane

A smooth map of the strip that is constant on the edges and far out has a frame: the coordinates of
the library along a disc serve, in charts flat for the one point on the edges.  So has a smooth map
of the plane that is constant off a disc, over every disc.

## Main results

* `HeegaardFloer.SphereSplicing.exists_frame_of_constant`: the frame over the strip.
* `HeegaardFloer.SphereSplicing.exists_planeFrame`: the frame over a disc of the plane.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.GLUA (AreSmoothCharts coordDeriv)
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The inverse of a smooth field of linear maps is smooth. -/
theorem contDiffWithinAt_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {s : Set E} {x : E} (hF : ContDiffWithinAt ℝ ∞ F s x)
    (hu : IsUnit (F x)) : ContDiffWithinAt ℝ ∞ (fun y => Ring.inverse (F y)) s x := by
  obtain ⟨u, hu⟩ := hu
  exact (hu ▸ contDiffAt_clm_ringInverse ℝ u : ContDiffAt ℝ ∞ Ring.inverse (F x)
    ).comp_contDiffWithinAt x hF

/-- The inverse of a field of linear maps that is smooth at a point is. -/
theorem contDiffAt_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {x : E} (hF : ContDiffAt ℝ ∞ F x)
    (hu : IsUnit (F x)) : ContDiffAt ℝ ∞ (fun y => Ring.inverse (F y)) x :=
  contDiffWithinAt_inverse hF hu

/-- The chart at `x₀`, moved to take `x₀` to `0`. -/
def centredChart (x₀ : X) : OpenPartialHomeomorph X (Fin d → ℂ) :=
  (chartAt (Fin d → ℂ) x₀).transHomeomorph (Homeomorph.addRight (-chartAt (Fin d → ℂ) x₀ x₀))

/-- The real vectors as a subspace. -/
def realSubmodule (d : ℕ) : Submodule ℝ (Fin d → ℂ) where
  carrier := realVectors d
  add_mem' := fun {v w} hv hw k => by simp [hv k, hw k]
  zero_mem' := fun k => rfl
  smul_mem' := fun a v hv k => by simp [hv k]

/-- A smooth map of the strip that is constant on the edges and far out has a frame. -/
theorem exists_frame_of_constant {g : ℝ × ℝ → X} {x₀ : X} {T : ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ g strip)
    (h0 : ∀ t, g (0, t) = x₀ ∧ g (1, t) = x₀) (hT : ∀ p ∈ strip, T ≤ |p.2| → g p = x₀) :
    ∃ Θ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ∀ p ∈ strip, IsUnit (Θ p) ∧
      ∀ w, g p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source →
        ContDiffWithinAt ℝ ∞ (fun q => chartDeriv w (g q) * Θ q) strip p := by
  set e := centredChart (d := d) x₀
  have hes : ∀ z, z ∈ e.source ↔ z ∈ (chartAt (Fin d → ℂ) x₀).source := fun z => Iff.rfl
  have he : AreSmoothCharts fun _ : Unit => e := fun _ => by
    have hadd : ∀ b : Fin d → ℂ,
        ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ fun v : Fin d → ℂ => v + b := fun b =>
      (contDiff_id.add contDiff_const).contMDiff
    exact ⟨(hadd _).comp_contMDiffOn (contMDiffOn_chart (x := x₀)),
      (contMDiffOn_chart_symm (x := x₀)).comp (hadd _).contMDiffOn fun v hv => hv⟩
  have hx : x₀ ∈ e.source ∧ e x₀ = 0 :=
    ⟨mem_chart_source _ x₀, add_neg_cancel (chartAt (Fin d → ℂ) x₀ x₀)⟩
  set S : Set X := {z | z ∈ e.source ∧ e z ∈ realVectors d}
  have hxS : x₀ ∈ S := ⟨hx.1, by rw [hx.2]; exact fun k => rfl⟩
  have hflat : ∀ z ∈ S, ∃ c : OpenPartialHomeomorph X (Fin d → ℂ), z ∈ c.source ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c.symm c.target ∧
      ∀ z' ∈ c.source, z' ∈ S ↔ c z' ∈ realVectors d := fun z hz =>
    ⟨e, hz.1, (he ()).1, (he ()).2, fun z' hz' => ⟨fun h => h.2, fun h => ⟨hz', h⟩⟩⟩
  have hlim : ∀ U ∈ 𝓝 x₀, ∀ p ∈ strip, T ≤ |p.2| → g p ∈ U := fun U hU p hp h =>
    hT p hp h ▸ mem_of_mem_nhds hU
  have hfl : ∀ z ∈ e.source, (z ∈ S ↔ e z ∈ realSubmodule d) ∧ (z ∈ S ↔ e z ∈ realSubmodule d) :=
    fun z hz => ⟨⟨fun h => h.2, fun h => ⟨hz, h⟩⟩, ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩⟩
  obtain ⟨F, O, R, hF, -⟩ := GLUA.exists_discCoordinates (Tα := S) (Tβ := S) (x := x₀) (y := x₀) hg
    (fun t => (h0 t).1 ▸ hxS) (fun t => (h0 t).2 ▸ hxS)
    (fun U hU => ⟨T, fun p hp h => hlim U hU p hp (h.trans (le_abs_self _))⟩)
    (fun U hU => ⟨T, fun p hp h => hlim U hU p hp (by
      linarith [neg_le_abs p.2])⟩) hflat hflat e e he he hx hx hfl hfl
    (A := fun _ => 1) contDiff_const (fun s _ => Function.injective_id) (fun v hv => hv)
    (fun v hv => hv)
  refine ⟨fun p => Ring.inverse (coordDeriv (fun z => F (p, z)) (g p)), fun p hp => ?_⟩
  have hu : ∀ q ∈ strip, IsUnit (coordDeriv (fun z => F (q, z)) (g q)) := fun q hq =>
    ContinuousLinearMap.isUnit_iff_bijective.2 (hF.graph q hq).2
  refine ⟨(hu p hp).ringInverse, fun w hw => ?_⟩
  -- the coordinates in the chart at `w`
  set ew := extChartAt 𝓘(ℝ, Fin d → ℂ) w with hew
  set D : Set ((ℝ × ℝ) × (Fin d → ℂ)) := {a | a.2 ∈ ew.target ∧ (a.1, ew.symm a.2) ∈ O}
  set G : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ := fun a => F (a.1, ew.symm a.2)
  have hsymm : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
      (fun a : (ℝ × ℝ) × (Fin d → ℂ) => (a.1, ew.symm a.2)) {a | a.2 ∈ ew.target} :=
    contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm w).comp contMDiffOn_snd fun a ha => ha)
  have hT' : IsOpen {a : (ℝ × ℝ) × (Fin d → ℂ) | a.2 ∈ ew.target} :=
    (isOpen_extChartAt_target w).preimage continuous_snd
  have hDo : IsOpen D := by
    have h1 := hsymm.continuousOn.isOpen_inter_preimage hT' hF.isOpen
    exact h1
  have hG : ContDiffOn ℝ ∞ G D := by
    have h1 := hF.contMDiffOn.comp (hsymm.mono fun a (ha : a ∈ D) => ha.1) fun a ha => ha.2
    have h2 : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ G D := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact h1
    exact h2.contDiffOn
  have hev : ∀ᶠ q in 𝓝[strip] p, g q ∈ ew.source :=
    (hg p hp).continuousWithinAt.eventually_mem ((isOpen_extChartAt_source w).mem_nhds hw)
  have hmem : ∀ q ∈ strip, g q ∈ ew.source → (q, ew (g q)) ∈ D := fun q hq hqs =>
    ⟨ew.map_source hqs, by rw [ew.left_inv hqs]; exact (hF.graph q hq).1⟩
  have hd : ∀ q ∈ strip, g q ∈ ew.source → coordDeriv (fun z => F (q, z)) (g q) =
      (fderiv ℝ G (q, ew (g q))).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) *
        chartDeriv w (g q) := fun q hq hqs => by
    have h1 : HasFDerivAt G (fderiv ℝ G (q, ew (g q))) (q, ew (g q)) :=
      ((hG.contDiffAt (hDo.mem_nhds (hmem q hq hqs))).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun a : Fin d → ℂ => (q, a))
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) (ew (g q)) := hasFDerivAt_prodMk_right _ _
    exact GLUA.coordDeriv_eq_of_change (c := fun _ : Unit => chartAt (Fin d → ℂ) w) (k := ())
      (fun _ => ⟨contMDiffOn_chart, contMDiffOn_chart_symm⟩)
      (by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)])
      (h1.comp (ew (g q)) h2)
  set D₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    (fderiv ℝ G (q, ew (g q))).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) with hD₂
  have hD₂u : ∀ q ∈ strip, g q ∈ ew.source → IsUnit (D₂ q) ∧
      chartDeriv w (g q) * Ring.inverse (coordDeriv (fun z => F (q, z)) (g q)) =
        Ring.inverse (D₂ q) := fun q hq hqs => by
    have h1 := isUnit_chartDeriv (d := d) hqs
    have h2 := hd q hq hqs
    have h3 : D₂ q = coordDeriv (fun z => F (q, z)) (g q) * Ring.inverse (chartDeriv w (g q)) := by
      rw [h2, mul_assoc, Ring.mul_inverse_cancel _ h1, mul_one]
    have h4 : IsUnit (D₂ q) := h3 ▸ (hu q hq).mul h1.ringInverse
    refine ⟨h4, left_inv_eq_right_inv (Ring.inverse_mul_cancel _ h4) ?_ |>.symm⟩
    rw [← mul_assoc, ← h2, Ring.mul_inverse_cancel _ (hu q hq)]
  have hvw : ContDiffWithinAt ℝ ∞ (fun q => ew (g q)) strip p :=
    contMDiffWithinAt_iff_contDiffWithinAt.1 ((contMDiffAt_extChartAt'
      (by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)])).comp_contMDiffWithinAt p (hg p hp))
  have hD₂s : ContDiffWithinAt ℝ ∞ D₂ strip p :=
    ((((hG.fderiv_of_isOpen hDo (by simp)).contDiffAt (hDo.mem_nhds (hmem p hp hw))
      ).comp_contDiffWithinAt p (contDiffWithinAt_id.prodMk hvw)).clm_comp contDiffWithinAt_const)
  have hinv := contDiffWithinAt_inverse hD₂s (hD₂u p hp hw).1
  refine hinv.congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs using (hD₂u q hqs hq).2

/-- A smooth map of the plane that is constant off a disc has a frame over any disc. -/
theorem exists_planeFrame {S : ℂ → X} {x₀ : X} {R₁ : ℝ}
    (hS : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ S) (h : ∀ z, R₁ ≤ ‖z‖ → S z = x₀) (R : ℝ) :
    ∃ Θ : ℂ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ∀ z, ‖z‖ ≤ R → IsUnit (Θ z) ∧
      ∀ w, S z ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source →
        ContDiffAt ℝ ∞ (fun z => chartDeriv w (S z) * Θ z) z := by
  set l : ℝ := 2 * (|R| + |R₁| + 1) with hl
  have hl0 : 0 < l := by positivity
  -- the strip covers the disc
  set g : ℝ × ℝ → ℂ := fun p => l * ((p.1 - 1 / 2 : ℝ) + p.2 * Complex.I) with hg
  set m : ℂ → ℝ × ℝ := fun z => (z.re / l + 1 / 2, z.im / l) with hm
  have hgm : ∀ z, g (m z) = z := fun z => by
    apply Complex.ext <;> simp [hg, hm] <;> field_simp
  have hgs : ContDiff ℝ ∞ g := contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
    (contDiff_fst.sub contDiff_const)).add ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
      contDiff_const))
  have hms : ContDiff ℝ ∞ m :=
    ((Complex.reCLM.contDiff.div_const _).add contDiff_const).prodMk
      (Complex.imCLM.contDiff.div_const _)
  have hre : ∀ p, |(g p).re| = l * |p.1 - 1 / 2| := fun p => by
    simp [hg, abs_mul, abs_of_pos hl0]
  have him : ∀ p, |(g p).im| = l * |p.2| := fun p => by
    simp [hg, abs_mul, abs_of_pos hl0]
  have hR₁ : R₁ ≤ l / 2 ∧ R₁ ≤ l := by
    have h1 := abs_nonneg R
    have h2 := le_abs_self R₁
    rw [hl]
    constructor <;> linarith [abs_nonneg R₁]
  have hedge : ∀ t, R₁ ≤ ‖g (0, t)‖ ∧ R₁ ≤ ‖g (1, t)‖ := fun t => by
    refine ⟨(hR₁.1.trans (le_of_eq ?_)).trans (Complex.abs_re_le_norm _),
      (hR₁.1.trans (le_of_eq ?_)).trans (Complex.abs_re_le_norm _)⟩ <;> rw [hre] <;> norm_num <;>
      ring
  have hfar : ∀ p : ℝ × ℝ, 1 ≤ |p.2| → R₁ ≤ ‖g p‖ := fun p hp =>
    (hR₁.2.trans (by rw [him]; exact le_mul_of_one_le_right hl0.le hp)).trans
      (Complex.abs_im_le_norm _)
  obtain ⟨Θ, hΘ⟩ := exists_frame_of_constant (g := fun p => S (g p)) (x₀ := x₀) (T := 1)
    (hS.comp hgs.contMDiff).contMDiffOn (fun t => ⟨h _ (hedge t).1, h _ (hedge t).2⟩)
      fun p _ hp => h _ (hfar p hp)
  refine ⟨fun z => Θ (m z), fun z hz => ?_⟩
  have hzR : |z.re| < l / 2 := by
    have h1 := (Complex.abs_re_le_norm z).trans hz
    have h2 := le_abs_self R
    have h3 := abs_nonneg R₁
    rw [hl]
    linarith
  have hmz : m z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hzR
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · show 0 < z.re / l + 1 / 2
      have : -(1 / 2) < z.re / l := by rw [lt_div_iff₀ hl0]; linarith
      linarith
    · show z.re / l + 1 / 2 < 1
      have : z.re / l < 1 / 2 := by rw [div_lt_iff₀ hl0]; linarith
      linarith
  have hn : strip ∈ 𝓝 (m z) := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmz)
    fun p hp => ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  obtain ⟨hu, hs⟩ := hΘ (m z) (mem_of_mem_nhds hn)
  refine ⟨hu, fun w hw => ?_⟩
  have h1 := ((hs w (by rwa [hgm])).contDiffAt hn).comp z hms.contDiffAt
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [Function.comp, hgm])

end HeegaardFloer.SphereSplicing
