/-
The product cobordism of a marked bifold and its constant instantons.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Marked
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation

/-!
# The product cylinder as a cobordism

The product of the line with a marked bifold, its metric and a cut-off of the perturbation in each
collar form a cobordism from the bifold to itself.  A flat critical connection at which the
gradient of the perturbation vanishes, constant in time, is an instanton on it.

## Main definitions

* `GaugeAnalysis.WebProductCylinder.endPerturbation`: the cut-off, one from distance `1` on.
* `GaugeAnalysis.WebProductCylinder.cobordism`: the product cobordism.

## Main results

* `GaugeAnalysis.WebProductCylinder.exists_cutoff_bump`: a cut-off that is one on `[1, ∞)` and a bump
  supported in `[0, 1]` that is not zero, both zero near `0`.
* `GaugeAnalysis.WebProductCylinder.isInstanton_marked`: constant instantons.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel

noncomputable section

namespace GaugeAnalysis.WebProductCylinder

/-- The factor of the perturbation of an end: zero up to `1/4`, one from `1` on. -/
def cutoff (s : ℝ) : ℝ := Real.smoothTransition (2 * s - 1 / 2)

/-- It is smooth. -/
theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The values of the factor. -/
theorem cutoff_values {s : ℝ} :
    (s ≤ 1 / 4 → cutoff s = 0) ∧ (1 ≤ s → cutoff s = 1) :=
  ⟨fun h => Real.smoothTransition.zero_of_nonpos (by linarith),
    fun h => Real.smoothTransition.one_of_one_le (by linarith)⟩

/-- A smooth cut-off, one on `[1, ∞)`, and a smooth bump supported in `[0, 1]` and not zero, both
zero near `0`. -/
theorem exists_cutoff_bump : ∃ f b : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ b ∧
    (∃ δ > 0, ∀ s ≤ δ, f s = 0 ∧ b s = 0) ∧ (∀ s, 1 ≤ s → f s = 1) ∧
      (∀ s, b s ≠ 0 → s ∈ Icc 0 1) ∧ ∃ s, b s ≠ 0 := by
  refine ⟨cutoff, fun s => cutoff (2 * s) * cutoff (2 * (1 - s)), contDiff_cutoff,
    (contDiff_cutoff.comp (contDiff_const.mul contDiff_id)).mul
      (contDiff_cutoff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))),
    ⟨1 / 8, by norm_num, fun s hs => ⟨cutoff_values.1 (by linarith), ?_⟩⟩,
    fun s hs => cutoff_values.2 hs, fun s hs => ⟨?_, ?_⟩, 1 / 2, ?_⟩
  · beta_reduce
    rw [cutoff_values.1 (by linarith : 2 * s ≤ 1 / 4), zero_mul]
  · beta_reduce at hs
    by_contra h
    exact hs (by rw [cutoff_values.1 (by linarith : 2 * s ≤ 1 / 4), zero_mul])
  · beta_reduce at hs
    by_contra h
    exact hs (by rw [cutoff_values.1 (by linarith : 2 * (1 - s) ≤ 1 / 4), mul_zero])
  · beta_reduce
    rw [cutoff_values.2 (by norm_num : (1 : ℝ) ≤ 2 * (1 / 2)),
      cutoff_values.2 (by norm_num : (1 : ℝ) ≤ 2 * (1 - 1 / 2))]
    norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S}

/-- The perturbation of the end switched on in the collar, nothing added. -/
def endPerturbation (A : BifoldAtlas 3 I M S) (U w : Set M) : EndPerturbation A U w where
  cutoff := cutoff
  bump _ := 0
  auxiliary := []
  contDiff := ⟨contDiff_cutoff, contDiff_const⟩
  cutoff_near := ⟨1 / 4, by norm_num, fun _ => cutoff_values.1⟩
  bump_near _ _ := rfl
  far _ h := ⟨cutoff_values.2 h, rfl⟩

/-- The product cobordism from a marked bifold with convex charts to itself. -/
def cobordism (hA : A.IsOriented) (hD : ∀ i, Convex ℝ (A.domain i)) (g : BifoldMetric A)
    (π : Perturbation A U w) :
    CylinderCobordism g π g π (univ ×ˢ S) (univ ×ˢ U : Set (ℝ × M)) (univ ×ˢ w) where
  atlas := atlas A
  isOriented := isOriented hA
  convex_domain := convex_domain A hD
  metric := metric g
  left := productEnd g (some false)
  right := productEnd g (some true)
  leftCollar := 1
  rightCollar := 1
  collar_pos := ⟨one_pos, one_pos⟩
  leftPerturbation := endPerturbation A U w
  rightPerturbation := endPerturbation A U w
  marking_left _ _ := ⟨Set.ext fun _ => by simp, Set.ext fun _ => by simp⟩
  marking_right _ _ := ⟨Set.ext fun _ => by simp, Set.ext fun _ => by simp⟩

variable {hD : ∀ i, Convex ℝ (A.domain i)} {g : BifoldMetric A} {π : Perturbation A U w}
  {c : MarkedConnection A U w}

/-- Over a window the slice of a form constant in time is the form of space. -/
theorem slice_form (o : Option Bool) {B : FrameOneForm A} {t : ℝ} (ht : t ∈ window o) :
    (productEnd g o).slice (form B) t = B := by
  funext i x μ
  change form B (o, i) (joinTime t x) μ.succ = B i x μ
  rw [(form_apply B (p := (o, i)) (z := joinTime t x) ht).2, spaceProj_joinTime]

/-- Over a window the form constant in time has no time part and is the form of space. -/
theorem oneFormPath_form (o : Option Bool) {B : FrameOneForm A} {t : ℝ} (ht : t ∈ window o) :
    (productEnd g o).oneFormPath (form B) t = (0, B) :=
  Prod.ext (funext₂ fun i x => (form_apply B (p := (o, i)) (z := joinTime t x) ht).1)
    (slice_form o ht)

/-- On an end the connection constant in time tends to the connection of space. -/
theorem isAsymptotic_marked (o : Option Bool) {T' : Set ℝ} (hT : T' ⊆ window o) :
    (productEnd g o).IsAsymptotic (marked c) c T' := by
  refine ⟨fun i j x y _ _ _ t _ => ?_, fun p hp => ⟨o, p, hp, rfl⟩,
    fun p hp q hq x _ y _ _ t _ => ?_,
    1, one_pos, fun i C _ _ k => ⟨0, fun t ht x _ => ?_⟩⟩
  · exact congrArg₂ (c.bundle.transition i j) (spaceProj_joinTime t x) (spaceProj_joinTime t y)
  · change c.spin.lift (under (piece o p)) (under (piece o q)) (spaceProj (joinTime t x))
      (spaceProj (joinTime t y)) = c.spin.lift p q x y
    simp
  · have e : ∀ᶠ p : ℝ × Coord 3 in 𝓝 (t, x),
        (productEnd g o).oneFormPath (marked c).form p.1 - ((0 : FrameZeroForm A), c.form) = 0 := by
      filter_upwards [((isOpen_window o).preimage continuous_fst).mem_nhds (hT ht)] with p hp
      rw [show (productEnd g o).oneFormPath (marked c).form p.1 = (0, c.form) from
        oneFormPath_form o hp, sub_self]
    refine ⟨?_, fun μ => ?_⟩
    · rw [(EventuallyEq.iteratedFDeriv ℝ (f₂ := fun _ : ℝ × Coord 3 => (0 : End3))
        (e.mono fun p hp => congrArg (fun u : FramePair A => u.1 i p.2) hp) k).eq_of_nhds]
      simp
    · rw [(EventuallyEq.iteratedFDeriv ℝ (f₂ := fun _ : ℝ × Coord 3 => (0 : End3))
        (e.mono fun p hp => congrArg (fun u : FramePair A => u.2 i p.2 μ) hp) k).eq_of_nhds]
      simp

/-- The equation on an end at a connection constant in time. -/
theorem solvesEquation_marked (o : Option Bool) (dist : ℝ → ℝ)
    (hF : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature c.form i x μ ν = 0)
    (hV : ∀ i, ∀ x ∈ A.domain i, ∀ μ, π.gradient g c.spin c.form i x μ = 0) :
    (productEnd g o).SolvesEquation π (endPerturbation A U w) dist (marked c) c := by
  intro i t ht x hx μ
  have hz : joinTime t x ∈ (atlas A).domain (o, i) :=
    ⟨ht, (spaceProj_joinTime t x).symm ▸ hx⟩
  change curvature (form c.form) (o, i) (joinTime t x) 0 μ.succ +
      starTwo g (curvature ((productEnd g o).slice (form c.form) t)) i x μ +
        (endPerturbation A U w).term g π c.spin (dist t)
          ((productEnd g o).slice (form c.form) t) i x μ = 0
  rw [slice_form o ht, ((curvature_form c.isConnection hz).1 μ.succ).1]
  simp [starTwo, hF i x hx, EndPerturbation.term, endPerturbation, hV i x hx, smul_zero_end,
    zero_smul_end]

/-- A critical connection, constant in time, tends to itself at both ends, whatever the
perturbation. -/
theorem hasLimits_marked (hA : A.IsOriented) (hc : c.form ∈ criticalForms g π c.spin) :
    (cobordism hA hD g π).HasLimits (marked c, c, c) :=
  ⟨hc, hc, isAsymptotic_marked (some false) fun t (ht : t ≤ -1) => show t < 0 by linarith,
    isAsymptotic_marked (some true) fun t (ht : 2 ≤ t) => show 1 < t by linarith⟩

/-- A flat connection at which the gradient of the perturbation vanishes, constant in time, is an
instanton of the product cobordism, with itself as both limits. -/
theorem isInstanton_marked (hA : A.IsOriented)
    (hF : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature c.form i x μ ν = 0)
    (hV : ∀ i, ∀ x ∈ A.domain i, ∀ μ, π.gradient g c.spin c.form i x μ = 0) :
    (cobordism hA hD g π).IsInstanton (marked c, c, c) := by
  have hc : c.form ∈ criticalForms g π c.spin :=
    ⟨c.isConnection, fun i x hx => funext fun μ => by
      simp [vectorField, starTwo, hF i x hx, hV i x hx, smul_zero_end]⟩
  refine ⟨hc, hc,
    isAsymptotic_marked (some false) fun t (ht : t ≤ -1) => show t < 0 by linarith,
    isAsymptotic_marked (some true) fun t (ht : 2 ≤ t) => show 1 < t by linarith,
    fun p z hz _ μ ν => ?_, solvesEquation_marked _ _ hF hV, solvesEquation_marked _ _ hF hV⟩
  obtain ⟨h0, hs⟩ := curvature_form c.isConnection hz
  have h : ∀ a b, curvature (form c.form) p z a b = 0 := fun a b => by
    cases a using Fin.cases with
    | zero => exact (h0 b).1
    | succ k =>
      cases b using Fin.cases with
      | zero => exact (h0 _).2
      | succ l => exact (hs k l).trans (hF _ _ hz.2 k l)
  change selfDualPart (metric g) (curvature (form c.form)) p z μ ν = 0
  simp [selfDualPart, starFour, h, smul_zero_end]

/-- A critical connection at which the gradient of the perturbation vanishes is flat. -/
theorem curvature_eq_zero_of_critical (hc : c.form ∈ criticalForms g π c.spin) {i : A.Index}
    {x : Coord 3} (hx : x ∈ A.domain i) (hV : ∀ μ, π.gradient g c.spin c.form i x μ = 0)
    (μ ν : Fin 3) : curvature c.form i x μ ν = 0 := by
  have hG : IsUnit (g.gram i x) := (g.posDef_gram i x hx).isUnit
  set G := g.gram i x with hGdef
  have hstar : ∀ μ, (∑ d, G μ d • curvature c.form i x (d + 1) (d + 2)) = 0 := fun μ => by
    have h := congrFun (hc.2 i x hx) μ
    simp only [vectorField, Pi.add_apply, Pi.zero_apply, hV, add_zero, starTwo, ← hGdef] at h
    have e := congrArg (fun a : End3 => Real.sqrt G.det • a) h
    have h0 : Real.sqrt G.det ≠ 0 := (Real.sqrt_pos.2 (g.posDef_gram i x hx).det_pos).ne'
    simpa [smul_smul, mul_inv_cancel₀ h0, smul_zero_end] using e
  have h1 : ∀ d, curvature c.form i x (d + 1) (d + 2) = 0 := fun d => by
    obtain ⟨K, hK⟩ := hG.exists_left_inv
    calc curvature c.form i x (d + 1) (d + 2)
        = ∑ e, (K * G) d e • curvature c.form i x (e + 1) (e + 2) := by
          simp [hK, Matrix.one_apply, ite_smul, zero_smul_end]
      _ = ∑ μ, K d μ • ∑ e, G μ e • curvature c.form i x (e + 1) (e + 2) := by
          simp [Fin.sum_univ_three, Matrix.mul_apply]
          module
      _ = 0 := by simp [hstar, smul_zero_end]
  have hanti : ∀ a b, curvature c.form i x b a = -curvature c.form i x a b := fun a b => by
    simp only [curvature]
    abel
  have f12 : curvature c.form i x 1 2 = 0 := h1 0
  have f20 : curvature c.form i x 2 0 = 0 := h1 1
  have f01 : curvature c.form i x 0 1 = 0 := h1 2
  fin_cases μ <;> fin_cases ν
  all_goals first
    | exact f12 | exact f20 | exact f01
    | exact (hanti 1 2).trans (by rw [f12, neg_zero])
    | exact (hanti 2 0).trans (by rw [f20, neg_zero])
    | exact (hanti 0 1).trans (by rw [f01, neg_zero])
    | simp [curvature]

/-- A critical connection at which the gradient of the perturbation vanishes, constant in time, is
an instanton. -/
theorem isInstanton_marked_of_critical (hA : A.IsOriented)
    (hc : c.form ∈ criticalForms g π c.spin)
    (hV : ∀ i, ∀ x ∈ A.domain i, ∀ μ, π.gradient g c.spin c.form i x μ = 0) :
    (cobordism hA hD g π).IsInstanton (marked c, c, c) :=
  isInstanton_marked hA (fun _ _ hx => curvature_eq_zero_of_critical hc hx (hV _ _ hx)) hV

/-- Without perturbation every flat connection gives a constant instanton. -/
theorem isInstanton_marked_nil (hA : A.IsOriented)
    (hF : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature c.form i x μ ν = 0) :
    (cobordism hA hD g ([] : Perturbation A U w)).IsInstanton (marked c, c, c) :=
  isInstanton_marked hA hF fun i x _ μ => by rw [gradient_nil_eq]; rfl

end GaugeAnalysis.WebProductCylinder

end
