/-
Discs of the structure of the quadric as holomorphic curves in the quadric.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotChords
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Tangency
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Confined
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Coordinates

/-!
# Discs as curves in the quadric

All points of a Reeb chord lie over one point of the quadric `w ⬝ w = 1`.  So the projection of a
holomorphic disc to the quadric is continuous at the punctures, and it is a holomorphic map of the
half plane.

## Main results

* `KnotContact.quadricPoint_reebFlow`: chords lie over points.
* `KnotContact.LinkDisc.exists_quadricCurve`, `KnotContact.IsDisc.exists_quadricCurve`: discs are
  curves in the quadric.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- All points of a chord lie over one point of the quadric. -/
theorem quadricPoint_reebFlow {x : Phase} (hx : ‖x.2‖ = 1) (t : ℝ) :
    quadricPoint (reebFlow t x) = quadricPoint x := by
  have h1 : direction (reebFlow t x) = direction x := rfl
  have h2 : direction x = x.2 := by rw [direction, hx, inv_one, one_smul]
  have h3 : level (reebFlow t x) = level x + t := by
    rw [level, level, h1, h2, reebFlow, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hx, one_pow, mul_one]
  have h4 : foot (reebFlow t x) = foot x := by
    rw [foot, foot, h3, h1, h2, reebFlow]
    module
  funext i
  rw [quadricPoint, quadricPoint, h1, h4]

/-- The point of the quadric depends on the unit covector alone. -/
theorem quadricPoint_unitCovector {x : Phase} (hx : x.2 ≠ 0) :
    quadricPoint (unitCovector x) = quadricPoint x := by
  have h1 : direction (unitCovector x) = direction x := by
    rw [direction, direction, unitCovector, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), inv_one, one_smul]
  have h2 : foot (unitCovector x) = foot x := by
    rw [foot, foot, level, level, h1, unitCovector]
  funext i
  rw [quadricPoint, quadricPoint, h1, h2]

theorem continuousAt_quadricPoint {x : Phase} (hx : x.2 ≠ 0) : ContinuousAt quadricPoint x :=
  (contDiffOn_quadricCoordinates.contDiffAt
    ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hx)).continuousAt.fst

variable {K : SpaceKnot} {p : Space}

/-- At an end the curve in the quadric tends to the point of the chord. -/
theorem IsAsymptoticToCylinder.tendsto_quadricPoint {u : ℂ → Phase} {x σ : ℝ} {c : LinkChord K p}
    {b : Bool} (h : IsAsymptoticToCylinder u x σ (c.cylinder b)) {l : Filter ℂ}
    (hl : ∀ᶠ z in l, z ∈ upperHalf ∧ z ≠ x ∧ (u z).2 ≠ 0)
    (hl' : Tendsto (fun z : ℂ => σ * Real.log ‖z - x‖) l atTop) :
    Tendsto (fun z => quadricPoint (u z)) l (𝓝 (quadricPoint c.start)) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun m hm => ?_
  obtain ⟨⟨_, ⟨t, -, rfl⟩, ht⟩, -⟩ := h.exists_tendsto (l := m)
    ((hl.filter_mono hm).mono fun z hz => ⟨hz.1, hz.2.1⟩) (hl'.mono_left hm)
  have h1 : (reebFlow t c.start).2 ≠ 0 := norm_ne_zero_iff.1 (by
    rw [show (reebFlow t c.start).2 = c.start.2 from rfl, c.norm_start]
    exact one_ne_zero)
  rw [← quadricPoint_reebFlow c.norm_start t]
  exact ((continuousAt_quadricPoint h1).tendsto.comp ht).congr' ((hl.filter_mono hm).mono
    fun z hz => quadricPoint_unitCovector hz.2.2)

/-- The projection of a disc to the quadric is continuous at the punctures. -/
theorem LinkDisc.exists_continuousOn_quadricPoint {J : Phase → Phase →L[ℝ] Phase}
    (D : LinkDisc K p J) :
    ∃ w : ℂ → Fin 3 → ℂ, ContinuousOn w upperHalf ∧
      (∀ z ∈ puncturedHalf D.puncture, w z = quadricPoint (D.toFun z)) ∧
      (∀ i, w (D.puncture i) = quadricPoint (D.chord i).start) ∧
      Tendsto w (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 (quadricPoint D.top.start)) := by
  have hA : upperHalf ⊆ closure (puncturedHalf D.puncture) :=
    (Complex.closure_setOfPred_lt_im 0).superset.trans (closure_mono fun z (hz : 0 < z.im) =>
      ⟨le_of_lt hz, fun i e => by simp [e] at hz⟩)
  have hcont : ∀ z ∈ puncturedHalf D.puncture,
      Tendsto (fun z => quadricPoint (D.toFun z)) (𝓝[puncturedHalf D.puncture] z)
        (𝓝 (quadricPoint (D.toFun z))) := fun z hz =>
    (continuousAt_quadricPoint (D.fibre_ne_zero z hz)).tendsto.comp (D.contDiffOn.continuousOn z hz)
  have hend : ∀ i, Tendsto (fun z => quadricPoint (D.toFun z))
      (𝓝[puncturedHalf D.puncture] (D.puncture i : ℂ)) (𝓝 (quadricPoint (D.chord i).start)) := by
    intro i
    refine (D.asymptotic i).tendsto_quadricPoint ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz using ⟨hz.1, hz.2 i, D.fibre_ne_zero z hz⟩
    · have h2 : Tendsto (fun z : ℂ => ‖z - D.puncture i‖)
          (𝓝[puncturedHalf D.puncture] (D.puncture i : ℂ)) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz using
            norm_pos_iff.2 (sub_ne_zero.2 (hz.2 i))
      simpa [Function.comp_def] using Real.tendsto_log_nhdsGT_zero.comp h2
  have hw : ∀ z ∈ puncturedHalf D.puncture, extendFrom (puncturedHalf D.puncture)
      (fun z => quadricPoint (D.toFun z)) z = quadricPoint (D.toFun z) := fun z hz =>
    extendFrom_eq (subset_closure hz) (hcont z hz)
  refine ⟨extendFrom (puncturedHalf D.puncture) fun z => quadricPoint (D.toFun z),
    continuousOn_extendFrom hA fun z hz => ?_, hw,
    fun i => extendFrom_eq (hA (by simp [upperHalf])) (hend i), ?_⟩
  · by_cases h2 : ∃ i, z = D.puncture i
    · obtain ⟨i, rfl⟩ := h2
      exact ⟨_, hend i⟩
    · exact ⟨_, hcont z ⟨hz, fun i e => h2 ⟨i, e⟩⟩⟩
  · have h2 : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 upperHalf, z ∈ puncturedHalf D.puncture := by
      filter_upwards [mem_inf_of_left ((finite_range fun i =>
        (D.puncture i : ℂ)).isCompact.compl_mem_cocompact), mem_inf_of_right (mem_principal_self _)]
        with z hz hz'
      exact ⟨hz', fun i e => hz ⟨i, e.symm⟩⟩
    have h3 : ∀ᶠ z : ℂ in cocompact ℂ ⊓ 𝓟 upperHalf, z ≠ (0 : ℝ) :=
      mem_inf_of_left isCompact_singleton.compl_mem_cocompact
    refine (D.asymptotic_top.tendsto_quadricPoint (l := cocompact ℂ ⊓ 𝓟 upperHalf) ?_ ?_).congr'
      (h2.mono fun z hz => (hw z hz).symm)
    · filter_upwards [h2, h3] with z hz hz' using ⟨hz.1, hz', D.fibre_ne_zero z hz⟩
    · simpa [Function.comp_def] using Real.tendsto_log_atTop.comp
        ((tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left)

/-- **A disc of the quadric is a curve in the quadric, continuous at the punctures.** -/
theorem LinkDisc.exists_quadricCurve {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (h : ∀ r, k r ∈ Icc (0 : ℝ) 1)
    (D : LinkDisc K p (quadricStructure fun q => k (‖q‖ ^ 2))) {R : ℝ} (hK : ∀ s, ‖K 0 s‖ ≤ R)
    (hp : ‖p‖ ≤ R) (h1 : ∀ r ≤ R ^ 2, k r = 1) :
    ∃ w : ℂ → Fin 3 → ℂ, ContinuousOn w upperHalf ∧ DifferentiableOn ℂ w {z | 0 < z.im} ∧
      (∀ z ∈ upperHalf, ∑ i, w z i ^ 2 = 1) ∧
      (∀ z ∈ puncturedHalf D.puncture, w z = quadricPoint (D.toFun z)) ∧
      (∀ i, w (D.puncture i) = quadricPoint (D.chord i).start) ∧
      Tendsto w (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 (quadricPoint D.top.start)) := by
  have hpos : {z : ℂ | 0 < z.im} ⊆ puncturedHalf D.puncture := fun z hz =>
    ⟨le_of_lt hz, fun i e => by simp [e] at hz⟩
  obtain ⟨w, hc, hw, hi, hlim⟩ := D.exists_continuousOn_quadricPoint
  refine ⟨w, hc, ?_, fun z hz => ?_, hw, hi, hlim⟩
  · have h2 := ((isHolomorphicOn_quadricStructure_iff
      (isOpen_lt continuous_const Complex.continuous_im)
      (fun z hz => D.fibre_ne_zero z (hpos hz)) fun z hz => h1 _ (pow_le_pow_left₀ (norm_nonneg _)
        (D.norm_fst_le_of_quadricStructure hk h hK hp z (hpos hz)) 2)).1 D.isHolomorphicOn).1
    exact (differentiableOn_pi.2 h2).congr fun z hz => hw z (hpos hz)
  · by_cases h2 : ∃ i, z = D.puncture i
    · obtain ⟨i, rfl⟩ := h2
      rw [hi]
      exact sum_quadricPoint_sq (norm_ne_zero_iff.1 ((D.chord i).norm_start ▸ one_ne_zero))
    · have h3 : z ∈ puncturedHalf D.puncture := ⟨hz, fun i e => h2 ⟨i, e⟩⟩
      rw [hw z h3]
      exact sum_quadricPoint_sq (D.fibre_ne_zero z h3)

open Compactness (Chord stripCylinder) in
/-- The same for a disc on the cone over the torus. -/
theorem IsDisc.exists_quadricCurve {k₀ : ℝ → ℝ} (hk : ContDiff ℝ ∞ k₀)
    (hk₀ : ∀ r, k₀ r ∈ Icc (0 : ℝ) 1) {R : ℝ} (hK : ∀ s, ‖K 0 s‖ ≤ R) (h1 : ∀ r ≤ R ^ 2, k₀ r = 1)
    {c : Chord (conormalCone K)} {k : ℕ} {e : Fin k → Chord (conormalCone K)} {x : Fin k → ℝ}
    {u : ℂ → Phase} (hu : IsDisc (conormalCone K) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
      (stripCylinder (c, false)) fun i => stripCylinder (e i, false)) :
    ∃ w : ℂ → Fin 3 → ℂ, ContinuousOn w upperHalf ∧ DifferentiableOn ℂ w {z | 0 < z.im} ∧
      (∀ z ∈ upperHalf, ∑ i, w z i ^ 2 = 1) ∧ (∀ z ∈ puncturedHalf x, w z = quadricPoint (u z)) ∧
      (∀ i, w (x i) = quadricPoint (e i).start) ∧
      Tendsto w (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 (quadricPoint c.start)) := by
  let l (c : Chord (conormalCone K)) : LinkChord K (K 0 0) :=
    ⟨c.start, c.length, c.length_pos, .inl (Compactness.mem_unitConormal c.start_mem c.norm_start),
      .inl (Compactness.mem_unitConormal c.finish_mem c.norm_start)⟩
  exact LinkDisc.exists_quadricCurve hk hk₀
    { arity := k
      puncture := x
      puncture_strictMono := hu.strictMono
      isPositive := fun _ => false
      toFun := u
      top := l c
      chord := fun i => l (e i)
      shape := .inl fun _ => rfl
      contDiffOn := hu.contDiffOn
      fibre_ne_zero := hu.fibre_ne_zero
      holomorphic := hu.holomorphic
      boundary := fun s hs => .inl (hu.boundary s hs)
      asymptotic_top := hu.asymptotic_top
      asymptotic := hu.asymptotic
      cylindrical := isCylindrical_quadricStructure (hk.comp (contDiff_id.norm_sq ℝ))
        fun q => hk₀ _ } hK (hK 0) h1

end KnotContact
