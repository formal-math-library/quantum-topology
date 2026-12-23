/-
Data for the instanton homology of the dumbbell web, with no generator.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Good
import Canon.Lemmas.GaugeAnalysis.SharpBridge.Meridian
import Canon.Lemmas.GaugeAnalysis.WebSharpSpace

/-!
# The instanton homology of a web with a bridge

The dumbbell is a segment joining two circles, so a sphere around one circle meets it once, on the
segment.  Seven boxes off the web, an upper and a lower one and five that go around a circle, show
that a flat bifold connection would have trivial holonomy on a meridian of the segment.  So there
is none: with no perturbation the complex has no generator, and for these data the group is zero.

## Main results

* `GaugeAnalysis.SharpBridge.exists_floerData`: data with no generator, for every marking.
* `GaugeAnalysis.SharpBridge.exists_sharpData`: data of the dumbbell with zero homology.
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.SphereModel
open GaugeAnalysis.WebAtlas FarTopology.Excision

noncomputable section

namespace GaugeAnalysis.SharpBridge

attribute [local instance] fact_four

/-- The lower corners of the seven boxes. -/
def boxLower : Bool ⊕ Fin 5 → Fin 3 → ℝ :=
  Sum.elim (fun b => ![-2, -3, if b then 0 else -1])
    ![![-1 / 2, 0, -1], ![-1 / 2, 2, -1], ![7 / 2, -3, -1], ![-1 / 2, -3, -1], ![-1 / 2, -3, -1]]

/-- The upper corners of the seven boxes. -/
def boxUpper : Bool ⊕ Fin 5 → Fin 3 → ℝ :=
  Sum.elim (fun b => ![5, 3, if b then 1 else 0])
    ![![1 / 2, 3, 1], ![5, 3, 1], ![5, 3, 1], ![5, -2, 1], ![1 / 2, 0, 1]]

/-- The boxes are not empty. -/
theorem boxLower_lt : ∀ j k, boxLower j k < boxUpper j k := by
  intro j k
  rcases j with b | m
  · cases b <;> fin_cases k <;> norm_num [boxLower, boxUpper]
  · fin_cases m <;> fin_cases k <;> norm_num [boxLower, boxUpper]

/-- The seven boxes stay within distance ten of the origin and miss the dumbbell. -/
theorem box_spec (j : Bool ⊕ Fin 5) {p : E3} (hp : p ∈ box (boxLower j) (boxUpper j)) :
    ‖p‖ ≤ 10 ∧ p ∉ {x : E3 | x 1 = 0 ∧ x 2 = 0 ∧ -1 ≤ x 0 ∧ x 0 ≤ 1} ∧
      ∀ a : ℝ, a = 2 ∨ a = -2 → p ∉ {x : E3 | x 2 = 0 ∧ (x 0 - a) ^ 2 + x 1 ^ 2 = 1} := by
  obtain ⟨h0, h0'⟩ := hp 0
  obtain ⟨h1, h1'⟩ := hp 1
  obtain ⟨h2, h2'⟩ := hp 2
  have hn := norm_sq_space p
  rcases j with b | m
  · cases b <;> simp [boxLower, boxUpper] at h0 h0' h1 h1' h2 h2' <;>
    refine ⟨by nlinarith [norm_nonneg p], ?_, ?_⟩ <;>
    · simp only [mem_ofPred_eq, not_and]
      intros
      linarith
  · fin_cases m <;> simp [boxLower, boxUpper] at h0 h0' h1 h1' h2 h2' <;>
    refine ⟨by nlinarith [norm_nonneg p], ?_, ?_⟩
    all_goals simp only [mem_ofPred_eq, not_and]
    any_goals (intros; linarith)
    all_goals
      rintro a (rfl | rfl) - hc
      all_goals nlinarith

/-- Where the upper or lower box meets two consecutive boxes of the row. -/
theorem boxes_meet (b : Bool) :
    (∀ m : Fin 4, ∃ p, p ∈ box (boxLower (Sum.inl b)) (boxUpper (Sum.inl b)) ∧
      p ∈ box (boxLower (Sum.inr m.castSucc)) (boxUpper (Sum.inr m.castSucc)) ∧
        p ∈ box (boxLower (Sum.inr m.succ)) (boxUpper (Sum.inr m.succ))) ∧
    ∀ m : Fin 5, ∃ p, p ∈ box (boxLower (Sum.inl b)) (boxUpper (Sum.inl b)) ∧
      p ∈ box (boxLower (Sum.inr m)) (boxUpper (Sum.inr m)) := by
  set c : ℝ := if b then 1 / 2 else -1 / 2 with hc
  constructor
  · intro m
    refine ⟨pt (![0, 4, 4, 0] m) (![5 / 2, 5 / 2, -5 / 2, -5 / 2] m) c, ?_⟩
    cases b <;> fin_cases m <;>
      simp [box, boxLower, boxUpper, Fin.forall_fin_succ, pt, hc] <;> norm_num
  · intro m
    refine ⟨pt (![0, 4, 4, 4, 0] m) (![5 / 2, 5 / 2, 0, -5 / 2, -5 / 2] m) c, ?_⟩
    cases b <;> fin_cases m <;>
      simp [box, boxLower, boxUpper, Fin.forall_fin_succ, pt, hc] <;> norm_num

/-- The upper and the lower box and the two boxes beside the segment. -/
def inner : Bool ⊕ Bool → Bool ⊕ Fin 5 :=
  Sum.elim Sum.inl fun b => Sum.inr (if b then 0 else 4)

/-- A flat connection cannot exist when the seven boxes are charts. -/
theorem false_of_boxCharts {S : Set ThreeSphere} {A : BifoldAtlas 3 (𝓡 3) ThreeSphere S}
    {e : Bool ⊕ Fin 5 → A.Index} (h : IsBoxCharts e boxLower boxUpper)
    (hoff : ∀ p : E3, |p 0| < 1 / 2 → p 1 = 0 → p 2 = 0 → toSphere p ∈ S)
    {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)
    (hflat : ∀ j x μ ν, curvature B (e j) x μ ν = 0) : False := by
  obtain ⟨σ, hd, hu, hp, hm⟩ := exists_matched h (fun b => (boxes_meet b).1)
    (fun b => (boxes_meet b).2) hB hflat
  have h' : IsBoxCharts (e ∘ inner) (boxLower ∘ inner) (boxUpper ∘ inner) :=
    ⟨fun j => h.lt _, fun j => h.axes_eq _, fun j => h.domain_eq _, fun j => h.chart_eq _⟩
  refine false_of_matched (σ := σ ∘ inner) h' hB (fun j => hd _) (fun j => hu _) (fun j => hp _)
    (fun j k p hjk => ?_) (isOpen_box (fun _ => -(1 / 2)) fun _ => 1 / 2) (p₀ := 0)
    (fun k => by simp) (hoff 0 (by norm_num) (by simp) (by simp)) fun p hpN hpS => ?_
  · have hself : ∀ i : Bool ⊕ Fin 5, p ∈ box (boxLower i) (boxUpper i) →
        P.transition (e i) (e i) (boxInv (boxLower i) (boxUpper i) p)
          (boxInv (boxLower i) (boxUpper i) p) * σ i (boxInv (boxLower i) (boxUpper i) p) =
            σ i (boxInv (boxLower i) (boxUpper i) p) := fun i _ => by
      rw [P.transition_self _ _ (h.isRegularPoint _ _), one_mul]
    rcases j with b | b <;> rcases k with b' | b' <;> simp only [Function.comp_apply]
    · cases b <;> cases b'
      · exact hself _ hjk.1
      · linarith [show 0 < p 2 from (hjk.2 2).1, show p 2 < 0 from (hjk.1 2).2]
      · linarith [show 0 < p 2 from (hjk.1 2).1, show p 2 < 0 from (hjk.2 2).2]
      · exact hself _ hjk.1
    · exact hm b _ p hjk
    · simp only [inner, Function.comp_apply, Sum.elim_inl, Sum.elim_inr] at hjk ⊢
      rw [← hm b' _ p ⟨hjk.2, hjk.1⟩, ← mul_assoc, P.transition_comp _ _ _ _ _ _
        (h.isRegularPoint _ _) (h.isRegularPoint _ _) (h.isRegularPoint _ _)
        ((h.chart_inv hjk.2).trans (h.chart_inv hjk.1).symm)
        ((h.chart_inv hjk.1).trans (h.chart_inv hjk.2).symm)]
      exact hself _ hjk.2
    · cases b <;> cases b'
      · exact hself _ hjk.1
      · linarith [show 0 < p 1 from (hjk.2 1).1, show p 1 < 0 from (hjk.1 1).2]
      · linarith [show 0 < p 1 from (hjk.1 1).1, show p 1 < 0 from (hjk.2 1).2]
      · exact hself _ hjk.1
  · obtain ⟨a0, a0'⟩ := hpN 0
    obtain ⟨a1, a1'⟩ := hpN 1
    obtain ⟨a2, a2'⟩ := hpN 2
    rcases lt_trichotomy (p 2) 0 with h2 | h2 | h2
    · exact ⟨Sum.inl false, fun k => by
        fin_cases k <;> simp [inner, boxLower, boxUpper] <;> constructor <;> linarith⟩
    · rcases lt_trichotomy (p 1) 0 with h1 | h1 | h1
      · exact ⟨Sum.inr false, fun k => by
          fin_cases k <;> simp [inner, boxLower, boxUpper] <;> constructor <;> linarith⟩
      · exact absurd (hoff p (abs_lt.2 ⟨a0, a0'⟩) h1 h2) hpS
      · exact ⟨Sum.inr true, fun k => by
          fin_cases k <;> simp [inner, boxLower, boxUpper] <;> constructor <;> linarith⟩
    · exact ⟨Sum.inl true, fun k => by
        fin_cases k <;> simp [inner, boxLower, boxUpper] <;> constructor <;> linarith⟩

/-- The dumbbell: a segment on the first axis and the unit circles about its two ends moved out
by one, in the plane of the first two coordinates. -/
def IsDumbbell (K : Web) : Prop :=
  K.carrier = {x | x 1 = 0 ∧ x 2 = 0 ∧ -1 ≤ x 0 ∧ x 0 ≤ 1} ∪
    {x | x 2 = 0 ∧ (x 0 - 2) ^ 2 + x 1 ^ 2 = 1} ∪
    {x | x 2 = 0 ∧ (x 0 - -2) ^ 2 + x 1 ^ 2 = 1}

variable {K : Web}

/-- The radii up to a tenth are radii of balls at infinity for the dumbbell. -/
theorem isBallRadius_dumbbell (hK : IsDumbbell K) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) :
    IsBallRadius K r := by
  refine (WebSharp.isBallRadius_iff K _).2 ⟨hr, fun x hx => ?_⟩
  have hn := norm_sq_space x
  rw [hK] at hx
  have h20 : ‖x‖ ^ 2 ≤ 20 := by
    rcases hx with (⟨h1, h2, h0, h0'⟩ | ⟨h2, hq⟩) | ⟨h2, hq⟩ <;> rw [h2] at hn <;>
      nlinarith [sq_nonneg (x 0 - 3), sq_nonneg (x 0 + 3)]
  nlinarith [norm_nonneg x]

/-- **Data with no generator, for every marking.**  For a small ball at infinity and any marking
the dumbbell with the link has positive data in normal coordinates with convex domains, no
perturbation, no critical connection and zero homology. -/
theorem exists_floerData (hK : IsDumbbell K) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (U w : Set ThreeSphere) :
    ∃ d : FloerData (𝓡 3) (sharpSet K r) U w, IsPositiveAtlas d.atlas ∧
      (∀ i, Convex ℝ (d.atlas.domain i)) ∧ (∀ p ∈ sharpSet K r, d.atlas.IsConicalAt p) ∧
      d.perturbation = [] ∧ IsEmpty d.CriticalClass ∧ Subsingleton d.homology := by
  obtain ⟨A₀, hpos, hconv, hsm, hcone⟩ := exists_atlas (isBallRadius_dumbbell hK hr hr')
  have havoid : ∀ j x, toSphere (boxMap (boxLower j) (boxUpper j) x) ∉ sharpSet K r := by
    intro j x
    obtain ⟨hn, hbar, hloop⟩ := box_spec j (boxMap_mem (boxLower_lt j) x)
    rw [WebSharp.toSphere_mem_sharpSet_iff K hr
      (by nlinarith [norm_nonneg (boxMap (boxLower j) (boxUpper j) x)]), hK]
    exact fun hc => hc.elim (fun hc => hc.elim hbar (hloop 2 (Or.inl rfl)))
      (hloop (-2) (Or.inr rfl))
  obtain ⟨A, hApos, hAor, hAconv, hAcone, ⟨g⟩, e, he⟩ := exists_addCharts A₀ hpos hconv
    (K.finite_vertices.image _) hsm (fun j => boxMap (boxLower j) (boxUpper j))
    (fun j => isDiffeoAt_boxMap (boxLower_lt j))
    (fun j => Function.LeftInverse.injective (g := boxInv (boxLower j) (boxUpper j))
      (boxInv_boxMap (boxLower_lt j)))
    (fun j => det_boxMap_pos (boxLower_lt j)) havoid
  have hbar : ∀ p : E3, |p 0| < 1 / 2 → p 1 = 0 → p 2 = 0 →
      toSphere p ∈ sharpSet K r := fun p h0 h1 h2 => by
    obtain ⟨a, b⟩ := abs_lt.1 h0
    exact Or.inl (mem_image_of_mem _ (hK ▸ Or.inl (Or.inl ⟨h1, h2, by linarith, by linarith⟩)))
  have hno : ∀ c : MarkedConnection A U w,
      c.form ∉ criticalForms g ([] : Perturbation A U w) c.spin := fun c hc =>
    false_of_boxCharts ⟨boxLower_lt, fun j => (he j).1, fun j => (he j).2.1, fun j => (he j).2.2⟩
      hbar c.isConnection fun j x μ ν => ParallelFrame.curvature_eq_zero g c.spin hc
        (by rw [(he j).2.1]; exact mem_univ x) μ ν
  let d : FloerData (𝓡 3) (sharpSet K r) U w :=
    { atlas := A
      isOriented := hAor
      convex_domain := hAconv
      metric := g
      perturbation := []
      isGood := (Supplements.isGoodUpTo_iff_isGoodOver hAor hAconv).2 fun c h =>
        absurd h (hno c) }
  have hempty : IsEmpty d.CriticalClass :=
    ⟨fun x => Quot.inductionOn x fun c => hno c.1 c.2⟩
  exact ⟨d, hApos, hAconv, fun p hp => hAcone p (hcone p hp), rfl, hempty,
    (Submodule.Quotient.mk_surjective d.boundaries).subsingleton⟩

/-- **Data of the dumbbell with zero homology.**  The dumbbell has data for its instanton homology
with no perturbation and no generator, so with zero group. -/
theorem exists_sharpData (hK : IsDumbbell K) :
    ∃ a : SharpData K, a.data.perturbation = [] ∧ IsEmpty a.data.CriticalClass ∧
      Subsingleton a.homology := by
  obtain ⟨d, hpos, -, hcone, h⟩ := exists_floerData hK (r := 1 / 10) (by norm_num) le_rfl
    (markedBall (1 / 10)) (hopfArc (1 / 10))
  exact ⟨⟨⟨1 / 10, isBallRadius_dumbbell hK (by norm_num) le_rfl⟩, d, hpos, hcone⟩, h⟩

end GaugeAnalysis.SharpBridge

end
