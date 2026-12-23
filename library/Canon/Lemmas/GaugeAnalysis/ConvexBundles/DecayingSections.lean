/-
Decaying sections over a cylinder and the charts of a bifold atlas.
-/
import Canon.Lemmas.Analysis.DecayChangeOfSpace
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Gradients
import Canon.Lemmas.GaugeAnalysis.WebFlowLines
import Canon.Lemmas.GaugeAnalysis.WebTemporalGauge.Limit

/-!
# Decaying sections and the charts of an atlas

A path of sections and one-forms of the adjoint bundle of a bifold bundle is smooth and decays over
all charts if it does over some charts which cover.  So restriction is a bijection of the smooth
decaying sections.

## Main definitions

* `InstantonWeb.partPath`: the restriction of a path of pairs.

## Main results

* `InstantonWeb.isExpSmall_partPath_iff`: smoothness and decay.
* `InstantonWeb.bijOn_partPath`: decaying sections.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis GaugeAnalysis.WebProductCylinder GaugeAnalysis.WebTemporalGauge SmoothDecay
open FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb

section Decay

variable {O T : Set ℝ} {R R' : Set (Coord 3)} {δ : ℝ} {f : ℝ × Coord 3 → End3}

/-- A smooth map of space keeps decay. -/
theorem smoothDecays_comp (hf : SmoothDecays O T R δ f) (hR' : IsOpen R') {φ : Coord 3 → Coord 3}
    (hφ : ContDiffOn ℝ ∞ φ R') (hm : MapsTo φ R' R) :
    SmoothDecays O T R' δ fun p => f (p.1, φ p.2) :=
  ⟨hf.1, hf.2.1, hR', hf.2.2.2.1.comp (contDiffOn_fst.prodMk
    (hφ.comp contDiffOn_snd fun _ hp => hp.2)) fun _ hp => ⟨hp.1, hm hp.2⟩,
    hf.2.2.2.2.comp_space hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hR' hφ hm⟩

/-- Products with smooth functions of space decay. -/
theorem smoothDecays_mul (hf : SmoothDecays O T R δ f) {h k : Coord 3 → End3}
    (hh : ContDiffOn ℝ ∞ h R) (hk : ContDiffOn ℝ ∞ k R) :
    SmoothDecays O T R δ fun p => h p.2 * (f p * k p.2) := by
  have hs : ∀ {h : Coord 3 → End3}, ContDiffOn ℝ ∞ h R → SmoothDecays O T R 0 fun p => h p.2 :=
    fun hh => ⟨hf.1, hf.2.1, hf.2.2.1, hh.comp contDiffOn_snd fun p hp => hp.2,
      DecaysOver.of_space hf.2.2.1 hh⟩
  simpa only [zero_add, add_zero] using (hs hh).mul (hf.mul (hs hk))

/-- Smoothness and decay are local in space. -/
theorem smoothDecays_of_locally (hO : IsOpen O) (hT : T ⊆ O) (hR : IsOpen R)
    (h : ∀ x ∈ R, ∃ V g, x ∈ V ∧ SmoothDecays O T V δ g ∧ EqOn f g (O ×ˢ V)) :
    SmoothDecays O T R δ f := by
  refine ⟨hO, hT, hR, fun p hp => ?_, DecaysOver.of_locally fun x hx => ?_⟩
  · obtain ⟨V, g, hV, hg, e⟩ := h p.2 hp.2
    have hn := (hO.prod hg.2.2.1).mem_nhds ⟨hp.1, hV⟩
    exact ((hg.2.2.2.1.contDiffAt hn).congr_of_eventuallyEq
      (e.eventuallyEq_of_mem hn)).contDiffWithinAt
  · obtain ⟨V, g, hV, hg, e⟩ := h x hx
    exact ⟨V, hg.2.2.1, hV, hg.2.2.2.2.congr hO hT hg.2.2.1 e⟩

end Decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M}
  {A : BifoldAtlas 3 I M S} {ι : Type} {κ : ι → A.Index} (hκ : A.Covers κ) {Q : BifoldBundle A}
  {T : Set ℝ} {δ : ℝ} {u : ℝ → FramePair A}

/-- The restriction of a path of pairs to some charts. -/
def partPath : (ℝ → FramePair A) →ₗ[ℝ] ℝ → FramePair (A.part hκ) where
  toFun u t := ((u t).1 ∘ κ, (u t).2 ∘ κ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A path of pairs with smooth components that decay at the rate `δ` over the times in `T`. -/
def SmoothPairDecays (T : Set ℝ) (δ : ℝ) (u : ℝ → FramePair A) : Prop :=
  ∀ i, SmoothDecays univ T (A.domain i) δ (fun p => (u p.1).1 i p.2) ∧
    ∀ μ, SmoothDecays univ T (A.domain i) δ fun p => (u p.1).2 i p.2 μ

variable {hκ}

/-- **A path of forms is smooth and decays if it does over some charts** which cover. -/
theorem smoothPairDecays_part_iff (hu : ∀ t, Q.IsZeroForm (u t).1 ∧ Q.IsOneForm (u t).2) :
    SmoothPairDecays T δ (partPath hκ u) ↔ SmoothPairDecays T δ u := by
  refine ⟨fun h i => ?_, fun h j => h (κ j)⟩
  have hloc : ∀ {f : ℝ × Coord 3 → End3}, (∀ (j : ι) (V : Set (Coord 3)) (φ : Coord 3 → Coord 3)
      (k : Coord 3 → End3), IsFrameChange Q i (κ j) V φ k → ∃ F : ℝ × Coord 3 → End3,
        SmoothDecays univ T V δ F ∧ ∀ t, ∀ x ∈ V, F (t, x) * k x = k x * f (t, x)) →
      SmoothDecays univ T (A.domain i) δ f := fun {f} hf => by
    refine smoothDecays_of_locally isOpen_univ (subset_univ T) (A.isOpen_domain i) fun x hx => ?_
    obtain ⟨j, V, φ, k, hV, hk⟩ := exists_isFrameChange_part hκ Q hx
    obtain ⟨F, hF, e⟩ := hf j V φ k hk
    refine ⟨V, _, hV, smoothDecays_mul hF
      (BifoldConnection.contDiff_star.comp_contDiffOn hk.contDiffOn) hk.contDiffOn, fun p hp => ?_⟩
    show f p = star (k p.2) * (F p * k p.2)
    rw [e p.1 p.2 hp.2, ← mul_assoc, (hk.isRotation hp.2).1, one_mul]
  refine ⟨hloc fun j V φ k hk => ⟨_, smoothDecays_comp (h j).1 hk.isLift.1 hk.isLift.2.2.2.1
    hk.isLift.2.2.1, fun t x hx => hk.mul_zeroForm (hu t).1 hx⟩, fun μ => hloc fun j V φ k hk =>
      ⟨fun p => ∑ ν, jacobian φ p.2 ν μ • (u p.1).2 (κ j) (φ p.2) ν, ?_, fun t x hx =>
        hk.mul_oneForm (hu t).2 hx μ⟩⟩
  have h1 : ∀ ν, SmoothDecays univ T V δ
      fun p => jacobian φ p.2 ν μ • (u p.1).2 (κ j) (φ p.2) ν := fun ν => by
    have h2 := smoothDecays_mul (smoothDecays_comp ((h j).2 ν) hk.isLift.1 hk.isLift.2.2.2.1
      hk.isLift.2.2.1) (h := fun x => jacobian φ x ν μ • (1 : End3)) (k := fun _ => 1)
        (fun x hx => ((contDiffAt_jacobian (hk.contDiffAt hx) ν μ).smul
          contDiffAt_const).contDiffWithinAt) contDiffOn_const
    simp only [mul_one, smul_mul_end3, one_mul] at h2
    exact h2
  simpa only [Fin.sum_univ_three] using ((h1 0).add (h1 1)).add (h1 2)

/-- A path is smooth and exponentially small exactly if it is smooth and decays at some rate. -/
theorem exists_smoothPairDecays_iff :
    (∃ δ > 0, SmoothPairDecays T δ u) ↔ IsSmoothPath univ u ∧ IsExpSmall T u := by
  refine ⟨fun ⟨δ, hδ, h⟩ => ⟨fun i => ⟨(h i).1.2.2.2.1, fun μ => ((h i).2 μ).2.2.2.1⟩,
    isExpSmall_iff.2 ⟨δ, hδ, fun i => ⟨(h i).1.2.2.2.2, fun μ => ((h i).2 μ).2.2.2.2⟩⟩⟩,
    fun ⟨hs, h⟩ => ?_⟩
  obtain ⟨δ, hδ, h⟩ := isExpSmall_iff.1 h
  have hT := subset_univ T
  exact ⟨δ, hδ, fun i => ⟨⟨isOpen_univ, hT, A.isOpen_domain i, (hs i).1, (h i).1⟩,
    fun μ => ⟨isOpen_univ, hT, A.isOpen_domain i, (hs i).2 μ, (h i).2 μ⟩⟩⟩

/-- **A path of forms is smooth and exponentially small if it is over some charts** which cover. -/
theorem isExpSmall_partPath_iff (hu : ∀ t, Q.IsZeroForm (u t).1 ∧ Q.IsOneForm (u t).2) :
    IsSmoothPath univ (partPath hκ u) ∧ IsExpSmall T (partPath hκ u) ↔
      IsSmoothPath univ u ∧ IsExpSmall T u := by
  simp only [← exists_smoothPairDecays_iff, smoothPairDecays_part_iff hu]

variable {B : FrameOneForm A}

/-- **Restriction is a bijection of the decaying sections.** -/
theorem bijOn_partPath (hi : κ.Injective) (hB : Q.IsConnection B) :
    BijOn (partPath hκ) (cylinderSections Q) (cylinderSections (Q.part hκ)) := by
  have hu : ∀ {u : ℝ → FramePair A}, (∀ t, Q.IsZeroForm (u t).1 ∧ Q.IsOneForm (u t).2) →
      (partPath hκ u ∈ cylinderSections (Q.part hκ) ↔ u ∈ cylinderSections Q) := fun hu =>
    and_congr ⟨fun _ => hu, fun _ t => ⟨(hu t).1.part hκ, (hu t).2.part hκ⟩⟩
      (isExpSmall_partPath_iff hu)
  refine ⟨fun u h => (hu h.1).2 h, fun u h v h' e => ?_, fun v h => ?_⟩
  · have h1 := (decayingSections Q).sub_mem h h'
    refine sub_eq_zero.1 (funext fun t => Prod.ext ?_ ?_)
    · exact funext fun i => funext fun x => (h1.1 t).1.eq_zero_of_part hκ fun j y _ _ =>
        sub_eq_zero.2 (congrFun (congrFun (congrArg Prod.fst (congrFun e t)) j) y)
    · exact funext fun i => funext fun x => (h1.1 t).2.eq_zero_of_part hκ fun j y _ _ =>
        sub_eq_zero.2 (congrFun (congrFun (congrArg Prod.snd (congrFun e t)) j) y)
  · choose γ hγ hγ' using fun t => exists_isZeroForm_part hi (h.1 t).1
    choose b hb hb' using fun t => exists_isOneForm_part hB (h.1 t).2
    have e : partPath hκ (fun t => (γ t, b t)) = v := funext fun t => Prod.ext (hγ' t) (hb' t)
    exact ⟨_, (hu fun t => ⟨hγ t, hb t⟩).1 (e ▸ h), e⟩

end InstantonWeb
