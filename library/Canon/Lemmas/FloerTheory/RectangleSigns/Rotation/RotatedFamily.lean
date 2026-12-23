/-
Continuous families of representatives read at the rotated points.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.CornerNear
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Families
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.OverTriangle

/-!
# Rotated continuous families

Near each end the rotation is a translation or a half turn up to a vanishing error, and a family
that settles uniformly at an end and is continuous across is equicontinuous across.  So a
continuous family of representatives stays one when read at the rotated points.

## Main results

* `FloerTheory.RectangleSigns.exists_settling_comp_near`: uniform settling through the rotation.
* `FloerTheory.RectangleSigns.hasUniformEnd_comp_near`: uniform ends through the rotation.
* `FloerTheory.RectangleSigns.isContinuousTriangleFamily_rotatedRep`: **the rotated family**.
-/

open Set Filter HeegaardFloer
open FloerAnalysis (cornerCoord cornerDeriv EndomorphismFamily)
open FloerAnalysis.Orientation (EndLimit endRegion)
open scoped Manifold ContDiff ComplexConjugate Real
open Complex (equivRealProdCLM)
open FarFloer.Signs (mapsTo_cornerCoord)
open FarFloer.ContactIndependence (triangleStrip scaleBy frameStructure cornerPoint cornerRep
  cornerDerivative IsContinuousTriangleFamily HasUniformStructure)

noncomputable section

namespace FloerTheory.RectangleSigns

/-- **Settling through an asymptotic translation or half turn.**  A family that settles uniformly
at the end `η σ` and is continuous across there settles at `σ` read at `Φ`, also paired with a
field with a limit and after a continuous map. -/
theorem exists_settling_comp_near {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ProperSpace F] [NormedAddCommGroup G] [ProperSpace G] [NormedAddCommGroup H]
    {g : ℝ → ℝ × ℝ → G} {c : ℝ × ℝ → F} {l : ℝ → F} {σ η : ℤˣ} {R₂ : ℝ}
    (hg : ∀ ε > 0, ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ (((η * σ : ℤˣ) : ℤ) : ℝ) * t → R ≤ (((η * σ : ℤˣ) : ℤ) : ℝ) * t' →
        ‖g τ (s, t) - g τ (s, t')‖ < ε)
    (hgc : ∀ t : ℝ, R₂ ≤ (((η * σ : ℤˣ) : ℤ) : ℝ) * t →
      ContinuousOn (fun a : ℝ × ℝ => g a.1 (a.2, t)) (Icc 0 1 ×ˢ Icc 0 1))
    (hc : EndLimit c l σ) {e Φ : ℝ × ℝ → ℝ × ℝ} (he : EndLimit e (fun _ => 0) σ) {v : ℝ × ℝ}
    {T₀ : ℝ} (hΦ : ∀ p ∈ strip, T₀ ≤ ((σ : ℤ) : ℝ) * p.2 →
      Φ p = ((η : ℤ) : ℝ) • p + v + e p ∧ Φ p ∈ strip)
    {Ψ : F × G → H} (hΨ : Continuous Ψ) :
    ∀ ε > 0, ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' →
        ‖Ψ (c (s, t), g τ (Φ (s, t))) - Ψ (c (s, t'), g τ (Φ (s, t')))‖ < ε := by
  intro ε hε
  set ι : ℝ := (((η * σ : ℤˣ) : ℤ) : ℝ)
  have hι : ∀ t : ℝ, ι * (ι * t) = t := fun t => by
    rcases Int.units_eq_one_or (η * σ) with h | h <;> simp [ι, h]
  -- bounds deep in the end
  obtain ⟨R₁, hR₁⟩ := hg 1 one_pos
  set t₁ := ι * max R₁ R₂
  have ht₁ : R₁ ≤ ι * t₁ ∧ R₂ ≤ ι * t₁ := by
    rw [hι]; exact ⟨le_max_left _ _, le_max_right _ _⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hgc t₁ ht₁.2)
  obtain ⟨Tc, hTc⟩ := hc.exists_norm_sub_le one_pos
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.contDiffOn_limit.continuousOn
  obtain ⟨δ₁, hδ₁, hΨδ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : F × G) (max (B + 1) (M + 1))).uniformContinuousOn_of_continuous
      hΨ.continuousOn) ε hε
  -- equicontinuity across at one height
  obtain ⟨R₀, hR₀⟩ := hg (δ₁ / 4) (by positivity)
  set t₀ := ι * max R₀ R₂
  have ht₀ : R₀ ≤ ι * t₀ ∧ R₂ ≤ ι * t₀ := by
    rw [hι]; exact ⟨le_max_left _ _, le_max_right _ _⟩
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hgc t₀ ht₀.2))
    (δ₁ / 4) (by positivity)
  obtain ⟨T₁, hT₁⟩ := FarFloer.Signs.exists_forall_norm_le_of_endLimit he
    (lt_min one_pos (show 0 < δ / 3 by positivity))
  obtain ⟨T₂, hT₂⟩ := hc.exists_norm_sub_le (show 0 < δ₁ / 3 by positivity)
  refine ⟨max (max (max T₀ T₁) (max T₂ Tc)) (max R₀ R₁ + |v.2| + 1),
    fun τ hτ s hs t t' ht ht' => ?_⟩
  -- the value at one height, moved
  have key : ∀ u : ℝ, max (max (max T₀ T₁) (max T₂ Tc)) (max R₀ R₁ + |v.2| + 1) ≤
      ((σ : ℤ) : ℝ) * u →
      ‖c (s, u) - l s‖ ≤ δ₁ / 3 ∧ ‖c (s, u)‖ ≤ B + 1 ∧ (Φ (s, u)).1 ∈ Icc (0 : ℝ) 1 ∧
        |(Φ (s, u)).1 - (((η : ℤ) : ℝ) * s + v.1)| ≤ δ / 3 ∧
        ‖g τ (Φ (s, u)) - g τ ((Φ (s, u)).1, t₀)‖ < δ₁ / 4 ∧ ‖g τ (Φ (s, u))‖ ≤ M + 1 := by
    intro u hu
    simp only [max_le_iff] at hu
    obtain ⟨⟨⟨h₀, h₁⟩, h₂, hc'⟩, hR⟩ := hu
    have hp : ((s, u) : ℝ × ℝ) ∈ strip := ⟨hs, mem_univ _⟩
    obtain ⟨hΦu, hΦm⟩ := hΦ _ hp h₀
    have he₁ := (norm_fst_le (e (s, u))).trans (hT₁ _ hp h₁)
    have he₂ := (norm_snd_le (e (s, u))).trans (hT₁ _ hp h₁)
    rw [Real.norm_eq_abs] at he₁ he₂
    have hfst : (Φ (s, u)).1 - (((η : ℤ) : ℝ) * s + v.1) = (e (s, u)).1 := by
      rw [hΦu]; simp
    have hlate : max R₀ R₁ ≤ ι * (Φ (s, u)).2 := by
      have hsnd : (Φ (s, u)).2 = ((η : ℤ) : ℝ) * u + v.2 + (e (s, u)).2 := by
        rw [hΦu]; simp
      rw [hsnd]
      have h1 := abs_le.1 (he₂.trans (min_le_left _ _))
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        rcases Int.units_eq_one_or η with rfl | rfl <;> simp [ι] at hR ⊢ <;>
          (try constructor) <;>
          linarith [le_abs_self v.2, neg_abs_le v.2, h1.1, h1.2, le_max_left R₀ R₁,
            le_max_right R₀ R₁]
    refine ⟨hT₂ _ hp h₂, ?_, hΦm.1, ?_, ?_, ?_⟩
    · linarith [norm_le_norm_sub_add (c (s, u)) (l s), hTc _ hp hc', hB s hs]
    · rw [hfst]
      exact he₁.trans (min_le_right _ _)
    · exact hR₀ τ hτ _ hΦm.1 _ t₀ ((le_max_left _ _).trans hlate) ht₀.1
    · have h := hR₁ τ hτ _ hΦm.1 _ t₁ ((le_max_right _ _).trans hlate) ht₁.1
      have h' := hM (τ, (Φ (s, u)).1) ⟨hτ, hΦm.1⟩
      simp only [Prod.mk.eta] at h
      linarith [norm_le_norm_sub_add (g τ (Φ (s, u))) (g τ ((Φ (s, u)).1, t₁))]
  obtain ⟨a₁, b₁, i₁, d₁, n₁, m₁⟩ := key t ht
  obtain ⟨a₂, b₂, i₂, d₂, n₂, m₂⟩ := key t' ht'
  have hmid : ‖g τ ((Φ (s, t)).1, t₀) - g τ ((Φ (s, t')).1, t₀)‖ < δ₁ / 4 := by
    rw [← dist_eq_norm]
    refine hgδ (τ, (Φ (s, t)).1) ⟨hτ, i₁⟩ (τ, (Φ (s, t')).1) ⟨hτ, i₂⟩ ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    rw [abs_le] at d₁ d₂
    exact abs_lt.2 ⟨by linarith [d₁.1, d₂.2], by linarith [d₁.2, d₂.1]⟩
  rw [← dist_eq_norm]
  refine hΨδ _ (mem_closedBall_zero_iff.2 (max_le_max b₁ m₁)) _
    (mem_closedBall_zero_iff.2 (max_le_max b₂ m₂)) ?_
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  refine max_lt ?_ ?_
  · rw [← dist_eq_norm]
    refine (dist_triangle_right _ _ (l s)).trans_lt ?_
    rw [dist_eq_norm, dist_eq_norm]
    linarith
  · rw [← dist_eq_norm] at n₁ n₂ hmid ⊢
    rw [dist_comm] at n₂
    linarith [dist_triangle4 (g τ (Φ (s, t))) (g τ ((Φ (s, t)).1, t₀))
      (g τ ((Φ (s, t')).1, t₀)) (g τ (Φ (s, t')))]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **Uniform ends through an asymptotic translation or half turn**, the potential changed by a
structure at a factor with a limit. -/
theorem hasUniformEnd_comp_near {r r' : ℝ → StripRep d X} {z : X} {σ η : ℤˣ}
    {A : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hu : StripRep.HasUniformEnd r z (η * σ))
    (hA : ∀ ε > 0, ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ (((η * σ : ℤˣ) : ℤ) : ℝ) * t → R ≤ (((η * σ : ℤˣ) : ℤ) : ℝ) * t' →
        ‖A τ (s, t) - A τ (s, t')‖ < ε)
    (hm : ∀ w, ContinuousOn (fun a : ℝ × ℝ × ℝ =>
      (⟨(r a.1).map a.2, (r a.1).frame a.2 w⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (Icc 0 1 ×ˢ endRegion (η * σ) 1))
    (hB : ContinuousOn (fun a : ℝ × ℝ × ℝ => (A a.1 a.2, (r a.1).potential a.2))
      (Icc 0 1 ×ˢ endRegion (η * σ) 1))
    {c : ℝ × ℝ → ℂ} {l : ℝ → ℂ} (hc : EndLimit c l σ) {e Φ : ℝ × ℝ → ℝ × ℝ}
    (he : EndLimit e (fun _ => 0) σ) {v : ℝ × ℝ} {T₀ : ℝ}
    (hΦ : ∀ p ∈ strip, T₀ ≤ ((σ : ℤ) : ℝ) * p.2 →
      Φ p = ((η : ℤ) : ℝ) • p + v + e p ∧ Φ p ∈ strip)
    (hr' : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, T₀ ≤ ((σ : ℤ) : ℝ) * p.2 →
      (r' τ).map p = (r τ).map (Φ p) ∧ (r' τ).frame p = (r τ).frame (Φ p) ∧
        (r' τ).potential p = scaleBy (conj (c p)) (A τ (Φ p)) * (r τ).potential (Φ p)) :
    StripRep.HasUniformEnd r' z σ := by
  set ι : ℝ := (((η * σ : ℤˣ) : ℤ) : ℝ)
  obtain ⟨Ru, hRu⟩ := hu 1 one_pos
  have hend : ∀ t : ℝ, max Ru 2 ≤ ι * t → MapsTo (fun a : ℝ × ℝ => (a.1, ((a.2, t) : ℝ × ℝ)))
      (Icc 0 1 ×ˢ Icc 0 1) (Icc 0 1 ×ˢ endRegion (η * σ) 1) := fun t ht a ha =>
    ⟨ha.1, ⟨ha.2, mem_univ _⟩, show (1 : ℝ) < ι * t by linarith [le_max_right Ru 2]⟩
  have hsrc : ∀ t : ℝ, max Ru 2 ≤ ι * t → ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (r a.1).map (a.2, t) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := fun t ht a ha =>
    (hRu a.1 ha.1 a.2 ha.2 t t ((le_max_left _ _).trans ht) ((le_max_left _ _).trans ht)).1
  have hcur : ∀ t : ℝ, max Ru 2 ≤ ι * t → ∀ w, ContinuousOn (fun a : ℝ × ℝ =>
      (⟨(r a.1).map (a.2, t), (r a.1).frame (a.2, t) w⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (Icc 0 1 ×ˢ Icc 0 1) := fun t ht w =>
    (hm w).comp (f := fun a : ℝ × ℝ => (a.1, ((a.2, t) : ℝ × ℝ))) (by fun_prop) (hend t ht)
  -- the chart, the frame and the potential read at `Φ`
  have h₁ := exists_settling_comp_near (R₂ := max Ru 2)
    (g := fun τ q => extChartAt 𝓘(ℝ, Fin d → ℂ) z ((r τ).map q))
    (fun ε hε => (hu ε hε).imp fun R hR τ hτ s hs t t' ht ht' =>
      (hR τ hτ s hs t t' ht ht').2.1)
    (fun t ht => (continuousOn_extChartAt z).comp ((FiberBundle.continuous_proj (Fin d → ℂ)
      (TangentSpace 𝓘(ℝ, Fin d → ℂ) : X → Type _)).comp_continuousOn (hcur t ht 0)) (hsrc t ht))
    hc he hΦ (Ψ := Prod.snd) continuous_snd
  have h₂ := exists_settling_comp_near (R₂ := max Ru 2)
    (g := fun τ q => (r τ).frameInChart z q)
    (fun ε hε => (hu ε hε).imp fun R hR τ hτ s hs t t' ht ht' =>
      (hR τ hτ s hs t t' ht ht').2.2.1)
    (fun t ht => FarFloer.Signs.continuousOn_frameInChart_comp (r := fun a : ℝ × ℝ => r a.1)
      (q := fun a => (a.2, t)) (hcur t ht) (hsrc t ht))
    hc he hΦ (Ψ := Prod.snd) continuous_snd
  have h₃ := exists_settling_comp_near (R₂ := max Ru 2)
    (g := fun τ q => (A τ q, (r τ).potential q))
    (FarFloer.Signs.exists_settling_prodMk (S := Icc (0 : ℝ) 1) hA fun ε hε =>
      (hu ε hε).imp fun R hR τ hτ s hs t t' ht ht' => (hR τ hτ s hs t t' ht ht').2.2.2)
    (fun t ht => hB.comp (f := fun a : ℝ × ℝ => (a.1, ((a.2, t) : ℝ × ℝ))) (by fun_prop)
      (hend t ht))
    hc he hΦ (Ψ := fun w : ℂ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
      ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => scaleBy (conj w.1) w.2.1 * w.2.2)
    ((FarFloer.Signs.continuous_scaleBy.comp ((Complex.continuous_conj.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).mul (continuous_snd.comp continuous_snd))
  obtain ⟨T₁, hT₁⟩ := FarFloer.Signs.exists_forall_norm_le_of_endLimit he one_pos
  intro ε hε
  obtain ⟨R₁', hR₁'⟩ := h₁ ε hε
  obtain ⟨R₂', hR₂'⟩ := h₂ ε hε
  obtain ⟨R₃', hR₃'⟩ := h₃ ε hε
  refine ⟨max (max (max R₁' R₂') (max R₃' T₀)) (max T₁ (Ru + |v.2| + 1)),
    fun τ hτ s hs t t' ht ht' => ?_⟩
  simp only [max_le_iff] at ht ht'
  obtain ⟨⟨⟨a₁, a₂⟩, a₃, a₀⟩, c₁, c₂⟩ := ht
  obtain ⟨⟨⟨b₁, b₂⟩, b₃, b₀⟩, -, -⟩ := ht'
  have hp : ((s, t) : ℝ × ℝ) ∈ strip := ⟨hs, mem_univ _⟩
  obtain ⟨em, ef, ep⟩ := hr' τ hτ _ hp a₀
  obtain ⟨em', ef', ep'⟩ := hr' τ hτ (s, t') ⟨hs, mem_univ _⟩ b₀
  have hfc : ∀ {p : ℝ × ℝ}, (r' τ).map p = (r τ).map (Φ p) →
      (r' τ).frame p = (r τ).frame (Φ p) →
      (r' τ).frameInChart z p = (r τ).frameInChart z (Φ p) := fun h h' => by
    rw [FloerAnalysis.Orientation.frameInChart_eq, FloerAnalysis.Orientation.frameInChart_eq, h, h']
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨hΦp, hΦm⟩ := hΦ _ hp a₀
    have hlate : Ru ≤ ι * (Φ (s, t)).2 := by
      have h := abs_le.1 ((Real.norm_eq_abs _).symm.trans_le
        ((norm_snd_le (e (s, t))).trans (hT₁ _ hp c₁)))
      rw [hΦp]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        rcases Int.units_eq_one_or η with rfl | rfl <;> simp [ι] at c₂ ⊢ <;>
          linarith [le_abs_self v.2, neg_abs_le v.2, h.1, h.2]
    rw [em, ← Prod.mk.eta (p := Φ (s, t))]
    exact (hRu τ hτ _ hΦm.1 _ _ hlate hlate).1
  · rw [em, em']
    exact hR₁' τ hτ s hs t t' a₁ b₁
  · rw [hfc em ef, hfc em' ef']
    exact hR₂' τ hτ s hs t t' a₂ b₂
  · rw [ep, ep']
    exact hR₃' τ hτ s hs t t' a₃ b₃

variable {x y v : X} {r : ℝ → StripRep d X} {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  (hc : IsContinuousTriangleFamily r (fun _ => K) x y v) (hKK' : IsRotatedFamily K K')
  (hA : ContinuousOn (fun a : ℝ × ℝ × ℝ => frameStructure (r a.1) K a.2)
    (Icc 0 1 ×ˢ triangleStrip))
  (hsq : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ triangleStrip,
    frameStructure (r τ) K p * frameStructure (r τ) K p = -1)
include hc hKK' hA hsq

/-- **A continuous family read at the rotated points** is one. -/
theorem isContinuousTriangleFamily_rotatedRep :
    IsContinuousTriangleFamily (fun τ => rotatedRep (r τ) K) (fun _ => K') v x y := by
  obtain ⟨hm, hB, hux, huv, huy, hsx, hsv, hsy⟩ := hc
  have hin : ContinuousOn (fun a : ℝ × ℝ × ℝ => (a.1, cornerCoord a.2))
      (Icc 0 1 ×ˢ triangleStrip) :=
    continuous_fst.continuousOn.prodMk (FloerAnalysis.contDiffOn_cornerCoord.continuousOn.comp
      continuous_snd.continuousOn fun a ha => ha.2)
  have hinm : MapsTo (fun a : ℝ × ℝ × ℝ => (a.1, cornerCoord a.2))
      (Icc 0 1 ×ˢ triangleStrip) (Icc 0 1 ×ˢ triangleStrip) := fun a ha =>
    ⟨ha.1, mapsTo_cornerCoord ha.2⟩
  -- the two ends of the strip
  have hend : ∀ σ : ℤˣ, Icc (0 : ℝ) 1 ×ˢ endRegion σ 1 ⊆ Icc (0 : ℝ) 1 ×ˢ triangleStrip :=
    fun σ => prod_mono Subset.rfl (FarFloer.Signs.endRegion_one_subset_triangleStrip σ)
  have hm' : ∀ (σ : ℤˣ) (w : Fin d → ℂ), ContinuousOn (fun a : ℝ × ℝ × ℝ =>
      (⟨(r a.1).map a.2, (r a.1).frame a.2 w⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (Icc 0 1 ×ˢ endRegion σ 1) := fun σ w =>
    hm.comp (f := fun a : ℝ × ℝ × ℝ => (a.1, a.2, w)) (by fun_prop)
      fun a ha => ⟨ha.1, (hend σ ha).2, mem_univ _⟩
  have hB' : ∀ σ : ℤˣ, ContinuousOn (fun a : ℝ × ℝ × ℝ =>
      (frameStructure (r a.1) K a.2, (r a.1).potential a.2)) (Icc 0 1 ×ˢ endRegion σ 1) :=
    fun σ => ((hA.prodMk hB).mono (hend σ))
  -- the middle corner
  have hneg : ∀ q ∈ endRegion (-1) 1, q.2 < 0 := fun q hq => by
    have : (1 : ℝ) < (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 := hq.2
    simp at this
    linarith
  have hcp : ContinuousOn (fun a : ℝ × ℝ × ℝ => (a.1, cornerPoint a.2))
      (Icc 0 1 ×ˢ endRegion (-1) 1) :=
    continuous_fst.continuousOn.prodMk
      (FarFloer.Signs.contDiffOn_cornerPoint.continuousOn.comp continuous_snd.continuousOn
        fun a ha => hneg _ ha.2)
  have hcpm : MapsTo (fun a : ℝ × ℝ × ℝ => (a.1, cornerPoint a.2))
      (Icc 0 1 ×ˢ endRegion (-1) 1) (Icc 0 1 ×ˢ triangleStrip) := fun a ha =>
    ⟨ha.1, (FarFloer.Signs.cornerPoint_mem ha.2.1 (hneg _ ha.2)).1⟩
  have hmc : ∀ w : Fin d → ℂ, ContinuousOn (fun a : ℝ × ℝ × ℝ =>
      (⟨(cornerRep (r a.1) K).map a.2, (cornerRep (r a.1) K).frame a.2 w⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (Icc 0 1 ×ˢ endRegion (-1) 1) := fun w =>
    hm.comp (f := fun a : ℝ × ℝ × ℝ => (a.1, cornerPoint a.2, w))
      ((continuous_fst.continuousOn.prodMk ((hcp.snd).prodMk continuousOn_const)))
      fun a ha => ⟨ha.1, (hcpm ha).2, mem_univ _⟩
  have hBc : ContinuousOn (fun a : ℝ × ℝ × ℝ => (frameStructure (r a.1) K (cornerPoint a.2),
      (cornerRep (r a.1) K).potential a.2)) (Icc 0 1 ×ˢ endRegion (-1) 1) :=
    (hA.comp hcp hcpm).prodMk ((FarFloer.Signs.continuous_scaleBy.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn
        (FarFloer.Signs.contDiffOn_cornerDerivative.continuousOn.comp continuous_snd.continuousOn
          fun a ha => hneg _ ha.2)).prodMk (hA.comp hcp hcpm))).clm_comp (hB.comp hcp hcpm))
  -- the maps near the three ends
  obtain ⟨el, Tl, hel, hΦl⟩ := FarFloer.Signs.exists_cornerCoord_left
  have hΦl' : ∀ p ∈ strip, Tl ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * p.2 →
      cornerCoord p = (((-1 : ℤˣ) : ℤ) : ℝ) • p + ((1 : ℝ), (0 : ℝ)) + el p ∧
        cornerCoord p ∈ strip := fun p hp ht => by
    obtain ⟨hpt, e'⟩ := hΦl p hp (by simpa using ht)
    exact ⟨by simpa using e', (mapsTo_cornerCoord hpt).1⟩
  obtain ⟨er, Tr, her, hΦr⟩ := FarFloer.Signs.exists_cornerCoord_right
  set Φ : ℝ × ℝ → ℝ × ℝ := fun p => -p + ((1 : ℝ), -(Real.log 2 / π)) + er p
  have hΦr' : ∀ p ∈ strip, Tr ≤ (((1 : ℤˣ) : ℤ) : ℝ) * p.2 →
      Φ p = (((-1 : ℤˣ) : ℤ) : ℝ) • p + ((1 : ℝ), -(Real.log 2 / π)) + er p ∧
        Φ p ∈ strip := fun p hp ht => by
    obtain ⟨-, hs, -, -⟩ := hΦr p hp (by simpa using ht)
    exact ⟨by simp [Φ], hs⟩
  obtain ⟨ec, Tc, hec, hΦc⟩ := FarFloer.Signs.exists_cornerCoord_corner
  have hΦc' : ∀ q ∈ strip, max Tc 1 ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 →
      (cornerCoord ∘ cornerPoint) q =
        (((1 : ℤˣ) : ℤ) : ℝ) • q + ((0 : ℝ), Real.log 2 / π) + ec q ∧
        (cornerCoord ∘ cornerPoint) q ∈ strip := fun q hq ht => by
    obtain ⟨hpt, e'⟩ := hΦc q hq (le_trans (le_max_left Tc 1) (by simpa using ht))
    exact ⟨by simpa using e', (mapsTo_cornerCoord hpt).1⟩
  refine ⟨hm.comp (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (a.1, cornerCoord a.2.1, a.2.2))
      (continuous_fst.continuousOn.prodMk
        ((FloerAnalysis.contDiffOn_cornerCoord.continuousOn.comp
          (continuous_fst.comp continuous_snd).continuousOn fun a ha => ha.2.1).prodMk
          (continuous_snd.comp continuous_snd).continuousOn))
      fun a ha => ⟨ha.1, mapsTo_cornerCoord ha.2.1, mem_univ _⟩,
    (FarFloer.Signs.continuous_scaleBy.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn
        (FarFloer.Signs.contDiffOn_cornerDeriv.continuousOn.comp continuous_snd.continuousOn
          fun a ha => ha.2)).prodMk (hA.comp hin hinm))).clm_comp (hB.comp hin hinm),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hasUniformEnd_comp_near (η := -1) (A := fun τ => frameStructure (r τ) K)
      (by simpa using huv) (by simpa [HasUniformStructure] using hsv) (by simpa using hm' 1)
      (by simpa using hB' 1)
      FarFloer.Signs.endLimit_cornerDeriv_left hel hΦl' fun τ _ p _ _ => ⟨rfl, rfl, rfl⟩
  · refine hasUniformEnd_comp_near (r := fun τ => cornerRep (r τ) K) (σ := 1) (η := -1)
      (A := fun τ q => frameStructure (r τ) K (cornerPoint q)) (by simpa using huy)
      (by simpa [HasUniformStructure] using hsy) (by simpa using hmc) (by simpa using hBc)
      FarFloer.Signs.endLimit_right_ratio her hΦr' fun τ hτ p hp ht => ?_
    obtain ⟨hpt, -, hq, he'⟩ := hΦr p hp (by simpa using ht)
    refine ⟨congrArg (r τ).map he', congrArg (r τ).frame he', ?_⟩
    have hqt : cornerPoint (Φ p) ∈ triangleStrip := he' ▸ mapsTo_cornerCoord hpt
    show (scaleBy (conj (cornerDeriv 0 (equivRealProdCLM.symm p)))
        (frameStructure (r τ) K (cornerCoord p))).comp ((r τ).potential (cornerCoord p)) =
      scaleBy _ (frameStructure (r τ) K (cornerPoint (Φ p))) *
        (scaleBy (conj (cornerDerivative (Φ p))) (frameStructure (r τ) K (cornerPoint (Φ p))) *
          (r τ).potential (cornerPoint (Φ p)))
    rw [← mul_assoc, FarFloer.Signs.scaleBy_mul_scaleBy (hsq τ hτ _ hqt), ← map_mul, he',
      (FarFloer.Signs.cornerDeriv_right hpt hq he').2]
    rfl
  · refine hasUniformEnd_comp_near (σ := -1) (η := 1) (T₀ := max Tc 1)
      (A := fun τ => frameStructure (r τ) K)
      (by simpa using hux) (by simpa [HasUniformStructure] using hsx) (by simpa using hm' (-1))
      (by simpa using hB' (-1)) FarFloer.Signs.endLimit_corner_ratio hec hΦc'
      fun τ hτ q hq ht => ?_
    have hq0 : q.2 < 0 := by
      simp at ht
      linarith [ht.2]
    have hpt := (hΦc q hq (le_trans (le_max_left Tc 1) (by simpa using ht))).1
    refine ⟨rfl, rfl, ?_⟩
    show (scaleBy (conj (cornerDerivative q))
        (frameStructure (rotatedRep (r τ) K) K' (cornerPoint q))).comp
      ((scaleBy (conj (cornerDeriv 0 (equivRealProdCLM.symm (cornerPoint q))))
          (frameStructure (r τ) K (cornerCoord (cornerPoint q)))).comp
        ((r τ).potential (cornerCoord (cornerPoint q)))) =
      scaleBy _ (frameStructure (r τ) K (cornerCoord (cornerPoint q))) *
        (r τ).potential (cornerCoord (cornerPoint q))
    rw [hKK'.frameStructure_eq (r τ) hpt, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      FarFloer.Signs.scaleBy_mul_scaleBy (hsq τ hτ _ (mapsTo_cornerCoord hpt)), ← map_mul,
      mul_comm (cornerDerivative q), FarFloer.Signs.cornerDeriv_corner hq0]
  · intro ε hε
    obtain ⟨R, hR⟩ := exists_settling_comp_near (η := -1) (R₂ := 2)
      (g := fun τ => frameStructure (r τ) K) (by simpa [HasUniformStructure] using hsv)
      (fun t ht => hA.comp (f := fun a : ℝ × ℝ => (a.1, ((a.2, t) : ℝ × ℝ))) (by fun_prop)
        fun a ha => hend 1 ⟨ha.1, ⟨ha.2, mem_univ _⟩, by simp at ht ⊢; linarith⟩)
      (FarFloer.Signs.endLimit_cornerDeriv_left) hel hΦl' (Ψ := Prod.snd) continuous_snd ε hε
    refine ⟨max R Tl, fun τ hτ s hs t t' ht ht' => ?_⟩
    simp only [max_le_iff] at ht ht'
    have hmem : ∀ u, Tl ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * u → ((s, u) : ℝ × ℝ) ∈ triangleStrip :=
      fun u hu => (hΦl (s, u) ⟨hs, mem_univ _⟩ (by simpa using hu)).1
    show ‖frameStructure (rotatedRep (r τ) K) K' (id (s, t)) -
      frameStructure (rotatedRep (r τ) K) K' (id (s, t'))‖ < ε
    rw [id, id, hKK'.frameStructure_eq (r τ) (hmem t ht.2),
      hKK'.frameStructure_eq (r τ) (hmem t' ht'.2)]
    exact hR τ hτ s hs t t' ht.1 ht'.1
  · intro ε hε
    obtain ⟨R, hR⟩ := exists_settling_comp_near (σ := 1) (η := -1) (R₂ := 2)
      (g := fun τ q => frameStructure (r τ) K (cornerPoint q))
      (by simpa [HasUniformStructure] using hsy)
      (fun t ht => (hA.comp hcp hcpm).comp (f := fun a : ℝ × ℝ => (a.1, ((a.2, t) : ℝ × ℝ)))
        (by fun_prop) fun a ha => ⟨ha.1, ⟨ha.2, mem_univ _⟩, by simp at ht ⊢; linarith⟩)
      FarFloer.Signs.endLimit_right_ratio her hΦr' (Ψ := Prod.snd) continuous_snd ε hε
    refine ⟨max R Tr, fun τ hτ s hs t t' ht ht' => ?_⟩
    simp only [max_le_iff] at ht ht'
    have hmem : ∀ u, Tr ≤ (((1 : ℤˣ) : ℤ) : ℝ) * u →
        frameStructure (rotatedRep (r τ) K) K' (s, u) =
          frameStructure (r τ) K (cornerPoint (Φ (s, u))) := fun u hu => by
      obtain ⟨hpt, -, -, he'⟩ := hΦr (s, u) ⟨hs, mem_univ _⟩ (by simpa using hu)
      rw [hKK'.frameStructure_eq (r τ) hpt, he']
    show ‖frameStructure (rotatedRep (r τ) K) K' (id (s, t)) -
      frameStructure (rotatedRep (r τ) K) K' (id (s, t'))‖ < ε
    rw [id, id, hmem t ht.2, hmem t' ht'.2]
    exact hR τ hτ s hs t t' ht.1 ht'.1
  · intro ε hε
    obtain ⟨R, hR⟩ := exists_settling_comp_near (σ := -1) (η := 1) (R₂ := 2) (T₀ := max Tc 1)
      (g := fun τ => frameStructure (r τ) K) (by simpa [HasUniformStructure] using hsx)
      (fun t ht => hA.comp (f := fun a : ℝ × ℝ => (a.1, ((a.2, t) : ℝ × ℝ))) (by fun_prop)
        fun a ha => hend (-1) ⟨ha.1, ⟨ha.2, mem_univ _⟩, by simp at ht ⊢; linarith⟩)
      FarFloer.Signs.endLimit_corner_ratio hec hΦc' (Ψ := Prod.snd) continuous_snd ε hε
    refine ⟨max R (max Tc 1), fun τ hτ s hs t t' ht ht' => ?_⟩
    simp only [max_le_iff] at ht ht'
    have hmem : ∀ u, Tc ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * u →
        cornerPoint (s, u) ∈ triangleStrip :=
      fun u hu => (hΦc (s, u) ⟨hs, mem_univ _⟩ (by simpa using hu)).1
    show ‖frameStructure (rotatedRep (r τ) K) K' (cornerPoint (s, t)) -
      frameStructure (rotatedRep (r τ) K) K' (cornerPoint (s, t'))‖ < ε
    rw [hKK'.frameStructure_eq (r τ) (hmem t ht.2.1),
      hKK'.frameStructure_eq (r τ) (hmem t' ht'.2.1)]
    exact hR τ hτ s hs t t' ht.1 ht'.1

end FloerTheory.RectangleSigns

end
