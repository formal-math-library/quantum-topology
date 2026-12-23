/-
A Jordan curve around the origin is ambient isotopic to a round circle.
-/
import Canon.Lemmas.Jordan.Annulus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Jordan curves around the origin are isotopic to round circles

Let `J` be a Jordan curve in the plane that goes around a closed round disc about the origin.
The annulus theorem, applied between a small round circle and `J` and between `J` and a large
round circle, gives a map `F` of a closed round annulus onto `Circle × [0, 3]` whose level sets
are Jordan curves: round circles near the inner boundary, and `J` itself at the level `2`
(`Jordan.exists_foliation`).  Conjugating by `F` the maps `(ζ, s) ↦ (ζ, 3 (s / 3) ^ p)` of
`Circle × [0, 3]` moves the leaves of this foliation, and yields an ambient isotopy of the plane,
supported in the annulus, that carries `J` onto a round circle
(`Jordan.exists_isotopy_sphere`).

## Main definitions and statements

* `Jordan.dir`: the direction `z / ‖z‖` of a complex number as a point of the circle.
* `Jordan.exists_stack`: gluing of two maps into `Y × ℝ` along a common level.
* `Jordan.exists_foliation`: the foliation of a round annulus containing a Jordan curve.
* `Jordan.slide`: the map that moves points along the leaves of a foliation.
* `Jordan.exists_isotopy_sphere`: a Jordan curve around the origin is ambient isotopic to a round
  circle, by an isotopy supported in a round annulus.
-/

open Set Metric

namespace Jordan

section Dir

/-- The direction `z / ‖z‖` of a complex number, as a point of the circle (`1` for `z = 0`). -/
noncomputable def dir (z : ℂ) : Circle :=
  if h : z = 0 then 1 else ⟨z / ‖z‖, by simp [Submonoid.unitSphere, h]⟩

/-- The direction of a non-zero complex number `z` is `z / ‖z‖`. -/
theorem coe_dir {z : ℂ} (hz : z ≠ 0) : (dir z : ℂ) = z / ‖z‖ := by
  simp [dir, hz]

/-- A non-zero complex number is its norm times its direction. -/
theorem norm_mul_dir {z : ℂ} (hz : z ≠ 0) : (‖z‖ : ℂ) * dir z = z := by
  rw [coe_dir hz]
  have : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  field_simp

/-- The direction of a positive multiple of a point of the circle is that point. -/
theorem dir_ofReal_mul {r : ℝ} (hr : 0 < r) (ζ : Circle) : dir ((r : ℂ) * ζ) = ζ := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  apply Circle.ext
  rw [coe_dir (mul_ne_zero hr0 (Circle.coe_ne_zero ζ)), norm_ofReal_mul_circle hr.le]
  field_simp

/-- The direction is continuous on the plane minus the origin. -/
theorem continuousOn_dir : ContinuousOn dir {0}ᶜ := by
  have hemb : Topology.IsEmbedding (fun ζ : Circle => (ζ : ℂ)) := Topology.IsEmbedding.subtypeVal
  rw [hemb.continuousOn_iff]
  have h : ContinuousOn (fun z : ℂ => z / (‖z‖ : ℂ)) {0}ᶜ :=
    continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
      fun z hz => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  exact h.congr fun z hz => coe_dir hz

end Dir

section Stack

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two maps into a product with the line, each continuous and injective on a closed set, the
first with second coordinate at most `s₀` and the second with second coordinate at least `s₀`,
that agree on the common part of the two sets, glue to a map that is continuous and injective on
the union, provided the points of the first set at the level `s₀` lie in the second set. -/
theorem exists_stack {D₁ D₂ : Set X} {G₁ G₂ : X → Y × ℝ} {s₀ : ℝ} (hD₁ : IsClosed D₁)
    (hD₂ : IsClosed D₂) (hc₁ : ContinuousOn G₁ D₁) (hc₂ : ContinuousOn G₂ D₂) (hi₁ : InjOn G₁ D₁)
    (hi₂ : InjOn G₂ D₂) (h₁ : ∀ z ∈ D₁, (G₁ z).2 ≤ s₀) (h₂ : ∀ z ∈ D₂, s₀ ≤ (G₂ z).2)
    (h₁₂ : ∀ z ∈ D₁, (G₁ z).2 = s₀ → z ∈ D₂) (heq : ∀ z ∈ D₁, z ∈ D₂ → G₁ z = G₂ z) :
    ∃ G : X → Y × ℝ, ContinuousOn G (D₁ ∪ D₂) ∧ InjOn G (D₁ ∪ D₂) ∧ EqOn G G₁ D₁ ∧
      EqOn G G₂ D₂ := by
  classical
  set G : X → Y × ℝ := fun z => if z ∈ D₁ then G₁ z else G₂ z with hG
  have hG₁ : EqOn G G₁ D₁ := fun z hz => if_pos hz
  have hG₂ : EqOn G G₂ D₂ := fun z hz => by
    by_cases hz₁ : z ∈ D₁
    · rw [hG₁ hz₁, heq z hz₁ hz]
    · exact if_neg hz₁
  have hcross : ∀ z ∈ D₁, ∀ w ∈ D₂, G₁ z = G₂ w → z = w := by
    intro z hz w hw h
    have hle : (G₁ z).2 ≤ s₀ := h₁ z hz
    have hge : s₀ ≤ (G₁ z).2 := by rw [h]; exact h₂ w hw
    have hz₂ : z ∈ D₂ := h₁₂ z hz (le_antisymm hle hge)
    exact hi₂ hz₂ hw (by rw [← heq z hz hz₂, h])
  refine ⟨G, (hc₁.congr hG₁).union_of_isClosed (hc₂.congr hG₂) hD₁ hD₂, ?_, hG₁, hG₂⟩
  rintro z (hz | hz) w (hw | hw) h
  · rw [hG₁ hz, hG₁ hw] at h
    exact hi₁ hz hw h
  · rw [hG₁ hz, hG₂ hw] at h
    exact hcross z hz w hw h
  · rw [hG₂ hz, hG₁ hw] at h
    exact (hcross w hw z hz h.symm).symm
  · rw [hG₂ hz, hG₂ hw] at h
    exact hi₂ hz hw h

end Stack

section Foliation

variable {γ : Circle → ℂ}

/-- **A foliation of a round annulus containing a Jordan curve.** Let the Jordan curve
parametrised by `γ` go around the closed disc of radius `a` about the origin and lie in the open
disc of radius `b`.  The closed annulus `a / 2 ≤ ‖z‖ ≤ b` is mapped onto `Circle × [0, 3]` by a
map `F` that is continuous and injective on the annulus, is given by polar coordinates on
`a / 2 ≤ ‖z‖ ≤ a`, sends the curve onto the level `2` and the outer circle into the level `3`. -/
theorem exists_foliation (hγ : Continuous γ) (hinj : Function.Injective γ) {a b : ℝ}
    (ha : 0 < a) (hball : closedBall (0 : ℂ) a ⊆ inside (range γ)) (hb : range γ ⊆ ball 0 b) :
    ∃ F : ℂ → Circle × ℝ, ContinuousOn F (closedBall 0 b \ ball 0 (a / 2)) ∧
      InjOn F (closedBall 0 b \ ball 0 (a / 2)) ∧
      F '' (closedBall 0 b \ ball 0 (a / 2)) = univ ×ˢ Icc 0 3 ∧
      (∀ z : ℂ, a / 2 ≤ ‖z‖ → ‖z‖ ≤ a → F z = (dir z, 2 * ‖z‖ / a - 1)) ∧
      F '' range γ = univ ×ˢ {2} ∧ ∀ z : ℂ, ‖z‖ = b → (F z).2 = 3 := by
  obtain ⟨Gi, hGic, hGii, hGiim, hGia, hGiJ⟩ := exists_annulus_map_inner hγ hinj ha hball
  obtain ⟨Go, hGoc, hGoi, hGoim, hGoγ, hGob⟩ := exists_annulus_map_outer hγ hinj ha hball hb
  have hJ : IsJordanCurve (range γ) := ⟨γ, hγ, hinj, rfl⟩
  have hout : (ball (0 : ℂ) b)ᶜ ⊆ outside (range γ) := compl_ball_subset_outside hJ.isCompact hb
  have hinb : inside (range γ) ∪ range γ ⊆ closedBall 0 b := by
    rintro z (hz | hz)
    · by_contra hcon
      exact (disjoint_inside_outside _).le_bot
        ⟨hz, hout fun h => hcon (ball_subset_closedBall h)⟩
    · exact ball_subset_closedBall (hb hz)
  have hab : a ≤ b := by
    have h1 : (a : ℂ) ∈ closedBall (0 : ℂ) a := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have h2 := hinb (Or.inl (hball h1))
    rwa [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg ha.le] at h2
  have hJRi : range γ ⊆ (inside (range γ) ∪ range γ) \ ball 0 a := fun z hz =>
    ⟨Or.inr hz, fun h => (hball (ball_subset_closedBall h)).1 hz⟩
  have hJRo : range γ ⊆ closedBall 0 b \ inside (range γ) := fun z hz =>
    ⟨ball_subset_closedBall (hb hz), fun h => h.1 hz⟩
  have hGi2 : ∀ z ∈ (inside (range γ) ∪ range γ) \ ball 0 a, (Gi z).2 ∈ Icc (0 : ℝ) 1 :=
    fun z hz => (hGiim ▸ mem_image_of_mem Gi hz : Gi z ∈ univ ×ˢ Icc (0 : ℝ) 1).2
  have hGo2 : ∀ z ∈ closedBall 0 b \ inside (range γ), (Go z).2 ∈ Icc (0 : ℝ) 1 :=
    fun z hz => (hGoim ▸ mem_image_of_mem Go hz : Go z ∈ univ ×ˢ Icc (0 : ℝ) 1).2
  -- the change of parametrisation of the curve between the two collars
  set φ : Circle → Circle := fun ζ => (Gi (γ ζ)).1 with hφ
  have hGi1 : ∀ ζ, (Gi (γ ζ)).2 = 1 := fun ζ =>
    (hGiJ ▸ mem_image_of_mem Gi (mem_range_self ζ) : Gi (γ ζ) ∈ univ ×ˢ ({1} : Set ℝ)).2
  have hφc : Continuous φ :=
    continuous_fst.comp (hGic.comp_continuous hγ fun ζ => hJRi (mem_range_self ζ))
  have hφi : Function.Injective φ := fun ζ ζ' h =>
    hinj (hGii (hJRi (mem_range_self ζ)) (hJRi (mem_range_self ζ'))
      (Prod.ext h (by rw [hGi1, hGi1])))
  have hφs : Function.Surjective φ := by
    intro ζ
    have h : ((ζ, 1) : Circle × ℝ) ∈ Gi '' range γ := by rw [hGiJ]; exact ⟨mem_univ _, rfl⟩
    obtain ⟨_, ⟨ξ, rfl⟩, hξ⟩ := h
    exact ⟨ξ, congrArg Prod.fst hξ⟩
  -- the polar collar and the inner collar
  have hP₀ : IsClosed (closedBall (0 : ℂ) a \ ball 0 (a / 2)) :=
    isClosed_closedBall.sdiff isOpen_ball
  have hP₁ : IsClosed ((inside (range γ) ∪ range γ) \ ball 0 a) := by
    rw [← hJ.closure_inside]
    exact isClosed_closure.sdiff isOpen_ball
  have hP₂ : IsClosed (closedBall 0 b \ inside (range γ)) :=
    isClosed_closedBall.sdiff hJ.isOpen_inside
  have hne0 : ∀ z ∈ closedBall (0 : ℂ) a \ ball 0 (a / 2), z ≠ 0 := by
    rintro z ⟨-, hz⟩ rfl
    exact hz (mem_ball_self (by linarith))
  have hF₀c : ContinuousOn (fun z : ℂ => (dir z, 2 * ‖z‖ / a - 1))
      (closedBall (0 : ℂ) a \ ball 0 (a / 2)) :=
    (continuousOn_dir.mono fun z hz => hne0 z hz).prodMk (Continuous.continuousOn (by fun_prop))
  have hF₀i : InjOn (fun z : ℂ => (dir z, 2 * ‖z‖ / a - 1))
      (closedBall (0 : ℂ) a \ ball 0 (a / 2)) := by
    intro z hz w hw h
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
    simp only at e1 e2
    have hn : ‖z‖ = ‖w‖ := by
      have : 2 * ‖z‖ / a = 2 * ‖w‖ / a := by linarith
      field_simp at this
      linarith
    rw [← norm_mul_dir (hne0 z hz), ← norm_mul_dir (hne0 w hw), e1, hn]
  have hF₁c : ContinuousOn (fun z : ℂ => ((Gi z).1, 1 + (Gi z).2))
      ((inside (range γ) ∪ range γ) \ ball 0 a) :=
    (continuous_fst.prodMk (continuous_const.add continuous_snd)).comp_continuousOn hGic
  have hF₁i : InjOn (fun z : ℂ => ((Gi z).1, 1 + (Gi z).2))
      ((inside (range γ) ∪ range γ) \ ball 0 a) := by
    intro z hz w hw h
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
    simp only at e1 e2
    exact hGii hz hw (Prod.ext e1 (by linarith))
  have hF₂c : ContinuousOn (fun z : ℂ => (φ (Go z).1, 2 + (Go z).2))
      (closedBall 0 b \ inside (range γ)) :=
    ((hφc.comp continuous_fst).prodMk (continuous_const.add continuous_snd)).comp_continuousOn hGoc
  have hF₂i : InjOn (fun z : ℂ => (φ (Go z).1, 2 + (Go z).2))
      (closedBall 0 b \ inside (range γ)) := by
    intro z hz w hw h
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
    simp only at e1 e2
    exact hGoi hz hw (Prod.ext (hφi e1) (by linarith))
  obtain ⟨F₁, hF₁c', hF₁i', hF₁P₀, hF₁P₁⟩ := exists_stack (s₀ := 1) hP₀ hP₁ hF₀c hF₁c hF₀i hF₁i
    (fun z hz => by
      have : ‖z‖ ≤ a := mem_closedBall_zero_iff.1 hz.1
      have h2 : 2 * ‖z‖ / a ≤ 2 := by rw [div_le_iff₀ ha]; linarith
      simp only
      linarith)
    (fun z hz => by simp only; linarith [(hGi2 z hz).1])
    (fun z hz h => by
      simp only at h
      have h2 : 2 * ‖z‖ / a = 2 := by linarith
      have hn : ‖z‖ = a := by field_simp at h2; linarith
      exact ⟨Or.inl (hball hz.1), fun hb => by rw [mem_ball_zero_iff] at hb; linarith⟩)
    (fun z hz hz' => by
      have h1 : ‖z‖ ≤ a := mem_closedBall_zero_iff.1 hz.1
      have h2 : ¬ ‖z‖ < a := fun h => hz'.2 (mem_ball_zero_iff.2 h)
      have hn : ‖z‖ = a := le_antisymm h1 (not_lt.1 h2)
      have hz0 : z = (a : ℂ) * dir z := by rw [← hn, norm_mul_dir (hne0 z hz)]
      have h3 : Gi z = (dir z, 0) := by rw [hz0, hGia, dir_ofReal_mul ha]
      simp only [h3, hn]
      refine Prod.ext rfl ?_
      simp only
      field_simp
      norm_num)
  obtain ⟨F, hFc, hFi, hFP₀₁, hFP₂⟩ := exists_stack (s₀ := 2) (hP₀.union hP₁) hP₂ hF₁c' hF₂c
    hF₁i' hF₂i
    (fun z hz => by
      rcases hz with hz | hz
      · rw [hF₁P₀ hz]
        have : ‖z‖ ≤ a := mem_closedBall_zero_iff.1 hz.1
        have h2 : 2 * ‖z‖ / a ≤ 2 := by rw [div_le_iff₀ ha]; linarith
        simp only
        linarith
      · rw [hF₁P₁ hz]
        simp only
        linarith [(hGi2 z hz).2])
    (fun z hz => by simp only; linarith [(hGo2 z hz).1])
    (fun z hz h => by
      rcases hz with hz | hz
      · rw [hF₁P₀ hz] at h
        have : ‖z‖ ≤ a := mem_closedBall_zero_iff.1 hz.1
        have h2 : 2 * ‖z‖ / a ≤ 2 := by rw [div_le_iff₀ ha]; linarith
        simp only at h
        linarith
      · rw [hF₁P₁ hz] at h
        simp only at h
        have h1 : (Gi z).2 = 1 := by linarith
        have hmem : Gi z ∈ Gi '' range γ := by rw [hGiJ]; exact ⟨mem_univ _, h1⟩
        obtain ⟨w, hw, hwz⟩ := hmem
        have : w = z := hGii (hJRi hw) hz hwz
        exact hJRo (this ▸ hw))
    (fun z hz hz' => by
      rcases hz with hz | hz
      · exact absurd (hball hz.1) hz'.2
      · have hzJ : z ∈ range γ := hz.1.resolve_left hz'.2
        obtain ⟨ζ, rfl⟩ := hzJ
        rw [hF₁P₁ hz]
        simp only [hGoγ, hGi1]
        refine Prod.ext rfl ?_
        simp only
        norm_num)
  have hAnn : closedBall (0 : ℂ) b \ ball 0 (a / 2) =
      (closedBall (0 : ℂ) a \ ball 0 (a / 2) ∪ (inside (range γ) ∪ range γ) \ ball 0 a) ∪
        closedBall 0 b \ inside (range γ) := by
    ext z
    constructor
    · rintro ⟨hzb, hza⟩
      by_cases h1 : z ∈ closedBall (0 : ℂ) a
      · exact Or.inl (Or.inl ⟨h1, hza⟩)
      · by_cases h2 : z ∈ inside (range γ)
        · exact Or.inl (Or.inr ⟨Or.inl h2, fun h => h1 (ball_subset_closedBall h)⟩)
        · exact Or.inr ⟨hzb, h2⟩
    · rintro ((hz | hz) | hz)
      · exact ⟨closedBall_subset_closedBall hab hz.1, hz.2⟩
      · exact ⟨hinb hz.1, fun h => hz.2 (ball_subset_ball (by linarith) h)⟩
      · exact ⟨hz.1, fun h => hz.2 (hball (ball_subset_closedBall
          (ball_subset_ball (by linarith) h)))⟩
  rw [hAnn]
  have hFJ : ∀ ζ, F (γ ζ) = (φ ζ, 2) := by
    intro ζ
    have h1 := hJRi (mem_range_self ζ)
    rw [hFP₀₁ (Or.inr h1), hF₁P₁ h1]
    simp only [hGi1]
    refine Prod.ext rfl ?_
    simp only
    norm_num
  refine ⟨F, hFc, hFi, ?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, (hz | hz) | hz, rfl⟩
      · rw [hFP₀₁ (Or.inl hz), hF₁P₀ hz]
        have h1 : ‖z‖ ≤ a := mem_closedBall_zero_iff.1 hz.1
        have h2 : a / 2 ≤ ‖z‖ := not_lt.1 fun h => hz.2 (mem_ball_zero_iff.2 h)
        have h3 : 2 * ‖z‖ / a ≤ 2 := by rw [div_le_iff₀ ha]; linarith
        have h4 : 1 ≤ 2 * ‖z‖ / a := by rw [le_div_iff₀ ha]; linarith
        exact ⟨mem_univ _, by simp only; linarith, by simp only; linarith⟩
      · rw [hFP₀₁ (Or.inr hz), hF₁P₁ hz]
        exact ⟨mem_univ _, by simp only; linarith [(hGi2 z hz).1],
          by simp only; linarith [(hGi2 z hz).2]⟩
      · rw [hFP₂ hz]
        exact ⟨mem_univ _, by simp only; linarith [(hGo2 z hz).1],
          by simp only; linarith [(hGo2 z hz).2]⟩
    · rintro ⟨ζ, s⟩ ⟨-, hs0, hs3⟩
      simp only at hs0 hs3
      by_cases hs1 : s ≤ 1
      · have hr : 0 < a * (s + 1) / 2 := by positivity
        have hn : ‖((a * (s + 1) / 2 : ℝ) : ℂ) * ζ‖ = a * (s + 1) / 2 :=
          norm_ofReal_mul_circle hr.le ζ
        have hz : ((a * (s + 1) / 2 : ℝ) : ℂ) * ζ ∈ closedBall (0 : ℂ) a \ ball 0 (a / 2) := by
          refine ⟨?_, ?_⟩
          · rw [mem_closedBall_zero_iff, hn]; nlinarith
          · rw [mem_ball_zero_iff, hn, not_lt]; nlinarith
        refine ⟨_, Or.inl (Or.inl hz), ?_⟩
        rw [hFP₀₁ (Or.inl hz), hF₁P₀ hz]
        simp only [hn, dir_ofReal_mul hr]
        refine Prod.ext rfl ?_
        simp only
        field_simp
        ring
      · by_cases hs2 : s ≤ 2
        · have h : ((ζ, s - 1) : Circle × ℝ) ∈ Gi '' ((inside (range γ) ∪ range γ) \ ball 0 a) := by
            rw [hGiim]; exact ⟨mem_univ _, by simp only; linarith, by simp only; linarith⟩
          obtain ⟨z, hz, hzs⟩ := h
          refine ⟨z, Or.inl (Or.inr hz), ?_⟩
          rw [hFP₀₁ (Or.inr hz), hF₁P₁ hz]
          simp only [hzs]
          refine Prod.ext rfl ?_
          simp only
          ring
        · obtain ⟨ξ, rfl⟩ := hφs ζ
          have h : ((ξ, s - 2) : Circle × ℝ) ∈ Go '' (closedBall 0 b \ inside (range γ)) := by
            rw [hGoim]; exact ⟨mem_univ _, by simp only; linarith, by simp only; linarith⟩
          obtain ⟨z, hz, hzs⟩ := h
          refine ⟨z, Or.inr hz, ?_⟩
          rw [hFP₂ hz]
          simp only [hzs]
          refine Prod.ext rfl ?_
          simp only
          ring
  · intro z hz1 hz2
    have hz : z ∈ closedBall (0 : ℂ) a \ ball 0 (a / 2) :=
      ⟨mem_closedBall_zero_iff.2 hz2, fun h => by rw [mem_ball_zero_iff] at h; linarith⟩
    rw [hFP₀₁ (Or.inl hz), hF₁P₀ hz]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨ζ, rfl⟩, rfl⟩
      rw [hFJ]
      exact ⟨mem_univ _, rfl⟩
    · rintro ⟨ζ, s⟩ ⟨-, hs⟩
      rw [mem_singleton_iff] at hs
      subst hs
      obtain ⟨ξ, rfl⟩ := hφs ζ
      exact ⟨γ ξ, mem_range_self ξ, hFJ ξ⟩
  · intro z hz
    have hzP : z ∈ closedBall 0 b \ inside (range γ) := by
      refine ⟨mem_closedBall_zero_iff.2 hz.le, fun h => ?_⟩
      exact (disjoint_inside_outside _).le_bot
        ⟨h, hout fun hb' => by rw [mem_ball_zero_iff] at hb'; linarith⟩
    have h1 : (Go z).2 = 1 :=
      (hGob ▸ mem_image_of_mem Go (mem_sphere_zero_iff_norm.2 hz) :
        Go z ∈ univ ×ˢ ({1} : Set ℝ)).2
    rw [hFP₂ hzP]
    simp only [h1]
    norm_num

end Foliation

section Slide

open Classical in
/-- The self-map of the plane that, on the set `D`, moves each point along the leaves of a map
`F` into `Circle × ℝ` by applying `μ` to the second coordinate, and fixes every other point. -/
noncomputable def slide (F : ℂ → Circle × ℝ) (D : Set ℂ) (μ : ℝ → ℝ) (z : ℂ) : ℂ :=
  if z ∈ D then Function.invFunOn F D ((F z).1, μ (F z).2) else z

variable {F : ℂ → Circle × ℝ} {D : Set ℂ}

/-- The slide fixes the points outside the set `D`. -/
theorem slide_of_notMem {μ : ℝ → ℝ} {z : ℂ} (hz : z ∉ D) : slide F D μ z = z := if_neg hz

/-- If `F` maps `D` onto `Circle × [0, 3]` and `μ` maps `[0, 3]` into itself, the slide maps `D`
into itself, and in the coordinates given by `F` it applies `μ` to the second coordinate. -/
theorem slide_mem (hT : F '' D = univ ×ˢ Icc 0 3) {μ : ℝ → ℝ}
    (hμ : MapsTo μ (Icc 0 3) (Icc 0 3)) {z : ℂ} (hz : z ∈ D) :
    slide F D μ z ∈ D ∧ F (slide F D μ z) = ((F z).1, μ (F z).2) := by
  have hy : ((F z).1, μ (F z).2) ∈ F '' D := by
    rw [hT]
    exact ⟨mem_univ _, hμ (hT ▸ mem_image_of_mem F hz : F z ∈ univ ×ˢ Icc (0 : ℝ) 3).2⟩
  rw [slide, if_pos hz]
  exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩

/-- Sliding by a map that fixes a level fixes the points of that level. -/
theorem slide_of_eq (hFi : InjOn F D) {μ : ℝ → ℝ} {z : ℂ} (h : μ (F z).2 = (F z).2) :
    slide F D μ z = z := by
  by_cases hz : z ∈ D
  · rw [slide, if_pos hz, h]
    exact hFi.leftInvOn_invFunOn hz
  · exact slide_of_notMem hz

/-- Sliding by `μ` and then by a map `ν` that undoes `μ` on `[0, 3]` gives every point back. -/
theorem slide_slide (hFi : InjOn F D) (hT : F '' D = univ ×ˢ Icc 0 3) {μ ν : ℝ → ℝ}
    (hμ : MapsTo μ (Icc 0 3) (Icc 0 3)) (hνμ : ∀ s ∈ Icc (0 : ℝ) 3, ν (μ s) = s) (z : ℂ) :
    slide F D ν (slide F D μ z) = z := by
  by_cases hz : z ∈ D
  · obtain ⟨h1, h2⟩ := slide_mem hT hμ hz
    have hs : (F z).2 ∈ Icc (0 : ℝ) 3 :=
      (hT ▸ mem_image_of_mem F hz : F z ∈ univ ×ˢ Icc (0 : ℝ) 3).2
    have h3 : slide F D ν (slide F D μ z) =
        Function.invFunOn F D ((F (slide F D μ z)).1, ν (F (slide F D μ z)).2) := if_pos h1
    rw [h3, h2]
    simp only
    rw [hνμ _ hs]
    exact hFi.leftInvOn_invFunOn hz
  · rw [slide_of_notMem hz, slide_of_notMem hz]

/-- Sliding along the leaves by a continuous family of maps of the interval that fix the levels
of the points of `D` in the closed set `C` is jointly continuous, when `D` is compact and `D`
and `C` cover the plane. -/
theorem continuous_slide {P : Type*} [TopologicalSpace P] {μ : P → ℝ → ℝ}
    (hμc : Continuous fun q : P × ℝ => μ q.1 q.2) (hμ : ∀ p, MapsTo (μ p) (Icc 0 3) (Icc 0 3))
    (hD : IsCompact D) (hFc : ContinuousOn F D) (hFi : InjOn F D)
    (hT : F '' D = univ ×ˢ Icc 0 3) {C : Set ℂ} (hC : IsClosed C) (hDC : D ∪ C = univ)
    (hfix : ∀ p, ∀ z ∈ D, z ∈ C → μ p (F z).2 = (F z).2) :
    Continuous fun q : P × ℂ => slide F D (μ q.1) q.2 := by
  rw [← continuousOn_univ]
  have hcover : (univ : Set (P × ℂ)) = (univ ×ˢ D) ∪ (univ ×ˢ C) := by
    rw [← prod_union, hDC, univ_prod_univ]
  rw [hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hD.isClosed)
    (isClosed_univ.prod hC)
  · have hinv : ContinuousOn (Function.invFunOn F D) (F '' D) := continuousOn_invFunOn hD hFc hFi
    have hF2 : ContinuousOn (fun q : P × ℂ => F q.2) (univ ×ˢ D) :=
      hFc.comp continuous_snd.continuousOn fun q hq => hq.2
    have hinner : ContinuousOn (fun q : P × ℂ => ((F q.2).1, μ q.1 (F q.2).2)) (univ ×ˢ D) :=
      (continuous_fst.comp_continuousOn hF2).prodMk
        (hμc.comp_continuousOn
          (continuous_fst.continuousOn.prodMk (continuous_snd.comp_continuousOn hF2)))
    refine (hinv.comp hinner fun q hq => ?_).congr fun q hq => if_pos hq.2
    rw [hT]
    exact ⟨mem_univ _,
      hμ q.1 (hT ▸ mem_image_of_mem F hq.2 : F q.2 ∈ univ ×ˢ Icc (0 : ℝ) 3).2⟩
  · refine continuous_snd.continuousOn.congr fun q hq => ?_
    by_cases hz : q.2 ∈ D
    · exact slide_of_eq hFi (hfix q.1 q.2 hz hq.2)
    · exact slide_of_notMem hz

end Slide

section PowerMaps

/-- The power maps `s ↦ 3 (s / 3) ^ p` of the interval `[0, 3]`. -/
noncomputable def powerMap (p s : ℝ) : ℝ := 3 * (s / 3) ^ p

/-- A power map with non-negative exponent maps the interval `[0, 3]` into itself. -/
theorem mapsTo_powerMap {p : ℝ} (hp : 0 ≤ p) : MapsTo (powerMap p) (Icc 0 3) (Icc 0 3) := by
  intro s hs
  have h0 : 0 ≤ s / 3 := div_nonneg hs.1 (by norm_num)
  have h1 : s / 3 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hs.2
  have h2 : 0 ≤ (s / 3) ^ p := Real.rpow_nonneg h0 p
  have h3 : (s / 3) ^ p ≤ 1 := Real.rpow_le_one h0 h1 hp
  exact ⟨by unfold powerMap; linarith, by unfold powerMap; linarith⟩

/-- The power map with exponent `p⁻¹` undoes the power map with exponent `p ≠ 0` on the
interval `[0, 3]`. -/
theorem powerMap_powerMap {p : ℝ} (hp : p ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 3) :
    powerMap p⁻¹ (powerMap p s) = s := by
  have h0 : 0 ≤ s / 3 := div_nonneg hs.1 (by norm_num)
  unfold powerMap
  rw [mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0), ← Real.rpow_mul h0, mul_inv_cancel₀ hp,
    Real.rpow_one]
  ring

/-- The power map with exponent `1` is the identity. -/
theorem powerMap_one (s : ℝ) : powerMap 1 s = s := by
  unfold powerMap
  rw [Real.rpow_one]
  ring

/-- A power map with non-zero exponent fixes `0`. -/
theorem powerMap_zero {p : ℝ} (hp : p ≠ 0) : powerMap p 0 = 0 := by
  unfold powerMap
  rw [zero_div, Real.zero_rpow hp, mul_zero]

/-- Every power map fixes `3`. -/
theorem powerMap_three (p : ℝ) : powerMap p 3 = 3 := by
  unfold powerMap
  rw [div_self (by norm_num), Real.one_rpow, mul_one]

/-- The power map is jointly continuous in the point and in a parameter on which a positive
exponent depends continuously. -/
theorem continuous_powerMap {P : Type*} [TopologicalSpace P] {e : P → ℝ} (he : Continuous e)
    (hpos : ∀ p, 0 < e p) : Continuous fun q : P × ℝ => powerMap (e q.1) q.2 :=
  continuous_const.mul ((continuous_snd.div_const 3).rpow (he.comp continuous_fst)
    fun q => Or.inr (hpos q.1))

end PowerMaps

section Isotopy

variable {γ : Circle → ℂ}

/-- **A Jordan curve around the origin is ambient isotopic to a round circle.** Let the Jordan
curve parametrised by `γ` go around the closed disc of radius `a` about the origin and lie in the
open disc of radius `b`.  Then there is a continuous family `K t`, `0 ≤ t ≤ 1`, of homeomorphisms
of the plane, starting at the identity and fixing every point outside the annulus
`a / 2 ≤ ‖z‖ ≤ b`, such that `K 1` maps the curve onto the circle of radius `17 a / 18`. -/
theorem exists_isotopy_sphere (hγ : Continuous γ) (hinj : Function.Injective γ) {a b : ℝ}
    (ha : 0 < a) (hball : closedBall (0 : ℂ) a ⊆ inside (range γ)) (hb : range γ ⊆ ball 0 b) :
    ∃ K : unitInterval → ℂ ≃ₜ ℂ, Continuous (fun p : unitInterval × ℂ => K p.1 p.2) ∧
      K 0 = Homeomorph.refl ℂ ∧ K 1 '' range γ = sphere 0 (17 * a / 18) ∧
      ∀ t z, z ∉ closedBall (0 : ℂ) b \ ball 0 (a / 2) → K t z = z := by
  obtain ⟨F, hFc, hFi, hT, hpol, hFJ, hFb⟩ := exists_foliation hγ hinj ha hball hb
  have hD : IsCompact (closedBall (0 : ℂ) b \ ball 0 (a / 2)) :=
    (isCompact_closedBall 0 b).diff isOpen_ball
  have hC : IsClosed (closedBall (0 : ℂ) (a / 2) ∪ (ball 0 b)ᶜ) :=
    isClosed_closedBall.union isOpen_ball.isClosed_compl
  have hDC : closedBall (0 : ℂ) b \ ball 0 (a / 2) ∪ (closedBall (0 : ℂ) (a / 2) ∪ (ball 0 b)ᶜ) =
      univ := by
    ext z
    simp only [mem_union, mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, mem_compl_iff,
      mem_univ, iff_true, not_lt]
    by_cases h1 : ‖z‖ ≤ a / 2
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : ‖z‖ ≤ b
      · exact Or.inl ⟨h2, (not_le.1 h1).le⟩
      · exact Or.inr (Or.inr (not_le.1 h2).le)
  -- the points of the annulus on its two boundary circles are at the levels `0` and `3`
  have hlev : ∀ z ∈ closedBall (0 : ℂ) b \ ball 0 (a / 2),
      z ∈ closedBall (0 : ℂ) (a / 2) ∪ (ball 0 b)ᶜ → (F z).2 = 0 ∨ (F z).2 = 3 := by
    rintro z ⟨hzb, hza⟩ (hz | hz)
    · left
      have h1 : ‖z‖ = a / 2 := le_antisymm (mem_closedBall_zero_iff.1 hz)
        (not_lt.1 fun h => hza (mem_ball_zero_iff.2 h))
      rw [hpol z h1.ge (by linarith), h1]
      simp only
      field_simp
      ring
    · right
      have h1 : ‖z‖ = b := le_antisymm (mem_closedBall_zero_iff.1 hzb)
        (not_lt.1 fun h => hz (mem_ball_zero_iff.2 h))
      exact hFb z h1
  have hpos : ∀ t : unitInterval, 0 < 1 + 2 * (t : ℝ) := fun t => by linarith [t.2.1]
  have hfix : ∀ p : ℝ, p ≠ 0 → ∀ z ∈ closedBall (0 : ℂ) b \ ball 0 (a / 2),
      z ∈ closedBall (0 : ℂ) (a / 2) ∪ (ball 0 b)ᶜ → powerMap p (F z).2 = (F z).2 := by
    intro p hp z hz hz'
    rcases hlev z hz hz' with h | h
    · rw [h, powerMap_zero hp]
    · rw [h, powerMap_three]
  have hcont1 : Continuous fun q : unitInterval × ℂ =>
      slide F (closedBall (0 : ℂ) b \ ball 0 (a / 2)) (powerMap (1 + 2 * (q.1 : ℝ))) q.2 :=
    continuous_slide (μ := fun t : unitInterval => powerMap (1 + 2 * (t : ℝ)))
      (continuous_powerMap (e := fun t : unitInterval => 1 + 2 * (t : ℝ)) (by fun_prop) hpos)
      (fun t => mapsTo_powerMap (hpos t).le) hD hFc hFi hT hC hDC
      fun t => hfix _ (hpos t).ne'
  have hcont2 : Continuous fun q : unitInterval × ℂ =>
      slide F (closedBall (0 : ℂ) b \ ball 0 (a / 2)) (powerMap (1 + 2 * (q.1 : ℝ))⁻¹) q.2 :=
    continuous_slide (μ := fun t : unitInterval => powerMap (1 + 2 * (t : ℝ))⁻¹)
      (continuous_powerMap (e := fun t : unitInterval => (1 + 2 * (t : ℝ))⁻¹)
        (Continuous.inv₀ (by fun_prop) fun t => (hpos t).ne') fun t => inv_pos.2 (hpos t))
      (fun t => mapsTo_powerMap (inv_pos.2 (hpos t)).le) hD hFc hFi hT hC hDC
      fun t => hfix _ (inv_pos.2 (hpos t)).ne'
  refine ⟨fun t =>
    { toFun := slide F (closedBall (0 : ℂ) b \ ball 0 (a / 2)) (powerMap (1 + 2 * (t : ℝ)))
      invFun := slide F (closedBall (0 : ℂ) b \ ball 0 (a / 2)) (powerMap (1 + 2 * (t : ℝ))⁻¹)
      left_inv := slide_slide hFi hT (mapsTo_powerMap (hpos t).le)
        fun s hs => powerMap_powerMap (hpos t).ne' hs
      right_inv := slide_slide hFi hT (mapsTo_powerMap (inv_pos.2 (hpos t)).le) fun s hs => by
        have := powerMap_powerMap (inv_ne_zero (hpos t).ne') hs
        rwa [inv_inv] at this
      continuous_toFun := hcont1.comp (Continuous.prodMk_right t)
      continuous_invFun := hcont2.comp (Continuous.prodMk_right t) },
    hcont1, ?_, ?_, fun t z hz => slide_of_notMem hz⟩
  · ext z
    show slide F _ (powerMap (1 + 2 * ((0 : unitInterval) : ℝ))) z = z
    refine slide_of_eq hFi ?_
    rw [Set.Icc.coe_zero, mul_zero, add_zero, powerMap_one]
  · have hJD : range γ ⊆ closedBall (0 : ℂ) b \ ball 0 (a / 2) := fun z hz =>
      ⟨ball_subset_closedBall (hb hz), fun h =>
        (hball (ball_subset_closedBall (ball_subset_ball (by linarith) h))).1 hz⟩
    have hJ2 : ∀ z ∈ range γ, (F z).2 = 2 := fun z hz =>
      (hFJ ▸ mem_image_of_mem F hz : F z ∈ univ ×ˢ ({2} : Set ℝ)).2
    have h89 : powerMap (1 + 2 * ((1 : unitInterval) : ℝ)) 2 = 8 / 9 := by
      have h3 : (1 : ℝ) + 2 * ((1 : unitInterval) : ℝ) = ((3 : ℕ) : ℝ) := by
        rw [Set.Icc.coe_one]; norm_num
      unfold powerMap
      rw [h3, Real.rpow_natCast]
      norm_num
    have hr : 0 < 17 * a / 18 := by positivity
    -- the points of the round circle of radius `17 a / 18`
    have hround : ∀ ζ : Circle, ((17 * a / 18 : ℝ) : ℂ) * ζ ∈
        closedBall (0 : ℂ) b \ ball 0 (a / 2) ∧
        F (((17 * a / 18 : ℝ) : ℂ) * ζ) = (ζ, 8 / 9) := by
      intro ζ
      have hn : ‖((17 * a / 18 : ℝ) : ℂ) * ζ‖ = 17 * a / 18 := norm_ofReal_mul_circle hr.le ζ
      have hab : a ≤ b := by
        have h1 : (a : ℂ) ∈ closedBall (0 : ℂ) a := by
          rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg ha.le]
        by_contra hcon
        have h2 : (a : ℂ) ∈ (ball (0 : ℂ) b)ᶜ := by
          rw [mem_compl_iff, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ha.le]
          linarith
        exact (disjoint_inside_outside _).le_bot
          ⟨hball h1, compl_closedBall_subset_outside (hb.trans ball_subset_closedBall)
            fun h3 => by
              rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg ha.le] at h3
              linarith⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, hn]; linarith
      · rw [mem_ball_zero_iff, hn]; linarith
      · rw [hpol _ (by rw [hn]; linarith) (by rw [hn]; linarith), hn, dir_ofReal_mul hr]
        refine Prod.ext rfl ?_
        simp only
        field_simp
        norm_num
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨h1, h2⟩ := slide_mem hT (mapsTo_powerMap (hpos 1).le) (hJD hz)
      rw [hJ2 z hz, h89] at h2
      obtain ⟨h3, h4⟩ := hround (F z).1
      have : slide F (closedBall (0 : ℂ) b \ ball 0 (a / 2))
          (powerMap (1 + 2 * ((1 : unitInterval) : ℝ))) z = ((17 * a / 18 : ℝ) : ℂ) * (F z).1 :=
        hFi h1 h3 (h2.trans h4.symm)
      show slide F _ _ z ∈ sphere (0 : ℂ) (17 * a / 18)
      rw [this, mem_sphere_zero_iff_norm, norm_ofReal_mul_circle hr.le]
    · intro w hw
      rw [mem_sphere_zero_iff_norm] at hw
      have hw0 : w ≠ 0 := fun h => hr.ne' (by rw [← hw, h, norm_zero])
      have hwd : w = ((17 * a / 18 : ℝ) : ℂ) * dir w := by rw [← hw, norm_mul_dir hw0]
      obtain ⟨h3, h4⟩ := hround (dir w)
      rw [← hwd] at h3 h4
      have hmem : ((dir w, 2) : Circle × ℝ) ∈ F '' range γ := by
        rw [hFJ]; exact ⟨mem_univ _, rfl⟩
      obtain ⟨z, hz, hzw⟩ := hmem
      obtain ⟨h1, h2⟩ := slide_mem hT (mapsTo_powerMap (hpos 1).le) (hJD hz)
      rw [hzw] at h2
      simp only at h2
      rw [h89] at h2
      exact ⟨z, hz, hFi h1 h3 (h2.trans h4.symm)⟩

end Isotopy

end Jordan
