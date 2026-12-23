/-
A boundary circle of pants is null homotopic when the other two are.
-/
import Canon.Lemmas.FloerAnalysis.HS.PantsDisc
import Canon.Lemmas.Topology.DiscCone

/-!
# Pants and null homotopic circles

When two boundary circles of smooth pants are null homotopic after a map of a set that holds the
pants, discs fill both holes, and the pants with these discs make the third circle null
homotopic.

## Main results

* `FloerTheory.BorderedUniqueness.Nice.nullhomotopic_of_pants`.
-/

open scoped Manifold ContDiff
open Set Function Topology FloerAnalysis.HS

noncomputable section

namespace FloerTheory.BorderedUniqueness.Nice

/-- A loop in the image of an embedded circle runs along it. -/
theorem exists_eq_comp_of_range_subset {X : Type*} [TopologicalSpace X] {γ δ : C(Circle, X)}
    (hγ : IsEmbedding γ) (h : range δ ⊆ range γ) : ∃ f : C(Circle, Circle), δ = γ.comp f := by
  refine ⟨⟨fun u => hγ.toHomeomorph.symm ⟨δ u, h (mem_range_self u)⟩,
    hγ.toHomeomorph.symm.continuous.comp (δ.continuous.subtype_mk _)⟩, ?_⟩
  ext u
  exact (congrArg Subtype.val (hγ.toHomeomorph.apply_symm_apply ⟨δ u, h (mem_range_self u)⟩)).symm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Pants between null homotopic circles.**  When two boundary circles of pants in a set are
null homotopic after a map of the set, so is the third. -/
theorem nullhomotopic_of_pants {U : Set ℂ} {P : ℂ → S} (hU : IsOpen U)
    (hsub : Manifold3.discWithHoles 2 ⊆ U) (hinj : InjOn P U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hd : ∀ ζ ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ)) {X : Set S}
    (hX : P '' Manifold3.discWithHoles 2 ⊆ X) {T : Type*} [TopologicalSpace T] (Θ : C(X, T))
    {γ₀ γ₁ γ₂ : C(Circle, X)} (he₀ : IsEmbedding γ₀) (he₁ : IsEmbedding γ₁)
    (hbd : ({P '' Metric.sphere 0 3, P '' Metric.sphere 0 (1 / 4),
      P '' Metric.sphere 1 (1 / 4)} : Set (Set S)) =
        {Subtype.val '' range γ₀, Subtype.val '' range γ₁, Subtype.val '' range γ₂})
    (h₀ : (Θ.comp γ₀).Nullhomotopic) (h₁ : (Θ.comp γ₁).Nullhomotopic) :
    (Θ.comp γ₂).Nullhomotopic := by
  classical
  obtain ⟨p, ψ, O, hψ, hpO, himg, hout, hold, hkept⟩ := exists_pantsDisc hU hsub hinj hP hd hbd
  obtain ⟨hl, hol, hor, hk, hkr⟩ :=
    And.intro p.outLeft_lt (And.intro p.old_lt (And.intro p.oldRight_lt
      (And.intro p.kept_lt p.keptRight_lt)))
  have hψX : ∀ z ∈ p.pants, ψ z ∈ X := fun z hz => hX (himg ▸ mem_image_of_mem ψ hz)
  let Ψ : C(p.pants, X) := ⟨fun z => ⟨ψ z, hψX z z.2⟩,
    ((hψ.contMDiffOn.continuousOn.mono hpO).domRestrict).subtype_mk _⟩
  -- the boundary circles in the plane
  have hval : ∀ x y t : ℝ, roundForm x y (t : ℂ) = (t - x) * (t - y) := fun x y t => by
    simp [roundForm_eq]
  have hbetween : ∀ {a c x y : ℝ} {z : ℂ}, a ≤ c → roundForm a c z = 0 →
      min ((a - x) * (a - y)) ((c - x) * (c - y)) ≤ roundForm x y z ∧
        roundForm x y z ≤ max ((a - x) * (a - y)) ((c - x) * (c - y)) := fun hac hz => by
    simpa [hval, uIcc, mem_Icc] using roundForm_mem_uIcc hac hz
  have hrim : ∀ z, roundForm p.outLeft p.outRight z = 0 ∨ roundForm p.oldLeft p.oldRight z = 0 ∨
      roundForm p.keptLeft p.keptRight z = 0 → z ∈ p.pants := by
    intro z hz
    rcases hz with hz | hz | hz
    · exact ⟨hz.le, (le_min (by nlinarith) (by nlinarith)).trans (hbetween (by linarith) hz).1,
        (le_min (by nlinarith) (by nlinarith)).trans (hbetween (by linarith) hz).1⟩
    · exact ⟨(hbetween hol.le hz).2.trans (max_le (by nlinarith) (by nlinarith)), hz.ge,
        (le_min (by nlinarith) (by nlinarith)).trans (hbetween hol.le hz).1⟩
    · exact ⟨(hbetween hk.le hz).2.trans (max_le (by nlinarith) (by nlinarith)),
        (le_min (by nlinarith) (by nlinarith)).trans (hbetween hk.le hz).1, hz.ge⟩
  -- a hole with null homotopic rim is filled
  have hfill : ∀ {a c : ℝ} (γ : C(Circle, X)), a < c → IsEmbedding γ → roundCircle a c ⊆ p.pants →
      ψ '' roundCircle a c = Subtype.val '' range γ → (Θ.comp γ).Nullhomotopic →
      ∃ g : ℂ → T, ContinuousOn g {z | roundForm a c z ≤ 0} ∧
        ∀ (z : ℂ) (hz : z ∈ p.pants), roundForm a c z = 0 → g z = Θ (Ψ ⟨z, hz⟩) := by
    intro a c γ hac he hsub hγ hnull
    have hrc : ∀ u, roundCurve a c u ∈ p.pants := fun u => hsub (roundForm_roundCurve a c u)
    let δ : C(Circle, X) := Ψ.comp ⟨fun u => ⟨roundCurve a c u, hrc u⟩,
      (Continuous.subtype_mk (by unfold roundCurve; fun_prop) _)⟩
    obtain ⟨f, hf⟩ := exists_eq_comp_of_range_subset (δ := δ) he <| by
      rintro x ⟨u, rfl⟩
      have : (δ u : S) ∈ Subtype.val '' range γ :=
        hγ ▸ mem_image_of_mem ψ (roundForm_roundCurve a c u)
      obtain ⟨y, hy, hyx⟩ := this
      exact (Subtype.ext hyx : y = δ u) ▸ hy
    obtain ⟨G, hG⟩ := Circle.exists_extension_closedBall_of_nullhomotopic (hnull.comp_left f)
    have hr : (0 : ℝ) < (c - a) / 2 := by linarith
    let s : ℂ → ℂ := fun z => (z - ((a + c) / 2 : ℝ)) / ((c - a) / 2 : ℝ)
    have hs : ∀ z, roundForm a c z ≤ 0 → s z ∈ Metric.closedBall (0 : ℂ) 1 := fun z hz => by
      rw [roundForm_eq_norm, sub_nonpos, sq_le_sq₀ (norm_nonneg _) hr.le] at hz
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact div_le_one_of_le₀ hz hr.le
    refine ⟨fun z => if h : s z ∈ Metric.closedBall (0 : ℂ) 1 then G ⟨s z, h⟩ else G ⟨0, by simp⟩,
      continuousOn_iff_continuous_domRestrict.2 ?_, fun z hz h0 => ?_⟩
    · have e : (fun z : {z | roundForm a c z ≤ 0} => G ⟨s z, hs z z.2⟩) = domRestrict _
          (fun z => if h : s z ∈ Metric.closedBall (0 : ℂ) 1 then G ⟨s z, h⟩
            else G ⟨0, by simp⟩) := funext fun z => by
        simp [domRestrict, hs z z.2]
      rw [← e]
      exact G.continuous.comp (Continuous.subtype_mk (by simp only [s]; fun_prop) _)
    · obtain ⟨u, rfl⟩ : z ∈ range (roundCurve a c) := (range_roundCurve hac).symm ▸ h0
      have hsu : s (roundCurve a c u) = u := by
        simp only [s, roundCurve, add_sub_cancel_left]
        exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')
      show (if h : _ then _ else _) = _
      rw [dif_pos (hs _ h0.le)]
      refine (congrArg G (show (⟨_, hs _ h0.le⟩ : Metric.closedBall (0 : ℂ) 1) =
        Circle.toClosedBall u from Subtype.ext hsu)).trans ((hG u).trans ?_)
      exact congrArg Θ (DFunLike.congr_fun hf u).symm
  obtain ⟨g₀, hg₀, he₀'⟩ := hfill γ₀ hk he₀ (fun z hz => hrim z (.inr (.inr hz))) hkept h₀
  obtain ⟨g₁, hg₁, he₁'⟩ := hfill γ₁ hol he₁ (fun z hz => hrim z (.inr (.inl hz))) hold h₁
  -- the pants with both fillings
  let f : ℂ → T := fun z => if h : z ∈ p.pants then Θ (Ψ ⟨z, h⟩) else
    if roundForm p.keptLeft p.keptRight z ≤ 0 then g₀ z else g₁ z
  have hfp : ContinuousOn f p.pants := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (Θ.continuous.comp Ψ.continuous).congr fun z => by simp [f, domRestrict, z.2]
  have hside : ∀ z, roundForm p.oldLeft p.oldRight z ≤ 0 →
      ¬ roundForm p.keptLeft p.keptRight z ≤ 0 := fun z h h' => by
    rw [roundForm_eq] at h h'
    have h1 : z.re ≤ p.oldRight := by nlinarith [sq_nonneg z.im]
    have h2 : p.keptLeft ≤ z.re := by nlinarith [sq_nonneg z.im]
    linarith
  have hf₀ : ContinuousOn f {z | roundForm p.keptLeft p.keptRight z ≤ 0} := hg₀.congr fun z hz => by
    simp only [f]
    split
    · next h => exact (he₀' z h (le_antisymm hz h.2.2)).symm
    · exact if_pos hz
  have hf₁ : ContinuousOn f {z | roundForm p.oldLeft p.oldRight z ≤ 0} := hg₁.congr fun z hz => by
    simp only [f]
    split
    · next h => exact (he₁' z h (le_antisymm hz h.2.1)).symm
    · exact if_neg (hside z hz)
  have hclosed : ∀ a c : ℝ, IsClosed {z | roundForm a c z ≤ 0} := fun a c =>
    isClosed_le (by unfold roundForm; fun_prop) continuous_const
  have hpc : IsClosed p.pants := by
    have e : p.pants = {z | roundForm p.outLeft p.outRight z ≤ 0} ∩
        ({z | 0 ≤ roundForm p.oldLeft p.oldRight z} ∩
          {z | 0 ≤ roundForm p.keptLeft p.keptRight z}) := rfl
    rw [e]
    exact (hclosed _ _).inter ((isClosed_le continuous_const (by unfold roundForm; fun_prop)).inter
      (isClosed_le continuous_const (by unfold roundForm; fun_prop)))
  have hD : {z | roundForm p.outLeft p.outRight z ≤ 0} ⊆ p.pants ∪
      ({z | roundForm p.keptLeft p.keptRight z ≤ 0} ∪
        {z | roundForm p.oldLeft p.oldRight z ≤ 0}) := fun z hz => by
    by_cases h : roundForm p.keptLeft p.keptRight z ≤ 0
    · exact .inr (.inl h)
    by_cases h' : roundForm p.oldLeft p.oldRight z ≤ 0
    exacts [.inr (.inr h'), .inl ⟨hz, (not_le.1 h').le, (not_le.1 h).le⟩]
  have hfD := (hfp.union_of_isClosed (hf₀.union_of_isClosed hf₁ (hclosed _ _) (hclosed _ _)) hpc
    ((hclosed _ _).union (hclosed _ _))).mono hD
  -- the outer circle shrinks in the filled disc
  have hlr : p.outLeft < p.outRight := by linarith
  set r := (p.outRight - p.outLeft) / 2
  have hr : 0 ≤ r := by simp only [r]; linarith
  let k : unitInterval × Circle → ℂ := fun q =>
    ((p.outLeft + p.outRight) / 2 : ℝ) + ((1 - (q.1 : ℝ)) * r : ℝ) * (q.2 : ℂ)
  have hkD : ∀ q, roundForm p.outLeft p.outRight (k q) ≤ 0 := fun q => by
    rw [roundForm_eq_norm, sub_nonpos]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simp only [k, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith [q.1.2.2] : (0 : ℝ) ≤ 1 - q.1), abs_of_nonneg hr]
    exact mul_le_of_le_one_left hr (by linarith [q.1.2.1])
  have hk0 : ∀ u, k (0, u) = roundCurve p.outLeft p.outRight u := fun u => by
    simp [k, roundCurve, r]
  have houtp : ∀ u, roundCurve p.outLeft p.outRight u ∈ p.pants := fun u =>
    hrim _ (.inl (roundForm_roundCurve _ _ u))
  let δ : C(Circle, X) := Ψ.comp ⟨fun u => ⟨roundCurve p.outLeft p.outRight u, houtp u⟩,
    Continuous.subtype_mk (by unfold roundCurve; fun_prop) _⟩
  have hδ : (Θ.comp δ).Nullhomotopic := by
    refine ⟨f (((p.outLeft + p.outRight) / 2 : ℝ) : ℂ), ⟨?_⟩⟩
    refine
      { toContinuousMap := ⟨fun q => f (k q),
          hfD.comp_continuous (by simp only [k]; fun_prop) hkD⟩
        map_zero_left := fun u => ?_
        map_one_left := fun u => by simp [k] }
    show f (k (0, u)) = Θ (δ u)
    rw [hk0]
    exact dif_pos (houtp u)
  obtain ⟨φ, hφ⟩ := exists_eq_comp_of_range_subset (δ := γ₂) (γ := δ) (by
      refine (Continuous.isClosedEmbedding δ.continuous fun u v huv => ?_).isEmbedding
      have h := hψ.injOn (hpO (houtp u)) (hpO (houtp v)) (congrArg Subtype.val huv)
      simp only [roundCurve, add_right_inj, mul_eq_mul_left_iff, Complex.ofReal_eq_zero] at h
      exact Circle.ext (h.resolve_right (by linarith))) <| by
    rintro x ⟨u, rfl⟩
    obtain ⟨z, hz, he⟩ : (γ₂ u : S) ∈ ψ '' roundCircle p.outLeft p.outRight :=
      hout.symm ▸ mem_image_of_mem _ (mem_range_self u)
    obtain ⟨w, rfl⟩ : z ∈ range (roundCurve p.outLeft p.outRight) :=
      (range_roundCurve hlr).symm ▸ hz
    exact ⟨w, Subtype.ext he⟩
  rw [hφ]
  exact hδ.comp_left φ

end FloerTheory.BorderedUniqueness.Nice

end
