/-
The surface of a region which grows or shrinks.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.StrandProfile
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Surfaces

/-!
# Growing regions are surfaces

Two links differ over a plane in a chart of a 3-manifold, where they bound a smaller and a larger
region.  The surface of this change is smooth and has no closed components.

## Main results

* `FurtherProofs.SingularCube.IsChartOff.isSurface`: surfaces over a plane in a chart whose
  function increases or decreases with the time.
* `FurtherProofs.SingularCube.IsChange.isSurface`: the surface of a change.
-/

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {U L₀ : Set Y} {κ : ℂ × ℝ → Y}

/-- The product of the line with a submanifold. -/
theorem IsSubmanifoldAt.of_snd {D : Set (ℝ × Y)} {L : Set Y} {p : ℝ × Y}
    (hL : IsSubmanifoldAt (𝓡 3) L p.2) (hD : ∀ᶠ x in 𝓝 p, x ∈ D ↔ x.2 ∈ L) :
    IsSubmanifoldAt (𝓘(ℝ, ℝ).prod (𝓡 3)) D p := by
  obtain ⟨g, hg, hg'⟩ := hL
  refine ⟨g ∘ Prod.snd, ?_, fun hp => ?_⟩
  · filter_upwards [hD, continuous_snd.continuousAt.eventually hg] with x hx hx'
    exact ⟨hx'.1.comp x contMDiffAt_snd, hx.trans hx'.2⟩
  · have h := hg' (hD.self_of_nhds.1 hp)
    have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) g p.2 :=
      hg.self_of_nhds.1.mdifferentiableAt (by simp)
    rw [mfderiv_comp p h1 mdifferentiableAt_snd, mfderiv_snd]
    intro c
    obtain ⟨v, hv⟩ := h c
    exact ⟨(0, v), hv⟩

/-- Simple zeros of a function on the product of the line with a plane in a chart. -/
theorem IsChartOff.isSubmanifoldAt (hκ : IsChartOff U κ) {F : ℝ × ℂ → ℝ} (hF : ContDiff ℝ ∞ F)
    {D : Set (ℝ × Y)} (hD : ∀ t q, (t, κ q) ∈ D ↔ F (t, q.1) = 0 ∧ q.2 = 0) {t : ℝ} {q : ℂ × ℝ}
    (h : F (t, q.1) = 0 → fderiv ℝ F (t, q.1) ≠ 0) :
    IsSubmanifoldAt (𝓘(ℝ, ℝ).prod (𝓡 3)) D (t, κ q) := by
  have hq := hκ.isLocalDiffeomorph q
  have hq' : IsOpen hq.localInverse.source := hq.localInverse_open_source
  let A : ℝ × (ℂ × ℝ) →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.id ℝ ℝ).prodMap (.fst ℝ ℂ ℝ)
  let B : ℝ × (ℂ × ℝ) →L[ℝ] ℂ :=
    ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (.snd ℝ ℝ (ℂ × ℝ))).smulRight Complex.I
  let G : ℝ × (ℂ × ℝ) → ℂ := fun x => F (A x) + B x
  have hG : ContDiff ℝ ∞ G :=
    (Complex.ofRealCLM.contDiff.comp (hF.comp A.contDiff)).add B.contDiff
  have hs : ∀ᶠ x : ℝ × Y in 𝓝 (t, κ q), x.2 ∈ hq.localInverse.source :=
    continuous_snd.continuousAt.eventually (hq'.mem_nhds hq.localInverse_mem_source)
  have hg : ∀ᶠ x : ℝ × Y in 𝓝 (t, κ q), ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      (fun x : ℝ × Y => G (x.1, hq.localInverse x.2)) x := by
    filter_upwards [hs] with x hx
    have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ hq.localInverse x.2 :=
      (hq.contmdiffOn_localInverse x.2 hx).contMDiffAt (hq'.mem_nhds hx)
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (ℂ × ℝ)) ∞
        (fun x : ℝ × Y => (x.1, hq.localInverse x.2)) x :=
      contMDiffAt_fst.prodMk_space (h1.comp x contMDiffAt_snd)
    exact hG.contMDiff.contMDiffAt.comp x h2
  refine ⟨fun x => G (x.1, hq.localInverse x.2), ?_, fun hp => ?_⟩
  · filter_upwards [hs, hg] with x hx hx'
    refine ⟨hx', ?_⟩
    have h1 : x = (x.1, κ (hq.localInverse x.2)) := by
      rw [hq.localInverse_right_inv hx]
    conv_lhs => rw [h1]
    rw [hD, Complex.ext_iff]
    simp [G, A, B]
  · have h1 : (fun x : ℝ × Y => G (x.1, hq.localInverse x.2)) ∘ (fun x => (x.1, κ x.2))
        =ᶠ[𝓝 (t, q)] G := by
      have h2 : ∀ᶠ x : ℝ × (ℂ × ℝ) in 𝓝 (t, q), (hq.localInverse ∘ κ) x.2 = id x.2 :=
        (continuous_snd.tendsto (t, q)).eventually hq.localInverse_eventuallyEq_left
      filter_upwards [h2] with x hx
      simp only [Function.comp_apply, id_eq] at hx ⊢
      rw [hx]
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × (ℂ × ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (fun x : ℝ × (ℂ × ℝ) => (x.1, κ x.2)) (t, q) := by
      refine MDifferentiableAt.prodMk ?_ ?_
      · exact differentiableAt_fst.mdifferentiableAt
      · exact (hq.mdifferentiableAt (by simp)).comp (t, q)
          (I' := 𝓘(ℝ, ℂ × ℝ)) differentiableAt_snd.mdifferentiableAt
    have h3 := h1.mfderiv_eq (I := 𝓘(ℝ, ℝ × (ℂ × ℝ))) (I' := 𝓘(ℝ, ℂ))
    rw [mfderiv_comp (t, q) (hg.self_of_nhds.mdifferentiableAt (by simp)) h2,
      mfderiv_eq_fderiv] at h3
    have h4 : Surjective (fderiv ℝ G (t, q)) := by
      obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ F (t, q.1) w = 1 := by
        obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 (h ((hD t q).1 hp).1)
        exact ⟨(fderiv ℝ F (t, q.1) w)⁻¹ • w, by simpa using inv_mul_cancel₀ hw⟩
      have h5 : HasFDerivAt G (Complex.ofRealCLM.comp ((fderiv ℝ F (t, q.1)).comp A) + B) (t, q) :=
        (Complex.ofRealCLM.hasFDerivAt.comp (t, q)
          ((hF.differentiable (by simp) _).hasFDerivAt.comp (t, q) A.hasFDerivAt)).add
          B.hasFDerivAt
      intro c
      have h6 : fderiv ℝ F (t, q.1) (A (c.re • w.1, c.re • w.2, c.im)) = c.re := by
        rw [show A (c.re • w.1, c.re • w.2, c.im) = c.re • w from rfl, map_smul, hw, smul_eq_mul,
          mul_one]
      refine ⟨(c.re • w.1, c.re • w.2, c.im), ?_⟩
      rw [h5.fderiv]
      change ((fderiv ℝ F (t, q.1) (A (c.re • w.1, c.re • w.2, c.im)) : ℝ) : ℂ) + B _ = c
      rw [h6]
      simp [B]
    intro c
    obtain ⟨v, hv⟩ := h4 c
    refine ⟨mfderiv 𝓘(ℝ, ℝ × (ℂ × ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (fun x : ℝ × (ℂ × ℝ) => (x.1, κ x.2)) (t, q) v, ?_⟩
    rw [← hv, ← h3]
    rfl

/-- Two closed sets which are disjoint over a segment of the line. -/
private theorem mem_of_segment {X : Type*} [TopologicalSpace X] {A B : Set (ℝ × X)}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) {s t : ℝ} {y : X}
    (h : ∀ r ∈ uIcc s t, (r, y) ∈ A ∪ B) (hs : (s, y) ∈ A) : (t, y) ∈ A := by
  have hc : Continuous fun r : ℝ => (r, y) := by fun_prop
  have h1 := isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_uIcc (a := s) (b := t)) _ _ (hA.preimage hc) (hB.preimage hc) h (by
      ext r
      simpa using fun _ h2 h3 => hAB.le_bot ⟨h2, h3⟩)
  rcases h1 with h1 | h1
  · exact h1 right_mem_uIcc
  · exact (hAB.le_bot ⟨hs, h1 left_mem_uIcc⟩).elim

/-- The zeros of a function on the product of the line with the plane, which increases with the time
and stands still far away, have no closed components between two times. -/
private theorem eq_empty_of_monotone {F : ℝ × ℂ → ℝ} (hF : Continuous F) {a b : ℝ}
    (hm : ∀ z, Monotone fun t => F (t, z))
    (hc : ∀ᶠ z in cocompact ℂ, ∀ t, F (t, z) = 0 ↔ F (a, z) = 0) {A B : Set (ℝ × ℂ)}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (h : ∀ x : ℝ × ℂ, x.1 ∈ Icc a b → F x = 0 → x ∈ A ∪ B)
    (hA' : ∀ x ∈ A, x.1 ∈ Ioo a b ∧ F x = 0) (hB' : ∀ x ∈ B, F x = 0) : A = ∅ := by
  have h1 : ∀ {s t : ℝ} {z : ℂ}, (s, z) ∈ A → t ∈ Icc a b → F (t, z) = 0 → (t, z) ∈ A := by
    intro s t z hs ht ht'
    refine mem_of_segment hA hB hAB (fun r hr => h (r, z) ?_ ?_) hs
    · exact uIcc_subset_Icc (Ioo_subset_Icc_self (hA' _ hs).1) ht hr
    · have h2 := (hm z).image_uIcc_subset (mem_image_of_mem _ hr)
      simpa [(hA' _ hs).2, ht'] using h2
  have h2 : ∀ {s : ℝ} {z : ℂ}, (s, z) ∈ A → F (a, z) < 0 ∧ 0 < F (b, z) := by
    intro s z hs
    obtain ⟨h3, h4⟩ := hA' _ hs
    have hab : a ≤ b := (h3.1.trans h3.2).le
    refine ⟨lt_of_le_of_ne (h4 ▸ hm z h3.1.le) fun h5 => ?_,
      lt_of_le_of_ne (h4 ▸ hm z h3.2.le) fun h5 => ?_⟩
    · exact (hA' _ (h1 hs (left_mem_Icc.2 hab) h5)).1.1.false
    · exact (hA' _ (h1 hs (right_mem_Icc.2 hab) h5.symm)).1.2.false
  obtain ⟨C, hC, hC'⟩ := mem_cocompact.1 hc
  have h3 : IsCompact (Prod.snd '' A) := by
    have hC2 : IsCompact (Icc a b ×ˢ C) := isCompact_Icc.prod hC
    refine (hC2.of_isClosed_subset hA fun x hx => ⟨Ioo_subset_Icc_self (hA' x hx).1, ?_⟩).image
      continuous_snd
    by_contra h4
    exact (h2 hx).1.ne ((hC' h4 x.1).1 (hA' x hx).2)
  have h4 : IsOpen (Prod.snd '' A) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨⟨s, z⟩, hs, rfl⟩
    have h5 : ∀ᶠ w in 𝓝 z, ∀ r ∈ Icc a b, (r, w) ∉ B := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
      refine (hB.isOpen_compl.preimage continuous_swap).mem_nhds fun h6 => ?_
      exact hAB.le_bot ⟨h1 hs hr (hB' _ h6), h6⟩
    have h6 : ∀ᶠ w in 𝓝 z, F (a, w) < 0 ∧ 0 < F (b, w) :=
      (((by fun_prop : Continuous fun w => F (a, w)).tendsto z).eventually_lt_const (h2 hs).1).and
        (((by fun_prop : Continuous fun w => F (b, w)).tendsto z).eventually_const_lt (h2 hs).2)
    filter_upwards [h5, h6] with w hw hw'
    have hab : a ≤ b := ((hA' _ hs).1.1.trans (hA' _ hs).1.2).le
    obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc hab
      (by fun_prop : Continuous fun r => F (r, w)).continuousOn ⟨hw'.1.le, hw'.2.le⟩
    exact ⟨(r, w), (h (r, w) hr hr').resolve_right (hw r hr), rfl⟩
  by_contra h5
  have h6 := IsClopen.eq_univ ⟨h3.isClosed, h4⟩ ((nonempty_iff_ne_empty.2 h5).image Prod.snd)
  exact noncompact_univ ℂ (h6 ▸ h3)

/-- **Growing and shrinking regions.**  A set in the product of the line with a 3-manifold is the
product with a link off a chart, and in the chart it is given by a function on the product of the
line with a plane, which increases or decreases with the time, has simple zeros and stands still far
away.  Then it is a surface. -/
theorem IsChartOff.isSurface [T2Space Y] (hκ : IsChartOff U κ) {F : ℝ × ℂ → ℝ}
    (hF : ContDiff ℝ ∞ F) {a b : ℝ} (hab : a < b)
    (hF0 : ∀ t ∈ Icc a b, ∀ z, F (t, z) = 0 → fderiv ℝ F (t, z) ≠ 0)
    (hm : (∀ z, Monotone fun t => F (t, z)) ∨ ∀ z, Antitone fun t => F (t, z))
    (hc : ∀ᶠ z in cocompact ℂ, ∀ t, F (t, z) = 0 ↔ F (a, z) = 0)
    (ha : ∀ᶠ t in 𝓝 a, ∀ z, F (t, z) = 0 ↔ F (a, z) = 0)
    (hb : ∀ᶠ t in 𝓝 b, ∀ z, F (t, z) = 0 ↔ F (b, z) = 0) {D : Set (ℝ × Y)} {L L' : Set Y}
    (hD : ∀ t q, (t, κ q) ∈ D ↔ F (t, q.1) = 0 ∧ q.2 = 0)
    (hL : ∀ q, κ q ∈ L ↔ F (a, q.1) = 0 ∧ q.2 = 0) (hL' : ∀ q, κ q ∈ L' ↔ F (b, q.1) = 0 ∧ q.2 = 0)
    (hDL : ∀ t, ∀ y ∉ range κ, (t, y) ∈ D ↔ y ∈ L) (hLL' : ∀ y ∉ range κ, y ∈ L ↔ y ∈ L')
    (hLs : ∀ y, IsSubmanifoldAt (𝓡 3) L y) (hU : ∀ y ∈ U, y ∈ L ↔ y ∈ L₀) :
    IsSurface U L₀ D a b L L' where
  lt := hab
  isSubmanifoldAt {p} hp := by
    obtain ⟨C, hC, hC'⟩ := mem_cocompact.1 hc
    have h1 : Continuous κ := hκ.isLocalDiffeomorph.contMDiff.continuous
    have h2 : IsClosed (κ '' (C ×ˢ {0})) := ((hC.prod isCompact_singleton).image h1).isClosed
    by_cases h3 : p.2 ∈ κ '' (C ×ˢ {0})
    · obtain ⟨q, -, hq⟩ := h3
      have h4 := hκ.isSubmanifoldAt hF hD (t := p.1) (q := q) (hF0 p.1 hp q.1)
      rwa [hq] at h4
    · refine IsSubmanifoldAt.of_snd (hLs p.2) ?_
      filter_upwards [(h2.isOpen_compl.preimage continuous_snd).mem_nhds h3] with x hx
      by_cases h4 : x.2 ∈ range κ
      · obtain ⟨q, hq⟩ := h4
        rw [show x = (x.1, κ q) from Prod.ext rfl hq.symm, hD, hL]
        refine and_congr_left fun h5 => hC' (fun h6 => hx ⟨q, ⟨h6, h5⟩, hq⟩) x.1
      · exact hDL x.1 x.2 h4
  mem_iff {p} _ hp' := by
    have h1 : p.2 ∉ range κ := fun h => hκ.disjoint.le_bot ⟨h, hp'⟩
    exact (hDL p.1 p.2 h1).trans (hU p.2 hp')
  eventually_left := by
    filter_upwards [ha] with t ht y
    by_cases h4 : y ∈ range κ
    · obtain ⟨q, rfl⟩ := h4
      rw [hD, hL, ht]
    · exact hDL t y h4
  eventually_right := by
    filter_upwards [hb] with t ht y
    by_cases h4 : y ∈ range κ
    · obtain ⟨q, rfl⟩ := h4
      rw [hD, hL', ht]
    · exact (hDL t y h4).trans (hLL' y h4)
  eq_empty {A} hA hB hA' := by
    have h1 : Continuous fun x : ℝ × ℂ => (x.1, κ (x.2, 0)) :=
      continuous_fst.prodMk (hκ.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop))
    have h2 : ∀ G : ℝ × ℂ → ℝ, Continuous G → (∀ x, G x = 0 ↔ F x = 0) →
        (∀ z, Monotone fun t => G (t, z)) → (fun x : ℝ × ℂ => (x.1, κ (x.2, 0))) ⁻¹' A = ∅ := by
      refine fun G hG hGF hGm => eq_empty_of_monotone hG hGm (by simpa only [hGF] using hc)
        (hA.preimage h1) (hB.preimage h1) (disjoint_sdiff_right.preimage _) (fun x hx hx' => ?_)
        (fun x hx => ⟨(hA' hx).2.1, (hGF x).2 ((hD x.1 (x.2, 0)).1 (hA' hx).1).1⟩)
        fun x hx => (hGF x).2 ((hD x.1 (x.2, 0)).1 hx.1.1).1
      by_cases h3 : (x.1, κ (x.2, 0)) ∈ A
      · exact Or.inl h3
      · exact Or.inr ⟨⟨(hD x.1 (x.2, 0)).2 ⟨(hGF x).1 hx', rfl⟩, hx, mem_univ _⟩, h3⟩
    have h5 : (fun x : ℝ × ℂ => (x.1, κ (x.2, 0))) ⁻¹' A = ∅ := by
      rcases hm with hm | hm
      · exact h2 F hF.continuous (fun x => Iff.rfl) hm
      · exact h2 (fun x => -F x) hF.continuous.neg (fun x => neg_eq_zero) fun z => (hm z).neg
    refine eq_empty_of_forall_notMem fun p hp => ?_
    by_cases h3 : p.2 ∈ range κ
    · obtain ⟨q, hq⟩ := h3
      have h4 := (hD p.1 q).1 (hq ▸ (hA' hp).1)
      have h6 : (p.1, q.1) ∈ (fun x : ℝ × ℂ => (x.1, κ (x.2, 0))) ⁻¹' A := by
        rw [mem_preimage, ← h4.2]
        exact hq ▸ hp
      exact h5.le h6
    · have h4 : (a, p.2) ∈ A := by
        refine mem_of_segment hA hB disjoint_sdiff_right (fun r hr => ?_) hp
        have h7 : r ∈ Icc a b :=
          uIcc_subset_Icc (Ioo_subset_Icc_self (hA' hp).2.1) (left_mem_Icc.2 hab.le) hr
        by_cases h6 : (r, p.2) ∈ A
        · exact Or.inl h6
        · exact Or.inr ⟨⟨(hDL r p.2 h3).2 ((hDL p.1 p.2 h3).1 (hA' hp).1), h7, mem_univ _⟩, h6⟩
      exact (hA' h4).2.1.1.false

/-- **The surface of a change** where a function increases or decreases. -/
theorem IsChange.isSurface [T2Space Y] (hκ : IsChartOff U κ) {f f' : ℂ → ℝ} {L L' : Set Y}
    (h : IsChange κ f f' L L') (hff' : f ≤ f' ∨ f' ≤ f)
    (hL : ∀ y, IsSubmanifoldAt (𝓡 3) L y) (hU : ∀ y ∈ U, y ∈ L ↔ y ∈ L₀) :
    IsSurface U L₀ (changeSurface κ f f' L) (-1) 2 L L' := by
  have hf := h.contDiff.differentiable (by simp)
  have hf' := h.contDiff'.differentiable (by simp)
  let F : ℝ × ℂ → ℝ := fun x => f x.2 + Real.smoothTransition x.1 * (f' x.2 - f x.2)
  have hF : ContDiff ℝ ∞ F :=
    (h.contDiff.comp contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((h.contDiff'.comp contDiff_snd).sub (h.contDiff.comp contDiff_snd)))
  have h0 : ∀ {t : ℝ}, t ≤ 0 → ∀ z, F (t, z) = f z := fun ht z => by
    simp [F, Real.smoothTransition.zero_of_nonpos ht]
  have h1 : ∀ {t : ℝ}, 1 ≤ t → ∀ z, F (t, z) = f' z := fun ht z => by
    simp [F, Real.smoothTransition.one_of_one_le ht]
  refine hκ.isSurface hF (by norm_num) (fun t _ z hz => ?_) ?_ ?_ ?_ ?_ (fun t q => ?_)
    (fun q => ?_) (fun q => ?_) (fun t y hy => ?_) (fun y => h.mem_iff_mem) hL hU
  · intro h2
    have h3 : HasFDerivAt F (0 : ℝ × ℂ →L[ℝ] ℝ) (t, z) :=
      h2 ▸ (hF.differentiable (by simp) (t, z)).hasFDerivAt
    have h4 : fderiv ℝ f z + Real.smoothTransition t • (fderiv ℝ f' z - fderiv ℝ f z) = 0 :=
      ((hf z).hasFDerivAt.add (((hf' z).hasFDerivAt.sub (hf z).hasFDerivAt).const_mul _)).unique
        (h3.comp z (hasFDerivAt_prodMk_right t z))
    rcases le_or_gt t 0 with h5 | h5
    · refine h.fderiv_ne_zero ((h0 h5 z).symm.trans hz) ?_
      simpa [Real.smoothTransition.zero_of_nonpos h5] using h4
    rcases le_or_gt 1 t with h6 | h6
    · refine h.fderiv_ne_zero' ((h1 h6 z).symm.trans hz) ?_
      simpa [Real.smoothTransition.one_of_one_le h6] using h4
    have h7 : deriv Real.smoothTransition t * (f' z - f z) = 0 := by
      have h8 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t).hasDerivAt
      have h9 := h3.comp_hasDerivAt t (hasDerivAt_id t |>.prodMk (hasDerivAt_const t z))
      exact ((h8.mul_const (f' z - f z)).const_add (f z)).unique h9
    have h8 : f' z - f z = 0 := (mul_eq_zero.1 h7).resolve_left
      (FloerTheory.BorderedUniqueness.Lower.deriv_smoothTransition_pos h5 h6).ne'
    have h9 : fderiv ℝ f' z - fderiv ℝ f z = 0 := by
      rw [← fderiv_fun_sub (hf' z) (hf z)]
      refine IsLocalExtr.fderiv_eq_zero (hff'.imp (fun h2 => ?_) fun h2 => ?_)
      · exact Eventually.of_forall fun w => by simpa [h8] using h2 w
      · exact Eventually.of_forall fun w => by simpa [h8] using h2 w
    refine h.fderiv_ne_zero (z := z) ?_ (by simpa [h9] using h4)
    simpa [F, h8] using hz
  · refine hff'.imp (fun h2 z s t hst => ?_) fun h2 z s t hst => ?_
    · exact add_le_add_right (mul_le_mul_of_nonneg_right (Real.smoothTransition.monotone hst)
        (sub_nonneg.2 (h2 z))) _
    · exact add_le_add_right (mul_le_mul_of_nonpos_right (Real.smoothTransition.monotone hst)
        (sub_nonpos.2 (h2 z))) _
  · filter_upwards [h.eventuallyEq] with z hz t
    simp [F, hz]
  · filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht z
    rw [h0 (le_of_lt ht), h0 (by norm_num)]
  · filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with t ht z
    rw [h1 (le_of_lt ht), h1 (by norm_num)]
  · have h2 := Real.smoothTransition.pos_denom t
    have h3 : expNegInvGlue (1 - t) * f q.1 + expNegInvGlue t * f' q.1 =
        (expNegInvGlue t + expNegInvGlue (1 - t)) * F (t, q.1) := by
      simp only [F, Real.smoothTransition]
      field_simp
      ring
    constructor
    · rintro (h4 | ⟨z, hz, hz'⟩)
      · exact (h4.2 (mem_range_self q)).elim
      · obtain rfl := hκ.injective hz
        exact ⟨(mul_eq_zero.1 (h3 ▸ hz')).resolve_left h2.ne', rfl⟩
    · rintro ⟨h4, h5⟩
      exact Or.inr ⟨q.1, congrArg κ (Prod.ext rfl h5.symm), by rw [h3, h4, mul_zero]⟩
  · rw [h.mem_iff, h0 (by norm_num)]
  · rw [h.mem_iff', h1 (by norm_num)]
  · exact ⟨fun h2 => h2.elim (fun h3 => h3.1) fun ⟨z, hz, _⟩ => (hy ⟨_, hz⟩).elim,
      fun h2 => Or.inl ⟨h2, hy⟩⟩

end FurtherProofs.SingularCube
