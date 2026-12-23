/-
Product coordinates on a gluing of two bordisms of 3-spheres.
-/
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.FloerLinks.Ball.CompositeReading.Collars
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SlabChart

/-!
# Product coordinates on a gluing

Let two composable bordisms have product coordinates that are the collars near the middle sphere.
Put one above the other, each at double speed, they are product coordinates of every gluing: near
the middle sphere they are its bicollar.

## Main results

* `FurtherTheorems.LinksInSpheres.IsSlabChart.eq_one`: only the top reaches the outgoing end.
* `FurtherTheorems.LinksInSpheres.IsSlabChart.exists_eq_bicollar`: near the middle sphere.
* `FurtherTheorems.LinksInSpheres.IsSlabChart.glued`: product coordinates on a gluing.
-/

open BordismB Set Manifold Function Metric FloerLinks.Ball
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

section Ends

variable {M N : ClosedOrientedManifold 3} {W : BordismB M N} {f : S₃ → M.carrier}
  {g : S₃ → N.carrier} {Θ : S₃ × ℝ → W.carrier}

/-- Between the ends there are only interior points. -/
theorem IsSlabChart.isInteriorPoint (h : IsSlabChart W f g Θ) (p : S₃) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : (𝓡∂ 4).IsInteriorPoint (Θ (p, t)) := by
  have hn : (univ ×ˢ Icc 0 1 : Set (S₃ × ℝ)) ∈ 𝓝 (p, t) :=
    prod_mem_nhds Filter.univ_mem (Icc_mem_nhds ht.1 ht.2)
  have hb := h.bijective (p, t) ⟨mem_univ _, Ioo_subset_Icc_self ht⟩
  rw [mfderivWithin_of_mem_nhds hn] at hb
  exact ((h.contMDiffOn.contMDiffAt hn).mdifferentiableAt
    (by simp)).isInteriorPoint_of_surjective_mfderiv hb.2
      BoundarylessManifold.isInteriorPoint

/-- Only the top reaches the outgoing end. -/
theorem IsSlabChart.eq_one (h : IsSlabChart W f g Θ) {p : S₃} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {y : N.carrier} (hy : Θ (p, t) = W.outCollar (halfLineMk 0, y)) : t = 1 := by
  by_contra h1
  rcases ht.1.eq_or_lt with rfl | h0
  · exact Set.disjoint_left.1 W.disjoint_range ⟨_, (h.bottom p).symm⟩ ⟨_, hy.symm⟩
  · refine ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (h.isInteriorPoint p ⟨h0, lt_of_le_of_ne ht.2 h1⟩) (W.boundary_eq.ge (Or.inr ?_))
    exact (IsGluing.mem_outSeam_iff W _).2 ⟨y, hy⟩

/-- The parametrisation of the outgoing end is smooth. -/
theorem IsSlabChart.contMDiff_top (h : IsSlabChart W f g Θ) : ContMDiff (𝓡 3) (𝓡 3) ∞ g := by
  have hc := W.isLocalDiffeomorph_outCollar
  have hemb : Topology.IsOpenEmbedding W.outCollar :=
    .of_continuous_injective_isOpenMap hc.contMDiff.continuous W.injective_outCollar hc.isOpenMap
  have hs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ fun p => Θ (p, 1) :=
    h.contMDiffOn.comp_contMDiff (contMDiff_id.prodMk contMDiff_const) fun p =>
      ⟨mem_univ _, zero_le_one, le_rfl⟩
  have hg : Continuous fun p => (halfLineMk 0, g p) :=
    hemb.isInducing.continuous_iff.2 (hs.continuous.congr h.top)
  intro p
  have h' : ContMDiffAt (𝓡 3) ((𝓡∂ 1).prod (𝓡 3)) ∞ (fun p => (halfLineMk 0, g p)) p :=
    (IsLocalDiffeomorphAt.contMDiffAt_comp_iff_left (hc _) hg.continuousAt).1
      ((hs p).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => (h.top p).symm))
  exact contMDiffAt_snd.comp p h'

end Ends

section Halves

variable {A B : Type*}

/-- The lower half of glued coordinates. -/
theorem gluedChart_lower (Φ Φ' : A × ℝ → B) {q : A × ℝ} (h : q.2 ≤ 1 / 2) :
    gluedChart Φ Φ' q = Φ (q.1, 2 * q.2 + 0) := by
  rw [gluedChart, if_pos h, add_zero]

/-- The upper half of glued coordinates that agree in the middle. -/
theorem gluedChart_upper {Φ Φ' : A × ℝ → B} (h : ∀ p, Φ (p, 1) = Φ' (p, 0)) {q : A × ℝ}
    (hq : 1 / 2 ≤ q.2) : gluedChart Φ Φ' q = Φ' (q.1, 2 * q.2 + -1) := by
  rcases hq.lt_or_eq with hlt | heq
  · rw [gluedChart, if_neg hlt.not_ge, sub_eq_add_neg]
  · rw [gluedChart, if_pos heq.ge, ← heq]
    norm_num [h]

/-- The lower height at double speed. -/
theorem mapsTo_lower : MapsTo (fun t : ℝ => 2 * t + 0) (Icc 0 (1 / 2)) (Icc 0 1) := fun t ht =>
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The upper height at double speed. -/
theorem mapsTo_upper : MapsTo (fun t : ℝ => 2 * t + -1) (Icc (1 / 2) 1) (Icc 0 1) := fun t ht =>
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 4) Z]
  {Φ Φ' : S₃ × ℝ → Z}

/-- Two smooth coordinates that agree in the middle glue to smooth ones as soon as these are
smooth there. -/
theorem contMDiffOn_gluedChart
    (hΦ : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Φ (univ ×ˢ Icc 0 1))
    (hΦ' : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Φ' (univ ×ˢ Icc 0 1))
    (h : ∀ p, Φ (p, 1) = Φ' (p, 0))
    (hmid : ∀ p, ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ (gluedChart Φ Φ') (p, 1 / 2)) :
    ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ (gluedChart Φ Φ') (univ ×ˢ Icc 0 1) := by
  rintro ⟨p, t⟩ ⟨-, ht0, ht1⟩
  rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
  · have hc := hΦ.comp (contMDiff_heightChange 2 0).contMDiffOn
      fun q (hq : q ∈ (univ : Set S₃) ×ˢ Icc (0 : ℝ) (1 / 2)) => ⟨mem_univ _, mapsTo_lower hq.2⟩
    refine ((hc.congr fun q hq => gluedChart_lower Φ Φ' hq.2.2)
      (p, t) ⟨mem_univ _, ht0, ht.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.2 ⟨univ ×ˢ Iio (1 / 2), isOpen_univ.prod isOpen_Iio, ⟨mem_univ _, ht⟩,
          fun q hq => ⟨mem_univ _, hq.2.2.1, hq.1.2.le⟩⟩)
  · exact (hmid p).contMDiffWithinAt
  · have hc := hΦ'.comp (contMDiff_heightChange 2 (-1)).contMDiffOn
      fun q (hq : q ∈ (univ : Set S₃) ×ˢ Icc (1 / 2 : ℝ) 1) => ⟨mem_univ _, mapsTo_upper hq.2⟩
    refine ((hc.congr fun q hq => gluedChart_upper h hq.2.1)
      (p, t) ⟨mem_univ _, ht.le, ht1⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.2 ⟨univ ×ˢ Ioi (1 / 2), isOpen_univ.prod isOpen_Ioi, ⟨mem_univ _, ht⟩,
          fun q hq => ⟨mem_univ _, hq.1.2.le, hq.2.2.2⟩⟩)

/-- Smooth glued coordinates have bijective differentials when the two halves have. -/
theorem bijective_mfderivWithin_gluedChart
    (hΦ : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Φ (univ ×ˢ Icc 0 1))
    (hΦ' : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Φ' (univ ×ˢ Icc 0 1))
    (hd : ∀ q ∈ (univ ×ˢ Icc 0 1 : Set (S₃ × ℝ)),
      Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) Φ (univ ×ˢ Icc 0 1) q))
    (hd' : ∀ q ∈ (univ ×ˢ Icc 0 1 : Set (S₃ × ℝ)),
      Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) Φ' (univ ×ˢ Icc 0 1) q))
    (h : ∀ p, Φ (p, 1) = Φ' (p, 0))
    (hs : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ (gluedChart Φ Φ') (univ ×ˢ Icc 0 1))
    {q : S₃ × ℝ} (hq : q ∈ (univ ×ˢ Icc 0 1 : Set (S₃ × ℝ))) :
    Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) (gluedChart Φ Φ') (univ ×ˢ Icc 0 1)
      q) := by
  -- the differential within a half is that of the coordinates
  have hhalf : ∀ {a b : ℝ} {F : S₃ × ℝ → Z}, a < b → 0 ≤ a → b ≤ 1 →
      (∀ r ∈ (univ : Set S₃) ×ˢ Icc a b, gluedChart Φ Φ' r = F r) → q.2 ∈ Icc a b →
        Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) F (univ ×ˢ Icc a b) q) →
          Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) (gluedChart Φ Φ')
            (univ ×ˢ Icc 0 1) q) := by
    intro a b F hab ha hb heq hq' hF
    rw [← mfderivWithin_congr heq (heq q ⟨mem_univ _, hq'⟩), mfderivWithin_subset
      (prod_mono subset_rfl (Icc_subset_Icc ha hb)) ((uniqueMDiffWithinAt_univ _).prod
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc hab _ hq')))
      ((hs q hq).mdifferentiableWithinAt (by simp))] at hF
    exact hF
  rcases le_total q.2 (1 / 2) with h2 | h2
  · exact hhalf (by norm_num) le_rfl (by norm_num) (fun r hr => gluedChart_lower Φ Φ' hr.2.2)
      ⟨hq.2.1, h2⟩ (bijective_mfderivWithin_rescale hΦ hd two_ne_zero mapsTo_lower
        (uniqueDiffOn_Icc (by norm_num)) ⟨hq.2.1, h2⟩)
  · exact hhalf (by norm_num) (by norm_num) le_rfl (fun r hr => gluedChart_upper h hr.2.1)
      ⟨h2, hq.2.2⟩ (bijective_mfderivWithin_rescale hΦ' hd' two_ne_zero mapsTo_upper
        (uniqueDiffOn_Icc (by norm_num)) ⟨h2, hq.2.2⟩)

end Halves

variable {L M N : ClosedOrientedManifold 3} {W₁ : BordismB L M} {W₂ : BordismB M N}
  {V : BordismB L N} {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
  {f : S₃ → L.carrier} {g : S₃ → M.carrier} {k : S₃ → N.carrier} {Θ₁ : S₃ × ℝ → W₁.carrier}
  {Θ₂ : S₃ × ℝ → W₂.carrier}

/-- In a gluing the top of the first coordinates is the bottom of the second. -/
theorem IsSlabChart.agree (hj : IsGluing W₁ W₂ V j₁ j₂) (h₁ : IsSlabChart W₁ f g Θ₁)
    (h₂ : IsSlabChart W₂ g k Θ₂) (p : S₃) : (j₁ ∘ Θ₁) (p, 1) = (j₂ ∘ Θ₂) (p, 0) :=
  (hj.eq_iff _ _).2 ⟨g p, h₁.top p, h₂.bottom p⟩

/-- Near the middle sphere glued coordinates are the bicollar. -/
theorem IsSlabChart.exists_eq_bicollar (hj : IsGluing W₁ W₂ V j₁ j₂) (h₁ : IsSlabChart W₁ f g Θ₁)
    (h₁' : IsCollaredChart W₁ f g Θ₁) (h₂ : IsSlabChart W₂ g k Θ₂)
    (h₂' : IsCollaredChart W₂ g k Θ₂) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p, ∀ t ∈ Ioo (1 / 2 - ε) (1 / 2 + ε),
      gluedChart (j₁ ∘ Θ₁) (j₂ ∘ Θ₂) (p, t) = bicollar W₁ W₂ j₁ j₂ (2 * t + -1, g p) := by
  obtain ⟨ε₁, hε₁, hc₁⟩ := h₁'
  obtain ⟨ε₂, hε₂, hc₂⟩ := h₂'
  refine ⟨min ε₁ ε₂ / 2, by positivity, fun p t ht => ?_⟩
  have hm₁ := min_le_left ε₁ ε₂
  have hm₂ := min_le_right ε₁ ε₂
  rcases le_total t (1 / 2) with h2 | h2
  · have h := (hc₁ p (1 - 2 * t) ⟨by linarith, by linarith [ht.1]⟩).2
    rw [gluedChart_lower _ _ h2, IsGluing.bicollar_of_nonpos (by linarith),
      show -(2 * t + -1) = 1 - 2 * t by ring, ← h, show 1 - (1 - 2 * t) = 2 * t + 0 by ring]
    rfl
  · have h := (hc₂ p (2 * t + -1) ⟨by linarith, by linarith [ht.2]⟩).1
    rw [gluedChart_upper (h₁.agree hj h₂) h2, hj.bicollar_of_nonneg (by linarith), ← h]
    rfl

/-- **Product coordinates on a gluing.**  Product coordinates on two composable bordisms that are
the collars near the ends give product coordinates on every gluing. -/
theorem IsSlabChart.glued (hj : IsGluing W₁ W₂ V j₁ j₂) (h₁ : IsSlabChart W₁ f g Θ₁)
    (h₁' : IsCollaredChart W₁ f g Θ₁) (h₂ : IsSlabChart W₂ g k Θ₂)
    (h₂' : IsCollaredChart W₂ g k Θ₂) :
    IsSlabChart V f k (gluedChart (j₁ ∘ Θ₁) (j₂ ∘ Θ₂)) := by
  set Φ := j₁ ∘ Θ₁
  set Φ' := j₂ ∘ Θ₂
  have hagree : ∀ p, Φ (p, 1) = Φ' (p, 0) := h₁.agree hj h₂
  have hΦ : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Φ (univ ×ˢ Icc 0 1) :=
    hj.contMDiff_left.comp_contMDiffOn h₁.contMDiffOn
  have hΦ' : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Φ' (univ ×ˢ Icc 0 1) :=
    hj.contMDiff_right.comp_contMDiffOn h₂.contMDiffOn
  have hu : UniqueMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (univ ×ˢ Icc 0 1 : Set (S₃ × ℝ)) :=
    uniqueMDiffOn_univ.prod (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one))
  have hbij : ∀ {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
      {j : W → V.carrier} {Θ : S₃ × ℝ → W} {q : S₃ × ℝ}, ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j →
      (∀ w, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) j w)) → q ∈ (univ ×ˢ Icc 0 1 : Set (S₃ × ℝ)) →
      ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Θ (univ ×ˢ Icc 0 1) →
      Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) Θ (univ ×ˢ Icc 0 1) q) →
      Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) (j ∘ Θ) (univ ×ˢ Icc 0 1) q) := by
    intro W _ _ j Θ q hjs hji hq hΘ hb
    rw [mfderiv_comp_mfderivWithin q ((hjs _).mdifferentiableAt (by simp))
      ((hΘ q hq).mdifferentiableWithinAt (by simp)) (hu q hq)]
    let A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mfderiv (𝓡∂ 4) (𝓡∂ 4) j (Θ q)
    have hA : Injective A := hji _
    exact (show Bijective A from ⟨hA, LinearMap.injective_iff_surjective.1 hA⟩).comp hb
  have hmid : ∀ p, ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ (gluedChart Φ Φ') (p, 1 / 2) := by
    intro p
    obtain ⟨ε, hε, hB⟩ := h₁.exists_eq_bicollar hj h₁' h₂ h₂'
    have hH : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ fun q : S₃ × ℝ =>
        bicollar W₁ W₂ j₁ j₂ (2 * q.2 + -1, g q.1) :=
      hj.contMDiff_bicollar.comp ((contMDiff_snd.comp (contMDiff_heightChange 2 (-1))).prodMk
        (h₁.contMDiff_top.comp contMDiff_fst))
    refine (hH (p, 1 / 2)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds (show (p, (1 / 2 : ℝ)) ∈
      univ ×ˢ Ioo (1 / 2 - ε) (1 / 2 + ε) from ⟨mem_univ _, by linarith, by linarith⟩)] with q hq
    exact hB q.1 q.2 hq.2
  have hs := contMDiffOn_gluedChart hΦ hΦ' hagree hmid
  refine ⟨hs, ?_, ?_, fun q hq => ?_, fun p => ?_, fun p => ?_⟩
  · -- a point in both halves has the height one half
    have hmix : ∀ q ∈ (univ ×ˢ Icc 0 1 : Set (S₃ × ℝ)), q.2 ≤ 1 / 2 →
        ∀ q' ∈ (univ ×ˢ Icc 0 1 : Set (S₃ × ℝ)), 1 / 2 ≤ q'.2 →
          gluedChart Φ Φ' q = gluedChart Φ Φ' q' → 1 / 2 ≤ q.2 := fun q hq h q' _ h' he => by
      rw [gluedChart_lower _ _ h, gluedChart_upper hagree h'] at he
      obtain ⟨y, hy, -⟩ := (hj.eq_iff _ _).1 he
      linarith [h₁.eq_one (mapsTo_lower ⟨hq.2.1, h⟩) hy]
    have hup : ∀ q ∈ (univ ×ˢ Icc 0 1 : Set (S₃ × ℝ)), 1 / 2 ≤ q.2 →
        ∀ q' ∈ (univ ×ˢ Icc 0 1 : Set (S₃ × ℝ)), 1 / 2 ≤ q'.2 →
          gluedChart Φ Φ' q = gluedChart Φ Φ' q' → q = q' := fun q hq h q' hq' h' he => by
      rw [gluedChart_upper hagree h, gluedChart_upper hagree h'] at he
      have he' := h₂.injOn ⟨mem_univ _, mapsTo_upper ⟨h, hq.2.2⟩⟩
        ⟨mem_univ _, mapsTo_upper ⟨h', hq'.2.2⟩⟩ (hj.injective_right he)
      simp only [Prod.mk.injEq] at he'
      exact Prod.ext he'.1 (by linarith [he'.2])
    intro q hq q' hq' he
    rcases le_total q.2 (1 / 2) with h | h <;> rcases le_total q'.2 (1 / 2) with h' | h'
    · rw [gluedChart_lower _ _ h, gluedChart_lower _ _ h'] at he
      have he' := h₁.injOn ⟨mem_univ _, mapsTo_lower ⟨hq.2.1, h⟩⟩
        ⟨mem_univ _, mapsTo_lower ⟨hq'.2.1, h'⟩⟩ (hj.injective_left he)
      simp only [Prod.mk.injEq] at he'
      exact Prod.ext he'.1 (by linarith [he'.2])
    · exact hup q hq (hmix q hq h q' hq' h' he) q' hq' h' he
    · exact hup q hq h q' hq' (hmix q' hq' h' q hq h he.symm) he
    · exact hup q hq h q' hq' h' he
  · intro z _
    rcases hj.range_union.ge (mem_univ z) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := h₁.surjOn (mem_univ w)
      refine ⟨(p, t / 2), ⟨mem_univ _, by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [gluedChart_lower _ _ (by linarith [ht.2] : t / 2 ≤ 1 / 2),
        show 2 * (t / 2) + 0 = t by ring]
      rfl
    · obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := h₂.surjOn (mem_univ w)
      refine ⟨(p, (t + 1) / 2), ⟨mem_univ _, by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [gluedChart_upper hagree (by linarith [ht.1] : 1 / 2 ≤ (t + 1) / 2),
        show 2 * ((t + 1) / 2) + -1 = t by ring]
      rfl
  · exact bijective_mfderivWithin_gluedChart hΦ hΦ'
      (fun q hq => hbij hj.contMDiff_left hj.injective_mfderiv_left hq h₁.contMDiffOn
        (h₁.bijective q hq))
      (fun q hq => hbij hj.contMDiff_right hj.injective_mfderiv_right hq h₂.contMDiffOn
        (h₂.bijective q hq)) hagree hs hq
  · obtain ⟨ε, hε, h⟩ := hj.exists_inCollar
    rw [gluedChart_lower _ _ (by norm_num)]
    norm_num
    exact (congrArg j₁ (h₁.bottom p)).trans (h _ (by simpa [halfLineMk] using hε))
  · obtain ⟨ε, hε, h⟩ := hj.exists_outCollar
    rw [gluedChart_upper hagree (by norm_num)]
    norm_num
    exact (congrArg j₂ (h₂.top p)).trans (h _ (by simpa [halfLineMk] using hε))

end FurtherTheorems.LinksInSpheres

end
