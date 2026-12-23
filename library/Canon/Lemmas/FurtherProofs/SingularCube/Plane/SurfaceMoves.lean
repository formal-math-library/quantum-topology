/-
Surfaces between links: other times, diffeomorphisms, ends and composites.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Surfaces

/-!
# Laws of surfaces between links

## Main results

* `FurtherProofs.SingularCube.IsSurface.congr`, `comp_time`, `of_diffeomorph`: equal surfaces,
  surfaces at other times and after a diffeomorphism.
* `FurtherProofs.SingularCube.IsSurface.isSubmanifoldAt_left`, `isSubmanifoldAt_right`: the ends
  of a surface are submanifolds.
* `FurtherProofs.SingularCube.LinkGroups.IsMap.exists_eq_smul`: equal surfaces have one map.
* `FurtherProofs.SingularCube.LinkGroups.IsMap.exists_apply_eq`: the map of a composite whose
  second part is given at other times.
-/

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {U L₀ : Set Y} {D D' : Set (ℝ × Y)} {a b : ℝ} {L L' : Set Y}

/-- Being a submanifold is a local property. -/
theorem IsSubmanifoldAt.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {Z Z' : Set M} {x : M} (h : IsSubmanifoldAt I Z x)
    (hZ : ∀ᶠ y in 𝓝 x, y ∈ Z ↔ y ∈ Z') : IsSubmanifoldAt I Z' x := by
  obtain ⟨g, hg, hs⟩ := h
  exact ⟨g, hg.mp (hZ.mono fun y hy h => ⟨h.1, hy.symm.trans h.2⟩),
    fun hx => hs (hZ.self_of_nhds.2 hx)⟩

/-- The preimage of a submanifold under a submersion is a submanifold. -/
theorem IsSubmanifoldAt.preimage {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
    [ChartedSpace H' M'] {Z : Set M'} {j : M → M'} (hj : ContMDiff I I' ∞ j) {x : M}
    (hx : Surjective (mfderiv I I' j x)) (h : IsSubmanifoldAt I' Z (j x)) :
    IsSubmanifoldAt I (j ⁻¹' Z) x := by
  obtain ⟨g, hg, hs⟩ := h
  refine ⟨g ∘ j, (hj.continuous.continuousAt.eventually hg).mono fun y hy =>
    ⟨hy.1.comp y hj.contMDiffAt, hy.2⟩, fun hxZ => ?_⟩
  rw [mfderiv_comp x (hg.self_of_nhds.1.mdifferentiableAt (by simp))
    (hj.contMDiffAt.mdifferentiableAt (by simp))]
  exact (hs hxZ).comp hx

/-- Surfaces over an interval only depend on the times near it. -/
theorem IsSurface.congr (h : IsSurface U L₀ D a b L L') {I : Set ℝ} (hI : IsOpen I)
    (hab : Icc a b ⊆ I) (hD : ∀ t ∈ I, ∀ y, (t, y) ∈ D ↔ (t, y) ∈ D') :
    IsSurface U L₀ D' a b L L' := by
  have ha : a ∈ I := hab (left_mem_Icc.2 h.lt.le)
  have hb : b ∈ I := hab (right_mem_Icc.2 h.lt.le)
  have he : D' ∩ Icc a b ×ˢ univ = D ∩ Icc a b ×ˢ univ := by
    ext ⟨t, y⟩
    exact and_congr_left fun ht => (hD t (hab ht.1) y).symm
  exact
  { lt := h.lt
    isSubmanifoldAt := fun {p} hp => (h.isSubmanifoldAt hp).congr <| by
      filter_upwards [continuousAt_fst.eventually (hI.mem_nhds (hab hp))] with q hq using hD _ hq _
    mem_iff := fun {p} hp hU => (hD _ (hab hp) _).symm.trans (h.mem_iff hp hU)
    eventually_left := by
      filter_upwards [h.eventually_left, hI.mem_nhds ha] with t ht htI y
      exact (hD t htI y).symm.trans (ht y)
    eventually_right := by
      filter_upwards [h.eventually_right, hI.mem_nhds hb] with t ht htI y
      exact (hD t htI y).symm.trans (ht y)
    eq_empty := fun {A} hA hA' hAD => h.eq_empty hA (he ▸ hA') fun p hp =>
      ⟨(hD _ (hab (Ioo_subset_Icc_self (hAD hp).2.1)) _).2 (hAD hp).1, (hAD hp).2⟩ }

/-- The differential of a diffeomorphism is surjective. -/
theorem surjective_mfderiv_diffeomorph {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
    [ChartedSpace H' M'] (j : M ≃ₘ^∞⟮I, I'⟯ M') (x : M) : Surjective (mfderiv I I' j x) :=
  (j.mfderivToContinuousLinearEquiv (by simp) x).surjective

/-- The line with another time. -/
def timeChange {c : ℝ} (hc : 0 < c) (d : ℝ) : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ where
  toFun t := c * t + d
  invFun t := c⁻¹ * (t - d)
  left_inv t := by field_simp; ring
  right_inv t := by field_simp; ring
  contMDiff_toFun := ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff

/-- The time of a surface may be changed. -/
theorem IsSurface.comp_time {c d : ℝ} (hc : 0 < c)
    (h : IsSurface U L₀ D (c * a + d) (c * b + d) L L') :
    IsSurface U L₀ {p | (c * p.1 + d, p.2) ∈ D} a b L L' := by
  set j : (ℝ × Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y) :=
    (timeChange hc d).prodCongr (.refl (𝓡 3) Y ∞)
  have hI {t : ℝ} : c * t + d ∈ Icc (c * a + d) (c * b + d) ↔ t ∈ Icc a b := by
    simp [hc]
  have hI' {t : ℝ} : c * t + d ∈ Ioo (c * a + d) (c * b + d) ↔ t ∈ Ioo a b := by
    simp [hc]
  have hc0 (s : ℝ) : Tendsto (fun t => c * t + d) (𝓝 s) (𝓝 (c * s + d)) :=
    ((continuous_const.mul continuous_id).add continuous_const).tendsto s
  exact
  { lt := by simpa [hc] using h.lt
    isSubmanifoldAt := fun {p} hp =>
      (h.isSubmanifoldAt (p := j p) (hI.2 hp)).preimage j.contMDiff
        (surjective_mfderiv_diffeomorph j p)
    mem_iff := fun {p} hp hU => h.mem_iff (p := j p) (hI.2 hp) hU
    eventually_left := (hc0 a).eventually h.eventually_left
    eventually_right := (hc0 b).eventually h.eventually_right
    eq_empty := fun {A} hA hA' hAD => by
      refine (image_eq_empty (f := j)).1 (h.eq_empty (j.toHomeomorph.isClosedMap A hA) ?_ ?_)
      · have hinj : Injective j := j.injective
        convert j.toHomeomorph.isClosedMap _ hA' using 1
        ext q
        obtain ⟨p, rfl⟩ := j.surjective q
        exact (and_congr (and_congr_right fun _ => and_congr_left fun _ => hI)
          (not_congr hinj.mem_set_image)).trans (hinj.mem_set_image (a := p)
            (s := ({p | (c * p.1 + d, p.2) ∈ D} ∩ Icc a b ×ˢ univ) \ A)).symm
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨(hAD hp).1, hI'.2 (hAD hp).2.1, mem_univ _⟩ }

/-- The image of a surface under a diffeomorphism which moves only the part between the ends. -/
theorem IsSurface.of_diffeomorph (h : IsSurface U L₀ D a b L L')
    (hl : ∀ᶠ t in 𝓝 a, ∀ y, (t, y) ∈ D' ↔ y ∈ L) (hr : ∀ᶠ t in 𝓝 b, ∀ y, (t, y) ∈ D' ↔ y ∈ L')
    (j : (ℝ × Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y))
    (hj : ∀ p, p.1 ∉ Ioo a b ∨ p.2 ∈ U → j p = p)
    (hD : ∀ p, p.1 ∈ Icc a b → (p ∈ D ↔ j p ∈ D')) : IsSurface U L₀ D' a b L L' := by
  have hinj : Injective j := j.injective
  have hsurj : Surjective j := j.surjective
  have hjI {p : ℝ × Y} : (j p).1 ∈ Ioo a b ↔ p.1 ∈ Ioo a b := by
    by_cases hp : p.1 ∈ Ioo a b
    · refine iff_of_true (by_contra fun h0 => ?_) hp
      exact h0 (by rwa [hinj (hj _ (.inl h0))])
    · rw [hj p (.inl hp)]
  have hjI' {p : ℝ × Y} : (j p).1 ∈ Icc a b ↔ p.1 ∈ Icc a b := by
    by_cases hp : p.1 ∈ Ioo a b
    · exact iff_of_true (Ioo_subset_Icc_self (hjI.2 hp)) (Ioo_subset_Icc_self hp)
    · rw [hj p (.inl hp)]
  exact
  { lt := h.lt
    isSubmanifoldAt := fun {p} hp => by
      by_cases hpI : p.1 ∈ Ioo a b
      · obtain ⟨q, rfl⟩ := hsurj p
        have h1 : IsSubmanifoldAt (𝓘(ℝ, ℝ).prod (𝓡 3)) D (j.symm (j q)) := by
          rw [j.symm_apply_apply]
          exact h.isSubmanifoldAt (hjI'.1 hp)
        refine (h1.preimage j.symm.contMDiff (surjective_mfderiv_diffeomorph j.symm _)).congr ?_
        filter_upwards [continuousAt_fst.eventually (Ioo_mem_nhds hpI.1 hpI.2)] with p' hp'
        obtain ⟨q', rfl⟩ := hsurj p'
        rw [mem_preimage, j.symm_apply_apply]
        exact hD q' (Ioo_subset_Icc_self (hjI.1 hp'))
      · refine (h.isSubmanifoldAt hp).congr ?_
        obtain h1 | h1 : p.1 = a ∨ p.1 = b := by
          by_contra! h1
          exact hpI ⟨hp.1.lt_of_ne' h1.1, hp.2.lt_of_ne h1.2⟩
        · filter_upwards [continuousAt_fst.eventually (h1 ▸ hl),
            continuousAt_fst.eventually (h1 ▸ h.eventually_left)] with q hq hq'
          exact (hq' q.2).trans (hq q.2).symm
        · filter_upwards [continuousAt_fst.eventually (h1 ▸ hr),
            continuousAt_fst.eventually (h1 ▸ h.eventually_right)] with q hq hq'
          exact (hq' q.2).trans (hq q.2).symm
    mem_iff := fun {p} hp hU => by
      have h1 := hD p hp
      rw [hj p (.inr hU)] at h1
      exact h1.symm.trans (h.mem_iff hp hU)
    eventually_left := hl
    eventually_right := hr
    eq_empty := fun {A} hA hA' hAD => by
      have h1 : j ⁻¹' A = ∅ := h.eq_empty (hA.preimage j.continuous) (by
        convert hA'.preimage j.continuous using 1
        ext p
        exact and_congr_left fun _ => (and_congr_left fun hp => hD p hp.1).trans
          (and_congr_right fun _ => and_congr_left fun _ => hjI'.symm)) fun p hp =>
        ⟨(hD p (hjI'.1 (Ioo_subset_Icc_self (hAD hp).2.1))).2 (hAD hp).1,
          hjI.1 (hAD hp).2.1, mem_univ _⟩
      rwa [preimage_eq_empty_iff, hsurj.range_eq, disjoint_univ] at h1 }

/-- If near some time a set is the product with `Z`, and a submanifold, then so is `Z`. -/
theorem IsSubmanifoldAt.of_eventually {c : ℝ} {y : Y}
    (h : IsSubmanifoldAt (𝓘(ℝ, ℝ).prod (𝓡 3)) D (c, y)) {Z : Set Y}
    (hZ : ∀ᶠ t in 𝓝 c, ∀ y, (t, y) ∈ D ↔ y ∈ Z) : IsSubmanifoldAt (𝓡 3) Z y := by
  obtain ⟨g, hg, hs⟩ := h
  have hl := hZ.self_of_nhds
  have hi : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => (c, y) :=
    contMDiff_const.prodMk contMDiff_id
  refine ⟨fun y => g (c, y), (hi.continuous.continuousAt.eventually hg).mono fun y' hy' =>
    ⟨hy'.1.comp y' hi.contMDiffAt, (hl y').symm.trans hy'.2⟩, fun hy w => ?_⟩
  obtain ⟨v, rfl⟩ := hs ((hl y).2 hy) w
  have h0 : ∀ᶠ t in 𝓝 c, g (t, y) = 0 := by
    filter_upwards [hZ, (continuous_id.prodMk continuous_const).continuousAt.eventually hg]
      with t ht ht'
    exact ht'.2.1 ((ht y).2 hy)
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => g (t, y)) c = 0 :=
    (Filter.EventuallyEq.mfderiv_eq h0).trans mfderiv_const
  refine ⟨v.2, ?_⟩
  rw [mfderiv_prod_eq_add_apply (hg.self_of_nhds.1.mdifferentiableAt (by simp)), h1]
  exact (zero_add _).symm

/-- If near some time a surface is the product with a link, then the link is a submanifold. -/
theorem IsSurface.isSubmanifoldAt_of_eventually (h : IsSurface U L₀ D a b L L') {c : ℝ}
    (hc : c ∈ Icc a b) {Z : Set Y} (hZ : ∀ᶠ t in 𝓝 c, ∀ y, (t, y) ∈ D ↔ y ∈ Z) (y : Y) :
    IsSubmanifoldAt (𝓡 3) Z y :=
  (h.isSubmanifoldAt (p := (c, y)) hc).of_eventually hZ

/-- The first end of a surface is a submanifold. -/
theorem IsSurface.isSubmanifoldAt_left (h : IsSurface U L₀ D a b L L') (y : Y) :
    IsSubmanifoldAt (𝓡 3) L y :=
  h.isSubmanifoldAt_of_eventually (left_mem_Icc.2 h.lt.le) h.eventually_left y

/-- The second end of a surface is a submanifold. -/
theorem IsSurface.isSubmanifoldAt_right (h : IsSurface U L₀ D a b L L') (y : Y) :
    IsSubmanifoldAt (𝓡 3) L' y :=
  h.isSubmanifoldAt_of_eventually (right_mem_Icc.2 h.lt.le) h.eventually_right y

/-- The first end of a surface is the given link over the set where nothing moves. -/
theorem IsSurface.mem_left_iff (h : IsSurface U L₀ D a b L L') {y : Y} (hy : y ∈ U) :
    y ∈ L ↔ y ∈ L₀ :=
  (h.eventually_left.self_of_nhds y).symm.trans
    (h.mem_iff (p := (a, y)) (left_mem_Icc.2 h.lt.le) hy)

/-- The second end of a surface is the given link over the set where nothing moves. -/
theorem IsSurface.mem_right_iff (h : IsSurface U L₀ D a b L L') {y : Y} (hy : y ∈ U) :
    y ∈ L' ↔ y ∈ L₀ :=
  (h.eventually_right.self_of_nhds y).symm.trans
    (h.mem_iff (p := (b, y)) (right_mem_Icc.2 h.lt.le) hy)

variable {T : LinkGroups U L₀}

/-- Surfaces which agree over an interval have one map up to sign. -/
theorem LinkGroups.IsMap.exists_eq_smul {m m' : T.Group L →+ T.Group L'}
    (h : T.IsMap D a b L L' m) (h' : T.IsMap D' a b L L' m')
    (hD : ∀ t ∈ Icc a b, ∀ y, (t, y) ∈ D ↔ (t, y) ∈ D') : ∃ s : ℤˣ, ∀ x, m' x = s • m x :=
  T.exists_eq_of_diffeomorph (.refl _ _ _) h h' (fun _ _ => rfl) fun p hp => hD p.1 hp p.2

/-- The map of a composite surface, the second part of which is given at other times. -/
theorem LinkGroups.IsMap.exists_apply_eq {D₁ D₂ : Set (ℝ × Y)} {c d : ℝ} {L'' : Set Y}
    {m : T.Group L →+ T.Group L'} {m' : T.Group L' →+ T.Group L''} {m'' : T.Group L →+ T.Group L''}
    (h : T.IsMap D₁ a b L L' m) (h' : T.IsMap D₂ (b + d) (c + d) L' L'' m')
    (h'' : T.IsMap D a c L L'' m'') {I I' : Set ℝ} (hI : IsOpen I) (hI' : IsOpen I')
    (hab : Icc a b ⊆ I) (hbc : Icc b c ⊆ I') (h₁ : ∀ t ∈ I, ∀ y, (t, y) ∈ D ↔ (t, y) ∈ D₁)
    (h₂ : ∀ t ∈ I', ∀ y, (t, y) ∈ D ↔ (t + d, y) ∈ D₂) : ∃ s : ℤˣ, ∀ x, m' (m x) = s • m'' x := by
  have hs₁ := (T.isSurface h).congr hI hab fun t ht y => (h₁ t ht y).symm
  have hs₂ := (IsSurface.comp_time (c := 1) (d := d) one_pos
    (by simpa using T.isSurface h')).congr hI' hbc fun t ht y => by
      simpa using (h₂ t ht y).symm
  obtain ⟨m₁, hm₁⟩ := T.exists_isMap hs₁
  obtain ⟨m₂, hm₂⟩ := T.exists_isMap hs₂
  obtain ⟨s₁, hs₁⟩ := h.exists_eq_smul hm₁ fun t ht y => (h₁ t (hab ht) y).symm
  obtain ⟨s₂, hs₂⟩ := T.exists_eq_of_time (τ := fun t => t + d) (contDiff_id.add contDiff_const)
    (fun t => by simp) hm₂ h' fun t ht y => h₂ t (hbc ht) y
  obtain ⟨s, hs⟩ := T.exists_apply_eq hm₁ hm₂ h''
  refine ⟨s₂ * s₁ * s, fun x => ?_⟩
  have h1 : m x = s₁ • m₁ x := by rw [hs₁, smul_smul, Int.units_mul_self, one_smul]
  rw [hs₂, h1, Units.smul_def s₁, map_zsmul, ← Units.smul_def, hs, smul_smul, smul_smul]

end FurtherProofs.SingularCube
