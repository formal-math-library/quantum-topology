/-
The walk of a cocore past a link in general position.
-/
import Canon.Lemmas.FurtherNotions.Column.Slide.Cross
import Canon.Lemmas.FurtherNotions.Column.Slide.Isolate
import Canon.Lemmas.Skein.Relative.CocoreSlide.WalkCalc

/-!
# The walk of a cocore past a link in general position

Let a parametrised relative framed link of the region with a dent under the disc of a column be in
general position over the segment from `w` to `w'` of the open disc
(`FurtherNotions.Column.IsWallGeneric`), with no centre line over the two ends of the segment.  Then
past one of its narrowings the cocore of the dent walks from `w` to `w'` in finitely many steps
(`FurtherNotions.Column.IsCocoreStep`).

The link is narrowed by the tapers `(η, taperFun δ₀ η)` with one margin `δ₀` at the ends of the
rectangles and `η` small.  Finitely many points of the segment lie under a centre line.  Along
a stretch of the segment with no such point the cocore moves freely past the narrowed link; at
such a point it crosses the one strand above it
(`FurtherNotions.Column.exists_reflTransGen_isCocoreStep_of_strand`).

## Main results

* `FurtherNotions.Column.IsWallGeneric.finite_crossing`: finitely many points of the segment lie under a
  centre line.
* `FurtherNotions.Column.IsColumn.exists_isTaper_reflTransGen_isCocoreStep`: the walk.
-/

open Set Function Skein Skein.Dent
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.Column

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}

/-- Finitely many points of the segment from `w` to `w'` lie under a centre line of a link in
general position over the segment. -/
theorem IsWallGeneric.finite_crossing {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    {w w' : EuclideanSpace ℝ (Fin 2)} (hgen : IsWallGeneric Φ b a w w') (hΦ : Injective Φ)
    (hne : w ≠ w') (hb : IsBandFamily I b) :
    {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ ((∃ i s, b i (s, 0) ∈ line Φ (w + x • (w' - w))) ∨
      ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∈ line Φ (w + x • (w' - w)))}.Finite := by
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x => w + x • (w' - w) with hγ
  have hγinj : Injective γ := by
    intro x y hxy
    have h2 : (x - y) • (w' - w) = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel hxy
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · exact absurd (sub_eq_zero.1 h3).symm hne
  have hseg : ∀ x ∈ Icc (0 : ℝ) 1, line Φ (γ x) ⊆ wall Φ w w' := fun x hx =>
    image_mono (prod_mono (singleton_subset_iff.2
      (by rw [segment_eq_image']; exact ⟨x, hx, rfl⟩)) subset_rfl)
  have hfin : ((⋃ i, (fun s => invFun γ (shadow Φ (b i (s, 0)))) ''
        {s | s ∈ Icc (0 : ℝ) 1 ∧ b i (s, 0) ∈ wall Φ w w'}) ∪
      ⋃ j, (fun s => invFun γ (shadow Φ (a j (s, 0)))) ''
        {s | s ∈ Icc (0 : ℝ) 1 ∧ a j (s, 0) ∈ wall Φ w w'}).Finite :=
    (finite_iUnion fun i => (hgen.finite_band i).image _).union
      (finite_iUnion fun j => (hgen.finite_arc j).image _)
  refine hfin.subset ?_
  rintro x ⟨hx, ⟨i, s, hs⟩ | ⟨j, s, hs, hsa⟩⟩
  · have hfr : b i (Int.fract s, 0) = b i (s, 0) := by
      have h1 := hb.apply_add_int i (Int.fract s) 0 ⌊s⌋
      rw [Int.fract_add_floor] at h1
      exact h1.symm
    have h2 : b i (Int.fract s, 0) ∈ line Φ (γ x) := by rw [hfr]; exact hs
    refine Or.inl (mem_iUnion.2 ⟨i, Int.fract s,
      ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, hseg x hx h2⟩, ?_⟩)
    change invFun γ (shadow Φ (b i (Int.fract s, 0))) = x
    rw [shadow_of_mem_line hΦ h2]
    exact leftInverse_invFun hγinj x
  · refine Or.inr (mem_iUnion.2 ⟨j, s, ⟨hs, hseg x hx hsa⟩, ?_⟩)
    change invFun γ (shadow Φ (a j (s, 0))) = x
    rw [shadow_of_mem_line hΦ hsa]
    exact leftInverse_invFun hγinj x

/-- **The walk past a link in general position.**  If a parametrised relative framed link of
the region with a dent is in general position over the segment from `w` to `w'` and no
centre line passes over the two ends of the segment, then past one of its narrowings the cocore
walks from `w` to `w'` in finitely many steps. -/
theorem IsColumn.exists_isTaper_reflTransGen_isCocoreStep [T2Space W] [IsManifold I ∞ W]
    (hΦ : IsColumn I Φ) {k n m : ℕ}
    {ξ : Fin k → ℝ → W}
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ)
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I (dented Φ) ξ b a)
    {w w' : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hw' : w' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hbw : ∀ i s, b i (s, 0) ∉ line Φ w ∧ b i (s, 0) ∉ line Φ w')
    (haw : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∉ line Φ w ∧ a j (s, 0) ∉ line Φ w')
    (hgen : IsWallGeneric Φ b a w w') :
    ∃ (c₁ : ℝ) (w₁ : ℝ → ℝ), IsTaper c₁ w₁ ∧
      Relation.ReflTransGen (IsCocoreStep Φ (narrowSet c₁ w₁ b a) (relCoreSet b a)) w w' := by
  rcases eq_or_ne w w' with rfl | hne
  · exact ⟨1, fun _ => 1, isTaper_one, Relation.ReflTransGen.refl⟩
  obtain ⟨δ₀, hδ₀, -, hend⟩ := hΦ.exists_end_margin hc h
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x => w + x • (w' - w) with hγ
  have hγ0 : γ 0 = w := by simp [hγ]
  have hγ1 : γ 1 = w' := by simp [hγ]
  have hγball : ∀ x ∈ Icc (0 : ℝ) 1, γ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun x hx => (convex_ball 0 1).segment_subset hw hw'
      (by rw [segment_eq_image']; exact ⟨x, hx, rfl⟩)
  have hγseg : ∀ x ∈ Icc (0 : ℝ) 1, γ x ∈ segment ℝ w w' := fun x hx => by
    rw [segment_eq_image']
    exact ⟨x, hx, rfl⟩
  -- the points of the segment under a centre line
  set Λ : Set ℝ := {x | x ∈ Icc (0 : ℝ) 1 ∧ ((∃ i s, b i (s, 0) ∈ line Φ (w + x • (w' - w))) ∨
    ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∈ line Φ (w + x • (w' - w)))} with hΛ
  have hΛfin : Λ.Finite := hgen.finite_crossing hΦ.injective hne h.1
  have hΛ01 : Λ ⊆ Ioo (0 : ℝ) 1 := by
    rintro x ⟨hx, hcross⟩
    refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
    · rintro rfl
      rw [zero_smul, add_zero] at hcross
      rcases hcross with ⟨i, s, hs⟩ | ⟨j, s, hs, hsa⟩
      · exact (hbw i s).1 hs
      · exact (haw j s hs).1 hsa
    · rintro rfl
      rw [one_smul, add_sub_cancel] at hcross
      rcases hcross with ⟨i, s, hs⟩ | ⟨j, s, hs, hsa⟩
      · exact (hbw i s).2 hs
      · exact (haw j s hs).2 hsa
  -- the walk past all small narrowings, between two points of the segment
  set K : ℝ → Set W := fun η => narrowSet η (taperFun δ₀ η) b a with hK
  set P : ℝ → ℝ → Prop := fun x y => ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ →
    Relation.ReflTransGen (IsCocoreStep Φ (K η) (relCoreSet b a)) (γ x) (γ y) with hP
  have htrans : ∀ x y z, P x y → P y z → P x z := by
    rintro x y z ⟨η₁, hη₁, h1⟩ ⟨η₂, hη₂, h2⟩
    exact ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η hη hle =>
      (h1 η hη (hle.trans (min_le_left _ _))).trans (h2 η hη (hle.trans (min_le_right _ _)))⟩
  -- a stretch with no point under a centre line
  have hfree : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → Disjoint (Icc x y) Λ → P x y := by
    intro x y hx hxy hy hdisj
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx, hxy.trans hy⟩
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hx.trans hxy, hy⟩
    have hsegball : segment ℝ (γ x) (γ y) ⊆ Metric.ball 0 1 :=
      (convex_ball 0 1).segment_subset (hγball x hxI) (hγball y hyI)
    have hsegγ : ∀ v ∈ segment ℝ (γ x) (γ y), ∃ t ∈ Icc x y, v = γ t := by
      intro v hv
      rw [segment_eq_image'] at hv
      obtain ⟨θ, hθ, rfl⟩ := hv
      refine ⟨x + θ * (y - x), ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩, ?_⟩
      simp only [hγ]
      module
    have hcore : Disjoint (relCoreSet b a) (wall Φ (γ x) (γ y)) := by
      rw [Set.disjoint_left]
      rintro p hp ⟨⟨v, t'⟩, ⟨hv, -⟩, hvp⟩
      obtain ⟨t, ht, rfl⟩ := hsegγ v hv
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hx.trans ht.1, ht.2.trans hy⟩
      have hline : p ∈ line Φ (γ t) := ⟨(γ t, t'), ⟨rfl, mem_univ _⟩, hvp⟩
      refine disjoint_left.1 hdisj ht ⟨htI, ?_⟩
      rcases hp with ⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩
      · exact Or.inl ⟨i, s, hline⟩
      · exact Or.inr ⟨j, s, ⟨hs0, hs1⟩, hline⟩
    obtain ⟨η₀, hη₀, -, hmiss⟩ := exists_forall_disjoint_narrowSet_taperFun h hδ₀ hend
      (hΦ.isClosed_wall (γ x) (γ y))
      (disjoint_left.2 fun p hp hpw => hp (image_mono (prod_mono hsegball subset_rfl) hpw)) hcore
    refine ⟨η₀, hη₀, fun η hη hle => Relation.ReflTransGen.single
      ⟨hγball x hxI, hγball y hyI, Or.inl ⟨segment ℝ (γ x) (γ y),
        (convex_segment _ _).isPreconnected, left_mem_segment ℝ _ _, right_mem_segment ℝ _ _,
        hsegball, fun v hv => (hmiss η hη hle).mono_right
          (image_mono (prod_mono (singleton_subset_iff.2 hv) (subset_univ _)))⟩⟩⟩
  -- a point under a centre line
  have hcross : ∀ μ ∈ Λ, ∃ ε > 0, ∀ x y, 0 ≤ x → μ - ε < x → x < μ → μ < y → y < μ + ε →
      y ≤ 1 → P x y := by
    rintro μ ⟨hμ, hcr⟩
    have hq₀ : γ μ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := hγball μ hμ
    have hmem : γ μ ∈ segment ℝ w w' := hγseg μ hμ
    have hlw : line Φ (γ μ) ⊆ wall Φ w w' :=
      image_mono (prod_mono (singleton_subset_iff.2 hmem) subset_rfl)
    have hlo : ∀ x ∈ line Φ (γ μ), x ∉ outer Φ := fun x hx =>
      not_not.2 (image_mono (prod_mono (singleton_subset_iff.2 hq₀) subset_rfl) hx)
    have key : ∃ ε > 0, ∀ x y : ℝ, -ε < x → x < 0 → 0 < y → y < ε → ∃ η₀ : ℝ, 0 < η₀ ∧
        ∀ η, 0 < η → η ≤ η₀ → Relation.ReflTransGen (IsCocoreStep Φ (K η) (relCoreSet b a))
          (γ μ + x • (w' - w)) (γ μ + y • (w' - w)) := by
      have hCK : ∀ η, 0 < η → η ≤ 1 → relCoreSet b a ⊆ K η := fun η hη hle =>
        relCoreSet_subset_narrowSet (isTaper_taperFun hη hle)
      rcases hcr with ⟨i₀, s₀, h₀⟩ | ⟨j₀, s₀, hs₀, h₀⟩
      · -- the strand is a closed band
        have hiso := hΦ.exists_isolated_band h hδ₀ hend hq₀
          (fun i s hs => by
            obtain ⟨h1, z, hz⟩ := hgen.band_band (γ μ) hmem i₀ i s₀ s h₀ hs
            exact ⟨h1.symm, z, hz⟩)
          (fun j s hs hsa => hgen.band_arc (γ μ) hmem i₀ j s₀ s hs h₀ hsa)
        have hopen : IsOpen (b i₀ ⁻¹' range Φ) := hΦ.isOpen_range.preimage (h.1.1 i₀).continuous
        exact exists_reflTransGen_isCocoreStep_of_strand hΦ.injective hq₀ hopen
          (show ((s₀, 0) : ℝ × ℝ) ∈ _ from line_subset_range Φ _ h₀) (fun p hp => hp)
          (fun p hp => (hΦ.contDiffAt_shadow (h.1.1 i₀ p) hp).contDiffWithinAt)
          (fun p hp => (hΦ.contDiffAt_height (h.1.1 i₀ p) hp).contDiffWithinAt) h₀
          (hΦ.height_mem_Ioo hc h (Or.inl ⟨i₀, s₀, 0, by simp, rfl⟩) (hlo _ h₀))
          (hgen.band_injective i₀ s₀ (hlw h₀)) (hgen.band_transverse i₀ s₀ (hlw h₀)) hiso hCK
          (fun q _ => Or.inl ⟨i₀, s₀ + q, congrArg (b i₀) (Prod.ext rfl (add_zero _).symm)⟩)
      · -- the strand is a rectangle
        have hs₀' : s₀ ∈ Ioo (0 : ℝ) 1 := hgen.arc_mem_Ioo j₀ s₀ hs₀ (hlw h₀)
        have hiso := hΦ.exists_isolated_arc h hδ₀ hend hq₀ hs₀ h₀
          (fun i s hs => hgen.band_arc (γ μ) hmem i j₀ s s₀ hs₀ hs h₀)
          (fun j s hs hsa => by
            obtain ⟨h1, h2⟩ := hgen.arc_arc (γ μ) hmem j₀ j s₀ hs₀ s hs h₀ hsa
            exact ⟨h1.symm, h2.symm⟩)
        have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
          prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
        have hrect : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := isOpen_Ioo.prod isOpen_Ioo
        have hopen : IsOpen ((Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ∩ a j₀ ⁻¹' range Φ) :=
          ((h.2.2.1 j₀).continuousOn.mono hsub).isOpen_inter_preimage hrect hΦ.isOpen_range
        have hat : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
            ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (a j₀) p := fun p hp =>
          (h.2.2.1 j₀).contMDiffAt (Filter.mem_of_superset (hrect.mem_nhds hp) hsub)
        exact exists_reflTransGen_isCocoreStep_of_strand hΦ.injective hq₀ hopen
          (show ((s₀, 0) : ℝ × ℝ) ∈ _ from ⟨⟨hs₀', by simp⟩, line_subset_range Φ _ h₀⟩)
          (fun p hp => hp.2)
          (fun p hp => (hΦ.contDiffAt_shadow (hat p hp.1) hp.2).contDiffWithinAt)
          (fun p hp => (hΦ.contDiffAt_height (hat p hp.1) hp.2).contDiffWithinAt) h₀
          (hΦ.height_mem_Ioo hc h (Or.inr ⟨j₀, s₀, 0, hs₀.1, hs₀.2, by simp, rfl⟩) (hlo _ h₀))
          (hgen.arc_injective j₀ s₀ hs₀ (hlw h₀)) (hgen.arc_transverse j₀ s₀ hs₀ (hlw h₀))
          hiso hCK fun q hq => Or.inr ⟨j₀, s₀ + q, hq.1.1.1.le, hq.1.1.2.le,
            congrArg (a j₀) (Prod.ext rfl (add_zero _).symm)⟩
    obtain ⟨ε, hε, hkey⟩ := key
    refine ⟨ε, hε, fun x y _ hx1 hx2 hy1 hy2 _ => ?_⟩
    obtain ⟨η₀, hη₀, hstep⟩ := hkey (x - μ) (y - μ) (by linarith) (by linarith) (by linarith)
      (by linarith)
    refine ⟨η₀, hη₀, fun η hη hle => ?_⟩
    have h1 : γ μ + (x - μ) • (w' - w) = γ x := by
      simp only [hγ]
      module
    have h2 : γ μ + (y - μ) • (w' - w) = γ y := by
      simp only [hγ]
      module
    rw [← h1, ← h2]
    exact hstep η hη hle
  obtain ⟨η₀, hη₀, hwalk⟩ := rel_zero_one_of_finite hΛfin hΛ01 htrans hfree hcross
  have h1 := hwalk (min η₀ 1) (lt_min hη₀ one_pos) (min_le_left _ _)
  rw [hγ0, hγ1] at h1
  exact ⟨min η₀ 1, taperFun δ₀ (min η₀ 1),
    isTaper_taperFun (lt_min hη₀ one_pos) (min_le_right _ _), h1⟩

end FurtherNotions.Column
