/-
A relative framed link between two cocores can be put in general position.
-/
import Canon.Lemmas.FurtherNotions.Column.Slide.RayTransverse
import Canon.Lemmas.FurtherNotions.Column.Slide.Walk
import Canon.Lemmas.FurtherNotions.Column.Slide.WallGeneric

/-!
# General position of a link between two cocores

Let `Φ : plane × [0, 1] → W` be a column in a three-manifold.  A relative framed link of the region
with a dent which misses the cocores over two points `w₁`, `w₂` of the open unit disc is isotopic,
in the complement of these two cocores, to a link past which the cocore walks from `w₁` to `w₂` in
finitely many steps (`FurtherNotions.Column.IsCocoreStep`).

The link is first seen from a point `w''` near `w₂` from which the segment to `w₁` meets the shadows
of its centre lines finitely often and across
(`FurtherNotions.Column.IsColumn.exists_transverse_segment_of_disjoint`), while the cocores over the
segment from `w''` to `w₂` miss the link.  It is then put in general position over the segment from
`w₁` to `w''` (`FurtherNotions.Column.IsColumn.exists_isWallGeneric`) and narrowed, by isotopies that
avoid the cocore over `w₁` and the column over the segment from `w''` to `w₂`; the last step of the
walk is this free segment.

## Main results

* `FurtherNotions.Column.IsColumn.exists_reflTransGen_isCocoreStep`: the statement above.
-/

open Set Function Skein Skein.KRel
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.Column

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}

/-- A subset of the region with a dent which misses the cocore over a point of the open unit disc
has no point over this point of the disc. -/
theorem disjoint_line_of_disjoint_cocore {W : Type*}
    {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W} (hΦ : Injective Φ) {L : Set W}
    (hL : L ⊆ dented Φ) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hd : Disjoint L (cocore Φ q)) :
    Disjoint L (line Φ q) := by
  rw [Set.disjoint_left]
  rintro _ hx ⟨p, ⟨rfl, -⟩, rfl⟩
  exact disjoint_left.1 hd hx ((apply_mem_cocore_iff hΦ).2
    ⟨rfl, ((apply_mem_dented_iff hΦ).1 (hL hx)).resolve_left
      (not_le.2 (mem_ball_zero_iff.1 hq))⟩)

/-- **General position.**  A relative framed link of the region with a dent which misses the cocores
over `w₁` and `w₂` is isotopic, in the complement of these two cocores, to a link past which, with
the centre lines of some parametrisation, the cocore walks from `w₁` to `w₂` in finitely many steps.
-/
theorem IsColumn.exists_reflTransGen_isCocoreStep [T2Space W] [IsManifold I ∞ W] (hΦ : IsColumn I Φ)
    {w₁ w₂ : EuclideanSpace ℝ (Fin 2)} (hw₁ : w₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hw₂ : w₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) {k : ℕ} {ξ : Fin k → ℝ → W}
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ) {K : Set W}
    (hK : Directed.IsRelLink I (dented Φ \ (cocore Φ w₁ ∪ cocore Φ w₂)) ξ K) :
    ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I (dented Φ) ξ b a ∧
      Relation.EqvGen (Directed.RelBandIsotopic I (dented Φ \ (cocore Φ w₁ ∪ cocore Φ w₂)) ξ) K
        (bandSet b ∪ arcSet a) ∧
      Relation.ReflTransGen (IsCocoreStep Φ (bandSet b ∪ arcSet a) (relCoreSet b a)) w₁ w₂ := by
  have hcl : IsClosed (cocore Φ w₁ ∪ cocore Φ w₂) :=
    (hΦ.isClosed_cocore w₁).union (hΦ.isClosed_cocore w₂)
  obtain ⟨n, m, b, a, hp, rfl⟩ := hK
  obtain ⟨hpd, hdis⟩ := (isRelLinkParam_diff_iff hcl).1 hp
  by_cases hne : w₁ = w₂
  · subst hne
    exact ⟨n, m, b, a, hpd, Relation.EqvGen.refl _, Relation.ReflTransGen.refl⟩
  have hdw₁ : Disjoint (bandSet b ∪ arcSet a) (cocore Φ w₁) := hdis.mono_right subset_union_left
  have hdw₂ : Disjoint (bandSet b ∪ arcSet a) (cocore Φ w₂) := hdis.mono_right subset_union_right
  have hlow : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ outer Φ := fun i t ht =>
    lowCircle_subset_outer hΦ.injective (hc i t ht)
  -- a point `w''` near `w₂` from which the link is seen finitely often and across
  obtain ⟨w'', hw'', hne'', hfree, hfb, hfa, htb, hta⟩ :=
    hΦ.exists_transverse_segment_of_disjoint (N := dented Φ) subset_rfl hlow hpd hw₁ hw₂ hne
      hdw₁ hdw₂
  -- the closed set which the isotopies avoid
  set C₀ : Set W := cocore Φ w₁ ∪ wall Φ w'' w₂ with hC₀def
  have hC₀ : IsClosed C₀ := (hΦ.isClosed_cocore w₁).union (hΦ.isClosed_wall w'' w₂)
  have hsegC : ∀ q ∈ segment ℝ w'' w₂, cocore Φ q ⊆ C₀ := fun q hq =>
    (image_mono (prod_mono (singleton_subset_iff.2 hq) (subset_univ _))).trans subset_union_right
  have hsubC : cocore Φ w₁ ∪ cocore Φ w₂ ⊆ C₀ :=
    union_subset subset_union_left (hsegC w₂ (right_mem_segment ℝ w'' w₂))
  have hdC₀ : Disjoint (bandSet b ∪ arcSet a) C₀ := by
    rw [disjoint_union_right]
    refine ⟨hdw₁, disjoint_left.2 ?_⟩
    rintro _ hx ⟨⟨q, t⟩, ⟨hq, -⟩, rfl⟩
    exact disjoint_left.1 (disjoint_line_of_disjoint_cocore hΦ.injective hpd.subset
      ((convex_ball 0 1).segment_subset hw'' hw₂ hq) (hfree q hq)) hx
      (mem_image_of_mem Φ ⟨rfl, mem_univ _⟩)
  have hp₀ : IsRelLinkParam I (dented Φ \ C₀) ξ b a := (isRelLinkParam_diff_iff hC₀).2 ⟨hpd, hdC₀⟩
  -- the shadows of the centre lines avoid `w₁` and `w''`
  have hmiss : ∀ x ∈ bandSet b ∪ arcSet a, x ∉ line Φ w₁ ∧ x ∉ line Φ w'' := fun x hx =>
    ⟨disjoint_left.1 (disjoint_line_of_disjoint_cocore hΦ.injective hpd.subset hw₁ hdw₁) hx,
      disjoint_left.1 (disjoint_line_of_disjoint_cocore hΦ.injective hpd.subset hw''
        (hfree w'' (left_mem_segment ℝ w'' w₂))) hx⟩
  have hbw : ∀ i s, b i (s, 0) ∉ line Φ w₁ ∧ b i (s, 0) ∉ line Φ w'' := fun i s =>
    hmiss _ (Or.inl ⟨i, s, 0, by simp, rfl⟩)
  have haw : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∉ line Φ w₁ ∧ a j (s, 0) ∉ line Φ w'' :=
    fun j s hs => hmiss _ (Or.inr ⟨j, s, 0, hs.1, hs.2, by simp, rfl⟩)
  -- general position over the segment from `w₁` to `w''`
  have hta' : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∈ wall Φ w₁ w'' → s ∈ Ioo (0 : ℝ) 1 ∧
      ∀ x : ℝ, deriv (fun s => shadow Φ (a j (s, 0))) s ≠ x • (w'' - w₁) := hta
  obtain ⟨b₁, a₁, hp₁, hiso₁, hbw₁, haw₁, hgen⟩ :=
    hΦ.exists_isWallGeneric hC₀ hc hp₀ hw₁ hw'' (Ne.symm hne'') hbw haw hfb hfa htb hta'
  obtain ⟨hp₁d, hd₁⟩ := (isRelLinkParam_diff_iff hC₀).1 hp₁
  -- the walk past a narrowing
  obtain ⟨c₁, v₁, htaper, hsteps⟩ :=
    hΦ.exists_isTaper_reflTransGen_isCocoreStep hc hp₁d hw₁ hw'' hbw₁ haw₁ hgen
  have hdn : Disjoint (narrowSet c₁ v₁ b₁ a₁) C₀ := hd₁.mono_left (narrowSet_subset htaper)
  have hnar : Directed.RelBandIsotopic I (dented Φ \ C₀) ξ (bandSet b₁ ∪ arcSet a₁)
      (narrowSet c₁ v₁ b₁ a₁) := by
    have h1 := hp₁d.relBandIsotopic_narrowSet isTaper_one htaper hC₀
      (by rw [narrowSet_one]; exact hd₁) hdn
    rwa [narrowSet_one] at h1
  refine ⟨n, m, thinBand c₁ b₁, narrowArc (fun _ => v₁) a₁, hp₁d.narrow_of_isTaper htaper,
    ?_, ?_⟩
  · exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ (hiso₁.diff_mono hC₀ hcl hsubC))
      (Relation.EqvGen.rel _ _ (hnar.diff_mono hC₀ hcl hsubC))
  · -- the last step: the free segment from `w''` to `w₂`
    rw [relCoreSet_narrow]
    exact hsteps.tail ⟨hw'', hw₂, Or.inl ⟨segment ℝ w'' w₂,
      (convex_segment w'' w₂).isPreconnected, left_mem_segment ℝ w'' w₂,
      right_mem_segment ℝ w'' w₂, (convex_ball 0 1).segment_subset hw'' hw₂,
      fun q hq => hdn.mono_right (hsegC q hq)⟩⟩

end FurtherNotions.Column
