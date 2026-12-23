/-
Matched closures of a knot differ by a regluing.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.Matching
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.PreferredClosure

/-!
# Regluing between matched closures of a knot

Matched closures of a knot differ by cutting along the surface of the first closure and gluing
again.  The logarithms of the quotient of the maps dual to the capped surfaces fit together off the
surface, where they have a limit from either side.

## Main results

* `InstantonKnot.IsFolding.exists_desc`: maps descend to a folded space cut along the image of the
  top.
* `InstantonKnot.IsMatching.exists_isReglued`: the regluing between matched closures.
-/

open Set Topology Sutured Filter
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

/-- A map of the unfolded space that agrees at points glued at one height descends to the folded
space.  There it is continuous off the image of the top, and on a side of the collar that lies in
the upper part. -/
theorem IsFolding.exists_desc {S X Y W : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace W] {e : X → ℝ} {q : X → Y}
    (hq : IsFolding e q) (he : Continuous e) {F : X → W} (hF : Continuous F)
    (h : ∀ x x', e x = e x' → q x = q x' → F x = F x') {u : S × ℝ → Y} (hu : IsOpenEmbedding u)
    (hu0 : range (fun p => u (p, 0)) = q '' {x | e x = 1}) {J : Set ℝ}
    (hJ : ∀ p, ∀ᶠ w in 𝓝 (p, (0 : ℝ)), w.2 ∈ J → w.2 ≠ 0 → ∃ x, q x = u w ∧ 0 < e x) :
    ∃ n : Y → W, (∀ x, e x ≠ -1 → n (q x) = F x) ∧
      (∀ y ∉ range fun p => u (p, 0), ContinuousAt n y) ∧ ContinuousOn (n ∘ u) {w | w.2 ∈ J} := by
  choose s hs hqs using hq.exists_ne
  have hn : ∀ x, e x ≠ -1 → F (s (q x)) = F x := fun x hx => by
    refine h _ _ ?_ (hqs _)
    rcases hq.height _ _ (hqs (q x)) with h | h | h
    exacts [h, absurd h.2 hx, absurd h.1 (hs _)]
  refine ⟨fun y => F (s y), hn, fun y hy => hq.continuousAt he hF hn (hu0 ▸ hy),
    hq.continuousOn he hF hn hu.continuous ?_⟩
  rintro ⟨p, t⟩ - hm
  obtain ⟨p', hp⟩ := hu0.superset hm
  obtain rfl : 0 = t := (Prod.ext_iff.1 (hu.injective hp)).2
  filter_upwards [(hJ p).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w h1 h2
  by_cases h3 : w.2 = 0
  · obtain ⟨x, hx, hxw⟩ := hu0.subset (mem_range_self w.1)
    exact ⟨x, hxw.trans (congrArg u (Prod.ext rfl h3.symm)),
      one_pos.trans_eq (show e x = 1 from hx).symm⟩
  · exact h1 h2 h3

/-- **Matched closures differ by a regluing**, and the logarithms on the pieces fit together off the
surface.  Their common value `n` is continuous at the surface from below, and `n'` is its
continuation to the surface from above. -/
theorem IsMatching.exists_isReglued {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
    {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1} {G G' : KnotClosure K oZ}
    {a : C(unitInterval, G.closure.T)} {μ : G.M ≃ₜ G'.M}
    {e : Fin G.sutures.numAnnuli ≃ Fin G'.sutures.numAnnuli} {c : Fin G.sutures.numAnnuli → Circle}
    {τ : G.closure.T ≃ₜ G'.closure.T} {l : C(G.M, ℝ)} {m : C(Icc (-1 : ℝ) 1 × G.closure.T, ℝ)}
    (h : IsMatching G G' a μ e c τ l m) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
    [ConnectedSpace S] (oS : Manifold.Orientation (𝓡 2) S) {u : S × ℝ → G.Y}
    (hu : IsOpenEmbedding u) (hd : IsDual G.closure.dual u) :
    ∃ (v : S × ℝ → G'.Y) (φ : S ≃ₜ S) (Ψ : G.Y ≃ G'.Y) (n : G.Y → ℝ) (n' : S × ℝ → ℝ),
      (IsReglued u v φ Ψ ∧ oS.HomeomorphPreserves oS φ ∧ IsDual G'.closure.dual v) ∧
      -- the values off the bottom
      ((∀ x ∉ G.sutures.rMinus, Ψ (G.closure.inclM x) = G'.closure.inclM (μ x) ∧
          n (G.closure.inclM x) = l x) ∧
        ∀ q : Icc (-1 : ℝ) 1 × G.closure.T, (q.1 : ℝ) ≠ -1 →
          Ψ (G.closure.inclT q) = G'.closure.inclT (q.1, τ q.2) ∧ n (G.closure.inclT q) = m q) ∧
      -- the values at the bottom
      ((∀ x ∈ G.sutures.rMinus, ∀ p, G.closure.inclM x = u (p, 0) →
          G'.closure.inclM (μ x) = v (φ p, 0) ∧ n' (p, 0) = l x) ∧
        ∀ q : Icc (-1 : ℝ) 1 × G.closure.T, (q.1 : ℝ) = -1 → ∀ p, G.closure.inclT q = u (p, 0) →
          G'.closure.inclT (q.1, τ q.2) = v (φ p, 0) ∧ n' (p, 0) = m q) ∧
      (∀ y, G'.cappedDual (Ψ y) = G.cappedDual y * Complex.exp (n y * .I)) ∧
      (∀ y ∉ range fun p => u (p, 0), ContinuousAt n y) ∧ ContinuousOn (n ∘ u) {x | x.2 ≤ 0} ∧
      ContinuousOn n' {x | 0 ≤ x.2} ∧ ∀ p, ∀ t > 0, n (u (p, t)) = n' (p, t) := by
  obtain ⟨i, -⟩ := h.exists_ends
  have hb := meets_annuli_of_isKnotExterior G.isKnotExterior
  obtain ⟨v, φ, Ψ, hv, hφ, hdv, hΨM, hΨT⟩ := exists_oriented_isReglued_closure hb i
    h.isSuturedHomeomorph G.closure G'.closure h.apply_edge oS hu hd
  obtain ⟨f, g, hf⟩ := exists_isHeight (GaugeAnalysis.Closure.tori_eq_empty_of_meets_annuli hb)
  obtain ⟨hneg, hpos⟩ := eventually_sides hf i G.closure (.refl _) hu hd
  have : CompactSpace G.closure.T := G.closure.isOfType.compactSpace
  have hq := isFolding_pieces hf G.closure (.refl _)
  have he := continuous_piecesHeight (T := G.closure.T) hf
  have hu0 : range (fun p => u (p, 0)) =
      pieces G.closure (.refl _) '' {x | piecesHeight f g x = 1} := by
    rw [image_pieces_top hf]
    ext y
    rw [← hd.eq_one_iff, G.closure.dual_eq_one]
    rfl
  -- the logarithm and the map to the second closure, on the pieces
  let F : G.M ⊕ Icc (-1 : ℝ) 1 × G.closure.T → ℝ × G'.Y :=
    Sum.elim (fun x => (l x, G'.closure.inclM (μ x))) fun q => (m q, G'.closure.inclT (q.1, τ q.2))
  have hF : Continuous F := by
    refine Continuous.sumElim ?_ ?_ <;> fun_prop
  have hglue : ∀ i z (t : Icc (-1 : ℝ) 1),
      F (.inl (G.sutures.collar i (z, (t : ℝ)))) = F (.inr (t, G.closure.edge i z)) := fun i z t =>
    Prod.ext (h.apply_collar i z t) <| by
      change G'.closure.inclM (μ _) = G'.closure.inclT (t, τ (G.closure.edge i z))
      rw [h.isSuturedHomeomorph.apply_collar i z t t.2, h.apply_edge, G'.closure.glue]
      rfl
  have hFq : ∀ x x', piecesHeight f g x = piecesHeight f g x' →
      pieces G.closure (.refl _) x = pieces G.closure (.refl _) x' → F x = F x' := by
    intro x x' h1 h2
    have h3 := (pieces_eq_iff hf G.closure (.refl _) h1).1 h2
    rcases x with x | ⟨t, y⟩ <;> rcases x' with x' | ⟨t', y'⟩
    · exact congrArg (F ∘ .inl) h3
    · obtain ⟨i, z, rfl, rfl⟩ := h3
      exact hglue i z t'
    · obtain ⟨i, z, rfl, rfl⟩ := h3
      exact (hglue i z t).symm
    · exact congrArg (F ∘ .inr) h3
  obtain ⟨N, hN, hNc, hNu⟩ := hq.exists_desc he hF hFq hu hu0 (J := Iic 0) fun p =>
    (hneg p).mono fun w h1 h2 h3 => h1 (lt_of_le_of_ne h2 h3)
  obtain ⟨N', hN', -, hNu'⟩ := hq.neg.exists_desc he.neg hF
    (fun x x' h1 => hFq x x' (neg_injective h1)) hu
    (by simpa only [neg_eq_iff_eq_neg, ← hq.top_eq_bottom] using hu0) (J := Ici 0) fun p =>
      (hpos p).mono fun w h1 h2 h3 => (h1 (lt_of_le_of_ne h2 (Ne.symm h3))).imp fun x hx =>
        hx.imp_right neg_pos.2
  have hΨ : ∀ y, (N y).2 = Ψ y := fun y => by
    obtain ⟨x, hx, rfl⟩ := hq.exists_ne y
    rw [hN x hx]
    rcases x with x | q
    · exact (hΨM x fun h1 => hx ((hf.eq_neg_one_iff x).2 h1)).symm
    · exact (hΨT q fun h1 => hx ((hf.eq_neg_one_iff' _ q.1.2).2 h1)).symm
  have hNN : ∀ p, ∀ t > 0, N (u (p, t)) = N' (u (p, t)) := fun p t ht => by
    obtain ⟨x, hx⟩ := hq.surjective (u (p, t))
    have h1 := hq.ne_of_notMem (x := x) fun h2 => by
      obtain ⟨p', hp⟩ := hu0.superset (hx ▸ h2)
      exact ht.ne (Prod.ext_iff.1 (hu.injective hp)).2
    rw [← hx, hN x h1.2, hN' x fun h2 => h1.1 (neg_injective h2)]
  -- the map to the second closure at the surface, from above
  have hv0 : ∀ p, v (φ p, 0) = (N' (u (p, 0))).2 := fun p => by
    have h1 : Tendsto (fun t : ℝ => v (φ p, t)) (𝓝[>] 0) (𝓝 (v (φ p, 0))) :=
      (Continuous.tendsto (hv.isOpenEmbedding_target.continuous.comp (by fun_prop)) 0).mono_left
        nhdsWithin_le_nhds
    have h2 : ContinuousOn (fun t : ℝ => N' (u (p, t))) (Ici 0) :=
      hNu'.comp (f := fun t => (p, t)) (by fun_prop) fun t ht => ht
    refine tendsto_nhds_unique (h1.congr' ?_) ((h2 0 self_mem_Ici).mono Ioi_subset_Ici_self).snd
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← hv.apply_of_pos p t ht, ← hΨ, hNN p t ht]
  have hbot : ∀ x, piecesHeight f g x = -1 → ∀ p, pieces G.closure (.refl _) x = u (p, 0) →
      (F x).2 = v (φ p, 0) ∧ (N' (u (p, 0))).1 = (F x).1 := fun x hx p hp => by
    rw [hv0, ← hp, hN' x (by norm_num [hx])]
    exact ⟨rfl, rfl⟩
  refine ⟨v, φ, Ψ, fun y => (N y).1, fun w => (N' (u w)).1, ⟨hv, hφ, hdv⟩,
    ⟨fun x hx => ⟨hΨM x hx, ?_⟩, fun q hq => ⟨hΨT q hq, ?_⟩⟩,
    ⟨fun x hx => hbot (.inl x) ((hf.eq_neg_one_iff x).2 hx),
      fun q hq => hbot (.inr q) ((hf.eq_neg_one_iff' _ q.1.2).2 hq)⟩, fun y => ?_,
    fun y hy => (hNc y hy).fst, hNu.fst, hNu'.fst, fun p t ht => congrArg Prod.fst (hNN p t ht)⟩
  · exact congrArg Prod.fst (hN (.inl x) fun h1 => hx ((hf.eq_neg_one_iff x).1 h1))
  · exact congrArg Prod.fst (hN (.inr q) fun h1 => hq ((hf.eq_neg_one_iff' _ q.1.2).1 h1))
  · obtain ⟨x, hx, rfl⟩ := hq.exists_ne y
    simp only [← hΨ, hN x hx]
    rcases x with x | q
    · exact h.apply_inclM x
    · exact h.apply_inclT q.1 q.2

end FurtherProofs.InstantonKnot
