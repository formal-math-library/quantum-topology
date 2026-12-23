/-
Admissible position of lower circles by fingers off a closed set.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCircles
import Canon.Lemmas.FloerAnalysis.ISO.SingleCrossing
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.WindingPosition

/-!
# Admissible position off a closed set

One of the lower circles lies in a closed set `C` and meets some upper circle in a single point.
The other lower circles leave `C`, and the complement of `C` and the lower circles is connected.
Then an isotopy that fixes `C` carries the lower circles to ones that are transverse to given
curves and have the tips of manifold fingers at a given basepoint on the frontier of `C`.  Such
circles are admissible with the upper circles: the tips make the coefficients of the circles with
fingers vanish, and the single crossing that of the first.

## Main definitions and results

* `FurtherProofs.ContactClass.HasTips`: tips of `N`-fold fingers at a point.
* `FurtherProofs.ContactClass.exists_tips_fixing`: the isotopy.
* `FurtherProofs.ContactClass.HasTips.isAdmissibleDiagram`: admissibility.
-/

open Set Function Filter Topology FloerAnalysis MOV HeegaardFloer.CurveFamily
open Manifold3 (IsAdmissibleDiagram IsCrossingChart circleSet)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ}
  {α a : Fin n → Circle → S}

/-- A common point of two crossing families has a crossing chart for the circle of the first
family at this point and the second family. -/
theorem exists_isCrossingChart_range (hα : IsCurveFamily α) (ha : IsCurveFamily a)
    (hx : Crosses α a) {i : Fin n} {p : S} (hp : p ∈ range (α i) ∩ circleSet a) :
    ∃ c, IsCrossingChart univ (range (α i)) (circleSet a) p c := by
  obtain ⟨⟨s, rfl⟩, ht⟩ := hp
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 ht
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
  have hU : (⋃ k ∈ ({i}ᶜ : Set (Fin n)), range (α k))ᶜ ∈ 𝓝 (α i (Circle.exp θ)) := by
    refine ((Set.toFinite _).isClosed_biUnion fun k _ =>
      (isCompact_range (hα.continuous k)).isClosed).isOpen_compl.mem_nhds fun h => ?_
    obtain ⟨k, hk, u, hu⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hα.disjoint hk) ⟨u, hu⟩ (mem_range_self _)
  obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, hΨU, -, -, hax⟩ :=
    exists_straightening_crossing (n := 1) one_ne_zero hα ha hx hα.contMDiff ha.contMDiff
      ht.symm hU
  refine ⟨(Homeomorph.Set.univ S).toOpenPartialHomeomorph.trans Ψ, ?_, ?_, fun z hz => ?_⟩
  · simp [hΨ.target_eq]
  · simpa [hΨ.map_self] using Ψ.left_inv hΨ.mem_source
  · have hz' : Ψ.symm z ∈ Ψ.source := Ψ.map_target (hΨ.target_eq ▸ hz)
    have h := hax _ hz'
    rw [Ψ.right_inv (hΨ.target_eq ▸ hz)] at h
    refine ⟨Iff.trans ⟨fun hm => mem_iUnion.2 ⟨i, hm⟩, fun hm => ?_⟩ h.1, h.2⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    by_cases hki : k = i
    · exact hki ▸ hk
    · exact absurd (mem_iUnion₂.2 ⟨k, hki, hk⟩) (hΨU hz')

/-- Near the point `w`, inside `U`, there are *tips of `N`-fold fingers* of the circles `α i` with
`i ≠ i₀`: paths from `w` in `U` that cross such a circle `N` times in either direction and the
others not at all. -/
def HasTips (α : Fin n → Circle → S) (i₀ : Fin n) (U : Set S) (w : S) (N : ℕ) : Prop :=
  ∃ F : Isotopy.CutFamily S (Fin n), (∀ i, F.curve i = range (α i)) ∧
    ∀ i, i ≠ i₀ → ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ y ∉ F.union, ∃ γ : Path w y, (∀ t, γ t ∈ U) ∧
      Isotopy.crossing (F.isCut i) γ = e * N ∧
        ∀ j, j ≠ i → Isotopy.crossing (F.isCut j) γ = 0

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- Tips inside a set are tips inside a larger one. -/
theorem HasTips.mono {i₀ : Fin n} {U V : Set S} {w : S} {N : ℕ} (h : HasTips α i₀ U w N)
    (hUV : U ⊆ V) : HasTips α i₀ V w N := by
  obtain ⟨F, hF, h⟩ := h
  refine ⟨F, hF, fun i hi e he => ?_⟩
  obtain ⟨y, hy, γ, hγ, h⟩ := h i hi e he
  exact ⟨y, hy, γ, fun t => hUV (hγ t), h⟩

/-- **Fingers off a closed set.** -/
theorem exists_tips_fixing [CompactSpace S]
    (hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i))
    (hdis : Pairwise fun i j => Disjoint (range (α i)) (range (α j))) {κ : Type*} [Finite κ]
    {b : κ → Circle → S} (hb : ∀ j, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j))
    (hx : ∀ k j s t, α k s = b j t →
      (conj (HeegaardFloer.velocity (α k) s) * HeegaardFloer.velocity (b j) t).im ≠ 0)
    {i₀ : Fin n} {C : Set S} (hC : IsClosed C) (h0 : range (α i₀) ⊆ C)
    (hcut : ∀ i, i ≠ i₀ → ¬range (α i) ⊆ C)
    (hconn : IsPreconnected (C ∪ ⋃ i, range (α i))ᶜ) {w : S} (hwC : w ∈ C ∩ closure Cᶜ)
    (hwα : ∀ i, w ∉ range (α i)) {U : Set S} (hU : IsOpen U) (hwU : w ∈ U) (N : ℕ) :
    ∃ D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) C,
      (∀ k j s t, D.map 1 (α k s) = b j t →
        (conj (HeegaardFloer.velocity (D.map 1 ∘ α k) s) *
          HeegaardFloer.velocity (b j) t).im ≠ 0) ∧
      HasTips (fun i => D.map 1 ∘ α i) i₀ U w N := by
  classical
  obtain ⟨F, hF⟩ := Isotopy.exists_cutFamily_of_circles hα hdis
  let F₀ : Isotopy.CutFamily S {i // i ≠ i₀} :=
    { curve := fun i => F.curve i
      cut := fun i => F.cut i
      isCut := fun i => F.isCut i
      disjoint := fun i j hij => F.disjoint fun e => hij (Subtype.ext e)
      isConnected := fun i => F.isConnected i }
  have hF₀ : C ∪ F₀.union = C ∪ ⋃ i, range (α i) := by
    refine subset_antisymm (union_subset_union_right C fun x hx => ?_)
      (union_subset subset_union_left fun x hx => ?_)
    · obtain ⟨i, hi⟩ := F₀.mem_union.1 hx
      exact mem_iUnion.2 ⟨i, hF i ▸ hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      by_cases h : i = i₀
      · exact Or.inl (h0 (h ▸ hi))
      · exact Or.inr (F₀.mem_union.2 ⟨⟨i, h⟩, (hF i).symm ▸ hi⟩)
  have hwF₀ : w ∉ F₀.union := fun h => by
    obtain ⟨i, hi⟩ := F₀.mem_union.1 h
    exact hwα i (hF i ▸ hi)
  have hU' : IsOpen (U \ range (α i₀)) := hU.sdiff (hF i₀ ▸ (F.isCut i₀).isClosed)
  obtain ⟨D, Q, htr, hQ, htip⟩ := exists_windingTips_fixing (b := b)
    (m := ((↑) : {i // i ≠ i₀} → Fin n)) (F := F₀) hα hdis hb hx hC (fun i => hF i)
    (fun k hk => by
      obtain rfl : k = i₀ := by_contra fun h => hk ⟨⟨k, h⟩, rfl⟩
      exact h0) (by rwa [hF₀]) (fun i => (hF i).symm ▸ hcut i i.2) hU'
    ⟨w, hwC.2, JoinedIn.refl ⟨⟨hwU, hwα i₀⟩, hwC.1, hwF₀⟩⟩ N
  set F' := F.comap (D.back 1)
  have hF' : ∀ i, F'.curve i = range (D.map 1 ∘ α i) := fun i => by
    ext x
    show D.back 1 x ∈ F.curve i ↔ _
    rw [hF]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, by show D.map 1 (α i u) = x; rw [hu, D.map_back_one]⟩,
      fun ⟨u, hu⟩ => ⟨u, by rw [← hu]; exact (D.back_one_map _).symm⟩⟩
  have hF₀' : F'.curve i₀ = range (α i₀) := by
    rw [hF', show D.map 1 ∘ α i₀ = α i₀ from
      funext fun u => D.map_eq_self 1 _ (h0 (mem_range_self u))]
  refine ⟨D, htr, F', hF', fun i hi e he => ?_⟩
  obtain ⟨y, hy, γ, hγ, h1, h2⟩ := htip ⟨i, hi⟩ e he
  refine ⟨y, fun h => ?_, γ, fun t => (hγ t).1, h1, fun j hj => ?_⟩
  · obtain ⟨j, hj⟩ := F'.mem_union.1 h
    by_cases hj₀ : j = i₀
    · exact (hQ hy).1.2 (hF₀' ▸ hj₀ ▸ hj)
    · exact (hQ hy).2 ((F₀.comap (D.back 1)).mem_union.2 ⟨⟨j, hj₀⟩, hj⟩)
  · by_cases hj₀ : j = i₀
    · exact Isotopy.crossing_eq_zero _ _ fun t h => (hγ t).2 (hF₀' ▸ hj₀ ▸ h)
    · exact h2 ⟨j, hj₀⟩ fun e => hj (congrArg Subtype.val e)

/-- **Tips make a diagram admissible** with upper circles off them, one of which meets the circle
without tips in a single point. -/
theorem HasTips.isAdmissibleDiagram [CompactSpace S] [ConnectedSpace S] {w : S}
    {i₀ j₀ : Fin n} {N : ℕ} (h : HasTips α i₀ (⋃ j, range (a j))ᶜ w N) (hN : 0 < N)
    (hα : IsSystem {w} α) (ha : IsSystem {w} a) (hx : Crosses α a) {p : S}
    (hp : range (α i₀) ∩ range (a j₀) = {p}) : IsAdmissibleDiagram univ α a {w} := by
  classical
  have hlp : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  obtain ⟨F, hF, htip⟩ := h
  obtain ⟨G, hG⟩ := Isotopy.exists_cutFamily_of_circles ha.isSmoothEmbedding ha.disjoint
  have hGu : G.union = circleSet a := by simp only [Isotopy.CutFamily.union, circleSet, hG]
  have hfam := Diag.isCurveFamily_of_isSmoothEmbedding hα.isSmoothEmbedding hα.disjoint
  have hafam := Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint
  have hwG : w ∉ G.union := fun h => by
    obtain ⟨i, hi⟩ := G.mem_union.1 h
    exact disjoint_left.1 (ha.disjoint_avoid i) (hG i ▸ hi) rfl
  refine isAdmissibleDiagram_of_isWitness hfam hafam hx hF hG (fun h => h.elim (fun h => ?_) hwG)
    Subset.rfl fun v m L hL hpos => ?_
  · obtain ⟨i, hi⟩ := F.mem_union.1 h
    exact disjoint_left.1 (hα.disjoint_avoid i) (hF i ▸ hi) rfl
  -- the coefficients of the circles with fingers
  have hv : ∀ i, i ≠ i₀ → v i = 0 := fun i hi => by
    have key : ∀ e : ℝ, e = 1 ∨ e = -1 → 0 ≤ (v i : ℝ) * (e * N) := fun e he => by
      obtain ⟨y, hy, γ, hγ, h1, h2⟩ := htip i hi e he
      have hγG : ∀ t, γ t ∉ G.union := fun t => hGu ▸ hγ t
      have h := hL.value_sub_value γ hγG
      rw [hL.2 w rfl, sub_zero, Finset.sum_eq_single i (fun j _ hj => by rw [h2 j hj, mul_zero])
        (fun h => absurd (Finset.mem_univ i) h), h1] at h
      exact h ▸ hpos y fun h => h.elim hy (γ.target ▸ hγG 1)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 := key 1 (Or.inl rfl)
    have h2 := key (-1) (Or.inr rfl)
    have : (v i : ℝ) = 0 := by nlinarith
    exact_mod_cast this
  -- that of the other one
  let F₁ : Isotopy.CutFamily S Unit :=
    { curve := fun _ => F.curve i₀
      cut := fun _ => F.cut i₀
      isCut := fun _ => F.isCut i₀
      disjoint := fun i j hij => absurd rfl hij
      isConnected := fun _ => F.isConnected i₀ }
  have hcombo : ∀ x, F₁.combo (fun _ => v i₀) x = F.combo v x := fun x => by
    rw [Isotopy.CutFamily.combo, Isotopy.CutFamily.combo, Finset.sum_eq_single i₀
      (fun i _ hi => by rw [hv i hi, Int.cast_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ i₀) h)]
    simp [F₁]
  have hL₁ : Isotopy.IsPeriodicLift F₁ G {w} (fun _ => v i₀) m L :=
    ⟨fun x => by rw [hcombo]; exact hL.1 x, fun y hy => by
      rw [Isotopy.liftValue, hcombo]
      exact hL.2 y hy⟩
  have hpa : p ∈ range (α i₀) ∩ range (a j₀) := hp.symm.subset rfl
  have hv₀ : v i₀ = 0 := by
    refine hL₁.coeff_eq_zero_of_single_crossing (i := ()) (j := j₀) (p := p) ?_
      (fun k hk => absurd rfl hk) ?_ ?_
    · rw [hG, ← hp, ← hF]
    · rw [hGu, show F₁.union = range (α i₀) from (iUnion_const _).trans (hF i₀)]
      exact exists_isCrossingChart_range hfam hafam hx ⟨hpa.1, mem_iUnion.2 ⟨j₀, hpa.2⟩⟩
    · obtain ⟨u, rfl⟩ := hpa.2
      have : LocallyPathConnectedSpace Circle :=
        ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
      rw [hG, ← image_singleton,
        ← image_compl_eq_range_sdiff_image (ha.isSmoothEmbedding j₀).isEmbedding.injective]
      exact (isOpen_compl_singleton.isConnected_iff_isPathConnected.1
        ⟨⟨-u, Circle.neg_ne_self u⟩, TorusCircles.isPreconnected_circle_compl u⟩).image
        (ha.isSmoothEmbedding j₀).isEmbedding.continuous
  obtain rfl : v = 0 := funext fun i => by
    by_cases hi : i = i₀
    exacts [hi ▸ hv₀, hv i hi]
  exact ⟨rfl, hL.eq_zero_of_joinedIn fun y hy => ⟨w, rfl,
    (G.isClosed_union.isOpen_compl.isConnected_iff_isPathConnected.1
      ⟨⟨w, hwG⟩, hGu ▸ ha.isPreconnected_compl⟩).joinedIn w hwG y hy⟩⟩

end FurtherProofs.ContactClass

end
