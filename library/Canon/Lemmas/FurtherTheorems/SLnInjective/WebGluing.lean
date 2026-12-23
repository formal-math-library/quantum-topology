/-
Gluing webs along open sets.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.WebStars
import Canon.Lemmas.Skein.SLnSkein.StateWeight

/-!
# Gluing webs

Sets of oriented framed points, vertices and end points that agree near each point with those of
some web are those of a web, if they have a compact set of points and the ends on one wall have
different heights.

## Main results

* `FurtherTheorems.SLnInjective.exists_framedWeb_of_agreeNear`: the web.
-/

open Set Filter Skein
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ} {A B : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))}
  {V V' : Set (S × ℝ)} {T T' : Fin n → Set (S × ℝ)} {p : S × ℝ}

/-- The star is an end on a wall also as one of another set. -/
theorem Star.IsWallEnd.congr {s : Star A p} (hs : s.IsWallEnd) (h : AgreeNear A B p) :
    (s.congr h).IsWallEnd :=
  ⟨hs.num_eq, hs.vertical⟩

/-- Being a web near a point depends on the data near it only. -/
theorem IsWebAt.congr (hW : IsWebAt A V T p) (h : AgreeNear A B p) (hV : p ∈ V ↔ p ∈ V')
    (hT : ∀ k, p ∈ T k ↔ p ∈ T' k) : IsWebAt B V' T' p := by
  rcases hW with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, s, h4⟩
  · exact Or.inl ⟨h1, fun k hk => h2 k ((hT k).2 hk), h3.congr h hV⟩
  · exact Or.inr ⟨h1, fun hV' => h2 (hV.2 hV'), by simpa only [hT] using h3, s.congr h, h4.congr h⟩

/-- A subset of a compact set is finite if it is so near each point of it. -/
theorem finite_of_eventually {X : Type*} [TopologicalSpace X] {K V : Set X} (hK : IsCompact K)
    (hV : V ⊆ K) (h : ∀ p ∈ K, ∃ V' : Set X, V'.Finite ∧ ∀ᶠ q in 𝓝 p, q ∈ V → q ∈ V') :
    V.Finite := by
  choose! V' hfin hV' using h
  obtain ⟨s, hs, hKs⟩ := hK.elim_nhds_subcover (fun p => {q | q ∈ V → q ∈ V' p}) hV'
  refine (s.finite_toSet.biUnion fun p hp => hfin p (hs p hp)).subset fun q hq => ?_
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hKs (hV hq))
  exact mem_iUnion₂.2 ⟨p, hp, hqp hq⟩

/-- **Sets that agree near each point with a web are a web.** -/
theorem exists_framedWeb_of_agreeNear [T2Space S] (hA : IsCompact (Sigma.fst '' A))
    (hVA : V ⊆ Sigma.fst '' A) (hTA : ∀ k, T k ⊆ Sigma.fst '' A)
    (h : ∀ p ∈ Sigma.fst '' A, ∃ W : FramedWeb I S n, AgreeNear W.frames A p ∧
      (∀ᶠ q in 𝓝 p, q ∈ W.vertices ↔ q ∈ V) ∧ ∀ k, ∀ᶠ q in 𝓝 p, q ∈ W.states k ↔ q ∈ T k)
    (hheight : ∀ p ∈ ⋃ k, T k, ∀ q ∈ ⋃ k, T k, connectedComponentIn (I.boundary S) p.1 =
      connectedComponentIn (I.boundary S) q.1 → p.2 = q.2 → p = q) :
    ∃ W : FramedWeb I S n, W.frames = A ∧ W.vertices = V ∧ W.states = T := by
  refine exists_framedWeb hA (fun p hp => ?_) (finite_of_eventually hA hVA fun p hp => ?_)
    (fun k => finite_of_eventually hA (hTA k) fun p hp => ?_) hVA hTA hheight
  · obtain ⟨W, h1, h2, h3⟩ := h p hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact (isWebAt_framedWeb W ⟨x, (h1.self_of_nhds x rfl).2 hx, rfl⟩).congr h1 h2.self_of_nhds
      fun k => (h3 k).self_of_nhds
  · obtain ⟨W, -, h2, -⟩ := h p hp
    exact ⟨W.vertices, W.finite_vertices, h2.mono fun q hq => hq.2⟩
  · obtain ⟨W, -, -, h3⟩ := h p hp
    exact ⟨W.states k, W.finite_states k, (h3 k).mono fun q hq => hq.2⟩

end FurtherTheorems.SLnInjective
