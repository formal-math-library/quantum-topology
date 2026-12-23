/-
What the entries of a Reidemeister move say about its map.
-/
import Canon.Lemmas.FloerLinks.Sweep.Components
import Canon.Lemmas.FloerLinks.TangleMaps.Realisations
import Canon.Lemmas.FoamCategories.Lasagna.Insertion
import Canon.Lemmas.FoamCategories.Reidemeister.NormalizedMaps

/-!
# The pieces of the map of a Reidemeister move

A chain map made of pieces is determined by them, so the map of a move has an inverse up to homotopy
made of the pieces for the way back.  This is the map of the move backwards, and one of the two maps
is normalised.

## Main results

* `FoamCat.eq_of_isLocalMapWith`: the pieces determine the map.
* `FoamCat.IsSheetBeside.isDiscs`: a sheet beside a cup or cap consists of discs.
* `FoamCat.IsReidemeisterMap.exists_inverse`: **the inverse of a map of a move is one.**
* `FoamCat.IsReidemeisterMap.exists_pieces`: **the map of a move, its inverse and their pieces.**
-/

open GlFoam

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {d : ℤ} {U : Set (ℝ × ℝ)} {m : ℕ}

/-- **A map made of pieces is determined by them.** -/
theorem eq_of_isLocalMapWith (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    {terms : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {f g : GradedChainMap N D D' d}
    (hf : IsLocalMapWith U m terms f) (hg : IsLocalMapWith U m terms g) : f = g := by
  have h : f.toFun = g.toFun := funext fun i => FloerLinks.Sweep.component_ext (fun r r' => by
    by_cases hs : SameOuter D D' m r r'
    · obtain ⟨W, hW, hf⟩ := (hf r r').2 hs
      obtain ⟨V, hV, hg⟩ := (hg r r').2 hs
      rw [hf, hg]
      exact Finset.sum_congr rfl fun k _ => congrArg _
        (FloerLinks.TangleMaps.foamMap_eq_of_isRealizedBy hU hUc (hW k) (hV k))
    · rw [(hf r r').1 hs, (hg r r').1 hs]) i
  cases f
  cases g
  cases h
  rfl

/-- A tangle equivalence read backwards is one. -/
theorem IsTangleEquivalence.symm {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    (h : IsTangleEquivalence D D' U m tf tg) : IsTangleEquivalence D' D U m tg tf :=
  fun E' E m' hA hs' hs =>
    have ⟨f, g, hf, hg, hfg⟩ := h E E' m' hA.symm hs hs'
    ⟨g, f, hg, hf, hfg.2, hfg.1⟩

/-- A third move read backwards is one. -/
theorem IsThirdMove.symm {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (h : IsThirdMove D D' U m c c') : IsThirdMove D' D U m c' c :=
  have ⟨hs, hs', ⟨l, l', hl, hl', he⟩, hc, hc', hm⟩ := h
  ⟨hs', hs, ⟨l', l, hl', hl, he.symm⟩, hc', hc, iff_not_comm.1 hm⟩

/-- The entries of a third move read backwards are those of one. -/
theorem HasThirdEntries.symm {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} (h : HasThirdEntries m c c' tf tg) :
    HasThirdEntries m c' c tg tf :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- A move read backwards is one. -/
theorem IsMoveMatrix.symm {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    (h : IsMoveMatrix D D' U m tf tg) : IsMoveMatrix D' D U m tg tf := by
  rcases h with h | h | h | h | ⟨c, c', h, he⟩
  exacts [.inr (.inl h), .inl h, .inr (.inr (.inr (.inl h))), .inr (.inr (.inl h)),
    .inr (.inr (.inr (.inr ⟨c', c, h.symm, he.symm⟩)))]

/-- The map of a move, an inverse up to homotopy and the pieces of both. -/
theorem IsReidemeisterMap.exists_matrix {f : GradedChainMap N D D' 0} (h : IsReidemeisterMap U f) :
    ∃ (m : ℕ) (g : GradedChainMap N D' D 0) (tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)),
      AgreeOutside D D' U m ∧ IsLocalMapWith U m tf f ∧ IsLocalMapWith U m tg g ∧
      f.IsHomotopyInverse g ∧ IsTangleEquivalence D D' U m tf tg ∧ IsMoveMatrix D D' U m tf tg := by
  obtain ⟨m, tf, tg, hA, hf, ht, hm⟩ := h
  have refl : ∀ E : DrawnDiagram, SameInside E E U m m := fun E =>
    ⟨rfl, rfl, fun c c' _ he => by
      obtain rfl : c = c' := Fin.ext (by omega)
      exact ⟨rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨f', g, hf', hg, hfg⟩ := ht D D' m hA (refl D) (refl D')
  obtain rfl := eq_of_isLocalMapWith hA.1 hA.2.1.isClosed hf hf'
  exact ⟨m, g, tf, tg, hA, hf, hg, hfg, ht, hm⟩

/-- **The map of a move has an inverse up to homotopy that is the map of the move backwards.** -/
theorem IsReidemeisterMap.exists_inverse {f : GradedChainMap N D D' 0}
    (h : IsReidemeisterMap U f) :
    ∃ g : GradedChainMap N D' D 0, IsReidemeisterMap U g ∧ f.IsHomotopyInverse g :=
  have ⟨m, g, tf, tg, hA, _, hg, hfg, ht, hm⟩ := h.exists_matrix
  ⟨g, ⟨m, tg, tf, hA.symm, hg, ht.symm, hm.symm⟩, hfg⟩

/-- A subspace homeomorphic to a ball is closed and connected. -/
theorem isClosed_isPreconnected_of_homeomorph {X : Type*} [TopologicalSpace X] [T2Space X]
    {A : Set X} (e : A ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) : IsClosed A ∧ IsPreconnected A := by
  have hr : Set.range (fun y => (e.symm y : X)) = A :=
    (e.symm.surjective.range_comp _).trans Subtype.range_coe
  have hc : Continuous fun y => (e.symm y : X) := continuous_subtype_val.comp e.symm.continuous
  have : CompactSpace (Metric.closedBall (0 : ℝ × ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : PreconnectedSpace (Metric.closedBall (0 : ℝ × ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  exact ⟨hr ▸ (isCompact_range hc).isClosed, hr ▸ isPreconnected_range hc⟩

/-- Of two disjoint closed sets a connected one is a component of their union. -/
theorem connectedComponentIn_union {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsClosed A ∧ IsPreconnected A) (hB : IsClosed B) (h : Disjoint A B) {x : X}
    (hx : x ∈ A) : connectedComponentIn (A ∪ B) x = A := by
  refine subset_antisymm (fun y hy => ?_)
    (hA.2.subset_connectedComponentIn hx Set.subset_union_left)
  have hsub := connectedComponentIn_subset (A ∪ B) x
  by_contra hyA
  obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn (F := A ∪ B) (x := x)) A B hA.1 hB hsub
    ⟨x, mem_connectedComponentIn (.inl hx), hx⟩ ⟨y, hy, (hsub hy).resolve_left hyA⟩
  exact Set.disjoint_left.1 h hz.1 hz.2

/-- **A sheet beside a cup or cap consists of discs.** -/
theorem IsSheetBeside.isDiscs {T : LocalTerm N} {h : ℝ} {A B : Set ((ℝ × ℝ) × ℝ)}
    (hT : IsSheetBeside T h A B) {through : Prop} (hthrough : ¬through) : T.IsDiscs through := by
  obtain ⟨hc, hd, hs, hAB, ⟨eA⟩, ⟨eB⟩, -⟩ := hT
  have hA := isClosed_isPreconnected_of_homeomorph eA
  have hB := isClosed_isPreconnected_of_homeomorph eB
  refine ⟨hc, hd, fun x hx => ⟨?_, fun h => absurd h hthrough⟩⟩
  rw [hs] at hx ⊢
  rcases hx with hx | hx
  · rw [connectedComponentIn_union hA hB.1 hAB hx]
    exact ⟨eA⟩
  · rw [Set.union_comm, connectedComponentIn_union hB hA.1 hAB.symm hx]
    exact ⟨eB⟩

/-- In a first move the map that makes a positive curl, or removes a negative one, is a piece of
discs between the choices oriented inside. -/
theorem HasFirstEntries.exists_isDiscs {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    (h : HasFirstEntries D' m tf tg) (hn : D'.numCrossings = m + 1) :
    (∀ c : Fin D'.numCrossings, m ≤ (c : ℕ) → D'.IsPositive c) ∧
        (∃ T : LocalTerm N, T.IsDiscs False ∧ tf 0 0 = [T]) ∨
      (∀ c : Fin D'.numCrossings, m ≤ (c : ℕ) → ¬D'.IsPositive c) ∧
        ∃ T : LocalTerm N, T.IsDiscs False ∧ tg 0 0 = [T] := by
  have hc : ∀ c : Fin D'.numCrossings, m ≤ (c : ℕ) → c = ⟨m, by omega⟩ := fun c hc =>
    Fin.ext (by simp only; omega)
  obtain ⟨h₁, h₂⟩ := h.1 ⟨m, by omega⟩ rfl
  by_cases hp : D'.IsPositive ⟨m, by omega⟩
  · obtain ⟨T, A, B, hT, e⟩ := (h₁ hp).1
    exact .inl ⟨fun c hm => hc c hm ▸ hp, T, hT.isDiscs id, e⟩
  · obtain ⟨T, A, B, hT, e⟩ := (h₂ hp).2
    exact .inr ⟨fun c hm => hc c hm ▸ hp, T, hT.isDiscs id, e⟩

/-- The map that makes the crossings of a second move is a piece of discs between the choices
oriented inside. -/
theorem HasSecondEntries.exists_isDiscs {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    (h : HasSecondEntries D' U m tf tg) : ∃ T : LocalTerm N, T.IsDiscs False ∧ tf 0 0 = [T] := by
  by_cases hp : RunsParallel D' U
  · obtain ⟨T, hT, e⟩ := (h.1 hp).1
    exact ⟨T, ⟨hT.1, hT.2.1, fun x hx => ⟨(hT.2.2 x hx).1, False.elim⟩⟩, e⟩
  · obtain ⟨T, A, B, hT, e⟩ := (h.2.1 hp).1
    exact ⟨T, hT.isDiscs id, e⟩

/-- **The map of a move, its inverse and their pieces**: one of the two maps is normalised. -/
theorem IsReidemeisterMap.exists_pieces {f : GradedChainMap N D D' 0} (h : IsReidemeisterMap U f) :
    ∃ (m a k k' : ℕ) (g : GradedChainMap N D' D 0)
      (tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)),
      AgreeOutside D D' U m ∧ IsMoveKind a k k' ∧ IsMoveShape D U m a k ∧ IsMoveShape D' U m a k' ∧
      IsLocalMapWith U m tf f ∧ IsLocalMapWith U m tg g ∧ f.IsHomotopyInverse g ∧
      IsTangleEquivalence D D' U m tf tg ∧
      (IsPlainDirection D D' m a k ∧ IsNormalized U m (a = 3) f ∨
        IsPlainDirection D' D m a k' ∧ IsNormalized U m (a = 3) g) := by
  obtain ⟨m, g, tf, tg, hA, hf, hg, hfg, ht, hm⟩ := h.exists_matrix
  have one : ((1 : ℕ) = 3) = False := by simp
  have two : ((2 : ℕ) = 3) = False := by simp
  have three : ((3 : ℕ) = 3) = True := by simp
  rcases hm with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨-, -, ⟨hs, hs', -⟩, ⟨T, hT, e⟩, -⟩
  · refine ⟨m, 1, 0, 1, g, tf, tg, hA, by simp [IsMoveKind], h.1, h.2, hf, hg, hfg, ht, ?_⟩
    rw [one]
    exact (he.exists_isDiscs h.2.1).imp
      (fun ⟨hc, T, hT, e⟩ => ⟨fun _ => .inl ⟨rfl, hc⟩, isNormalized_of_isLocalMapWith hf hT e⟩)
      fun ⟨hc, T, hT, e⟩ => ⟨fun _ => .inr ⟨rfl, hc⟩, isNormalized_of_isLocalMapWith hg hT e⟩
  · refine ⟨m, 1, 1, 0, g, tf, tg, hA, by simp [IsMoveKind], h.2, h.1, hf, hg, hfg, ht, ?_⟩
    rw [one]
    exact ((he.exists_isDiscs h.2.1).imp
      (fun ⟨hc, T, hT, e⟩ => ⟨fun _ => .inl ⟨rfl, hc⟩, isNormalized_of_isLocalMapWith hg hT e⟩)
      fun ⟨hc, T, hT, e⟩ => ⟨fun _ => .inr ⟨rfl, hc⟩, isNormalized_of_isLocalMapWith hf hT e⟩).symm
  · obtain ⟨T, hT, e⟩ := he.exists_isDiscs
    refine ⟨m, 2, 0, 2, g, tf, tg, hA, by simp [IsMoveKind], h.1, h.2.1, hf, hg, hfg, ht,
      .inl ⟨fun h => absurd h (by simp), ?_⟩⟩
    rw [two]
    exact isNormalized_of_isLocalMapWith hf hT e
  · obtain ⟨T, hT, e⟩ := he.exists_isDiscs
    refine ⟨m, 2, 2, 0, g, tf, tg, hA, by simp [IsMoveKind], h.2.1, h.1, hf, hg, hfg, ht,
      .inr ⟨fun h => absurd h (by simp), ?_⟩⟩
    rw [two]
    exact isNormalized_of_isLocalMapWith hg hT e
  · refine ⟨m, 3, 3, 3, g, tf, tg, hA, by simp [IsMoveKind], hs, hs', hf, hg, hfg, ht,
      .inl ⟨fun h => absurd h (by simp), ?_⟩⟩
    rw [three]
    exact isNormalized_of_isLocalMapWith hf hT e

end FoamCat
