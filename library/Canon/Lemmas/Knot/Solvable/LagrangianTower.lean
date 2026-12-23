/-
Dual classes do not depend on the coverings.
-/
import Canon.Lemmas.Knot.Solvable.PieceClass

/-!
# Dual classes in a given tower of coverings

Let `b ≤ a`.  A compact connected oriented 4-manifold `W` has a tower `W⁽ᵃ⁾ → W⁽ᵇ⁾ → W` of regular
coverings that belong to the derived subgroups of `π₁(W)` of the orders `a` and `b`.  If `W` has
dual classes of these levels, then there are such classes in every tower of this kind, whatever the
base point and the orientations are.

## Main results

* `TopManifold.exists_tower`: the towers exist.
* `Supplements.hasDualClasses_iff`: the classes in a given tower.
-/

open Supplements
open AlgebraicTopology CategoryTheory SingularHomology MixedLemmas.HalfSolvable Topology

noncomputable section

namespace TopManifold

/-- The group of a connected covering is the same derived subgroup at all base points. -/
theorem derivedSeries_le_range_mapOfEq {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [PathConnectedSpace E] {p : C(E, X)} {n : ℕ} {e : E}
    (h : (FundamentalGroup.Concat.map p (rfl : p e = p e)).range = derivedSeries _ n) {e' : E}
    {x : X} (hx : p e' = x) :
    derivedSeries (FundamentalGroup X x) n ≤ (FundamentalGroup.mapOfEq p hx).range := by
  subst hx
  obtain ⟨δ⟩ := (inferInstance : PathConnectedSpace E).joined e e'
  let Ψ := FundamentalGroup.fundamentalGroupMulEquivOfPath (δ.map p.continuous)
  rw [← map_derivedSeries_eq (f := Ψ.toMonoidHom) Ψ.surjective, ← range_map_eq_derivedSeries h]
  rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
  refine ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath δ γ,
    (FundamentalGroup.mapOfEq_apply p rfl _).trans (Eq.trans ?_
      (FundamentalGroup.map_fundamentalGroupMulEquivOfPath p δ γ))⟩
  simp

/-- A map whose loops lie in a derived subgroup lifts to the covering of this subgroup. -/
theorem exists_lift_of_range_eq_derivedSeries {E X T : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [TopologicalSpace T] [PathConnectedSpace E] [PathConnectedSpace T]
    [LocallyPathConnectedSpace T] {p : C(E, X)} (hp : IsCoveringMap p) {n : ℕ} {e : E}
    (h : (FundamentalGroup.Concat.map p (rfl : p e = p e)).range = derivedSeries _ n) (g : C(T, X))
    {s : T} {e' : E} (he : p e' = g s)
    (hg : (FundamentalGroup.map g s).range ≤ derivedSeries (FundamentalGroup X (g s)) n) :
    ∃ F : C(T, E), F s = e' ∧ p.comp F = g := by
  obtain ⟨F, ⟨hF, hpF⟩, -⟩ := hp.existsUnique_continuousMap_lifts_of_range_le (f := g) (a₀ := s)
    (e₀ := e') he (hg.trans (derivedSeries_le_range_mapOfEq h he))
  exact ⟨F, hF, ContinuousMap.ext (congrFun hpF)⟩

variable {W : Type} [TopologicalSpace W]

/-- **The classes in a given tower of coverings.**  A compact 4-manifold has dual classes of the
levels `a` and `b` exactly if there are such classes in one given tower of regular coverings that
belong to the derived subgroups of the orders `a` and `b`. -/
theorem _root_.Supplements.hasDualClasses_iff [CompactSpace W] (hW : IsTopologicalManifold 4 W)
    {a b : ℕ} {E' E : Type} [TopologicalSpace E'] [TopologicalSpace E] [PathConnectedSpace E']
    [PathConnectedSpace E] {r : C(E', E)} {q : C(E, W)} (hqr : IsNormalCovering (q.comp r))
    (hs : Function.Surjective (q.comp r)) (hq : IsNormalCovering q) {e : E'}
    (ha : (FundamentalGroup.Concat.map (q.comp r) (rfl : q.comp r e = q.comp r e)).range =
      derivedSeries _ a)
    (hb : (FundamentalGroup.Concat.map q (rfl : q (r e) = q (r e))).range = derivedSeries _ b)
    {o' : Orientation (2 + 2) E'} {o : Orientation (2 + 2) E}
    (ho' : ∃ oW : Orientation (2 + 2) W, ∀ c, ∃ U ∈ 𝓝 c, o'.PreservesOn oW (q.comp r) U)
    (ho : ∃ oW : Orientation (2 + 2) W, ∀ c, ∃ U ∈ 𝓝 c, o.PreservesOn oW q U) :
    HasDualClasses a b W ↔ ∃ (k : ℕ) (l : Fin k → integralH2 E') (d : Fin k → integralH2 E),
      (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o' (q.comp r) (e₀ := e) (derivedSeries _ a)
        (l i) (l j) 0) ∧
      (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o q (e₀ := r e) (derivedSeries _ b)
        (integralH2Map r (l i)) (d j) (if i = j then 1 else 0)) ∧
      Module.rank ℤ (integralH2 W) = 2 * k := by
  classical
  refine ⟨fun h => ?_, fun ⟨k, l, d, h⟩ => ⟨E', E, _, _, r, q, e, o', o, k, l, d, h⟩⟩
  obtain ⟨k, l, d, hll, hld, -, -, hk⟩ := h.exists_piece (V := W) hW hW (f := .id W)
    hW.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
    (fun v => map_derivedSeries_le_derivedSeries _ _)
    (fun v => map_derivedSeries_le_derivedSeries _ _) hqr hs hq
    (fun T _ _ _ g s e' => exists_lift_of_range_eq_derivedSeries hqr.isCoveringMap ha g)
    (fun T _ _ _ g s e' => exists_lift_of_range_eq_derivedSeries hq.isCoveringMap hb g) o' o
  refine ⟨k, l, d, fun i j => ?_, fun i j => ?_, hk⟩
  · have h := FurtherNotions.Wall.isIntersectionNumber_of_deck (P := False) hqr hs ho' ha fun τ => by
      rw [if_neg fun h => h.1]
      exact hll i j τ
    rwa [if_neg not_false] at h
  · refine FurtherNotions.Wall.isIntersectionNumber_of_deck hq (.of_comp hs) ho hb fun τ => ?_
    simpa using hld i j τ

/-- **The towers exist**: a compact connected oriented 4-manifold has a tower of regular coverings
that belong to the derived subgroups of the orders `a` and `b`, over any base point. -/
theorem exists_tower [CompactSpace W] [ConnectedSpace W] (hW : IsTopologicalManifold 4 W)
    (oW : Orientation (2 + 2) W) {a b : ℕ} (hab : b ≤ a) (x : W) :
    ∃ (E' E : Type) (_ : TopologicalSpace E') (_ : TopologicalSpace E) (r : C(E', E)) (q : C(E, W))
      (e : E') (o' : Orientation (2 + 2) E') (o : Orientation (2 + 2) E), q (r e) = x ∧
      PathConnectedSpace E' ∧ PathConnectedSpace E ∧ IsNormalCovering (q.comp r) ∧
      Function.Surjective (q.comp r) ∧ IsNormalCovering q ∧
      (FundamentalGroup.Concat.map (q.comp r) (rfl : q.comp r e = q.comp r e)).range =
        derivedSeries _ a ∧
      (FundamentalGroup.Concat.map q (rfl : q (r e) = q (r e))).range = derivedSeries _ b ∧
      (∀ c, ∃ U ∈ 𝓝 c, o'.PreservesOn oW (q.comp r) U) ∧
      ∀ c, ∃ U ∈ 𝓝 c, o.PreservesOn oW q U := by
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  have := hW.pathConnectedSpace
  have := hW.locallyPathConnectedSpace
  have := hW.t2Space
  obtain ⟨E', _, p, e', he', hp, hps, _, hpN, -⟩ :=
    FurtherNotions.Wall.exists_derivedCovering hW.semilocallySimplyConnected a x
  obtain ⟨E, _, q, e, he, hq, -, _, hqN, hlift⟩ :=
    FurtherNotions.Wall.exists_derivedCovering hW.semilocallySimplyConnected b x
  have := (isTopologicalManifold_of_isCoveringMap hW hp.isCoveringMap).locallyPathConnectedSpace
  obtain ⟨r, rfl, rfl⟩ := hlift E' p e' e (he.trans he'.symm)
    ((range_map_eq_derivedSeries hpN).le.trans (derivedSeries_antitone _ hab))
  have horient : ∀ {D : Type} [TopologicalSpace D] [PathConnectedSpace D] {π : C(D, W)},
      IsCoveringMap π → ∃ o : Orientation (2 + 2) D, ∀ c, ∃ U ∈ 𝓝 c, o.PreservesOn oW π U :=
    fun hπ => by
    have := (isTopologicalManifold_of_isCoveringMap hW hπ).t2Space
    obtain ⟨o, ho, -⟩ := FurtherNotions.LocalPreservation.existsUnique_orientation_of_isLocalHomeomorph
      hπ.isLocalHomeomorph oW
    exact ⟨o, fun c => have ⟨U, hU, hc, h⟩ := ho c; ⟨U, hU.mem_nhds hc, h⟩⟩
  obtain ⟨o', ho'⟩ := horient hp.isCoveringMap
  obtain ⟨o, ho⟩ := horient hq.isCoveringMap
  exact ⟨E', E, _, _, r, q, e', o', o, he, ‹_›, ‹_›, hp, hps, hq, hpN, hqN, ho', ho⟩

end TopManifold
