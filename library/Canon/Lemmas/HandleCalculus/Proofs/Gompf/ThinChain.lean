/-
Connected thin sets along paths.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Covered

/-!
# Connected thin sets along paths

Near a path of a manifold of dimension at least three there is a compact connected thin set with a
continuous function to the interval, such that each of its points is close to the point of the path
with this parameter.  The set is disjoint from a given thin set, apart from the ends of the path.

## Main result

* `HandleCalculus.Gompf.exists_thin_chain`
-/

open Set Function Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

omit [FiniteDimensional ℝ E] in
/-- A point is thin. -/
theorem isThin_singleton (p : M) : IsThin I {p} :=
  (IsThin.range (c := fun _ => p) contMDiff_const).mono (by simp)

/-- **Connected thin sets along a path.** -/
theorem exists_thin_chain [T2Space M] [NormalSpace M] [LocallyConnectedSpace M] [IsManifold I ∞ M]
    (hE : 2 < finrank ℝ E) (hM : ∀ x : M, I.IsInteriorPoint x) {R : Set M} (hR : IsOpen R)
    {p q : M} (hpq : p ≠ q) (γ : Path p q) (hγ : ∀ t, γ t ∈ R) {B : Set M} (hB : IsThin I B)
    {O : Set (M × M)} (hO : IsOpen O) (hOd : ∀ x ∈ R, (x, x) ∈ O) :
    ∃ (X : Set M) (u : M → unitInterval), IsCompact X ∧ IsPreconnected X ∧ IsThin I X ∧ p ∈ X ∧
      q ∈ X ∧ X ⊆ R ∧ X ∩ B ⊆ {p, q} ∧ ContinuousOn u X ∧ u p = 0 ∧ u q = 1 ∧
      ∀ x ∈ X, (x, γ (u x)) ∈ O := by
  classical
  -- small connected sets
  have hD : ∀ x : R, ∃ D : Set M, IsOpen D ∧ IsPreconnected D ∧ x.1 ∈ D ∧ D ⊆ R ∧ D ×ˢ D ⊆ O := by
    intro x
    obtain ⟨A, B, hA, hxA, hB, hxB, hAB⟩ := mem_nhds_prod_iff'.1 (hO.mem_nhds (hOd x x.2))
    obtain ⟨D, hDs, hD, hxD, hDc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› x.1
      (A ∩ B ∩ R) (((hA.inter hB).inter hR).mem_nhds ⟨⟨hxA, hxB⟩, x.2⟩)
    exact ⟨D, hD, hDc.isPreconnected, hxD, fun y hy => (hDs hy).2,
      fun y hy => hAB ⟨(hDs hy.1).1.1, (hDs hy.2).1.2⟩⟩
  choose D hDo hDc hxD hDR hDO using hD
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun x : R => γ ⁻¹' D x) (fun x => (hDo x).preimage γ.continuous)
    fun s _ => mem_iUnion.2 ⟨⟨γ s, hγ s⟩, hxD _⟩
  choose i hi using ht
  have hiD : ∀ k, ∀ s ∈ Icc (t k) (t (k + 1)), γ s ∈ D (i k) := fun k s hs => hi k hs
  -- one more piece of the set
  have step : ∀ {k : ℕ} {x x' : M} {X : Set M} {u : M → unitInterval} {b : unitInterval},
      x ∈ D (i k) → x' ∈ D (i k) → x' ∉ X → IsCompact X → IsPreconnected X → IsThin I X → x ∈ X →
      X ⊆ R → ContinuousOn u X → u x = t k → (∀ y ∈ X, (y, γ (u y)) ∈ O) → t k ≤ b →
      b ≤ t (k + 1) → ∃ (X' : Set M) (u' : M → unitInterval), IsCompact X' ∧ IsPreconnected X' ∧
        IsThin I X' ∧ X ⊆ X' ∧ x' ∈ X' ∧ X' ⊆ R ∧ (∀ y ∈ X', y ∈ B ∪ {q} → y ∈ X ∨ y = x') ∧
        ContinuousOn u' X' ∧ EqOn u' u X ∧ u' x' = b ∧ ∀ y ∈ X', (y, γ (u' y)) ∈ O := by
    intro k x x' X u b hx hx' hxX hX hXc hXt hxX' hXR hu hux hXO hb hb'
    obtain ⟨Y, hY, hYc, hYt, hSY, hYD, hYB⟩ := exists_isPreconnected_thin (I := I) hE (hDo (i k))
      (hDc (i k)) (fun y _ => hM y) ((hB.union (isThin_singleton q)).union hXt)
      (S := {x, x'}) (by simp) (by rintro y (rfl | rfl) <;> assumption)
    have hne : x ≠ x' := fun h => hxX (h ▸ hxX')
    obtain ⟨lam, hlam0, hlam1, hlam⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := x)) (isClosed_singleton (x := x')) (by simpa using hne)
    let v : M → unitInterval := fun y => ⟨(1 - lam y) • (t k : ℝ) + lam y • (b : ℝ),
      convex_Icc (0 : ℝ) 1 (t k).2 b.2 (sub_nonneg.2 (hlam y).2) (hlam y).1 (sub_add_cancel _ _)⟩
    have hv : Continuous v := by fun_prop
    have hvx : v x = t k := Subtype.ext (by simp [v, hlam0 rfl])
    have hvx' : v x' = b := Subtype.ext (by simp [v, hlam1 rfl])
    have hvI : ∀ y, v y ∈ Icc (t k) (t (k + 1)) := fun y => by
      have h := convex_Icc (t k : ℝ) b ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ (sub_nonneg.2 (hlam y).2)
        (hlam y).1 (sub_add_cancel _ _)
      exact ⟨h.1, h.2.trans hb'⟩
    have hYX : ∀ y ∈ Y, y ∈ X → y = x := fun y hy hyX =>
      (hYB ⟨hy, .inr hyX⟩).resolve_right fun h => hxX (h ▸ hyX)
    have hu' : EqOn (fun y => if y ∈ X then u y else v y) u X := fun y hy => if_pos hy
    have hv' : EqOn (fun y => if y ∈ X then u y else v y) v Y := fun y hy => by
      by_cases hyX : y ∈ X
      · obtain rfl := hYX y hy hyX
        exact (if_pos hyX).trans (hux.trans hvx.symm)
      · exact if_neg hyX
    refine ⟨X ∪ Y, fun y => if y ∈ X then u y else v y, hX.union hY,
      hXc.union x hxX' (hSY (.inl rfl)) hYc, hXt.union hYt, subset_union_left,
      .inr (hSY (.inr rfl)), union_subset hXR (hYD.trans (hDR _)), ?_,
      (hu.congr hu').union_of_isClosed (hv.continuousOn.congr hv') hX.isClosed hY.isClosed, hu',
      (hv' (hSY (.inr rfl))).trans hvx', ?_⟩
    · rintro y (hy | hy) hyB
      · exact .inl hy
      · rcases hYB ⟨hy, .inl hyB⟩ with rfl | h
        exacts [.inl hxX', .inr h]
    · rintro y (hy | hy)
      · rw [hu' hy]
        exact hXO y hy
      · rw [hv' hy]
        exact hDO (i k) ⟨hYD hy, hiD k _ (hvI y)⟩
  -- the induction
  have key : ∀ k, ∃ (x : M) (X : Set M) (u : M → unitInterval), x ∈ D (i k) ∧
      IsCompact X ∧ IsPreconnected X ∧ IsThin I X ∧ p ∈ X ∧ x ∈ X ∧ X ⊆ R ∧ X ∩ (B ∪ {q}) ⊆ {p} ∧
      ContinuousOn u X ∧ u p = 0 ∧ u x = t k ∧ ∀ y ∈ X, (y, γ (u y)) ∈ O := fun k => by
    induction k with
    | zero =>
      have h0 := hiD 0 (t 0) ⟨le_rfl, htm (Nat.le_succ 0)⟩
      rw [ht0, γ.source] at h0
      refine ⟨p, {p}, fun _ => 0, h0, isCompact_singleton, isPreconnected_singleton,
        isThin_singleton p, rfl, rfl, singleton_subset_iff.2 (hDR _ h0), inter_subset_left,
        continuousOn_const, rfl, ht0.symm, ?_⟩
      rintro _ rfl
      rw [γ.source]
      exact hOd _ (hDR _ h0)
    | succ k ih =>
      obtain ⟨x, X, u, hx, hX, hXc, hXt, hpX, hxX, hXR, hXB, hu, hup, hux, hXO⟩ := ih
      have h1 : t (k + 1) ∈ Icc (t k) (t (k + 1)) := ⟨htm (Nat.le_succ k), le_rfl⟩
      obtain ⟨x', ⟨hx', hx''⟩, hxn⟩ := IsCoveredBy.nonempty_sdiff
        ((hB.union (isThin_singleton q)).union hXt).isCoveredBy (by rw [finrank_self]; omega)
        ((hDo (i k)).inter (hDo (i (k + 1)))) (fun y _ => hM y)
        ⟨γ (t (k + 1)), hiD k _ h1, hiD (k + 1) _ ⟨le_rfl, htm (Nat.le_succ _)⟩⟩
      rw [mem_union, not_or] at hxn
      obtain ⟨X', u', h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := step hx hx' hxn.2 hX hXc hXt
        hxX hXR hu hux hXO h1.1 le_rfl
      refine ⟨x', X', u', hx'', h2, h3, h4, h5 hpX, h6, h7, fun y hy => ?_, h9,
        (h10 hpX).trans hup, h11, h12⟩
      rcases h8 y hy.1 hy.2 with h | rfl
      · exact hXB ⟨h, hy.2⟩
      · exact absurd hy.2 hxn.1
  obtain ⟨x, X, u, hx, hX, hXc, hXt, hpX, hxX, hXR, hXB, hu, hup, hux, hXO⟩ := key n
  have hqX : q ∉ X := fun h => hpq (hXB ⟨h, .inr rfl⟩).symm
  have h1 := hiD n 1 ⟨(hn n le_rfl).le, (hn (n + 1) (Nat.le_succ n)).ge⟩
  rw [γ.target] at h1
  obtain ⟨X', u', h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := step hx h1 hqX hX hXc hXt
    hxX hXR hu hux hXO (hn n le_rfl).le (hn (n + 1) (Nat.le_succ n)).ge
  exact ⟨X', u', h2, h3, h4, h5 hpX, h6, h7, fun y hy => (h8 y hy.1 (.inl hy.2)).imp_left
    fun h => hXB ⟨h, .inl hy.2⟩, h9, (h10 hpX).trans hup, h11, h12⟩

end HandleCalculus.Gompf
