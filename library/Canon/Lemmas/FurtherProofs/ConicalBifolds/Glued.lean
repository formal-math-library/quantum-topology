/-
Bifolds that agree on the intersection of two open sets are glued.
-/
import Canon.Lemmas.FurtherProofs.BifoldPart.Atlas
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Germs

/-!
# Glued bifolds

Two bifolds with the same singular set, which agree where two open sets that cover the manifold
meet, are parts of one.

## Main result

* `FoamBifolds.exists_glued`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S : Set M} {A A' : BifoldAtlas n I M S} {U U' : Set M}

/-- **Bifolds are glued** along the intersection of two open sets. -/
theorem exists_glued (hU : IsOpen U) (hU' : IsOpen U') (hc : U ∪ U' = univ)
    (h : ∀ p ∈ U ∩ U', A.IsIsoAt A' id p) : ∃ B : BifoldAtlas n I M S,
      (∀ p ∈ U, A.IsIsoAt B id p) ∧ ∀ p ∈ U', A'.IsIsoAt B id p := by
  have hS : IsClosed S := isOpen_compl_iff.1 (FurtherProofs.BifoldPart.regularPart A).isOpen
  let Q (A : BifoldAtlas n I M S) (c : Coord n → M) (x : Coord n) : Prop :=
    ∃ i, ∃ y ∈ A.domain i, IsGermEquiv c x (A.chart i) y
  -- the germs of one bifold
  have hQ (A : BifoldAtlas n I M S) {c c' : Coord n → M} {x x' : Coord n} (h : Q A c x)
      (h' : Q A c' x') (he : c x = c' x') : IsGermEquiv c x c' x' := by
    obtain ⟨i, y, hy, e⟩ := h
    obtain ⟨i', y', hy', e'⟩ := h'
    exact e.trans (.trans (BifoldAtlas.exists_isLocalDiffeomorphAt hy hy'
      (e.apply_eq.symm.trans (he.trans e'.apply_eq))) e'.symm)
  have hQ' {A A' : BifoldAtlas n I M S} {i : A.Index} {y : Coord n} (hy : y ∈ A.domain i)
      (h : A.IsIsoAt A' id (A.chart i y)) : Q A' (A.chart i) y := by
    obtain ⟨j, z, hz, hzy⟩ := A'.exists_chart (A.chart i y)
    obtain ⟨ψ, hψ⟩ := h.exists_lift hy rfl hz hzy
    exact ⟨j, z, hz, ψ, hψ⟩
  -- the charts of each of the two near its points
  have key {A A' : BifoldAtlas n I M S} {U U' : Set M} (hU : IsOpen U)
      (h : ∀ p ∈ U ∩ U', A.IsIsoAt A' id p) {p : M} (hp : p ∈ U) :
      ∃ T c x, (∃ D, x ∈ D ∧ FurtherProofs.FoamMaps.IsBifoldChart I S T D c) ∧
        (∀ k ∈ T, x k = 0) ∧ c x = p ∧
          (∀ᶠ y in 𝓝 x, (c y ∈ U → Q A c y) ∧ (c y ∈ U' → Q A' c y)) ∧
            ∀ (B : BifoldAtlas n I M S) (i : B.Index), x ∈ B.domain i → B.axes i = T →
              B.chart i = c → A.IsIsoAt B id p ∧ (p ∈ U' → A'.IsIsoAt B id p) := by
    obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
    refine ⟨_, A.chart i, x, A.exists_isBifoldChart hx (.of_forall fun _ => .rfl),
      fun k hk => (Finset.mem_filter.1 hk).2, rfl, ?_, fun B j hj _ hc => ?_⟩
    · filter_upwards [(A.isOpen_domain i).mem_nhds hx,
        (BifoldAtlas.continuousAt_chart hx).eventually (hU.mem_nhds hp)] with y hy hyU
      exact ⟨fun _ => ⟨i, y, hy, .refl _ _⟩, fun hyU' => hQ' hy (h _ ⟨hyU, hyU'⟩)⟩
    · have h1 : A.IsIsoAt B id (A.chart i x) := ⟨i, j, id, x, hx, rfl, hj,
        (Diffeomorph.refl _ _ _).isLocalDiffeomorph x, .of_forall fun y => congrFun hc y⟩
      exact ⟨h1, fun hp' => ((h _ ⟨hp, hp'⟩).symm (.of_forall fun _ => rfl)).trans (g := id) h1⟩
  obtain ⟨B, hB⟩ := exists_bifoldAtlas_of_isGermEquiv hS
    (Q := fun c x => (c x ∈ U → Q A c x) ∧ (c x ∈ U' → Q A' c x))
    (P := fun p B => (p ∈ U → A.IsIsoAt B id p) ∧ (p ∈ U' → A'.IsIsoAt B id p))
    (fun {c c' x x'} h1 h2 he _ => by
      obtain hx | hx := hc.symm ▸ mem_univ (c x)
      exacts [hQ A (h1.1 hx) (h2.1 (he ▸ hx)) he, hQ A' (h1.2 hx) (h2.2 (he ▸ hx)) he]) fun p => by
      obtain hp | hp := hc.symm ▸ mem_univ p
      · obtain ⟨T, c, x, h1, h2, h3, h4, h5⟩ := key hU h hp
        exact ⟨T, c, x, h1, h2, h3, h4.mono fun _ h _ => h, fun B i hi ha hc =>
          ⟨fun _ => (h5 B i hi ha hc).1, (h5 B i hi ha hc).2⟩⟩
      · obtain ⟨T, c, x, h1, h2, h3, h4, h5⟩ := key hU' (U' := U) (A' := A)
          (fun p hp => (h p ⟨hp.2, hp.1⟩).symm (.of_forall fun _ => rfl)) hp
        exact ⟨T, c, x, h1, h2, h3, h4.mono fun _ h _ => ⟨h.2, h.1⟩, fun B i hi ha hc =>
          ⟨(h5 B i hi ha hc).2, fun _ => (h5 B i hi ha hc).1⟩⟩
  exact ⟨B, fun p => (hB p).1, fun p => (hB p).2⟩

end FoamBifolds
