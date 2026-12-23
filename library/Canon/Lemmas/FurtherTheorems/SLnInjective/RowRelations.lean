/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.RowPosition
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallVertex
import Canon.Lemmas.Skein.SLnCut.WallRelations

/-!
# The relation of a vertex in front of a wall for rows

The relation of a vertex in front of a wall holds for the classes of a web with all states at its
ends, wherever these ends are next to each other.

## Main results

* `FurtherTheorems.SLnInjective.HasEnds.vertex`, `IsRow.vertex`: parallel ends next to each other are
  joined in a vertex.
-/

open Set Skein Skein.WebPicture
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {n : ℕ} {ι F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {R : Type*} [CommRing R] {v : Rˣ} {b : Bool} {C : Set S} {d : ι → Bool} {w : ι → Set S}
  {r : ι → ℝ}

/-- **A vertex in front of a wall.**  If a web has `n` parallel ends next to each other on a wall,
then the web in which they are joined in a vertex is a sum, with units as coefficients, over the
permutations as states of these ends.  It does not change over the interior edges. -/
theorem HasEnds.vertex (hk : IsFaceCharts o lam κ) (hn : 2 ≤ n) {W : FramedWeb (𝓡∂ 2) S n}
    {p : Fin n ⊕ ι → S × ℝ} (h : HasEnds W p (Sum.elim (fun _ => b) d))
    (hC : ∀ i, connectedComponentIn ((𝓡∂ 2).boundary S) (p (.inl i)).1 = C)
    (hr : StrictMono fun i => (p (.inl i)).2)
    (hout : ∀ j, connectedComponentIn ((𝓡∂ 2).boundary S) (p (.inr j)).1 = C →
      (∀ i, (p (.inr j)).2 < (p (.inl i)).2) ∨ ∀ i, (p (.inl i)).2 < (p (.inr j)).2) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S n) (p' : ι → S × ℝ) (h' : HasEnds W' p' d),
      FramedWeb.AgreeOutside (Prod.fst ⁻¹' lam.interiorEdgeSetᶜ) W W' ∧
      (∀ w r, IsOrdered p w r → IsOrdered p' (w ∘ Sum.inr) (r ∘ Sum.inr)) ∧
      ∃ u : Equiv.Perm (Fin n) → Rˣ, ∀ t, StatedSLnSkein.mk o R v (h'.restate t) =
        ∑ σ, u σ • StatedSLnSkein.mk o R v (h.restate (Sum.elim σ t)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨W₁, p₁, h₁, ψ, f, hL, hψ, ha, ho, hi⟩ := h.exists_hasLegs hk hn (by omega) hC hr hout
  have hA : WebPicture.wallStrands n b = ⋃ i, oriented b
      (WebPicture.wallStrand (strandPos n i) (strandPos n i) (strandPos n i)) := by
    cases b
    exacts [preimage_iUnion, rfl]
  obtain ⟨W', h', hf, hv, hW'⟩ := hL.exists_isWallMove h₁ fun s =>
    hA ▸ isWallPicture_vertexNearWall hn b s
  refine ⟨W', _, h', agreeOutside_trans ha (agreeOutside_of_sdiff_eq
    lam.disjoint_interiorEdgeSet_boundary ?_ hf hv), fun w r hw => ⟨fun i => (ho w r hw).1 (.inr i),
      fun i j => (ho w r hw).2 (.inr i) (.inr j)⟩, fun σ =>
      (v ^ (n.choose 2 * (2 * n + 1)))⁻¹ * (-v ^ (2 * n)) ^
        Garside.Perm.invCount (σ * Fin.revPerm), fun t => ?_⟩
  · rintro _ ⟨q, -, rfl⟩
    exact hψ q.1
  have h1 := hW' (fun (σ : Equiv.Perm (Fin n)) k => σ (Fin.rev k)) t
  have h2 := StatedSLnSkein.mk_vertexNearWall (o := o) (R := R) (v := v) (b := b) (by
    rw [hA]
    exact h1)
  refine h2.trans (Fintype.sum_equiv (Equiv.mulRight Fin.revPerm) _ _ fun σ => ?_)
  have h3 : σ * Fin.revPerm * Fin.revPerm = σ := by
    ext k
    simp
  simp only [Equiv.coe_mulRight, h3,
    StatedSLnSkein.mk_eq_of_isotopic (o := o) (R := R) (v := v) (hi _)]
  refine congrArg₂ (· • ·) ?_ rfl
  push_cast
  rfl

/-- **A vertex in front of a wall for rows.** -/
theorem IsRow.vertex (hk : IsFaceCharts o lam κ) (hn : 2 ≤ n) {ρ : Fin n → ℝ} (hρ : StrictMono ρ)
    {G : (Fin n ⊕ ι → Fin n) → StatedSLnSkein n o R v}
    (hG : IsRow o v (Sum.elim (fun _ => b) d) (Sum.elim (fun _ => C) w) (Sum.elim ρ r) G)
    (hc : ∀ k, w k = C → (∀ i, r k < ρ i) ∨ ∀ i, ρ i < r k) :
    ∃ V, IsRow o v d w r V ∧
      ∃ u : Equiv.Perm (Fin n) → Rˣ, ∀ t, V t = ∑ σ, u σ • G (Sum.elim σ t) := by
  obtain ⟨W, p, h, ho, hG⟩ := hG
  obtain ⟨W', p', h', -, ho', u, hu⟩ := h.vertex (R := R) (v := v) hk hn (C := C)
    (fun i => ho.1 (.inl i)) (fun i i' hii => (ho.2 (.inl i) (.inl i') rfl).2 (hρ hii))
    fun j hj => by
      rw [ho.1] at hj
      exact (hc j hj).imp (fun h1 i => (ho.2 (.inr j) (.inl i) hj).2 (h1 i))
        fun h1 i => (ho.2 (.inl i) (.inr j) hj.symm).2 (h1 i)
  exact ⟨_, ⟨W', p', h', ho' _ _ ho, fun _ => rfl⟩, u, fun t => by simp only [hG, hu]⟩

end FurtherTheorems.SLnInjective
