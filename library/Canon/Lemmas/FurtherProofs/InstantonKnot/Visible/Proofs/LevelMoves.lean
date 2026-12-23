/-
Closed curves are moved by diffeomorphisms of the levels of a collar.
-/
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Signs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.CurvePieces

/-!
# Moves of the levels of a collar

A family of diffeomorphisms of a surface that starts at the identity moves the levels of a collar,
and with them the closed curves, up to homotopy.

## Main results

* `FurtherProofs.InstantonKnot.IsCircles.exists_level_move`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

variable {S N : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [CompactSpace S] [Nonempty S] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] {u : S × ℝ → N} {w : Set N} {n : ℕ} {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯}

/-- **Closed curves are moved with the levels of a collar**, and do not change off it. -/
theorem IsCircles.exists_level_move (hc : IsCircles w c)
    (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u) (hi : Injective u)
    {Φ Ψ : ℝ × S → S} (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ Φ)
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ Ψ) (h1 : ∀ t s, Ψ (t, Φ (t, s)) = s)
    (h2 : ∀ t s, Φ (t, Ψ (t, s)) = s) (h0 : ∀ s, Φ (0, s) = s) {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hκ1 : ∀ t, 1 ≤ |t| → κ t = 0) :
    ∃ (v : Set N) (b : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯), IsCircles v b ∧
      (∀ s t, u (s, t) ∈ v ↔ u (Φ (κ t, s), t) ∈ w) ∧ (∀ x ∉ range u, x ∈ v ↔ x ∈ w) ∧
        ∀ (ρ : PathTransport N ℤˣ) (ε : ℤˣ), HasSign ρ w ε → HasSign ρ v ε := by
  have h0' (s) : Ψ (0, s) = s := by simpa [h0] using h1 0 s
  have key {F : ℝ × S → S} (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ F) :
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        fun p : ℝ × S × ℝ => (F (p.1 * κ p.2.2, p.2.1), p.2.2) :=
    (hF.comp ((contMDiff_fst.smul (hκ.contMDiff.comp (contMDiff_snd.comp contMDiff_snd))).prodMk
      (contMDiff_fst.comp contMDiff_snd))).prodMk (contMDiff_snd.comp contMDiff_snd)
  obtain ⟨Ξ, hΞ, hΞ0, hΞu, hΞ1⟩ := Manifold.exists_diffeomorph_family_implant hi hu
    (isCompact_univ.prod isCompact_Icc : IsCompact ((univ : Set S) ×ˢ Icc (-1 : ℝ) 1))
    (k := fun r p => (Ψ (r * κ p.2, p.1), p.2)) (l := fun r p => (Φ (r * κ p.2, p.1), p.2))
    (key hΨ) (key hΦ) (fun r p => by simp [h1]) (fun r p => by simp [h2]) (fun p => by simp [h0'])
    fun r p hp => by
      have h3 : 1 ≤ |p.2| := (not_le.1 fun h => hp ⟨trivial, abs_le.1 h⟩).le
      simp [hκ1 _ h3, h0']
  obtain ⟨b, -, hb⟩ := hc.exists_image (φ := Ξ 1) (fun x _ => (Ξ 1).isLocalDiffeomorph x)
    (Ξ 1).injective.injOn
  refine ⟨_, b, hb, fun s t => ?_, fun x hx => ?_, fun ρ ε h => ?_⟩
  · have h3 : Ξ 1 (u (Φ (κ t, s), t)) = u (s, t) := by simp [hΞu, h1]
    rw [← h3]
    exact (Ξ 1).injective.mem_set_image
  · conv_lhs => rw [← hΞ1 1 x fun h => hx (image_subset_range _ _ h)]
    exact (Ξ 1).injective.mem_set_image
  · refine HasSign.image_of_homotopic (f := .id N) (g := ((Ξ 1).toHomeomorph : C(N, N))) ⟨{
      toFun p := Ξ p.1 p.2
      continuous_toFun := hΞ.continuous.comp (continuous_subtype_val.prodMap continuous_id)
      map_zero_left := hΞ0
      map_one_left := fun _ => rfl }⟩ hc.isCompact (injOn_id _) (Ξ 1).injective.injOn ?_
    simpa using h

end FurtherProofs.InstantonKnot

end
