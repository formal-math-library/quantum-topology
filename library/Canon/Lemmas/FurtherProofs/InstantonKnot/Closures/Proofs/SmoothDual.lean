/-
Topological regluings as smooth ones, with maps dual to the collars.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Duals
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.ClosureSides
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SmoothModel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SurfaceDiffeomorphism

/-!
# Smooth regluings and dual maps

A closed 3-manifold that is another one, cut along a surface and glued again after a homeomorphism
that keeps the orientation, is that as well after a diffeomorphism.  The new collar has the class of
the old one.

## Main result

* `InstantonKnot.IsReglued.exists_isSmoothlyReglued_isDual`
-/

open Set Topology Filter Function
open scoped Manifold ContDiff
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Topology

variable {S Z : Type*} [TopologicalSpace S] [TopologicalSpace Z] {θ : Z → ℂ} {v v' : S × ℝ → Z}
  {G : Z ≃ₜ Z}

/-- A dual map is carried along by a homeomorphism that respects the levels of the collars. -/
theorem IsDual.comp_symm [CompactSpace S] (h : IsDual θ v) (hv : IsOpenEmbedding v)
    (h0 : ∀ p, ∀ t ≤ 0, v' (p, t) = G (v (p, t))) (h1 : ∀ p t, ∃ q, v' (p, t) = G (v (q, t))) :
    IsDual (θ ∘ G.symm) v' := by
  obtain ⟨δ, hδ, hsign⟩ := h.exists_band hv
  refine ⟨h.continuous.comp G.symm.continuous, fun z => h.norm_eq_one _, fun z => ?_, fun p => ?_,
    fun p => ?_⟩
  · rw [comp_apply, h.eq_one_iff]
    refine exists_congr fun p => ?_
    change v (p, 0) = G.symm z ↔ v' (p, 0) = z
    rw [h0 p 0 le_rfl, G.eq_symm_apply]
  · filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    obtain ⟨q, hq⟩ := h1 p t
    rw [comp_apply, hq, G.symm_apply_apply]
    exact (hsign q t (abs_lt.2 ⟨by linarith [ht.1], ht.2⟩)).2.2 ht.1
  · filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hδ)] with t ht
    obtain ⟨q, hq⟩ := h1 p t
    rw [comp_apply, hq, G.symm_apply_apply]
    exact (hsign q t (abs_lt.2 ⟨ht.1, by linarith [ht.2]⟩)).1.2 ht.2

/-- A homeomorphism that is homotopic to the identity does not change classes. -/
theorem SameClassOn.comp_symm_of_homotopic [CompactSpace Z] (h : Continuous θ)
    (h1 : ∀ z, ‖θ z‖ = 1) (hG : (G : C(Z, Z)).Homotopic (.id Z)) :
    SameClassOn univ θ (θ ∘ G.symm) := by
  obtain ⟨F⟩ := hG
  have h2 := SameClassOn.of_continuous (F := fun (t : unitInterval) z => θ (F (t, G.symm z)))
    (h.comp (F.continuous.comp (continuous_fst.prodMk (G.symm.continuous.comp continuous_snd))))
    (fun _ _ => h1 _) 0 1
  exact h2.congr (fun z _ => by simp) fun z _ => by simp

end Topology

variable {S Y Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [T2Space Y] [CompactSpace Y] [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
  {oY : Manifold.Orientation (𝓡 3) Y} {oZ : Manifold.Orientation (𝓡 3) Z}

/-- **Topological regluings are smooth regluings**, without a change of the class of the collar or
on a closed set off the surface. -/
theorem IsReglued.exists_isSmoothlyReglued_isDual {g : ℕ} (s : Surface.ClosedOriented S g)
    {u : S × ℝ → Y} {v : S × ℝ → Z} {φ : S ≃ₜ S} {Ψ : Y ≃ Z} (h : IsReglued u v φ Ψ)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (ho : (s.orientation.prod Manifold3.realLine).Preserves oY u)
    (hφ : s.orientation.HomeomorphPreserves s.orientation φ) {U : Set Y} (hU : IsOpen U)
    (hne : U.Nonempty) (hd : Disjoint U (u '' (univ ×ˢ Icc 0 1)))
    (hΨ : ∀ y ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ Ψ y ∧ oY.PreservesAt oZ Ψ y) {K : Set Y}
    (hK : IsClosed K) (hKU : K ⊆ U) {θ : Z → ℂ} (hθ : IsDual θ v) :
    ∃ (v' : S × ℝ → Z) (f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) (Ψ' : Y ≃ Z) (G : Z ≃ₜ Z) (η : Z → ℂ),
      s.orientation.Preserves s.orientation f ∧ IsSmoothlyReglued oY oZ u v' f Ψ' ∧
        (G : C(Z, Z)).Homotopic (.id Z) ∧ (∀ p, v' (p, 0) = G (v (p, 0))) ∧ EqOn Ψ' Ψ K ∧
          IsCircleMap η ∧ (∀ z, η z = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) η z ≠ 0) ∧ IsDual η v' ∧
            SameClassOn univ θ η := by
  obtain ⟨f, hf, -, H, h0, h1, hH⟩ := exists_diffeomorph_isotopic s hφ finite_empty
  obtain ⟨v', Ψ', G, h2, hG, hv0, hvq, -, hΨK⟩ := h.exists_isSmoothlyReglued hs ho hf h0 h1 hH hU
    hne hd (fun y hy => (hΨ y hy).1.contMDiffWithinAt) (fun y hy => (hΨ y hy).2) hK hKU
  have h3 := hθ.comp_symm h.isOpenEmbedding_target hv0 fun p t => by
    obtain ⟨q, rfl⟩ := (hH (projIcc 0 1 zero_le_one t)).2 p
    exact ⟨_, hvq q t⟩
  obtain ⟨η, h4, h5, h6, -⟩ := exists_isDual h2.isOpenEmbedding_target h2.isLocalDiffeomorph_target
    one_pos
  exact ⟨v', f, Ψ', G, η, hf, h2, hG, fun p => hv0 p 0 le_rfl, hΨK, h5,
    fun z hz => mfderiv_ne_zero hz (h6 z hz), h4,
    (SameClassOn.comp_symm_of_homotopic hθ.continuous hθ.norm_eq_one hG).trans
      (h3.sameClassOn h2.isOpenEmbedding_target h4)⟩

end FurtherProofs.InstantonKnot
