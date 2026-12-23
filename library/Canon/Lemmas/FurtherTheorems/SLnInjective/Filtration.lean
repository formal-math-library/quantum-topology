/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.TopPart

/-!
# Injectivity of a cut trace from spanning webs

Let a family of webs of a triangulated surface be given which, up to webs with fewer points on the
edges, is spanned by webs whose lifts to the faces with the highest states have linearly independent
values.  Then a cut trace is injective on the span of the family.

## Main results

* `FurtherTheorems.SLnInjective.eq_zero_of_span`: the criterion.
-/

open scoped Manifold ContDiff
open Set Skein Surface SLnTriangle

universe u

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ} {F : Type*} [Fintype F] {R : Type*} [CommRing R] {w : Rˣ}
  {S D : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)} {E : Type*}
  {lam : IdealTriangulation S F E} {χ : F → D → S}
  {φ₀ : StatedSLnSkein n o' R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}
  {Φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] QuantumTorus R w (faceForm n F)}

/-- **Injectivity from spanning webs.**  Let the webs of the family `𝒲` be transverse to the
interior edges.  For every `k` let the class of a web of `𝒲` with `k` points on the sides be a
combination of those of the webs `g k j` and of webs of `𝒲` with fewer points.  Let `g k j` have `k`
points and a lift to the faces with the highest states, whose value on the face `f` is `y f i` with
an index `i` that depends on `j` and `f` and these indices determine `j`.  If the values `y f i` are
linearly independent for every `f`, then a cut trace is injective on the span of `𝒲`. -/
theorem eq_zero_of_span (hn : 2 ≤ n) (hφ : IsTriangleHomogeneous φ₀) (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (hχ : lam.IsFaceMapFamily τ χ) (hΦ : IsCutTrace φ₀ lam χ Φ)
    {𝒲 : Set (FramedWeb (𝓡∂ 2) S n)} (h𝒲 : ∀ W ∈ 𝒲, W.IsTransverse lam.interiorEdgeSet)
    {ι : F → Type*} {y : ∀ f, ι f → FockGoncharovTorus R w τ n}
    (hy : ∀ f, LinearIndependent R (y f)) {J : ℕ → Type*} {g : ∀ k, J k → FramedWeb (𝓡∂ 2) S n}
    (hg : ∀ k j, g k j ∈ 𝒲 ∧ sidePoints lam (g k j) = k)
    {i : ∀ k, J k → ∀ f, ι f} (hi : ∀ k, Function.Injective (i k))
    (hL : ∀ k j, ∃ L ∈ (g k j).faceLifts χ, (∀ f, HasHighestStates (L f)) ∧
      ∀ f, φ₀ (StatedSLnSkein.mk o' R (w ^ n) (L f)) = y f (i k j f))
    (hspan : ∀ W ∈ 𝒲, StatedSLnSkein.mk o R (w ^ n) W ∈
      Submodule.span R (range fun j => StatedSLnSkein.mk o R (w ^ n) (g (sidePoints lam W) j)) ⊔
        Submodule.span R (StatedSLnSkein.mk o R (w ^ n) ''
          {W' ∈ 𝒲 | sidePoints lam W' < sidePoints lam W}))
    {x : StatedSLnSkein n o R (w ^ n)}
    (hx : x ∈ Submodule.span R (StatedSLnSkein.mk o R (w ^ n) '' 𝒲)) (h0 : Φ x = 0) : x = 0 := by
  have htop := stateDegree_pos hn
  set N : ℕ → Submodule R (StatedSLnSkein n o R (w ^ n)) := fun k =>
    Submodule.span R (StatedSLnSkein.mk o R (w ^ n) '' {W ∈ 𝒲 | sidePoints lam W ≤ k}) with hN
  have hmono : ∀ k l, k ≤ l → N k ≤ N l := fun k l hkl =>
    Submodule.span_mono (image_mono fun W hW => ⟨hW.1, hW.2.trans hkl⟩)
  have key : ∀ k, ∀ x ∈ N k, Φ x = 0 → x = 0 := by
    intro k x hx h0
    refine eq_zero_of_filtration (R := R) Φ.toLinearMap (N := N) (ι := J)
      (g := fun k j => StatedSLnSkein.mk o R (w ^ n) (g k j))
      (π := fun k => degreePart w n F (k * stateDegree n (n - 1))) ?_ ?_ ?_ hx h0
    · intro k x hx
      have hle : N k ≤ Submodule.span R (range fun j => StatedSLnSkein.mk o R (w ^ n) (g k j)) ⊔
          Submodule.span R (StatedSLnSkein.mk o R (w ^ n) '' {W ∈ 𝒲 | sidePoints lam W < k}) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨W, ⟨hW, hk⟩, rfl⟩
        obtain rfl | hlt := hk.eq_or_lt
        · exact hspan W hW
        · exact Submodule.mem_sup_right (Submodule.subset_span ⟨W, ⟨hW, hlt⟩, rfl⟩)
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hle hx)
      refine ⟨y, hy, ?_⟩
      rw [add_sub_cancel_left]
      obtain rfl | hk := k.eq_zero_or_pos
      · refine .inl ((Submodule.mem_bot R).1 (Submodule.span_le.2 ?_ hz))
        rintro _ ⟨W, ⟨-, hW⟩, rfl⟩
        exact absurd hW (Nat.not_lt_zero _)
      · refine .inr ⟨k - 1, by omega, Submodule.span_mono (image_mono fun W hW => ?_) hz⟩
        exact ⟨hW.1, by have := hW.2; omega⟩
    · intro k l hl x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨W, ⟨hW, hWl⟩, rfl⟩ := hx
        refine degreePart_mk_eq_zero hφ hτ hlam hχ hΦ (h𝒲 W hW) ?_
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hWl.trans_lt hl) htop
      | zero => rw [map_zero, map_zero]
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | smul c x _ hx => rw [map_smul, map_smul, hx, smul_zero]
    · intro k
      have hprod := (linearIndependent_noncommProd (IdealTriangulation.side_unit_injective τ)
        hy).comp (i k) (hi k)
      choose L hLW hhigh hval using hL k
      have hfac : ∀ j, faceProd φ₀ (L j) = Finset.univ.noncommProd
          (fun f => ofTriangle τ () (fun _ => rfl) w f (y f (i k j f)))
          (pairwise_commute_ofTriangle (fun f => y f (i k j f)) _) := fun j =>
        Finset.noncommProd_congr rfl (fun f _ => by rw [faceFactor, hval]) _
      have hdeg : ∀ j, faceProd φ₀ (L j) ∈ exponentsIn w (faceForm n F)
          {x | faceDegree x = k * stateDegree n (n - 1)} := by
        intro j
        obtain ⟨K, hK, -, hiff⟩ := exists_faceDegree hφ hτ hlam hχ (hLW j)
        rwa [hiff.2 (hhigh j), (hg k j).2] at hK
      have hind := hprod.map_injOn (degreePart w n F (k * stateDegree n (n - 1))) ?_
      · have he : (fun j => degreePart w n F (k * stateDegree n (n - 1))
            (Φ (StatedSLnSkein.mk o R (w ^ n) (g k j)))) =
            degreePart w n F (k * stateDegree n (n - 1)) ∘ (fun i : ∀ f, ι f =>
              Finset.univ.noncommProd (fun f => ofTriangle τ () (fun _ => rfl) w f (y f (i f)))
                (pairwise_commute_ofTriangle (fun f => y f (i f)) _)) ∘ i k := by
          funext j
          have h := degreePart_mk hφ hτ hlam hχ hΦ (h𝒲 _ (hg k j).1) (hLW j) (hhigh j)
          rw [(hg k j).2] at h
          exact h.trans (congrArg _ (hfac j))
        rw [← he] at hind
        exact hind
      · refine fun a ha b hb hab => sub_eq_zero.1 (eq_zero_of_degreePart
          (K := k * stateDegree n (n - 1)) ?_ (by rw [map_sub, hab, sub_self]))
        have hsub : Submodule.span R (range ((fun i : ∀ f, ι f => Finset.univ.noncommProd
            (fun f => ofTriangle τ () (fun _ => rfl) w f (y f (i f)))
            (pairwise_commute_ofTriangle (fun f => y f (i f)) _)) ∘ i k)) ≤
            exponentsIn w (faceForm n F) {x | faceDegree x = k * stateDegree n (n - 1)} := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨j, rfl⟩
          have h := hdeg j
          rw [hfac j] at h
          exact h
        exact sub_mem (hsub ha) (hsub hb)
  obtain ⟨k, hk⟩ : ∃ k, x ∈ N k := by
    clear h0
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨W, hW, rfl⟩ := hx
      exact ⟨sidePoints lam W, Submodule.subset_span ⟨W, ⟨hW, le_rfl⟩, rfl⟩⟩
    | zero => exact ⟨0, zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨l, hl⟩ := hy
      exact ⟨max k l, add_mem (hmono _ _ (le_max_left k l) hk) (hmono _ _ (le_max_right k l) hl)⟩
    | smul c x _ hx =>
      obtain ⟨k, hk⟩ := hx
      exact ⟨k, Submodule.smul_mem _ c hk⟩
  exact key k x hk h0

end FurtherTheorems.SLnInjective
