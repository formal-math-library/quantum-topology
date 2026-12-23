/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.Counting
import Canon.Lemmas.FurtherTheorems.SLnInjective.FillClass
import Canon.Lemmas.FurtherTheorems.SLnInjective.PlacedPoints
import Canon.Lemmas.FurtherTheorems.SLnInjective.TriangleIndependence

/-!
# Webs with standard tangles over the faces

If the tangles over one face may be replaced by finitely many standard ones, up to webs with fewer
points on the edges, the webs with standard tangles over all faces span.  In the triangle they have
linearly independent values, if there are as many webs with this property.

## Main definitions

* `FurtherTheorems.SLnInjective.standardValues`: the classes of the webs with standard tangles.

## Main results

* `FurtherTheorems.SLnInjective.mem_span_standardValues`: they span.
* `FurtherTheorems.SLnInjective.linearIndependent_standard`: independence in the triangle.
-/

open scoped Manifold ContDiff
open Set Function Skein Surface SLnTriangle

universe u

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {R : Type*} [CommRing R]

/-- A function of several variables whose values are, in each variable and up to a submodule, in the
span of the values at some places is in the span of the values at these places. -/
theorem mem_span_sup_of_update {F : Type*} [Finite F] [DecidableEq F] {X Y : F → Type*}
    {M : Type*} [AddCommGroup M] [Module R M] (L : (∀ f, X f) → M) (N : Submodule R M)
    (g : ∀ f, Y f → X f)
    (h : ∀ x f, L x ∈ Submodule.span R (range fun y => L (update x f (g f y))) ⊔ N)
    (x : ∀ f, X f) :
    L x ∈ Submodule.span R (range fun y : ∀ f, Y f => L fun f => g f (y f)) ⊔ N := by
  have key : ∀ A : Set M, Submodule.span R A ⊔ N =
      (Submodule.span R (N.mkQ '' A)).comap N.mkQ := fun A => by
    rw [Submodule.span_image, Submodule.comap_map_eq, Submodule.ker_mkQ]
  simp only [key, Submodule.mem_comap, ← range_comp] at h ⊢
  exact mem_span_of_update (fun x => N.mkQ (L x)) g h x

section Span

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [Fintype F] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {v : Rˣ} {lam : IdealTriangulation S F E}
  {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : F → Fin 3 → ℝ}

/-- The classes of the webs with `k` points on the sides whose directions are in `A` and which have
one of the tangles `std` over every face. -/
def standardValues (o : Manifold.Orientation (𝓡∂ 2) S) {R : Type*} [CommRing R] (v : Rˣ)
    (lam : IdealTriangulation S F E) (κ : F → EuclideanSpace ℝ (Fin 2) → S) (ε : F → Fin 3 → ℝ)
    (A : Set (F → Fin 3 → List Bool)) {𝒟 : (Fin 3 → List Bool) → Type*}
    (std : ∀ c, 𝒟 c → FaceTangle n (portWord c)) (k : ℕ) : Set (StatedSLnSkein n o R v) :=
  {z | ∃ w ∈ A, strandNumber w = k ∧ ∃ d : ∀ f, 𝒟 (w f),
    fillValue o v lam κ ε w (fun f => std (w f) (d f)) = z}

/-- **Spanning by webs with standard tangles over all faces.** -/
theorem mem_span_standardValues [DecidableEq F] {A : Set (F → Fin 3 → List Bool)}
    {𝒟 : (Fin 3 → List Bool) → Type*} {std : ∀ c, 𝒟 c → FaceTangle n (portWord c)}
    (hstd : ∀ w ∈ A, ∀ x f, fillValue o v lam κ ε w x ∈
      Submodule.span R (range fun d => fillValue o v lam κ ε w (update x f (std (w f) d))) ⊔
        fewerPoints n o v lam (strandNumber w))
    {w : F → Fin 3 → List Bool} (hw : w ∈ A) (x : ∀ f, FaceTangle n (portWord (w f))) :
    fillValue o v lam κ ε w x ∈ Submodule.span R
      (standardValues o v lam κ ε A std (strandNumber w)) ⊔
        fewerPoints n o v lam (strandNumber w) := by
  have h := mem_span_sup_of_update (fillValue o v lam κ ε w) _ (fun f => std (w f)) (hstd w hw) x
  refine SetLike.le_def.1 (sup_le_sup_right (Submodule.span_mono ?_) _) h
  rintro _ ⟨d, rfl⟩
  exact ⟨w, hw, rfl, d, rfl⟩

end Span

/-- Finitely many words of a given total length, with elements of finite sets. -/
theorem finite_words {C : Set (Fin 3 → List Bool)} {𝒟 : (Fin 3 → List Bool) → Type*}
    [∀ c, Finite (𝒟 c)] (k : ℕ) : Finite {p : Σ c : C, 𝒟 c // ∑ j, (p.1.1 j).length = k} := by
  have := (Set.Finite.pi' fun _ : Fin 3 => List.finite_length_le Bool k).to_subtype
  refine Finite.of_injective (β := Σ c : {c : Fin 3 → List Bool | ∀ j, c j ∈
      {l : List Bool | l.length ≤ k}}, 𝒟 c) (fun p => ⟨⟨p.1.1, fun j => ?_⟩, p.1.2⟩) ?_
  · exact (Finset.single_le_sum (f := fun j => (p.1.1.1 j).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans_eq p.2
  · rintro ⟨⟨⟨c, hc⟩, d⟩, hp⟩ ⟨⟨⟨c', hc'⟩, d'⟩, hp'⟩ h
    simp only [Sigma.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain rfl := eq_of_heq h
    rfl

section Triangle

variable {n : ℕ} {w : Rˣ} {D : Type u} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}
  {φ₀ : StatedSLnSkein n o' R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}
  {κ : EuclideanSpace ℝ (Fin 2) → D} {ε : Fin 3 → ℝ} {C : Set (Fin 3 → List Bool)}
  {𝒟 : (Fin 3 → List Bool) → Type*} {std : ∀ c, 𝒟 c → FaceTangle n (portWord c)}

/-- The points of a web of the triangle on the sides are its end points. -/
theorem sidePoints_unit (hτ : τ.IsSmooth (𝓡∂ 2) o') (U : FramedWeb (𝓡∂ 2) D n) :
    sidePoints τ U = endNumber U := by
  have hid : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (D × ℝ),
      tangentPairMap (Prod.map id (id : ℝ → ℝ)) x = x := fun x => by
    rw [Prod.map_id, tangentPairMap, mfderiv_id]
    rfl
  have hL : (fun _ : Unit => U) ∈ U.faceLifts fun _ : Unit => (id : D → D) := by
    refine ⟨fun _ => ⟨?_, by simp, fun k p _ => Iff.rfl⟩, fun k _ _ x y h hxy => ?_⟩
    · ext x
      rw [mem_preimage, hid]
    · rw [show x = y from hxy]
  have h := sum_ncard_boundary_eq hτ hτ (χ := fun _ => id) (fun _ _ => rfl) hL
  rw [← h]
  simp [endNumber]

/-- The triangle has no interior edges, so all its webs are transverse to them. -/
theorem isTransverse_unit (U : FramedWeb (𝓡∂ 2) D n) : U.IsTransverse τ.interiorEdgeSet := by
  rw [τ.interiorEdgeSet_eq_empty fun p q h => Prod.ext rfl (τ.side_unit_injective h)]
  exact isTransverse_of_frames disjoint_bot_left (fun _ _ => id) (fun _ _ h => h.elim)
    fun _ _ _ _ h => h.elim

/-- The webs of the triangle with the highest states and fewer end points. -/
theorem fewerPoints_unit (hτ : τ.IsSmooth (𝓡∂ 2) o') (v : Rˣ) (k : ℕ) :
    fewerPoints n o' v τ k = Submodule.span R (StatedSLnSkein.mk o' R v ''
      {U | HasHighestStates U ∧ endNumber U < k}) := by
  simp only [fewerPoints, sidePoints_unit hτ, isTransverse_unit, true_and]

/-- **Independence of the values of the standard tangles in the triangle.** -/
theorem linearIndependent_standard [∀ c, Finite (𝒟 c)] (hn : 2 ≤ n) (hφ : IsTriangleHomogeneous φ₀)
    (hτ : τ.IsSmooth (𝓡∂ 2) o') (hκ : IsFaceCharts o' τ fun _ => κ)
    (hspan : ∀ U : FramedWeb (𝓡∂ 2) D n, HasHighestStates U →
      StatedSLnSkein.mk o' R (w ^ n) U ∈ Submodule.span R
          (standardValues o' (w ^ n) τ (fun _ => κ) (fun _ => ε) {c | c () ∈ C} std
            (sidePoints τ U)) ⊔
        fewerPoints n o' (w ^ n) τ (sidePoints τ U))
    (hind : ∃ s : (Σ c : C, 𝒟 c) → StatedSLnSkein n o' R (w ^ n),
      (∀ p, s p ∈ Submodule.span R (StatedSLnSkein.mk o' R (w ^ n) ''
        {U | HasHighestStates U ∧ endNumber U = ∑ k, (p.1.1 k).length})) ∧
      LinearIndependent R fun p => φ₀ (s p))
    {z : {p : Σ c : C, 𝒟 c // ∃ U : FramedWeb (𝓡∂ 2) D n, IsFilled τ (fun _ => κ) (fun _ => ε)
      (fun _ => p.1.1) (fun _ => std p.1 p.2) U} → FramedWeb (𝓡∂ 2) D n}
    (hz : ∀ p, IsFilled τ (fun _ => κ) (fun _ => ε) (fun _ => p.1.1.1)
      (fun _ => std p.1.1 p.1.2) (z p)) :
    LinearIndependent R fun p => φ₀ (StatedSLnSkein.mk o' R (w ^ n) (z p)) := by
  have := τ.t2Space
  obtain ⟨s, hs, hind⟩ := hind
  let N : {p : Σ c : C, 𝒟 c // ∃ U : FramedWeb (𝓡∂ 2) D n, IsFilled τ (fun _ => κ)
      (fun _ => ε) (fun _ => p.1.1) (fun _ => std p.1 p.2) U} → ℕ := fun p =>
    ∑ k, (p.1.1.1 k).length
  have hN : ∀ p, endNumber (z p) = N p := fun p => by
    rw [← sidePoints_unit hτ, (hz p).placed.sidePoints_eq hκ]
    simp [strandNumber, N]
  have hfin : ∀ k, Finite {p // N p = k} := fun k =>
    have := finite_words (C := C) (𝒟 := 𝒟) k
    Finite.of_injective (β := {p : Σ c : C, 𝒟 c // ∑ j, (p.1.1 j).length = k})
      (fun p => ⟨p.1.1, p.2⟩) fun p q h => Subtype.ext (Subtype.ext (Subtype.mk.inj h))
  have key := linearIndependent_values hn hφ (I := fun k => {p // N p = k})
    (z := fun _ p => z p) (s := fun _ p => s p.1.1) (fun k p => ⟨(hz p).highest, (hN p).trans p.2⟩)
    (fun k p => by
      have h := hs p.1.1
      rwa [show ∑ k, (p.1.1.1.1 k).length = k from p.2] at h)
    (fun k => hind.comp (fun p : {p // N p = k} => p.1.1)
      (Subtype.val_injective.comp Subtype.val_injective)) ?_
  · exact key.comp (fun p => ⟨N p, p, rfl⟩) fun p q h => by
      have h1 := congrArg (fun x : Σ k, {p // N p = k} => x.2.1) h
      exact h1
  · intro U hU
    have h1 := hspan U hU
    rw [fewerPoints_unit hτ, sidePoints_unit hτ] at h1
    refine SetLike.le_def.1 (sup_le_sup_right (Submodule.span_le.2 ?_) _) h1
    rintro _ ⟨c, hc, hk, d, rfl⟩
    by_cases h : ∃ U, IsFilled τ (fun _ => κ) (fun _ => ε) c (fun f => std (c f) (d f)) U
    · have hp : ∃ U : FramedWeb (𝓡∂ 2) D n, IsFilled τ (fun _ => κ) (fun _ => ε)
          (fun _ => c ()) (fun _ => std (c ()) (d ())) U := h
      refine Submodule.subset_span ⟨⟨⟨⟨⟨c (), hc⟩, d ()⟩, hp⟩, ?_⟩, ?_⟩
      · exact (by simpa [strandNumber] using hk)
      · exact (IsFilled.fillValue_eq (w ^ n) hκ (hz ⟨⟨⟨c (), hc⟩, d ()⟩, hp⟩)).symm
    · rw [fillValue, dif_neg h]
      exact zero_mem _

end Triangle

end FurtherTheorems.SLnInjective
