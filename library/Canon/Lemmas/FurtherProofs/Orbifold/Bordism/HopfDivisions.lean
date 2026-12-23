/-
Three-manifolds with a Hopf map which consist of slices.
-/
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HopfParts

/-!
# Divisions of three-manifolds with a Hopf map

A three-manifold with a Hopf map may consist of several slices.  Such divisions are put together for
disjoint unions, and the empty family of slices may be added on either side.  The ends of a part of
a four-manifold with a Hopf map matter from the time one on.

## Main results

* `FurtherProofs.Orbifold.FloerSlice.IsHopf.isHopfDivision`: one slice.
* `FurtherProofs.Orbifold.IsHopfDivision.sum`: disjoint unions.
* `FurtherProofs.Orbifold.Bordism.IsHopfPart.congr`: other ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

section Division

variable {Y Y' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
  {ψ : Y → ℂ × ℂ} {ψ' : Y' → ℂ × ℂ} {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {a : ∀ i, (N i).Space → Y} {m : ∀ i, (N i).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {a' : ∀ k, (N' k).Space → Y'} {m' : ∀ k, (N' k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- One slice may be the whole three-manifold. -/
theorem FloerSlice.IsHopf.isHopfDivision {N : FloerSlice} {a : N.Space → Y}
    {m : N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : N.IsHopf o ψ a m) (ha : Bijective a) :
    IsHopfDivision (fun _ : Unit => N) o ψ (fun _ => a) fun _ => m where
  isHopf _ := h
  bijective := ⟨fun _ _ h => Sigma.ext rfl (heq_of_eq (ha.1 h)), fun y =>
    let ⟨x, hx⟩ := ha.2 y
    ⟨⟨(), x⟩, hx⟩⟩

namespace IsHopfDivision

/-- Disjoint unions. -/
theorem sum (h : IsHopfDivision N o ψ a m) (h' : IsHopfDivision N' o' ψ' a' m') :
    IsHopfDivision (Sum.elim N N') (o.sum o') (Sum.elim ψ ψ')
      (Sum.rec (fun i x => .inl (a i x)) fun k x => .inr (a' k x)) (Sum.rec m m') where
  isHopf := Sum.rec (fun i => (h.isHopf i).comp (fun y => isLocalDiffeomorphAt_inl y)
    (Orientation.preserves_inl o o') fun _ => rfl) fun k => (h'.isHopf k).comp
      (fun y => isLocalDiffeomorphAt_inr y) (Orientation.preserves_inr o o') fun _ => rfl
  bijective := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i | i, x⟩ ⟨j | j, y⟩ hxy
      · obtain ⟨⟩ := @h.bijective.1 ⟨i, x⟩ ⟨j, y⟩ (Sum.inl_injective hxy)
        rfl
      · exact (Sum.inl_ne_inr hxy).elim
      · exact (Sum.inr_ne_inl hxy).elim
      · obtain ⟨⟩ := @h'.bijective.1 ⟨i, x⟩ ⟨j, y⟩ (Sum.inr_injective hxy)
        rfl
    · rintro (y | y)
      · obtain ⟨⟨i, x⟩, rfl⟩ := h.bijective.2 y
        exact ⟨⟨.inl i, x⟩, rfl⟩
      · obtain ⟨⟨i, x⟩, rfl⟩ := h'.bijective.2 y
        exact ⟨⟨.inr i, x⟩, rfl⟩

/-- The empty family may be added. -/
theorem elim_noSlice (h : IsHopfDivision N o ψ a m) :
    IsHopfDivision (Sum.elim N noSlice) o ψ (Sum.rec a fun k => k.elim)
      (Sum.rec m fun k => k.elim) where
  isHopf := Sum.rec h.isHopf fun k => k.elim
  bijective := by
    refine ⟨?_, fun y => ?_⟩
    · rintro ⟨i | i, x⟩ ⟨j | j, y⟩ hxy
      · obtain ⟨⟩ := @h.bijective.1 ⟨i, x⟩ ⟨j, y⟩ hxy
        rfl
      · exact j.elim
      · exact i.elim
      · exact i.elim
    · obtain ⟨⟨i, x⟩, rfl⟩ := h.bijective.2 y
      exact ⟨⟨.inl i, x⟩, rfl⟩

/-- The empty family may be added on the other side. -/
theorem noSlice_elim (h : IsHopfDivision N o ψ a m) :
    IsHopfDivision (Sum.elim noSlice N) o ψ (Sum.rec (fun k => k.elim) a)
      (Sum.rec (fun k => k.elim) m) where
  isHopf := Sum.rec (fun k => k.elim) h.isHopf
  bijective := by
    refine ⟨?_, fun y => ?_⟩
    · rintro ⟨i | i, x⟩ ⟨j | j, y⟩ hxy
      · exact i.elim
      · exact i.elim
      · exact j.elim
      · obtain ⟨⟩ := @h.bijective.1 ⟨i, x⟩ ⟨j, y⟩ hxy
        rfl
    · obtain ⟨⟨i, x⟩, rfl⟩ := h.bijective.2 y
      exact ⟨⟨.inr i, x⟩, rfl⟩

end IsHopfDivision

end Division

namespace Bordism.IsHopfPart

variable {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {X : Bordism N N'} {F : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {V V' : Set M}
  {e f : ∀ i, ℝ × (N i).Space → M} {e' f' : ∀ k, ℝ × (N' k).Space → M}
  {m n : ∀ i, (N i).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {m' n' : ∀ k, (N' k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- The ends matter from the time one on. -/
theorem congr (h : X.IsHopfPart F U V e e' m m') (hV : V = V')
    (he : ∀ i p, p.1 < -1 → e i p = f i p) (he' : ∀ k p, 1 < p.1 → e' k p = f' k p) :
    X.IsHopfPart F U V' f f' m m' := by
  obtain ⟨a, R, h⟩ := h
  exact ⟨a, R, h.source_eq, h.target_eq.trans hV, h.isPositive, h.map_mul, h.isCovered,
    fun i p hp => (h.incoming i p hp).trans (he i p hp),
    fun k p hp => (h.outgoing k p hp).trans (he' k p hp),
    fun i z hz hp => (h.eqOn_incoming i z hz hp).trans (by simp only [hopfMark]; rw [he i _ hp]),
    fun k z hz hp => (h.eqOn_outgoing k z hz hp).trans (by simp only [hopfMark]; rw [he' k _ hp])⟩

/-- Other names for the isomorphisms of the fibres. -/
theorem congr_right (h : X.IsHopfPart F U V e e' m m') (hm : ∀ i, m i = n i)
    (hm' : ∀ k, m' k = n' k) : X.IsHopfPart F U V e e' n n' := by
  obtain rfl := funext hm
  obtain rfl := funext hm'
  exact h

end Bordism.IsHopfPart

end FurtherProofs.Orbifold
