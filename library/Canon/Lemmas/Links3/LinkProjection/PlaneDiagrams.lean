/-
Links with a regular projection are those with a plane diagram.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Links3.LinkProjection.IrregularLinks
import Canon.Published3.Knot.RegularProjection

/-!
# Regular projections and plane diagrams

## Main results

* `Published3.Links.PlaneProjection.mem_multiplePoints_iff`: a multiple point is a point where two
  branches meet.
* `Published3.Links.PlaneProjection.isRegular_iff`: the projection of a link is regular exactly if
  a plane diagram is its vertical projection.
-/

open Diagram Published3.LinkProjection
open scoped Manifold

namespace Published3.Links.PlaneProjection

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Two branches of the shadow of a link meet at every multiple point. -/
theorem mem_multiplePoints_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ multiplePoints L ↔ ∃ i j s t, shadow L i s = p ∧ shadow L j t = p ∧ L i s ≠ L j t :=
  mem_crossings_vertProj_iff

/-- Different parameters of a link give different points. -/
theorem apply_ne_iff {i j : Fin n} {s t : ℝ} : L i s ≠ L j t ↔ ¬ SameParam i j s t :=
  not_congr ⟨fun h => L.injective h, PlaneDiagram.link_apply_eq_of_sameParam L⟩

/-- The points of a link over two branches of a plane diagram that meet. -/
theorem encard_pointsOver {D : PlaneDiagram n} (hD : D.IsProjectionOf L) {i j : Fin n} {s t : ℝ}
    (h : shadow L i s = shadow L j t) (hne : L i s ≠ L j t) :
    (pointsOver L (shadow L i s)).encard = 2 := by
  have hs : ∀ i t, shadow L i t = D i t := fun i t => (hD.1 i t).symm
  rw [← Set.encard_pair hne]
  congr 1
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨hx, hp⟩
    obtain ⟨k, u, rfl⟩ := Set.mem_iUnion.1 hx
    have hk : D k u = D i s := (hs k u).symm.trans (hp.trans (hs i s))
    have hj : D i s = D j t := (hs i s).symm.trans (h.trans (hs j t))
    rcases D.no_triple hk hj with h' | h' | h'
    · exact .inl (PlaneDiagram.link_apply_eq_of_sameParam L h')
    · exact absurd h' (apply_ne_iff.1 hne)
    · exact .inr (PlaneDiagram.link_apply_eq_of_sameParam L h')
  · rintro x (rfl | rfl)
    · exact ⟨Set.mem_iUnion.2 ⟨i, s, rfl⟩, rfl⟩
    · exact ⟨Set.mem_iUnion.2 ⟨j, t, rfl⟩, h.symm⟩

/-- **Regular projections.** The projection of a link is regular exactly if a plane diagram is the
vertical projection of the link. -/
theorem isRegular_iff : LinkProjection.IsRegular L ↔ ∃ D : PlaneDiagram n, D.IsProjectionOf L := by
  constructor
  · rintro ⟨h₁, -, h₂⟩
    have hd : ∀ i t, deriv (shadow L i) t = vertProj (deriv (L i) t) := fun i t =>
      deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) t)
    have hp : ∀ {i j s t}, shadow L i s = shadow L j t → ¬ SameParam i j s t →
        shadow L i s ∈ multiplePoints L := fun h hne =>
      mem_multiplePoints_iff.2 ⟨_, _, _, _, rfl, h.symm, apply_ne_iff.2 hne⟩
    refine ⟨_, PlaneDiagram.isProjectionOf_ofLink L (fun i t => hd i t ▸ h₁ i t)
      (fun i j s t h hne => ?_) fun i j k s t u h h' => ?_⟩
    · have := (h₂ _ (hp h hne)).2 i j s t rfl h.symm (apply_ne_iff.2 hne)
      rwa [hd, hd] at this
    · by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨h₁₂, h₂₃, h₁₃⟩ := hcon
      have h₄ : ({L i s, L j t, L k u} : Set (EuclideanSpace ℝ (Fin 3))) ⊆
          pointsOver L (shadow L i s) := by
        rintro x (rfl | rfl | rfl)
        · exact ⟨Set.mem_iUnion.2 ⟨i, s, rfl⟩, rfl⟩
        · exact ⟨Set.mem_iUnion.2 ⟨j, t, rfl⟩, h.symm⟩
        · exact ⟨Set.mem_iUnion.2 ⟨k, u, rfl⟩, (h.trans h').symm⟩
      have h₅ := Set.encard_le_encard h₄
      rw [(h₂ _ (hp h h₁₂)).1, Set.encard_insert_of_notMem (by
        simp [apply_ne_iff.2 h₁₂, apply_ne_iff.2 h₁₃]), Set.encard_pair (apply_ne_iff.2 h₂₃)] at h₅
      exact absurd h₅ (by decide)
  · rintro ⟨D, hD⟩
    have hs : ∀ i, shadow L i = D i := fun i => funext fun t => (hD.1 i t).symm
    refine ⟨fun i t => hs i ▸ D.deriv_ne_zero i t, D.finite_crossings.subset fun p hp => ?_,
      fun p hp => ⟨?_, fun i j s t h₁ h₂ h₃ => ?_⟩⟩
    · obtain ⟨i, j, s, t, h₁, h₂, h₃⟩ := mem_multiplePoints_iff.1 hp
      exact ⟨i, j, s, t, hs i ▸ h₁, hs j ▸ h₂, apply_ne_iff.1 h₃⟩
    · obtain ⟨i, j, s, t, rfl, h₂, h₃⟩ := mem_multiplePoints_iff.1 hp
      exact encard_pointsOver hD h₂.symm h₃
    · rw [hs] at h₁ h₂ ⊢
      rw [hs]
      exact D.transversal (h₁.trans h₂.symm) (apply_ne_iff.1 h₃)

end Published3.Links.PlaneProjection
