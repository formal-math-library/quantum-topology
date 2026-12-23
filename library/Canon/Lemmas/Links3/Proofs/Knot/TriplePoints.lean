import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.Knot.Link
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Regular
import Canon.Published3.Knot.TriplePoint

/-!
# Triple points of moving links

Reidemeister's theorem follows the projection of a link that moves through a smooth family.  The
condition that the projection has no triple point at a time is the official one for the link at this
time, run with period `2π`.

## Main results

* `Published3.Links.TriplePoints.hasNoTriple_iff`.
-/

open Real
open Canon (CurveFamily SameParam)
open scoped Manifold

namespace Published3.Links.TriplePoints

/-- The projection of a link has no triple point exactly if two of any three parameters over one
point of the plane belong to one point of the link. -/
theorem hasNoTriplePoint_iff_sameParam {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    HasNoTriplePoint L ↔ ∀ i j k s t u, Diagram.vertProj (L i s) = Diagram.vertProj (L j t) →
      Diagram.vertProj (L j t) = Diagram.vertProj (L k u) →
      Diagram.SameParam i j s t ∨ Diagram.SameParam j k t u ∨ Diagram.SameParam i k s u := by
  have hmem : ∀ i t, L i t ∈ L.carrier := fun i t => Set.mem_iUnion.2 ⟨i, t, rfl⟩
  constructor
  · intro h i j k s t u h1 h2
    by_contra! hne
    have hsub : ({L i s, L j t, L k u} : Set _) ⊆
        {p ∈ L.carrier | Diagram.vertProj p = Diagram.vertProj (L j t)} := by
      rintro p (rfl | rfl | rfl)
      exacts [⟨hmem i s, h1⟩, ⟨hmem j t, rfl⟩, ⟨hmem k u, h2.symm⟩]
    have h3 := (Set.encard_le_encard hsub).trans (h _)
    rw [Set.encard_eq_three.2 ⟨_, _, _, fun h => hne.1 (L.injective h),
      fun h => hne.2.2 (L.injective h), fun h => hne.2.1 (L.injective h), rfl⟩] at h3
    exact absurd h3 (by decide)
  · intro h q
    by_contra! hq
    obtain ⟨T, hT, hcard⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hq)
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.1 hcard
    obtain ⟨hx, hxq⟩ := hT (Set.mem_insert x _)
    obtain ⟨hy, hyq⟩ := hT (Set.mem_insert_of_mem x (Set.mem_insert y _))
    obtain ⟨hz, hzq⟩ := hT (Set.mem_insert_of_mem x (Set.mem_insert_of_mem y rfl))
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.1 hy
    obtain ⟨k, u, rfl⟩ := Set.mem_iUnion.1 hz
    rcases h i j k s t u (hxq.trans hyq.symm) (hyq.trans hzq.symm) with h1 | h1 | h1
    exacts [hxy (Diagram.PlaneDiagram.link_apply_eq_of_sameParam L h1),
      hyz (Diagram.PlaneDiagram.link_apply_eq_of_sameParam L h1),
      hxz (Diagram.PlaneDiagram.link_apply_eq_of_sameParam L h1)]

/-- **Triple points** agree: the projection of a moving link has no triple point at a time exactly
when that of the link at this time has none. -/
theorem hasNoTriple_iff (F : CurveFamily) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    F.HasNoTriple τ ↔ HasNoTriplePoint (Knot.Link.ofPeriodOne (F.link hτ) (Equiv.refl _)) := by
  set L := Knot.Link.ofPeriodOne (F.link hτ) (Equiv.refl _)
  have hL : ∀ p q : Fin F.numComponents × ℝ,
      Diagram.vertProj (L p.1 (2 * π * p.2)) = Diagram.vertProj (L q.1 (2 * π * q.2)) ↔
        F.plane p.1 (τ, p.2) = F.plane q.1 (τ, q.2) := fun p q => by
    have h (i : Fin F.numComponents) (t : ℝ) : Diagram.vertProj (L i (2 * π * t)) =
        !₂[(F.plane i (τ, t)).1, (F.plane i (τ, t)).2] := by
      change Diagram.vertProj ((F.link hτ).curve i ((2 * π)⁻¹ * (2 * π * t))) = _
      rw [inv_mul_cancel_left₀ (by positivity)]
      rfl
    rw [h, h, Prod.ext_iff]
    simp
  have hs : ∀ p q : Fin F.numComponents × ℝ,
      SameParam p q ↔ Diagram.SameParam p.1 q.1 (2 * π * p.2) (2 * π * q.2) := fun p q => by
    rw [Diagram.sameParam_two_pi_mul_iff_add]
    exact and_congr_right fun _ => ⟨fun ⟨k, hk⟩ => ⟨-k, by push_cast; linarith⟩,
      fun ⟨k, hk⟩ => ⟨-k, by push_cast; linarith⟩⟩
  rw [hasNoTriplePoint_iff_sameParam]
  constructor
  · intro h i j k s t u h1 h2
    obtain ⟨s, rfl⟩ : ∃ x, 2 * π * x = s := ⟨s / (2 * π), mul_div_cancel₀ s (by positivity)⟩
    obtain ⟨t, rfl⟩ : ∃ x, 2 * π * x = t := ⟨t / (2 * π), mul_div_cancel₀ t (by positivity)⟩
    obtain ⟨u, rfl⟩ : ∃ x, 2 * π * x = u := ⟨u / (2 * π), mul_div_cancel₀ u (by positivity)⟩
    have h1 := (hL (i, s) (j, t)).1 h1
    have h2 := (hL (j, t) (k, u)).1 h2
    by_cases h3 : SameParam (i, s) (j, t)
    · exact .inl ((hs _ _).1 h3)
    by_cases h4 : SameParam (i, s) (k, u)
    · exact .inr (.inr ((hs _ _).1 h4))
    · exact .inr (.inl ((hs _ _).1 (h (i, s) (j, t) (k, u) ⟨h1, h3⟩ ⟨h1.trans h2, h4⟩)))
  · intro h p q r hpq hpr
    rcases h p.1 q.1 r.1 _ _ _ ((hL p q).2 hpq.1) ((hL q r).2 (hpq.1.symm.trans hpr.1)) with
      h | h | h
    exacts [(hpq.2 ((hs _ _).2 h)).elim, (hs _ _).2 h, (hpr.2 ((hs _ _).2 h)).elim]

end Published3.Links.TriplePoints
