/-
The degree of the map of a movie.
-/
import Canon.Lemmas.FloerLinks.Ball.MovieCore
import Canon.Lemmas.FloerLinks.MovieDegree.Euler
import Canon.Lemmas.FloerLinks.MovieDegree.FlatShift
import Canon.Lemmas.FloerLinks.MovieDegree.ResolutionWalls

/-!
# The degree of the map of a movie

A planar isotopy and a Reidemeister move have degree zero and traced cobordisms, of Euler
characteristic zero.  A flat piece has the degree of its foams, `1 - N` times the Euler
characteristic of its cobordism.  Both numbers add up when cobordisms are stacked.

## Main results

* `FloerLinks.Ball.hasMovieDegree`: the map of a movie has bidegree `(0, (1 - N) χ)`.
-/

open GlFoam hiding Space
open Knot Set AlgebraicTopology HandleCalculus
open scoped Manifold ContDiff

noncomputable section

namespace FoamCat

variable {N : ℕ} {k : Type} [CommRing k]

/-- A contact of an outer segment with the disc lies in the piece at every height. -/
theorem mem_support_of_contact (X : DrawnLink) {m : ℕ}
    {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (E : LinkCobordism X.link L') {U : Set (ℝ × ℝ)} {T : Set ((ℝ × ℝ) × ℝ)} {z₀ : ℝ}
    {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hU : StrictConvex ℝ U)
    (hHout : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) X.chart (interior U)ᶜ)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier))
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x 2 = z₀ ∧ ∃ q ∈ U, H t q = planeProj x ∧ (q, t) ∈ T))
    {g : Fin X.diagram.numEdges}
    (hg : segment ℝ (X.diagram.tail g) (X.diagram.head g) ∩ interior U = ∅) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (X.diagram.tail g) (X.diagram.head g)) (hpU : p ∈ U) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (p, t) ∈ T := by
  obtain ⟨γ, hγc, hγ, -⟩ := exists_lift X.draws
  have hp' := hp
  rw [segment_eq_image_lineMap] at hp'
  obtain ⟨s, hs, rfl⟩ := hp'
  have hproj : planeProj (γ g s) = X.chart (AffineMap.lineMap (X.diagram.tail g)
      (X.diagram.head g) s) := (hγ g s hs).2
  obtain ⟨-, q, -, hq, hqT⟩ := (hin t ht _ ⟨_, hpU, hproj.symm⟩).1
    (lift_mem_surface X E hU hout hg (hγc g) (hγ g) hs ht).1
  rw [hproj, ← hHout t ht (show _ ∉ interior U from fun h =>
    eq_empty_iff_forall_notMem.1 hg _ ⟨hp, h⟩)] at hq
  rwa [(H t).injective hq] at hqT

/-- **The map of a flat event** shifts by `1 - N` times the Euler characteristic of its
cobordism. -/
theorem IsFlatEvent.map_part_le {X Y : DrawnLink} {E : LinkCobordism X.link Y.link}
    {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram} (h : IsFlatEvent N k X Y E f) (p : ℤ × ℤ) :
    (KhR.part N k X.diagram p).map f ≤ KhR.part N k Y.diagram
      (p + (0, (1 - (N : ℤ)) * eulerCharacteristic E.surface)) := by
  classical
  obtain ⟨U, T, d, F, z₀, H, hF, rfl, -, hH, hHout, -, -, hout, hin⟩ := h
  obtain ⟨m, hag, hm, hm', -, -, hthin, hcomp⟩ := id hF
  obtain ⟨hU, hUc, hne, hcol, -, ⟨-, hfit, hcr, -⟩, -⟩ := id hag
  have hcorn : ∀ c : Fin X.diagram.numCrossings,
      convexHull ℝ (corners X.diagram c) ∩ interior U = ∅ := fun c => hcr c (hm ▸ c.2)
  obtain ⟨W, hW, -⟩ := (hcomp (fun _ => 0) fun _ => 0).2 fun _ _ _ _ => rfl
  obtain ⟨hTc, a, fT⟩ := hW.exists_hasFiniteEuler
  obtain ⟨_, -, hχ⟩ := hasFiniteEuler_flat_surface X E hU hfit hTc (hW.support_subset hU.convex) hH
    hHout hout hin fT
  rw [hχ]
  have h := map_part_le_of_isFlatMap (k := k) F hF (fun _ _ _ _ r _ _ V hV =>
    degree_eq_of_isRealizedBy hU hne hcorn hUc hcol hfit hthin r hV
      (fun g hg q hq hqU t ht => mem_support_of_contact X E hU hHout hout hin
        ((hfit g).resolve_left (Finset.mem_filter.1 hg).2) hq hqU ht) fT) p
  rintro _ ⟨x, hx, rfl⟩
  exact zsmul_mem (h ⟨x, hx, rfl⟩) _

end FoamCat

namespace FloerLinks.Ball

open FoamCat

/-- **The map of a movie has bidegree `(0, (1 - N) χ)`.** -/
theorem hasMovieDegree (N : ℕ) (k : Type) [CommRing k] : HasMovieDegree N k := by
  intro X Y S f hf
  induction hf with
  | @event X Y E S f hev hiso =>
    intro p x hx
    rw [LinkCobordism.eulerCharacteristic_congr hiso]
    have htraced : ∀ (F : GradedChainMap N X.diagram Y.diagram 0) {Φ}, IsTracedBy X Y E Φ →
        F.homologyMap k x ∈ KhR.part N k Y.diagram
          (p + (0, (1 - (N : ℤ)) * eulerCharacteristic E.surface)) := fun F _ hΦ => by
      rw [LinkCobordism.eulerCharacteristic_of_traced E _ hΦ.1 hΦ.2, mul_zero]
      exact F.map_part_le p ⟨x, hx, rfl⟩
    rcases hev with ⟨_, _, F, _, _, -, rfl, hΦ, -⟩ | ⟨_, F, _, _, -, rfl, hΦ, -⟩ | hflat
    · exact htraced F hΦ
    · exact htraced F hΦ
    · exact hflat.map_part_le p ⟨x, hx, rfl⟩
  | @comp X Y Z S₁ S₂ S f g _ _ hiso ih₁ ih₂ =>
    intro p x hx
    rw [LinkCobordism.eulerCharacteristic_congr hiso,
      LinkCobordism.eulerCharacteristic_surface_stack]
    have := ih₂ _ _ (ih₁ p x hx)
    rwa [show ∀ a b : ℤ, p + (0, a) + (0, b) = p + (0, a + b) from fun a b => by simp [add_assoc],
      ← mul_add] at this

end FloerLinks.Ball

end
