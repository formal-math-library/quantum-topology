/-
Links drawn in ribbon tubes run along parallels.
-/
import Canon.Bridge.Proofs.KhRTwo.Records
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ParallelPicture
import Canon.Lemmas.Knot.RibbonTube

/-!
# Pictures of links in ribbon tubes

The mirror image of a drawn link in a narrow ribbon tube of a mirrored link runs along parallels of
the plane diagram of this link, at its heights.

## Main results

* `FoamCat.isParallelPicture_mirrorDrawn`: the picture.
-/

noncomputable section

open Diagram KhRTwo Set
open FurtherProofs.LasagnaAlgebra (mirrorMap_mirrorMap)
open scoped Manifold

namespace FoamCat

variable {r : ℕ}

/-- The points of the mirror image of a drawn link. -/
theorem mem_image_mirrorDrawn_iff {X : DrawnLink} {P : EuclideanSpace ℝ (Fin 3)} :
    P ∈ (mirrorDrawn X).link.image ↔ Knot.mirrorMap P ∈ X.link.carrier := by
  constructor
  · intro hP
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hP
    refine mem_iUnion.2 ⟨i, 2 * Real.pi * t, ?_⟩
    exact (mirrorMap_mirrorMap _).symm
  · intro hP
    obtain ⟨i, θ, hθ⟩ := mem_iUnion.1 hP
    refine mem_iUnion.2 ⟨i, θ / (2 * Real.pi), ?_⟩
    show Knot.mirrorMap (X.link i (2 * Real.pi * (θ / (2 * Real.pi)))) = P
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
    exact (congrArg Knot.mirrorMap hθ).trans (mirrorMap_mirrorMap P)

/-- The real places of the discs of a ribbon tube of a mirrored link lie over the parallels. -/
theorem mirrorMap_ribbonPoint {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r}
    {D : PlaneDiagram r} (hD : D.IsProjectionOf L) {T : Knot.Tube L.mirror} {ε : ℝ}
    (hT : T.IsRibbon ε) (i : Fin r) (x θ : ℝ) :
    Knot.mirrorMap (ribbonPoint D (fun i t => L i t 2) i (-(ε * Real.arctan x)) θ) =
      T i (θ, (x : ℂ)) := by
  have hm : ∀ t, L.mirror i t = !₂[L i t 0, L i t 1, -L i t 2] := fun t => Knot.mirrorMap_apply _
  have h0 : deriv (L.mirror i) θ 0 = deriv (D i) θ 0 := by
    rw [deriv_euclidean_apply ((L.mirror.contDiff i).differentiable (by simp) θ),
      deriv_euclidean_apply ((D.contDiff i).differentiable (by simp) θ)]
    exact congrArg (fun f => deriv f θ) (funext fun t => by rw [hm, hD.1]; rfl)
  have h1 : deriv (L.mirror i) θ 1 = deriv (D i) θ 1 := by
    rw [deriv_euclidean_apply ((L.mirror.contDiff i).differentiable (by simp) θ),
      deriv_euclidean_apply ((D.contDiff i).differentiable (by simp) θ)]
    exact congrArg (fun f => deriv f θ) (funext fun t => by rw [hm, hD.1]; rfl)
  rw [hT.2, Knot.besidePoint, Knot.mirrorMap_apply]
  ext j
  fin_cases j
  · simp [ribbonPoint, parallel, Lasagna.CableBraid.Winding.tubeOffset, hm, leftNormal, h1, hD.1,
      vertProj]
  · simp [ribbonPoint, parallel, Lasagna.CableBraid.Winding.tubeOffset, hm, leftNormal, h0, hD.1,
      vertProj]
    ring
  · simp [ribbonPoint, Lasagna.CableBraid.Winding.tubeOffset, hm, leftNormal]

/-- **A drawn link in a ribbon tube** lies at the real places `y i a` of the discs, at all
parameters outside `G i a`, and has no other points but between two neighbouring places that it
leaves there.  Then its mirror image runs along parallels. -/
theorem isParallelPicture_mirrorDrawn {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r}
    {D : PlaneDiagram r} (hD : D.IsProjectionOf L) {ε₀ δ : ℝ}
    (hg : IsFamilyGrid D (fun i t => L i t 2) ε₀ δ) {T : Knot.Tube L.mirror} {ε : ℝ}
    (hT : T.IsRibbon ε) (hε : 2 * ε ≤ ε₀) {m : Fin r → ℕ} {y : Fin r → ℕ → ℝ}
    (hy : ∀ i a b, a < b → b < m i → y i a < y i b) {G : Fin r → ℕ → Set ℝ}
    (hG : ∀ i a, ∀ θ ∈ G i a, ∀ j b c, D.IsCrossingParam i j b c → δ < |θ - b|) {X : DrawnLink}
    (hmem : ∀ i, ∀ a < m i, ∀ θ ∉ G i a, T i (θ, (y i a : ℂ)) ∈ X.link.carrier)
    (hex : ∀ P ∈ X.link.carrier, ∃ i, ∃ a < m i, ∃ x θ : ℝ, T i (θ, (x : ℂ)) = P ∧
      (x = y i a ∨ a + 1 < m i ∧ x ∈ Icc (y i a) (y i (a + 1)) ∧ θ ∈ G i a ∩ G i (a + 1))) :
    IsParallelPicture (mirrorDrawn X) D (fun i t => L i t 2) ε₀ δ m
      (fun i a => -(ε * Real.arctan (y i a))) G where
  grid := hg
  contDiff i := contDiff_euclidean.1 (L.contDiff i) 2
  periodic i t := congrArg (fun P : EuclideanSpace ℝ (Fin 3) => P 2) (L.periodic i t)
  height_lt i j a b h := (hD.2 i j a b h.1 h.2).1
  abs_le i a _ := by
    rw [abs_neg, abs_mul, abs_of_pos hT.1]
    refine le_trans ?_ hε
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hT.1.le
    · linarith [Real.neg_pi_div_two_lt_arctan (y i a), Real.pi_le_four]
    · linarith [Real.arctan_lt_pi_div_two (y i a), Real.pi_le_four]
  lev_lt i a b hab hb :=
    neg_lt_neg (mul_lt_mul_of_pos_left (Real.arctan_strictMono (hy i a b hab hb)) hT.1)
  mem i a ha θ hθ := by
    rw [mem_image_mirrorDrawn_iff, mirrorMap_ribbonPoint hD hT]
    exact hmem i a ha θ hθ
  exists_level P hP := by
    obtain ⟨i, a, ha, x, θ, hP', h⟩ := hex _ (mem_image_mirrorDrawn_iff.1 hP)
    refine ⟨i, a, ha, -(ε * Real.arctan x), θ, Knot.mirrorMap.injective
      ((mirrorMap_ribbonPoint hD hT i x θ).trans hP'), ?_⟩
    rcases h with rfl | ⟨h1, h2, h3⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h1, ⟨neg_le_neg (mul_le_mul_of_nonneg_left
        (Real.arctan_strictMono.monotone h2.2) hT.1.le), neg_le_neg (mul_le_mul_of_nonneg_left
        (Real.arctan_strictMono.monotone h2.1) hT.1.le)⟩, h3⟩
  clear := hG

end FoamCat

end
