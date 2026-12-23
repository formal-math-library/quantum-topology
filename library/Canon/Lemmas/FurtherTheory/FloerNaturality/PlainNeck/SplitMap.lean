/-
The map from the disjoint union to the model of a long neck, read for the split path.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.InnerChart
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.TupleMap

/-!
# The split tuples of a plain neck

A tuple of the surface and a point of the torus near the cross give a tuple of the model of a long
neck: glued to it where no point is in a small disc about the centre, and by the parameters of the
inner tuples where one point is in the unit disc and the others are those of a given open set.  The
two agree and make up one partial homeomorphism, smooth both ways.  For the inner tuples, seen in
their parameters, it carries to the complex structure of the model one that is `i` off the annulus
of the cut-off and the conjugate of `i` by the untwist on it.

## Main definitions

* `FurtherTheory.FloerNaturality.innerTuple`: the inner tuple with given parameters.
* `FurtherTheory.FloerNaturality.IsSplitMap`: the properties of the map.

## Main results

* `FurtherTheory.FloerNaturality.exists_isSplitMap`: the map exists.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.PairBlend

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {m : ℕ}

/-- The tuple of the disjoint union with given others, coordinate in the disc and point of the
torus. -/
def innerTuple (c₀ : BoundaryCoordinates X 1) (q : SymmetricProductSpace X m × (ℂ × AngleTorus)) :
    SymmetricProductSpace (X ⊕ AngleTorus) (m + 1 + 1) :=
  sumTuple (appendPoint (q.1, (c₀.coord 0).symm q.2.1)) q.2.2

/-- The properties of the map from the tuples of the surface and the points of the torus to the
tuples of the model of a long neck, for a cut-off `β` at the radius `r` and its untwist `N`. -/
structure IsSplitMap (c c₀ : BoundaryCoordinates X 1) (l r : ℝ) (β : ℂ → ℝ)
    (N : ℂ × AngleTorus → (ℂ × ℂ →L[ℝ] ℂ × ℂ)) (O : Set (SymmetricProductSpace X (m + 1)))
    (Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (m + 1 + 1))
      (SymmetricProductSpace (ModelSurface c) (m + 1 + 1))) : Prop
    extends IsTupleMap c c₀ l r β O Θ where
  /-- At the inner tuples it is holomorphic off the annulus of the cut-off. -/
  smul_I : ∀ q ∈ othersTuples c₀ O ×ˢ (ball (0 : ℂ) 1 ×ˢ crossNbhd 1),
    ‖q.2.1‖ < 3 * r / 4 ∨ 9 * r / 4 < ‖q.2.1‖ → ∀ v : (Fin m → ℂ) × (ℂ × ℂ),
      mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) (fun q => Θ (innerTuple c₀ q)) q
          (Complex.I • v : (Fin m → ℂ) × (ℂ × ℂ)) =
        Complex.I • (show Fin (m + 1 + 1) → ℂ from
          mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) (fun q => Θ (innerTuple c₀ q)) q v)
  /-- On the annulus it carries the conjugate of `i` by the untwist to `i`. -/
  zoneField : ∀ q ∈ othersTuples c₀ O ×ˢ (ball (0 : ℂ) 1 ×ˢ crossNbhd 1), q.2 ∈ bandPairs r →
    ∀ v : (Fin m → ℂ) × (ℂ × ℂ),
      mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) (fun q => Θ (innerTuple c₀ q)) q
          (Stab.zoneField (fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) => N q.2) q v) =
        Complex.I • (show Fin (m + 1 + 1) → ℂ from
          mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) (fun q => Θ (innerTuple c₀ q)) q v)
  /-- The point of the torus is the sum of the image. -/
  torusSum_eq : ∀ q ∈ othersTuples c₀ O ×ˢ (ball (0 : ℂ) 1 ×ˢ crossNbhd 1),
    torusSum (pinchMap c (neckFunction c₀ β l)) (Θ (innerTuple c₀ q)) = q.2.2
  /-- At the inner tuples it keeps the others, and two points are inside the unit circle. -/
  points_eq : ∀ q ∈ othersTuples c₀ O ×ˢ (ball (0 : ℂ) 1 ×ˢ crossNbhd 1),
    ∃ P : Multiset (ModelSurface c), (∀ z ∈ P, z ∈ innerSide c c₀ 1) ∧
      points (Θ (innerTuple c₀ q)) = (points q.1).map (oldMap c) + P

variable {c c₀ : BoundaryCoordinates X 1} {B ε M r l : ℝ} {β : ℂ → ℝ}
  {O : Set (SymmetricProductSpace X (m + 1))}
  (hsplit : ∀ x ∈ O, ∃ (b : X) (x₃ : SymmetricProductSpace X m), points x = b ::ₘ points x₃ ∧
    (b ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 b‖ < 1) ∧ ∀ a ∈ points x₃, a ∈ farSide c₀)
  {N : ℂ × AngleTorus → (ℂ × ℂ →L[ℝ] ℂ × ℂ)}
include hsplit

/-- **The map to the split tuples of a plain neck** exists. -/
theorem exists_isSplitMap (hc : IsShrunkCoordinate c c₀ l)
    (h : IsPairScale B ε M (l / 4) r β) (hlr : 8 * l ≤ r) (hl : 8 * l ≤ 1) (hO : IsOpen O)
    (hN : IsUntwist (l / 4) r β N) : ∃ Θ, IsSplitMap c c₀ l r β N O Θ := by
  have hr8 := h.le_eighth
  have hr4 : 2 * r < 4 := by linarith
  have hl4 : 4 * l ≤ 1 := by linarith [hc.pos]
  obtain ⟨G, hGs, hGv, hGt, hG, hG', -, -⟩ := exists_sumInnerChart hsplit hc.target₀ hO
  obtain ⟨H, hHs, hHt, hH, hH', hHv, hHI, hHN, hHS, hHP⟩ :=
    exists_plainInnerChart hsplit hc h hlr hl hO hN
  set Θ₂ := G.symm.trans H with hΘ₂
  have hGH : ∀ q, q ∈ G.source ↔ q ∈ H.source := fun q => by rw [hGs, hHs]
  have hs₂ : Θ₂.source = G.target := by
    rw [hΘ₂, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, inter_eq_left]
    exact fun y hy => (hGH _).1 (G.map_target hy)
  have ht₂ : Θ₂.target = H.target := by
    rw [hΘ₂, OpenPartialHomeomorph.trans_target, inter_eq_left]
    exact fun y hy => (hGH _).2 (H.map_target hy)
  have hv₂ : ∀ q ∈ G.source, Θ₂ (G q) = H q := fun q hq => by
    show H (G.symm (G q)) = _
    rw [G.left_inv hq]
  obtain ⟨Θ, hΘ, hE⟩ := exists_isTupleMap hc (by linarith [hc.pos]) hr4 hl4 (Θ₂ := Θ₂)
    (hs₂.trans hGt) (ht₂.trans hHt) (fun x hx hxo e he => by
      obtain ⟨q, hq, hqy⟩ : ∃ q ∈ G.source, G q = sumTuple x e := by
        have hy : sumTuple x e ∈ G.target := hGt ▸ mem_image_of_mem _ (mk_mem_prod hx he)
        exact ⟨_, G.map_target hy, G.right_inv hy⟩
      have hq' := hGs ▸ hq
      rw [← hqy, hv₂ q hq]
      rw [hGv] at hqy
      obtain ⟨rfl, rfl⟩ := sumTuple_inj hqy
      have hqt : q.2.1 ∈ (c₀.coord 0).target := by
        rw [hc.target₀]
        exact ball_subset_ball (by norm_num) hq'.2.1
      have hout := (notMem_disc_iff hc.target₀ hr4).1
        (hxo _ (by rw [points_appendPoint]; exact Multiset.mem_cons_self _ _))
        ((c₀.coord 0).map_target hqt)
      rw [(c₀.coord 0).right_inv hqt] at hout
      exact hHv q ((hGH q).1 hq) hout.le)
    (by
      rw [hs₂]
      exact hH.comp hG' fun y hy => (hGH _).1 (G.map_target hy))
    (by
      rw [ht₂]
      exact hG.comp hH' fun y hy => (hGH _).2 (H.map_target hy))
  have hin : ∀ q ∈ G.source, (fun q => Θ (innerTuple c₀ q)) =ᶠ[𝓝 q] H := fun q hq => by
    filter_upwards [G.open_source.mem_nhds hq] with p hp
    rw [innerTuple, ← hGv, hE (hs₂ ▸ G.map_source hp), hv₂ p hp]
  refine ⟨Θ, hΘ, fun q hq hq' v => ?_, fun q hq hq' v => ?_, fun q hq => ?_, fun q hq => ?_⟩ <;>
    have hqG : q ∈ G.source := hGs ▸ hq
  · rw [(hin q hqG).mfderiv_eq]
    exact hHI q ((hGH q).1 hqG) hq' v
  · rw [(hin q hqG).mfderiv_eq]
    exact hHN q ((hGH q).1 hqG) hq' v
  · rw [← hHS q ((hGH q).1 hqG)]
    exact congrArg _ (hin q hqG).eq_of_nhds
  · rw [(hin q hqG).eq_of_nhds]
    exact hHP q ((hGH q).1 hqG)

end FurtherTheory.FloerNaturality

end
