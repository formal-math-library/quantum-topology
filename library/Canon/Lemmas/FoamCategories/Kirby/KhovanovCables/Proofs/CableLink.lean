/-
The word of the cable of a framed tangle diagram as a picture of the cable of the link.
-/
import Canon.Lemmas.FoamCategories.Kirby.CableWord
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.DrawnCable
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.LinkFraming
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CablePicture
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableTowers
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.RibbonPicture
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.RibbonCable

/-!
# Pictures of cables of links

Let a framed tangle diagram without ends draw a link.  The stages of its cable together draw the
cable of the link, which runs in a tube whose framing is that of the diagram.

## Main results

* `FoamCat.FramedTangle.IsDiagramOf.exists_wordReading_cableTower`: the picture of the cable.
-/

open Diagram Filter FoamCat.KirbyColour Set
open Lasagna (copyRadius)
open scoped Manifold Topology

noncomputable section

namespace FoamCat

variable {r : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r} {D : PlaneDiagram r}
  {ε : ℝ} {τ : Knot.Tube L}

/-- The real places of the discs of a ribbon tube lie over the parallels. -/
theorem ribbonPoint_eq_apply (hD : D.IsProjectionOf L) (hτ : τ.IsRibbon ε) (i : Fin r) (x θ : ℝ) :
    ribbonPoint D (fun i t => L i t 2) i (-(ε * Real.arctan x)) θ = τ i (θ, (x : ℂ)) := by
  have h0 : deriv (L i) θ 0 = deriv (D i) θ 0 := by
    rw [deriv_euclidean_apply ((L.contDiff i).differentiable (by simp) θ),
      deriv_euclidean_apply ((D.contDiff i).differentiable (by simp) θ)]
    exact congrArg (fun f => deriv f θ) (funext fun t => by rw [hD.1]; rfl)
  have h1 : deriv (L i) θ 1 = deriv (D i) θ 1 := by
    rw [deriv_euclidean_apply ((L.contDiff i).differentiable (by simp) θ),
      deriv_euclidean_apply ((D.contDiff i).differentiable (by simp) θ)]
    exact congrArg (fun f => deriv f θ) (funext fun t => by rw [hD.1]; rfl)
  rw [hτ.2, Knot.besidePoint]
  ext j
  fin_cases j
  · simp [ribbonPoint, parallel, Lasagna.CableBraid.Winding.tubeOffset, leftNormal, h1, hD.1,
      vertProj]
  · simp [ribbonPoint, parallel, Lasagna.CableBraid.Winding.tubeOffset, leftNormal, h0, hD.1,
      vertProj]
    ring
  · simp [ribbonPoint, Lasagna.CableBraid.Winding.tubeOffset, leftNormal]

/-- A drawn cable in a narrow ribbon tube of a link is a picture of parallels. -/
theorem isParallelPicture_alternatingCable (hD : D.IsProjectionOf L) {ε₀ δ : ℝ}
    (hg : IsFamilyGrid D (fun i t => L i t 2) ε₀ δ) (hτ : τ.IsRibbon ε) (hε : 2 * ε ≤ ε₀)
    {m : Fin r → ℕ} {Z : Canon.DrawnDiagram} (hZ : Z.link.image = (alternatingCable τ m).carrier) :
    IsParallelPicture Z D (fun i t => L i t 2) ε₀ δ m
      (fun _ a => -(ε * Real.arctan (copyRadius a))) fun _ _ => ∅ where
  grid := hg
  contDiff i := contDiff_euclidean.1 (L.contDiff i) 2
  periodic i t := congrArg (fun P : EuclideanSpace ℝ (Fin 3) => P 2) (L.periodic i t)
  height_lt i j a b h := (hD.2 i j a b h.1 h.2).1
  abs_le i a _ := by
    rw [abs_neg, abs_mul, abs_of_pos hτ.1]
    refine le_trans ?_ hε
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hτ.1.le
    · linarith [Real.neg_pi_div_two_lt_arctan (copyRadius a), Real.pi_le_four]
    · linarith [Real.arctan_lt_pi_div_two (copyRadius a), Real.pi_le_four]
  lev_lt i a b hab hb :=
    neg_lt_neg (mul_lt_mul_of_pos_left (Real.arctan_strictMono
      (arePlaces_copyRadius (m := m) ⟨i, a, hab.trans hb⟩ ⟨i, b, hb⟩ rfl hab)) hτ.1)
  mem i a ha θ _ := by
    rw [hZ, ribbonPoint_eq_apply hD hτ]
    exact mem_carrier_placedCable (hx := arePlaces_copyRadius).2 ⟨⟨i, a, ha⟩, θ, rfl⟩
  exists_level P hP := by
    rw [hZ] at hP
    obtain ⟨⟨i, a⟩, θ, rfl⟩ := mem_carrier_placedCable (hx := arePlaces_copyRadius).1 hP
    exact ⟨i, a, a.2, _, θ, ribbonPoint_eq_apply hD hτ i _ θ, Or.inl rfl⟩
  clear _ _ θ hθ := absurd hθ (notMem_empty θ)

namespace FramedTangle

/-- **The word of a cable draws the cable of the link.**  A link that `T` draws can be moved, by an
isotopy, to one with a tube `τ` whose framing is that of `T`, such that for all numbers `m` the
cable with `m i` parallels of the component `i` in this tube is drawn by the stages of
`cableTower T m`. -/
theorem IsDiagramOf.exists_wordReading_cableTower {T : FramedTangle r [] []}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r} (hT : T.IsDiagramOf L) :
    ∃ (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r) (τ : Knot.Tube L'), L.IsotopicB L' ∧
      (∀ i, (τ.corePair i).linkingNumber 0 1 = T.framing i) ∧
      ∀ m, ∃ Z : Canon.DrawnDiagram, Z.link.image = (alternatingCable τ m).carrier ∧
        Nonempty (WordReading ((cableTower T m).flatMap TowerStage.word) Z.diagram) := by
  obtain ⟨o, D, comp, par, hm, ⟨L', hL, hD⟩, hc⟩ := hT
  obtain ⟨ε₀, δ, hg⟩ := D.exists_isFamilyGrid (z := fun i t => L' i t 2)
    (fun i => (EuclideanSpace.proj (2 : Fin 3)).continuous.comp (L'.contDiff i).continuous)
    (fun i t => congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) (L'.periodic i t))
    fun i j a b h => by
      rcases hD.height_lt_or h.1 h.2 with ⟨-, h'⟩ | ⟨-, h'⟩
      exacts [h'.ne', h'.ne]
  obtain ⟨P⟩ := FramedTangle.nonempty_strandParameters hm hc hg.δ_pos hg.separated
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * ε < ε₀ :=
    ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero _) |>.mono_left
      nhdsWithin_le_nhds).eventually (eventually_lt_nhds hg.ε_pos)
  obtain ⟨ε, ⟨τ, hτ⟩, hlk, hε⟩ := ((Knot.eventually_exists_isRibbon hD.deriv_horizontal).and
    ((Knot.Tube.IsRibbon.eventually_linkingNumber_corePair hD).and hsmall)).exists
  refine ⟨L', τ, hL, fun i => (hlk τ hτ i).trans (T.finsum_overCrossings_eq_framing hm hc i),
    fun m => ?_⟩
  obtain ⟨E, hE⟩ := hτ.exists_isProjectionOf_placedCable hD hg hε.le (arePlaces_copyRadius (m := m))
  obtain ⟨R⟩ := KhRTwo.nonempty_placed (L := alternatingCable τ m) hE
  have hZ : (R.record.frameOfFrame R.frame).drawnDiagram.link.image =
      (alternatingCable τ m).carrier := by
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i, 2 * Real.pi * t, rfl⟩
    · obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hx
      refine mem_iUnion.2 ⟨i, θ / (2 * Real.pi), ?_⟩
      show alternatingCable τ m i (2 * Real.pi * (θ / (2 * Real.pi))) = _
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
  obtain ⟨W, -⟩ := (isParallelPicture_alternatingCable hD hg hτ hε.le hZ).exists_wordReading P
  rw [flatMap_word_cableTower, ← cableWord_segmentBase]
  exact ⟨_, hZ, ⟨W⟩⟩

end FramedTangle

end FoamCat

end
