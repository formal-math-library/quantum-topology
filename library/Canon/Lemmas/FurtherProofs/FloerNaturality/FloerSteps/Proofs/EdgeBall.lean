/-
A stabilisation edge is a bend in a ball which contains the ball of the stabilisation.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Isotopies
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.Proofs.VertexSide
import Canon.Lemmas.FurtherProofs.FloerNaturality.FloerSteps.Proofs.BendRescale
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.Proofs.EdgeIsBend

/-!
# Stabilisation edges are bends in their balls

The side of a stabilisation is a bend of the old side up to an isotopy in a chart onto space off the
basepoint. Rescaled, the ball of this bend contains the support of the isotopy and the ball in which
the stabilisation is placed.

## Main results

* `FurtherProofs.FloerNaturality.exists_isBendIn_placementBall`,
  `FurtherProofs.FloerNaturality.exists_isBendIn_of_isStretchedStabilisation`: the bend.
-/

open Metric Set Filter Topology FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
  FurtherProofs.StabilisationBall
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n n' : FloerVertex X f s}
  {K : StabilisationDatum n.diagram n.path} {ε : Ioo (0 : ℝ) (1 / 4)}
  {J' : n'.diagram.StructurePath} {h : K.ConnectedSum ε ≃ₜ n'.diagram.Surface}

/-- **Every placed stabilisation is a bend** in a ball that contains its ball, up to a
diffeomorphism at rest off this ball. -/
theorem exists_isBendIn_placementBall (hp : K.IsPlacedBy ε n'.diagram J' h) :
    ∃ (ψ c : OpenPartialHomeomorph X.carrier E3) (V : BasedSide X) (d : BasedDiffeomorphism X X),
      IsBendIn ψ n.side.carrier V.carrier ∧ X.basepoint ∉ ψ.source ∧ n'.side.image d = V ∧
      IsPlacementBall K ε h c ∧ c.symm '' closedBall 0 1 ⊆ ψ.symm '' closedBall 0 128 ∧
      d.IsIsotopicToId ∧ ∀ x ∉ ψ.symm '' closedBall 0 128, ∀ᶠ y in 𝓝 x, d y = y := by
  obtain ⟨k, hk, hkl, hku, hki, -⟩ := exists_isFreeSplitting_sides n.diagram
  obtain ⟨k', hk', hkl', hku', hki', -⟩ := exists_isFreeSplitting_sides n'.diagram
  obtain ⟨B, hB, hdisc, H⟩ := exists_isPlacementBall hp hk hkl hku hk' hkl' hku'
  have hwB : X.basepoint ∉ B := fun hw => by
    obtain ⟨y, hy, hyw⟩ := hdisc.le ⟨hw, n.inclusion_basepoint ▸ mem_range_self _⟩
    rw [← n.inclusion_basepoint] at hyw
    rw [n.diagram.isDiagram.complexStructure.isEmbedding.injective hyw] at hy
    exact disjoint_left.1 K.disjoint_disc hy (.inr rfl)
  obtain ⟨ψ₀, c, κ, hψ₀, hO, hc, hcψ⟩ := H {X.basepoint}ᶜ isOpen_compl_singleton fun x hx hxw =>
    hwB (hxw ▸ hx)
  obtain ⟨ψ₁, V, Φ, L, hψ₁, ht, hV, hL, hLψ, hΦ, hΦV⟩ := hψ₀.exists_isBendIn hk'
  have hcc : IsCompact (c.symm '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hc.closedBall_subset)
  obtain ⟨ψ, hψ, hVψ, hC⟩ := exists_isBendIn_rescaled hV ht (hL.union hcc)
    (hψ₁ ▸ union_subset hLψ hcψ)
  have hwψ : X.basepoint ∉ ψ.source := fun hx => hO (hψ₁ ▸ hψ ▸ hx) rfl
  have hΦ' : IsIsotopyOn L {X.basepoint} Φ := ⟨hΦ.contMDiff, hΦ.apply_zero, hΦ.eq_of_notMem,
    fun t x hx => hΦ.eq_of_notMem t x fun hxL => hwψ (hψ ▸ hψ₁ ▸ hLψ (hx ▸ hxL))⟩
  have hside : n'.side.carrier = {x | k' x < 0} := ext hki'
  have hVU : (n'.side.image (hΦ'.based 1).inv).carrier = V := by
    show (fun x => (Φ 1).symm x) '' n'.side.carrier = V
    rw [hside, ← hΦV, image_image]
    simp
  refine ⟨ψ, c, n'.side.image (hΦ'.based 1).inv, (hΦ'.based 1).inv, ?_, hwψ, rfl, hc,
    subset_union_right.trans hC, isIsotopicToId_inv (hΦ'.isIsotopicToId 1), fun x hx => ?_⟩
  · rw [hVU, show n.side.carrier = {x | k x < 0} from ext hki]
    exact hVψ
  · filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun hxL => hx (hC (.inl hxL))] with y hy
    exact (Φ 1).symm_apply_eq.2 (hΦ.eq_of_notMem 1 y hy).symm

/-- **Every stabilisation is a bend** in a ball in which it is placed, up to a diffeomorphism at
rest off this ball. -/
theorem exists_isBendIn_of_isStretchedStabilisation {ε : ℝ}
    (hs : IsStretchedStabilisation K ε n'.diagram J') :
    ∃ (ψ : OpenPartialHomeomorph X.carrier E3) (V : BasedSide X) (d : BasedDiffeomorphism X X),
      IsBendIn ψ n.side.carrier V.carrier ∧ X.basepoint ∉ ψ.source ∧ n'.side.image d = V ∧
      IsPlacedIn (ψ.symm '' closedBall 0 128) K ε n'.diagram J' ∧ d.IsIsotopicToId ∧
      ∀ x ∉ ψ.symm '' closedBall 0 128, ∀ᶠ y in 𝓝 x, d y = y :=
  let ⟨hg, hε, h, hp⟩ := hs
  let ⟨ψ, c, V, d, hV, hw, hd, hc, hcψ, hi, hr⟩ := exists_isBendIn_placementBall hp
  ⟨ψ, V, d, hV, hw, hd, ⟨hg, hε, h, hp, c, hc, hcψ⟩, hi, hr⟩

end FurtherProofs.FloerNaturality

end
