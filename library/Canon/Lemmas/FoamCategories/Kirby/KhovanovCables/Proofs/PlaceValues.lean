/-
The parallels of a drawn cable move to other places.
-/
import Canon.Bridge.Proofs.KhRTwo.PlanarDrawn
import Canon.Lemmas.Diagram.FamilyGridWindows
import Canon.Lemmas.Diagram.MovingCrossings
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.DrawnCable
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.RibbonPicture
import Canon.Lemmas.Knot.Cobordism.StepReverse
import Canon.Lemmas.Knot.SphereCarrier

/-!
# Drawn cables whose parallels move

The parallels of a cable in a narrow ribbon tube move along the ribbon.  The picture of the mirrored
cable is in general position at all times, so the record of the last cable is that of the first one
with other names: crossings and arcs are those of the same parallels.

## Main results

* `FoamCat.exists_relabelling_of_places`: the relabelling.
-/

noncomputable section

open Diagram KhRTwo Set Filter
open FoamCat.KirbyColour
open FurtherProofs.LasagnaAlgebra (mirrorCobordism)
open scoped Manifold ContDiff Topology

namespace FoamCat

variable {r : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r} {D : PlaneDiagram r}
  {ε₀ δ ε : ℝ} {τ : Knot.Tube L.mirror} {m : Fin r → ℕ} {γ : Parallel m → ℝ → ℝ} {X Y : DrawnLink}
  {E : Knot.LinkCobordism X.link Y.link}

/-- Moving parallels trace the cobordism, with regular projections at all times. -/
theorem exists_isTracedBy_of_places (hD : D.IsProjectionOf L)
    (hg : IsFamilyGrid D (fun i t => L i t 2) ε₀ δ) (hτ : τ.IsRibbon ε) (hε : 2 * ε ≤ ε₀)
    (hγ : ∀ a, ContDiff ℝ ∞ (γ a)) (hγ' : ∀ t, ArePlaces fun a => γ a t)
    (hE : ∀ t p, (p, t) ∈ E.carrier ↔ ∃ (a : Parallel m) (θ : ℝ), τ a.1 (θ, (γ a t : ℂ)) = p) :
    ∃ Φ, IsTracedBy X Y E Φ ∧ ∀ t, ∃ P, PlaneDiagram.IsProjectionOf P (Φ t) := by
  obtain ⟨Φ, h1, h2, h3⟩ : ∃ Φ : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) X.numComponents,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) ∧
        (∀ t, (Φ t).carrier = (placedCable τ (hγ' t)).carrier) ∧
          ∀ t, ∃ P, PlaneDiagram.IsProjectionOf P (Φ t) := by
    have hn : X.numComponents = Fintype.card (Parallel m) :=
      Knot.Link.eq_of_carrier_eq X.link (placedCable τ (hγ' 0)) (Set.ext fun p => by
        rw [← Knot.LinkCobordism.mem_carrier_zero E, hE, mem_carrier_placedCable])
    generalize X.numComponents = N at hn
    subst hn
    refine ⟨fun t => placedCable τ (hγ' t), fun l => ?_, fun _ => rfl, fun t =>
      hτ.exists_isProjectionOf_placedCable hD.mirror hg.mirror hε (hγ' t)⟩
    let a := (Fintype.equivFin (Parallel m)).symm l
    have h : (fun p : ℝ × ℝ => placedCable τ (hγ' p.1) l p.2) = fun p =>
        Knot.besidePoint L.mirror a.1 (parallelSign a.2 * p.2,
          Lasagna.CableBraid.Winding.tubeOffset ε (γ a p.1 : ℂ)) := funext fun p => hτ.2 _ _ _
    rw [h]
    exact (Knot.contDiff_besidePoint a.1).comp ((contDiff_const.mul contDiff_snd).prodMk
      ((Knot.contDiff_tubeOffset ε).comp (Complex.ofRealCLM.contDiff.comp
        ((hγ a).comp contDiff_fst))))
  exact ⟨Φ, ⟨h1, fun t _ p => by rw [hE, h2, mem_carrier_placedCable]⟩, h3⟩

/-- The level of a parallel. -/
private def placeLevel (ε : ℝ) (γ : Parallel m → ℝ → ℝ) (a : Parallel m) (t : ℝ) : ℝ :=
  -(ε * Real.arctan (γ a t))

private theorem abs_placeLevel_le (hτ : τ.IsRibbon ε) (hε : 2 * ε ≤ ε₀) (a : Parallel m) (t : ℝ) :
    |placeLevel ε γ a t| ≤ ε₀ := by
  rw [placeLevel, abs_neg, abs_mul, abs_of_pos hτ.1]
  refine le_trans ?_ hε
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hτ.1.le
  · linarith [Real.neg_pi_div_two_lt_arctan (γ a t), Real.pi_le_four]
  · linarith [Real.arctan_lt_pi_div_two (γ a t), Real.pi_le_four]

/-- The point of the parallel `a` at the parameter `θ` and the time `t`, seen from above. -/
private theorem planePoint_eq (hD : D.IsProjectionOf L) (hτ : τ.IsRibbon ε) (a : Parallel m)
    (t θ : ℝ) : planePoint (τ a.1 (θ, (γ a t : ℂ))) =
      (parallel (D a.1) (placeLevel ε γ a t) θ 0, parallel (D a.1) (placeLevel ε γ a t) θ 1) := by
  rw [← mirrorMap_ribbonPoint hD hτ, Knot.mirrorMap_apply]
  rfl

private theorem planePoint_eq_iff (hD : D.IsProjectionOf L) (hτ : τ.IsRibbon ε) {a b : Parallel m}
    {t θ θ' : ℝ} : planePoint (τ a.1 (θ, (γ a t : ℂ))) = planePoint (τ b.1 (θ', (γ b t : ℂ))) ↔
      parallel (D a.1) (placeLevel ε γ a t) θ = parallel (D b.1) (placeLevel ε γ b t) θ' := by
  rw [planePoint_eq hD hτ, planePoint_eq hD hτ]
  exact planePoint_ribbonPoint_eq_iff (z := fun _ _ => 0)

private theorem mem_slab_iff
    (hE : ∀ t p, (p, t) ∈ E.carrier ↔ ∃ (a : Parallel m) (θ : ℝ), τ a.1 (θ, (γ a t : ℂ)) = p)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (p : EuclideanSpace ℝ (Fin 3)) :
    (p, t) ∈ (mirrorCobordism E).toSlab.carrier ↔
      ∃ (a : Parallel m) (θ : ℝ), τ a.1 (θ, (γ a t : ℂ)) = Knot.mirrorMap p :=
  (⟨fun h => h.1, fun h => ⟨h, ht.1, ht.2⟩⟩ :
    (p, t) ∈ (mirrorCobordism E).toSlab.carrier ↔ (p, t) ∈ (mirrorCobordism E).carrier).trans
    (hE t _)

/-- **A point of a parallel that is on no other parallel** is the only drawn point there. -/
private theorem existsUnique_mem (hD : D.IsProjectionOf L)
    (hg : IsFamilyGrid D (fun i t => L i t 2) ε₀ δ) (hτ : τ.IsRibbon ε) (hε : 2 * ε ≤ ε₀)
    (hE : ∀ t p, (p, t) ∈ E.carrier ↔ ∃ (a : Parallel m) (θ : ℝ), τ a.1 (θ, (γ a t : ℂ)) = p)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (a : Parallel m) (θ : ℝ)
    (hfree : ∀ (b : Parallel m) c d θ', D.IsCrossingParam a.1 b.1 c d → |θ - c| < δ → |θ' - d| < δ →
      parallel (D a.1) (placeLevel ε γ a t) θ ≠ parallel (D b.1) (placeLevel ε γ b t) θ') :
    ∃! p : EuclideanSpace ℝ (Fin 3), (p, t) ∈ (mirrorCobordism E).toSlab.carrier ∧
      ((p 0, p 1) : ℝ × ℝ) = planePoint (τ a.1 (θ, (γ a t : ℂ))) := by
  have hinv := FurtherProofs.LasagnaAlgebra.mirrorMap_mirrorMap
  refine ⟨Knot.mirrorMap (τ a.1 (θ, (γ a t : ℂ))), ⟨(mem_slab_iff hE ht _).2 ⟨a, θ, (hinv _).symm⟩,
    rfl⟩, fun p ⟨hp, hp'⟩ => ?_⟩
  obtain ⟨b, θ', hb⟩ := (mem_slab_iff hE ht p).1 hp
  have hpar : planePoint (τ a.1 (θ, (γ a t : ℂ))) = planePoint (τ b.1 (θ', (γ b t : ℂ))) := by
    rw [hb, ← hp']
    rfl
  have h := (planePoint_eq_iff hD hτ).1 hpar
  rcases hg.complete _ _ _ _ _ _ (abs_placeLevel_le hτ hε a t) (abs_placeLevel_le hτ hε b t) h with
    ⟨hs, hi, k, hk⟩ | ⟨c, d, hcd, hc, hd⟩
  · have hγ : γ a t = γ b t :=
      Real.arctan_injective (mul_left_cancel₀ hτ.1.ne' (neg_injective hs))
    have hper : Function.Periodic (fun u : ℝ => τ b.1 (u, (γ b t : ℂ))) (2 * Real.pi) :=
      fun u => τ.periodic _ u _
    rw [← hinv p, ← hb, hi, hγ, show θ = θ' + k * (2 * Real.pi) by linarith]
    exact congrArg Knot.mirrorMap (hper.int_mul k θ').symm
  · exact absurd h (hfree b c d θ' hcd hc hd)

/-- **The record of a drawn cable whose parallels move**: a relabelling takes the arcs and crossings
of the parallels at the first places to those of the same parallels at the last ones. -/
theorem exists_relabelling_of_places (hD : D.IsProjectionOf L)
    (hg : IsFamilyGrid D (fun i t => L i t 2) ε₀ δ) (hτ : τ.IsRibbon ε) (hε : 2 * ε ≤ ε₀)
    (hγ : ∀ a, ContDiff ℝ ∞ (γ a)) (hγ' : ∀ t, ArePlaces fun a => γ a t)
    (hE : ∀ t p, (p, t) ∈ E.carrier ↔ ∃ (a : Parallel m) (θ : ℝ), τ a.1 (θ, (γ a t : ℂ)) = p) :
    let P (a : Parallel m) (t θ : ℝ) : ℝ × ℝ := planePoint (τ a.1 (θ, (γ a t : ℂ)))
    ∃ M : (mirrorDrawn X).diagram.Relabelling (mirrorDrawn Y).diagram,
      (mirrorCobordism E).toSlab.IsPlanarIsotopyPiece 0 1 (mirrorDrawn X).drawing
        (mirrorDrawn Y).drawing M ∧
      (∀ a θ q, (∀ j c d, D.IsCrossingParam a.1 j c d → δ ≤ |θ - c|) →
        IsOver (mirrorDrawn X) q (P a 0 θ) → IsOver (mirrorDrawn Y) (M.point q) (P a 1 θ)) ∧
      ∀ a b c d θ θ' θ₁ θ₁' x, D.IsCrossingParam a.1 b.1 c d → |θ - c| < δ → |θ' - d| < δ →
        |θ₁ - c| < δ → |θ₁' - d| < δ → P a 0 θ = P b 0 θ' → P a 1 θ₁ = P b 1 θ₁' →
        (mirrorDrawn X).drawing.crossingPoint x = P a 0 θ →
          (mirrorDrawn Y).drawing.crossingPoint (M.crossing x) = P a 1 θ₁ ∧
          ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ᶠ t in 𝓝[>] 0, ∀ q,
            IsOver (mirrorDrawn X) q (P a 0 (θ + σ * t)) →
              IsOver (mirrorDrawn Y) (M.point q) (P a 1 (θ₁ + σ * t)) := by
  intro P
  obtain ⟨Φ, hΦ, hproj⟩ := exists_isTracedBy_of_places hD hg hτ hε hγ hγ' hE
  obtain ⟨M, hM⟩ := Canon.LinkCobordism.exists_isPlanarIsotopyPiece_of_isGenericOver one_pos
    subset_rfl (fun t ht => isGenericOver_mirrorCobordism hΦ ht (hproj t).choose_spec)
    (mirrorDrawn X).drawing (mirrorDrawn Y).drawing (mirrorCobordism E).toSlab.slice_zero
    (mirrorCobordism E).toSlab.slice_one
  have hlev : ∀ a : Parallel m, Continuous (placeLevel ε γ a) := fun a =>
    (continuous_const.mul (Real.continuous_arctan.comp (hγ a).continuous)).neg
  have hP : ∀ (a : Parallel m) {f : ℝ → ℝ}, Continuous f → Continuous fun t => P a t (f t) :=
    fun a f hf => by
      have h : Continuous fun t => parallel (D a.1) (placeLevel ε γ a t) (f t) :=
        (contDiff_parallel (D.contDiff a.1)).continuous.comp ((hlev a).prodMk hf)
      simp only [P, planePoint_eq hD hτ]
      exact ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp h).prodMk
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp h)
  refine ⟨M, hM, fun a θ q hθ hq => isOver_of_path hM (hP a continuous_const).continuousOn
    (fun t ht => existsUnique_mem hD hg hτ hε hE ht a θ fun b c d θ' hcd hc _ => ?_) hq, ?_⟩
  · exact absurd hc (hθ _ _ _ hcd).not_gt
  intro a b c d θ θ' θ₁ θ₁' x hcd hθ hθ' hθ₁ hθ₁' he he₁ hx
  have hle := abs_placeLevel_le (γ := γ) hτ hε
  -- the common points with the parallels of the other curve
  choose q hqc hq using fun b' : Parallel m =>
    hg.exists_continuous hcd (hlev a) (hlev b') (hle a) (hle b')
  have hf (b' : Parallel m) : Continuous fun t => (q b' t).1 := continuous_fst.comp (hqc b')
  have huniq {b' : Parallel m} {t u u' : ℝ} (hu : |u - c| < δ) (hu' : |u' - d| < δ)
      (h : parallel (D a.1) (placeLevel ε γ a t) u = parallel (D b.1) (placeLevel ε γ b' t) u') :
      (q b' t).1 = u :=
    congrArg Prod.fst ((hg.existsUnique _ _ _ _ hcd _ _ (hle a t) (hle b' t)).unique (hq b' t)
      (y₂ := (u, u')) ⟨hu, hu', h⟩)
  have h0 : (q b 0).1 = θ := huniq hθ hθ' ((planePoint_eq_iff hD hτ).1 he)
  have h1 : (q b 1).1 = θ₁ := huniq hθ₁ hθ₁' ((planePoint_eq_iff hD hτ).1 he₁)
  refine ⟨?_, fun σ hσ => ?_⟩
  · rw [← h1]
    refine crossingPoint_of_path hM (hP a (hf b)).continuousOn (fun t ht => ?_)
      (hx.trans (by rw [h0]))
    have hinv := FurtherProofs.LasagnaAlgebra.mirrorMap_mirrorMap
    refine ⟨Knot.mirrorMap (τ a.1 ((q b t).1, (γ a t : ℂ))),
      Knot.mirrorMap (τ b.1 ((q b t).2, (γ b t : ℂ))), (mem_slab_iff hE ht _).2
        ⟨a, _, (hinv _).symm⟩, (mem_slab_iff hE ht _).2 ⟨b, _, (hinv _).symm⟩, fun h => ?_, rfl,
        ((planePoint_eq_iff hD hτ).2 (hq b t).2.2).symm⟩
    obtain ⟨hi, -, k, hk⟩ := τ.injective (Knot.mirrorMap.injective h)
    exact hg.not_sameParam hcd (hq b t).1.le (hq b t).2.1.le ⟨hi, k, by linarith⟩
  · -- near the common point no other parallel is met
    obtain ⟨ρ, hρ, hmin⟩ : ∃ ρ > 0, ∀ t ∈ Icc (0 : ℝ) 1, |(q b t).1 - c| + ρ ≤ δ ∧
        ∀ b' : Parallel m, b'.1 = b.1 → b' ≠ b → ρ ≤ |(q b' t).1 - (q b t).1| := by
      have hne {b' : Parallel m} (hb : b'.1 = b.1) (hb' : b' ≠ b) (t : ℝ) :
          (q b' t).1 ≠ (q b t).1 := fun h => by
        have hlt : ∀ b₁ b₂ : Parallel m, (q b₁ t).1 = (q b₂ t).1 →
            ¬ placeLevel ε γ b₁ t < placeLevel ε γ b₂ t := fun b₁ b₂ h hlt => by
          have := hg.monotone _ _ _ _ hcd _ _ _ _ _ _ _ (hle a t) (hle b₁ t) (hle b₂ t)
            (hq b₁ t).1 (hq b₁ t).2.1 (hq b₂ t).1 (hq b₂ t).2.1 (hq b₁ t).2.2 (hq b₂ t).2.2 hlt
          rw [h, sub_self, zero_mul] at this
          exact this.false
        exact hb' ((hγ' t).eq_of_eq hb (Real.arctan_injective (mul_left_cancel₀ hτ.1.ne'
          (neg_injective (le_antisymm (not_lt.1 (hlt _ _ h.symm)) (not_lt.1 (hlt _ _ h)))))))
      let g (b' : Parallel m) (t : ℝ) : ℝ :=
        if b'.1 = b.1 ∧ b' ≠ b then |(q b' t).1 - (q b t).1| else δ - |(q b t).1 - c|
      have hg' (b' : Parallel m) : ∃ ρ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ρ ≤ g b' t := by
        have hc : Continuous (g b') := by
          unfold g
          split_ifs
          exacts [((hf b').sub (hf b)).abs, continuous_const.sub ((hf b).sub continuous_const).abs]
        obtain ⟨t₀, -, hmin⟩ :=
          isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hc.continuousOn
        refine ⟨g b' t₀, ?_, fun t ht => hmin ht⟩
        simp only [g]
        split_ifs with h
        exacts [abs_pos.2 (sub_ne_zero.2 (hne h.1 h.2 t₀)), sub_pos.2 (hq b t₀).1]
      choose ρ' hρ' hmin using hg'
      obtain ⟨ρ, hρ, h⟩ := NormalBand.exists_pos_forall_le ρ' hρ'
      refine ⟨ρ, hρ, fun t ht => ⟨?_, fun b' hb hb' => ?_⟩⟩
      · have h := (h b).trans (hmin b t ht)
        rw [show g b t = _ from if_neg fun h => h.2 rfl] at h
        linarith
      · have h := (h b').trans (hmin b' t ht)
        rwa [show g b' t = _ from if_pos ⟨hb, hb'⟩] at h
    filter_upwards [Ioo_mem_nhdsGT hρ] with s hs q' hq'
    rw [← h1]
    refine isOver_of_path hM (P := fun t => P a t ((q b t).1 + σ * s))
      (hP a ((hf b).add continuous_const)).continuousOn (fun t ht => ?_) (by rwa [h0])
    refine existsUnique_mem hD hg hτ hε hE ht a _ fun b' c' d' θ'' hcd' hc' hd' h => ?_
    have hσs : |σ * s| = s := by
      rcases hσ with rfl | rfl <;> simp [abs_of_pos hs.1]
    have hu : |(q b t).1 + σ * s - c| < δ := by
      have := abs_add_le ((q b t).1 - c) (σ * s)
      rw [hσs, sub_add_eq_add_sub] at this
      linarith [(hmin t ht).1, hs.2]
    obtain rfl := hg.eq_of_abs_sub_le hcd hcd' hu.le hc'.le
    obtain ⟨hi, k, hk⟩ := hcd.sameParam hcd'
    have hper := (parallel_periodic (D.periodic b'.1) (placeLevel ε γ b' t)).int_mul k θ''
    have hqu := huniq (b' := b') hu (u' := θ'' + k * (2 * Real.pi))
      (by rwa [show θ'' + k * (2 * Real.pi) - d = θ'' - d' by linarith]) (by rw [hi, hper, h])
    by_cases hb : b' = b
    · subst hb
      have : σ * s = 0 := by linarith
      rw [this, abs_zero] at hσs
      exact hs.1.ne hσs
    · have := (hmin t ht).2 b' hi.symm hb
      rw [hqu, add_sub_cancel_left, hσs] at this
      exact this.not_gt hs.2

end FoamCat

end
