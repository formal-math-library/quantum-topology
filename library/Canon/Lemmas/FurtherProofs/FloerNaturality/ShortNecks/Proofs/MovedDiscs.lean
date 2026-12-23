/-
The disc of a neck on a marked surface, moved by translations.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.KeptSurfaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MetricChange
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MultiNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.QuietPaths

/-!
# Moved discs

A translation of a disc in a larger disc, followed by a marking that is holomorphic on the larger
disc, carries the disc to a coordinate disc about any given point near the image of the centre.
Quiet data that are carried by both have another metric on the larger disc only.

## Main results

* `FurtherProofs.FloerNaturality.exists_movedPlace`: the disc about a given point.
* `FurtherProofs.FloerNaturality.eventually_centre_notMem`: points off a finite set.
* `FurtherProofs.FloerNaturality.exists_movedData`: the carried data.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab FloerAnalysis.SymFamily
open SymmetricProductSpace FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {n : ℕ} {D : MultiDiagram n} {N M : MultiPlace D} {i j : Fin n} {hij : i ≠ j}
  {Z : MarkedSurface D.Surface} {p : ℂ}

/-- **The disc about a given point** on the marked surface. -/
theorem exists_movedPlace (hM : IsShrunkCoordinate N.coord M.coord (1 / 2))
    (hZ : (M.pair hij).IsKeptBy Z) (hp : ‖p‖ ≤ 1) :
    ∃ N' : MultiPlace (markedMulti D Z), N'.coord.point 0 = Z.map ((M.coord.coord 0).symm p) ∧
      (∀ y ∈ (N'.coord.coord 0).source, Z.map.symm y ∈ (M.coord.coord 0).source) ∧
      ∀ (τ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (hτ : IsDiscTranslation M.coord p τ),
        IsMatched N.coord N'.coord (markedThrough ⟨D.Surface, τ, hτ.1⟩ Z).map := by
  obtain ⟨M', hM'⟩ := hZ.exists_isMatched
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have ht : (scaledChart (M'.coord.coord 0) p h2).target = ball 0 4 := by
    refine scaledChart_target _ _ _ ?_
    rw [M'.target, Complex.norm_ofNat]
    exact ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hpM : p ∈ (M.coord.coord 0).target := M.target ▸ mem_ball_zero_iff.2 (by linarith)
  have hps := (M.coord.coord 0).map_target hpM
  have hpv : M'.coord.coord 0 (Z.map ((M.coord.coord 0).symm p)) = p :=
    (hM'.coord_eq _ hps).trans ((M.coord.coord 0).right_inv hpM)
  have hsrc : ∀ y ∈ (scaledChart (M'.coord.coord 0) p h2).source,
      Z.map.symm y ∈ (M.coord.coord 0).source := fun y hy =>
    hM'.symm.mem_source y ((mem_scaledChart_source _ p h2 y).1 hy).1
  refine ⟨⟨⟨fun _ => Z.map ((M.coord.coord 0).symm p), fun _ => scaledChart (M'.coord.coord 0) p h2,
    fun _ => scaledChart_mem_maximalAtlas (M'.coord.coord_mem 0) p h2, fun _ => ?_, fun _ => ?_,
    fun _ => ht ▸ closedBall_subset_ball (by norm_num), Subsingleton.pairwise⟩, ht, ?_⟩, rfl, hsrc,
    fun τ hτ => ⟨N.target, ht, fun x hx => ?_, fun x hx => ?_⟩⟩
  · refine (mem_scaledChart_source _ p h2 _).2 ⟨hM'.mem_source _ hps, ?_⟩
    rw [hpv]
    simp
  · rw [scaledChart_apply, hpv, sub_self, mul_zero]
  · refine disjoint_left.2 fun y hy hy' => disjoint_left.1 M.disjoint (hsrc y hy) ?_
    rcases hy' with hy' | ⟨m, rfl⟩
    · obtain ⟨a, k, t, rfl⟩ := mem_iUnion₂.1 hy'
      exact .inl (mem_iUnion₂.2 ⟨a, k, t, (Z.map.symm_apply_apply _).symm⟩)
    · exact .inr ⟨m, (Z.map.symm_apply_apply _).symm⟩
  · obtain ⟨h1, h3⟩ := (hM.mem_source x).1 hx
    obtain ⟨h4, h5⟩ := hτ.coord_eq x h1 (by linarith)
    refine (mem_scaledChart_source _ p h2 _).2 ⟨hM'.mem_source _ h4, ?_⟩
    refine (congrArg (fun z => ‖2 * (z - p)‖) ((hM'.coord_eq _ h4).trans h5)).trans_lt ?_
    rw [add_sub_cancel_right, norm_mul, Complex.norm_ofNat]
    linarith
  · obtain ⟨h1, h3⟩ := (hM.mem_source x).1 hx
    obtain ⟨h4, h5⟩ := hτ.coord_eq x h1 (by linarith)
    refine (congrArg (fun z => 2 * (z - p)) ((hM'.coord_eq _ h4).trans h5)).trans ?_
    rw [add_sub_cancel_right, hM.coord_eq x hx]
    push_cast
    ring

variable (M Z) in
/-- **The centres off a finite set** of the marked surface. -/
theorem eventually_centre_notMem {F : Set Z.Carrier} (hF : F.Finite) :
    ∀ᶠ p in 𝓝[≠] (0 : ℂ), ‖p‖ ≤ 1 ∧ Z.map ((M.coord.coord 0).symm p) ∉ F := by
  have hfin : (ball 0 4 ∩ (Z.map ∘ (M.coord.coord 0).symm) ⁻¹' F).Finite :=
    Finite.of_finite_image (hF.subset (image_subset_iff.2 inter_subset_right))
      (Z.map.injective.comp_injOn
        ((M.coord.coord 0).symm.injOn.mono fun z hz => M.target.ge hz.1))
  filter_upwards [nhdsNE_le_cofinite 0 hfin.eventually_cofinite_notMem,
    nhdsWithin_le_nhds (closedBall_mem_nhds (0 : ℂ) one_pos)] with p hp hp1
  have hp1 := mem_closedBall_zero_iff.1 hp1
  exact ⟨hp1, fun h => hp ⟨mem_ball_zero_iff.2 (by linarith), h⟩⟩

variable {Δ : MultiAnalyticData D} {τ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}

/-- The data are quiet over a disc whose points come from a disc where they are quiet. -/
theorem isQuiet_moved (hΔ : (M.pair hij).IsQuiet (Δ.pairData i j hij))
    {N' : MultiPlace (markedMulti D Z)}
    (h : ∀ y ∈ (N'.coord.coord 0).source, Z.map.symm y ∈ (M.coord.coord 0).source) :
    (N'.pair hij).IsQuiet ((markedMultiData Z Δ).pairData i j hij) := fun x ⟨a, ha, has⟩ =>
  ⟨symmetricHomeomorph Z.map.symm x, hΔ _ ⟨_, Multiset.mem_map_of_mem _ ha, h a has⟩,
    symmetricMap_symm_apply Z.map.symm x⟩

/-- **The data carried by a translation** have another metric where all structures are standard. -/
theorem exists_movedData (hΔ : (M.pair hij).IsQuiet (Δ.pairData i j hij))
    (hτ : IsDiscTranslation M.coord p τ) (Z : MarkedSurface D.Surface) :
    ∃ Δ' : MultiAnalyticData (markedMulti D Z), IsSameOff (markedMultiData Z Δ) Δ' ∧
      ∀ a b (hab : a ≠ b), Δ'.nearDiagonal = (markedData (markedThrough ⟨D.Surface, τ, hτ.1⟩ Z)
          (Δ.pairData a b hab)).nearDiagonal ∧
        Δ'.metric = (markedData (markedThrough ⟨D.Surface, τ, hτ.1⟩ Z)
          (Δ.pairData a b hab)).metric := by
  have hC : IsClosed ((M.coord.coord 0).symm '' closedBall 0 3) :=
    ((isCompact_closedBall (0 : ℂ) 3).image_of_continuousOn
      ((M.coord.coord 0).continuousOn_symm.mono
        (M.target ▸ closedBall_subset_ball (by norm_num)))).isClosed
  have hCN : (M.coord.coord 0).symm '' closedBall 0 3 ⊆ (M.coord.coord 0).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (M.coord.coord 0).map_target (M.target ▸ closedBall_subset_ball (by norm_num) hz)
  have hid : ∀ x ∉ (M.coord.coord 0).symm '' closedBall 0 3, τ x = x := fun x hx => by
    refine hτ.eq_self x (or_iff_not_imp_left.2 fun hs => le_of_not_gt fun h => hx ?_)
    exact ⟨_, mem_closedBall_zero_iff.2 h.le, (M.coord.coord 0).left_inv (not_not.1 hs)⟩
  have hV := fun a b (hab : a ≠ b) => NeckPlace.IsQuiet.nearDiagonal_through (N := M.pair hab)
    (A := Δ.pairData a b hab) hτ.1 hCN hid hΔ Z
  refine ⟨{ markedMultiData Z Δ with
    metric := markedMetric (markedThrough ⟨D.Surface, τ, hτ.1⟩ Z) Δ
    exists_isNearlySymmetric := ?_ }, ⟨rfl, rfl, ?_⟩, fun a b hab => ⟨?_, ?_⟩⟩
  · exact ⟨complexStructure (SymmetricProductSpace Z.Carrier D.d), fun i j =>
      have h := isNearlySymmetric_markedMulti Z Δ i j
        (isInvariantI_markedMetric (markedThrough ⟨D.Surface, τ, hτ.1⟩ Z) Δ)
      ⟨h, ComplexStructurePath.isNearlySymmetricPathFor_smul_I h.2.2.2.1 _⟩⟩
  · intro x hx a ha v w
    have hx' : Z.map.symm a ∉ (M.coord.coord 0).source := fun hs => hx
      ⟨symmetricHomeomorph Z.map.symm x, hΔ _ ⟨_, Multiset.mem_map_of_mem _ ha, hs⟩,
        symmetricMap_symm_apply Z.map.symm x⟩
    exact inner_metric_through (D := D.pair _ _ (zero_ne_one_index D)) hτ.1 hid hC
      (fun h => hx' (hCN h)) (Z.map.apply_symm_apply a).symm v w
  · exact (nearDiagonal_markedData (D := D.pair a b hab) Z (Δ.pairData a b hab)).symm.trans
      (hV a b hab).symm
  · exact markedMetric_eq (markedThrough ⟨D.Surface, τ, hτ.1⟩ Z) Δ hab

end FurtherProofs.FloerNaturality

end
