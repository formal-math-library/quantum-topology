import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.ChernClass.Removal
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Homology.CupSquare

/-!
# Classes agreeing off a loop and finitely many points

The loop of a tube is straight in its tube, and so is a finite set of interior points.  So two
classes of the sides of a surgery on a loop which agree off the loop and finitely many further
points outside the tube agree on the whole common complement, and have the same square.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopTube.isStraightAt`: the loop is
  straight.
*
  `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopExchange.isCupSquare_of_map_eq_off_finite`:
  the squares. -/

open Set Function Topology AlgebraicTopology

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {T : LoopModel → X}

/-- The loop of a tube, with a set outside the tube, is straight at the points of the loop. -/
theorem IsLoopTube.isStraightAt (hT : IsLoopTube oX T) {P : Set X} (hP : ∀ p ∈ P, p ∉ range T)
    {x : X} (hx : x ∈ loopCore T) : IsStraightAt (loopCore T ∪ P) x := by
  obtain ⟨⟨v, θ⟩, hv, rfl⟩ := hx
  obtain rfl : v = 0 := hv
  obtain ⟨t₀, rfl⟩ := Circle.exp_surjective θ
  let g : ℝ → ℝ := fun t => 2 * Real.arctan t + t₀
  let ψ : ℝ × EuclideanSpace ℝ (Fin 3) → LoopModel := fun q => (q.2, Circle.exp (g q.1))
  have hψc : Continuous ψ := continuous_snd.prodMk
    (Circle.exp.continuous.comp
      (((Real.continuous_arctan.comp continuous_fst).const_mul 2).add continuous_const))
  have hg : Injective g := fun s t hst => Real.arctan_injective (by simpa [g] using hst)
  have hψi : Injective ψ := fun q q' hqq => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hqq
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    have hb := Real.arctan_lt_pi_div_two q.1
    have hb' := Real.arctan_lt_pi_div_two q'.1
    have hc := Real.neg_pi_div_two_lt_arctan q.1
    have hc' := Real.neg_pi_div_two_lt_arctan q'.1
    have hm0 : m = 0 := by
      have h3 : (m : ℝ) * (2 * π) < 1 * (2 * π) := by
        simp only [g] at hm; linarith
      have h4 : (-1 : ℝ) * (2 * π) < (m : ℝ) * (2 * π) := by
        simp only [g] at hm; linarith
      have h5 := lt_of_mul_lt_mul_right h3 Real.two_pi_pos.le
      have h6 := lt_of_mul_lt_mul_right h4 Real.two_pi_pos.le
      have : m < 1 := by exact_mod_cast h5
      have : -1 < m := by exact_mod_cast h6
      omega
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    exact Prod.ext (hg hm) h1
  have hgo : IsOpenMap g := by
    have h1 : IsOpenMap Real.arctan :=
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
        Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding).isOpenMap
    exact ((Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).trans (Homeomorph.addRight t₀)).isOpenMap.comp
      h1
  have hψo : IsOpenMap ψ := by
    have h2 : IsOpenMap (Prod.map (Circle.exp ∘ g) id :
        ℝ × EuclideanSpace ℝ (Fin 3) → Circle × EuclideanSpace ℝ (Fin 3)) :=
      (isLocalHomeomorph_circleExp.isOpenMap.comp hgo).prodMap IsOpenMap.id
    exact (Homeomorph.prodComm _ _).isOpenMap.comp h2
  have hemb : IsOpenEmbedding (T ∘ ψ) :=
    hT.isOpenEmbedding.comp (IsOpenEmbedding.of_continuous_injective_isOpenMap hψc hψi hψo)
  refine ⟨range (T ∘ ψ), hemb.isEmbedding.toHomeomorph.symm, hemb.isOpen_range,
    ⟨(0, 0), by simp [ψ, g]⟩, fun y hy => ?_⟩
  obtain ⟨q, hq⟩ := hemb.isEmbedding.toHomeomorph.surjective y
  rw [← hq] at hy ⊢
  rw [Homeomorph.symm_apply_apply]
  refine hy.elim (fun hl => hT.mem_core_iff.1 hl) fun hl => absurd ?_ (hP _ hl)
  exact ⟨ψ q, rfl⟩

variable [T2Space X] [CompactSpace X] {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace 4) X'] [IsManifold (𝓡∂ 4) ∞ X'] [T2Space X'] [CompactSpace X']
  {oX' : Manifold.Orientation (𝓡∂ 4) X'} {F : BeltModel → X'} {h : X → X'}

/-- **Classes agreeing off the loop and finitely many points outside the tube have the same
square.** -/
theorem IsLoopExchange.isCupSquare_of_map_eq_off_finite (e : IsLoopExchange oX oX' T F h)
    [Subsingleton (singularCohomologyB ℚ ↥((𝓡∂ 4).boundary X) ℚ 1)]
    {a : singularCohomologyB ℚ X ℚ 1}
    (ha : singularCohomologyB.map ℚ ℚ 1 e.loopTube.coreMap a ≠ 0)
    {P : Set X} (hP : P.Finite) (hPT : ∀ p ∈ P, p ∉ range T)
    {c : relativeCohomology ℚ X ℚ (∅ : Set X) 2} {c' : relativeCohomology ℚ X' ℚ (∅ : Set X') 2}
    (hc : singularCohomologyB.map ℚ ℚ 2 (subsetInclusion (loopCore T ∪ P)ᶜ)
        (relativeCohomology.forget ℚ X ℚ ∅ 2 c) =
      singularCohomologyB.map ℚ ℚ 2 (e.map _ (compl_subset_compl.2 subset_union_left))
        (relativeCohomology.forget ℚ X' ℚ ∅ 2 c'))
    {q : ℚ} (hq : IsCupSquare oX c q) : IsCupSquare oX' c' q := by
  obtain ⟨γ, hγ, -⟩ := e.exists_map_eq ha (relativeCohomology.forget ℚ X' ℚ ∅ 2 c')
  have key : relativeCohomology.forget ℚ X ℚ ∅ 2 c - γ = 0 := by
    refine eq_zero_of_map_compl_eq_zero (e.loopTube.isClosed_core.union hP.isClosed)
      (fun p hp hi => ?_) ?_
    · rcases hp with hp | hp
      · exact e.loopTube.isStraightAt hPT hp
      · obtain ⟨B, f, hB, hpB, hf⟩ := isStraightAt_of_finite hP hi
        -- shrink the straight piece to avoid the loop
        obtain ⟨Ω, g, hΩ, hpΩ, hsubU, hg⟩ := exists_axis_box (t₀ := (f ⟨p, hpB⟩).1)
          (U := f '' {y : B | (y : X) ∉ loopCore T})
          (f.isOpenMap _ (e.loopTube.isClosed_core.isOpen_compl.preimage continuous_subtype_val))
          ⟨⟨p, hpB⟩, fun hl => hPT p hp (image_subset_range _ _ hl),
            Prod.ext rfl (hf ⟨p, hpB⟩ hp)⟩
        let j : Ω → X := fun w => (f.symm w.1 : B)
        have hj : IsOpenEmbedding j := hB.isOpenEmbedding_subtypeVal.comp
          (f.symm.isOpenEmbedding.comp hΩ.isOpenEmbedding_subtypeVal)
        refine ⟨range j, hj.isEmbedding.toHomeomorph.symm.trans g, hj.isOpen_range,
          ⟨⟨_, hpΩ⟩, ?_⟩, fun y hy => ?_⟩
        · show ((f.symm ((f ⟨p, hpB⟩).1, 0) : B) : X) = p
          rw [show ((f ⟨p, hpB⟩).1, (0 : EuclideanSpace ℝ (Fin 3))) = f ⟨p, hpB⟩ from
            Prod.ext rfl (hf ⟨p, hpB⟩ hp).symm, f.symm_apply_apply]
        · obtain ⟨w, rfl⟩ := hj.isEmbedding.toHomeomorph.surjective y
          rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
          obtain ⟨b, hb, hbw⟩ := hsubU w.2
          have hjw : j w = b := by
            show ((f.symm w.1 : B) : X) = b
            rw [← hbw, f.symm_apply_apply]
          refine hg w ?_
          rw [← hbw]
          refine hf b ?_
          rcases hy with hl | hl
          · exact absurd (hjw ▸ hl) hb
          · exact hjw ▸ hl
    · rw [map_sub, sub_eq_zero, hc, ← singularCohomologyB.map_inclusionMap_subsetInclusion
        (compl_subset_compl.2 subset_union_left : (loopCore T ∪ P)ᶜ ⊆ (loopCore T)ᶜ),
        hγ, singularCohomologyB.map_map]
      rfl
  refine e.isCupSquare_of_map_eq ha ?_ hq
  rw [sub_eq_zero.1 key, hγ]

end FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery
