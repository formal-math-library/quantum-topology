/-
The framed points of a tangle with a strip and loops in a strand.
-/
import Canon.Lemmas.Homfly.SmallCircle.Insert

/-!
# The framed points after an insertion

In the cube of the strand the changed tangle has the framed points of the strip and of the loops,
outside it those of the old tangle.  So a picture shown by the strip and the loops is shown by the
changed tangle as well, and isotopic strips give isotopic tangles.

## Main results

* `Homfly.SmallCircle.points_insert`: the framed points.
* `Homfly.SmallCircle.showsPicture_insert`, `agreeOff_insert`: pictures in smaller cubes.
* `Homfly.SmallCircle.isotopic_insert`: isotopic strips give isotopic tangles.
-/

noncomputable section

namespace Homfly.SmallCircle

open Set Skein Skein.StripSurgery FurtherTheory.CrossingCurl
open scoped ContDiff Topology Manifold

/-- A map carries the framed points over a point to those over its image. -/
theorem image_pushPoints_fibre (φ : E3 → E3) (P V W : E3) :
    pushPoints φ '' fibre P V W = fibre (φ P) (fderiv ℝ φ P V) (fderiv ℝ φ P W) := by
  ext q
  constructor
  · rintro ⟨_, ⟨a, e, b, ha, he, rfl⟩, rfl⟩
    exact ⟨a, e, b, ha, he, by simp [pushPoints]⟩
  · rintro ⟨a, e, b, ha, he, rfl⟩
    exact ⟨_, ⟨a, e, b, ha, he, rfl⟩, by simp [pushPoints]⟩

variable {F Qin Qout : Set ℂ} {ψ : E3 → E3} {L : FramedCurves} {m : ℕ} {S : ℝ × ℝ → E3}
  {ℓ : Fin m → ℝ × ℝ → E3} {I : Set ℝ} {γ f : ℝ → E3}

/-- The framed points of a strip with loops in the cube. -/
theorem mem_points_inter (hS : IsStripOn 0 S ℓ) {q : E3 × E3 × E3} :
    q ∈ (ofStrips S ℓ).points ∩ Prod.fst ⁻¹' standardBall ↔
      (∃ t : ℝ, |t| ≤ 3 ∧ q ∈ coreFibre S t) ∨ ∃ j τ, q ∈ coreFibre (ℓ j) τ := by
  rw [mem_inter_iff, mem_points_ofStrips hS.contDiff hS.contDiff_loop]
  constructor
  · rintro ⟨⟨t, -, hq⟩ | h, hm⟩
    · refine Or.inl ⟨t, ?_, hq⟩
      by_contra ht
      rw [mem_preimage, fst_of_mem_fibre hq, hS.flat t 0 (by linarith [not_le.1 ht])] at hm
      exact ht (by simpa using hm 0)
    · exact Or.inr h
  · rintro (⟨t, ht, hq⟩ | ⟨j, τ, hq⟩)
    · refine ⟨Or.inl ⟨t, ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩, hq⟩, ?_⟩
      rw [mem_preimage, fst_of_mem_fibre hq]
      exact (core_props hS ht).1
    · refine ⟨Or.inr ⟨j, τ, hq⟩, ?_⟩
      rw [mem_preimage, fst_of_mem_fibre hq]
      exact hS.loop_mem j τ 0 (by simp)

/-- The framed points over a parameter of a bent curve. -/
theorem IsStrand.mem_fibre_iff (h : IsStrand ψ I γ f) (hψ : IsStraightIn F ψ L)
    (hS : IsStripOn 0 S ℓ) {τ : ℝ} (hτ : τ ∈ I) {q : E3 × E3 × E3} :
    q ∈ fibre (bentCurve ψ S I γ τ) (deriv (bentCurve ψ S I γ) τ) (bentField ψ S I γ f τ) ↔
      (q ∈ fibre (γ τ) (deriv γ τ) (f τ) ∧ γ τ ∉ ψ '' standardBall) ∨
        ∃ t : ℝ, |t| ≤ 3 ∧ γ τ = ψ !₂[t, 0, 0] ∧ q ∈ pushPoints ψ '' coreFibre S t := by
  have hax : ∀ t : ℝ, |t| ≤ 3 → ψ !₂[t, 0, 0] ∈ ψ '' standardBall := fun t ht =>
    mem_image_of_mem _ fun k => by fin_cases k <;> simp [ht]
  by_cases hm : γ τ ∈ ψ '' standardBall
  · obtain ⟨t, ht, h0, h1, a, e, b, ha, he, h2, h3⟩ :=
      h.on hψ.ball hψ.injective hS.contDiff hS.flat hτ hm
    have hf : fibre (bentCurve ψ S I γ τ) (deriv (bentCurve ψ S I γ) τ) (bentField ψ S I γ f τ) =
        pushPoints ψ '' coreFibre S t := by
      rw [h1, h2, h3, ← image_pushPoints_fibre, fibre_congr _ _ _ _ ha he]
      rfl
    rw [hf]
    refine ⟨fun hq => Or.inr ⟨t, ht, h0, hq⟩, ?_⟩
    rintro (⟨-, h'⟩ | ⟨t', -, h0', hq⟩)
    · exact absurd hm h'
    · obtain rfl : t = t' := by simpa using hψ.injective (h0.symm.trans h0')
      exact hq
  · obtain ⟨h1, h2, h3⟩ := h.off hψ.ball.1.continuous S fun _ => hm
    rw [h1, h2, h3]
    refine ⟨fun hq => Or.inl ⟨hq, hm⟩, ?_⟩
    rintro (⟨hq, -⟩ | ⟨t, ht, h0, -⟩)
    · exact hq
    · exact absurd (h0 ▸ hax t ht) hm

/-- Every point of the axis lies on a strand of the tangle. -/
theorem IsStraightIn.exists_strand (h : IsStraightIn F ψ L) {t : ℝ} (ht : |t| ≤ 3) :
    (∃ i, ∃ τ ∈ Icc (0 : ℝ) 1, (L.2.2.1 i).1 τ = ψ !₂[t, 0, 0]) ∨
      ∃ j τ, (L.2.2.2 j).1 τ = ψ !₂[t, 0, 0] := by
  obtain ⟨hq, -⟩ := h.shows.symm.subset (mem_image_of_mem _
    (⟨⟨t, mem_univ t, 1, 1, 0, one_pos, one_pos, rfl⟩, fun k => by fin_cases k <;> simp [ht]⟩ :
      _ ∈ twistedStrand 0 ∩ Prod.fst ⁻¹' standardBall))
  rcases hq with hq | hq
  · obtain ⟨i, hq⟩ := mem_iUnion.1 hq
    obtain ⟨τ, hτ, hq⟩ := mem_framedPointsOn.1 hq
    exact Or.inl ⟨i, τ, hτ, (fst_of_mem_fibre hq).symm⟩
  · obtain ⟨j, hq⟩ := mem_iUnion.1 hq
    obtain ⟨τ, -, hq⟩ := mem_framedPointsOn.1 hq
    exact Or.inr ⟨j, τ, (fst_of_mem_fibre hq).symm⟩

/-- **The framed points after an insertion**: the old ones outside the cube, those of the strip and
the loops in it. -/
theorem points_insert (hL : IsSurfaceTangle F Qin Qout L) (hψ : IsStraightIn F ψ L)
    (hS : IsStripOn 0 S ℓ) : (insert ψ L S ℓ).points =
      L.points \ Prod.fst ⁻¹' (ψ '' standardBall) ∪
        pushPoints ψ '' ((ofStrips S ℓ).points ∩ Prod.fst ⁻¹' standardBall) := by
  have hA := hψ.isStrand_arc hL
  have hC := hψ.isStrand_circle hL
  have hloop : ∀ j τ, fibre (ψ (ℓ j (τ, 0))) (deriv (fun τ => ψ (ℓ j (τ, 0))) τ)
      (fderiv ℝ ψ (ℓ j (τ, 0)) (coreField (ℓ j) τ)) = pushPoints ψ '' coreFibre (ℓ j) τ := by
    intro j τ
    rw [((loop_props hψ hS j).2.2.2.2 τ).1, coreFibre, image_pushPoints_fibre]
  ext q
  simp only [FramedCurves.points, insert, mem_union, mem_iUnion, mem_framedPointsOn, mem_univ,
    true_and, mem_sdiff, mem_preimage]
  constructor
  · rintro (⟨i, τ, hτ, hq⟩ | ⟨j, τ, hq⟩)
    · rcases ((hA i).mem_fibre_iff hψ hS hτ).1 hq with ⟨hq, hm⟩ | ⟨t, ht, -, p, hp, rfl⟩
      · exact Or.inl ⟨Or.inl ⟨i, τ, hτ, hq⟩, by rwa [fst_of_mem_fibre hq]⟩
      · exact Or.inr (mem_image_of_mem _ ((mem_points_inter hS).2 (Or.inl ⟨t, ht, hp⟩)))
    · revert hq
      refine Fin.addCases (fun j hq => ?_) (fun j hq => ?_) j
      all_goals simp only [Fin.append_left, Fin.append_right] at hq
      · rcases ((hC j).mem_fibre_iff hψ hS (mem_univ τ)).1 hq with ⟨hq, hm⟩ | ⟨t, ht, -, p, hp, rfl⟩
        · exact Or.inl ⟨Or.inr ⟨j, τ, hq⟩, by rwa [fst_of_mem_fibre hq]⟩
        · exact Or.inr (mem_image_of_mem _ ((mem_points_inter hS).2 (Or.inl ⟨t, ht, hp⟩)))
      · obtain ⟨p, hp, rfl⟩ := (hloop j τ).subset hq
        exact Or.inr (mem_image_of_mem _ ((mem_points_inter hS).2 (Or.inr ⟨j, τ, hp⟩)))
  · rintro (⟨⟨i, τ, hτ, hq⟩ | ⟨j, τ, hq⟩, hm⟩ | ⟨p, hp, rfl⟩)
    · rw [fst_of_mem_fibre hq] at hm
      exact Or.inl ⟨i, τ, hτ, ((hA i).mem_fibre_iff hψ hS hτ).2 (Or.inl ⟨hq, hm⟩)⟩
    · rw [fst_of_mem_fibre hq] at hm
      refine Or.inr ⟨Fin.castAdd m j, τ, ?_⟩
      simp only [Fin.append_left]
      exact ((hC j).mem_fibre_iff hψ hS (mem_univ τ)).2 (Or.inl ⟨hq, hm⟩)
    · rcases (mem_points_inter hS).1 hp with ⟨t, ht, hp⟩ | ⟨j, τ, hp⟩
      · rcases hψ.exists_strand ht with ⟨i, τ, hτ, h0⟩ | ⟨j, τ, h0⟩
        · exact Or.inl ⟨i, τ, hτ, ((hA i).mem_fibre_iff hψ hS hτ).2
            (Or.inr ⟨t, ht, h0, mem_image_of_mem _ hp⟩)⟩
        · refine Or.inr ⟨Fin.castAdd m j, τ, ?_⟩
          simp only [Fin.append_left]
          exact ((hC j).mem_fibre_iff hψ hS (mem_univ τ)).2
            (Or.inr ⟨t, ht, h0, mem_image_of_mem _ hp⟩)
      · refine Or.inr ⟨Fin.natAdd L.2.1 j, τ, ?_⟩
        simp only [Fin.append_right]
        exact (hloop j τ).symm.subset (mem_image_of_mem _ hp)

section Pictures

variable (hL : IsSurfaceTangle F Qin Qout L) (hψ : IsStraightIn F ψ L)
include hL hψ

/-- A picture that a strip with loops shows in a smaller cube is shown by the tangle as well. -/
theorem showsPicture_insert (hS : IsStripOn 0 S ℓ) {φ : E3 → E3} (hφ : Differentiable ℝ φ)
    (hsub : φ '' standardBall ⊆ standardBall) {P : Set (E3 × E3 × E3)}
    (h : ShowsPicture φ P (ofStrips S ℓ)) : ShowsPicture (fun p => ψ (φ p)) P (insert ψ L S ℓ) := by
  have hd : ∀ q : E3 × E3 × E3, pushPoints (fun p => ψ (φ p)) q = pushPoints ψ (pushPoints φ q) :=
    fun q => pushPoints_comp (hψ.ball.1.contDiff.differentiable (by simp) _) (hφ _)
  rw [ShowsPicture, points_insert hL hψ hS]
  ext q
  constructor
  · rintro ⟨⟨-, hm⟩ | ⟨p, ⟨hp, -⟩, rfl⟩, c, hc, he⟩
    · exact absurd ⟨φ c, hsub (mem_image_of_mem φ hc), he⟩ hm
    · obtain ⟨r, hr, rfl⟩ := h.subset ⟨hp, c, hc, hψ.injective he⟩
      exact ⟨r, hr, hd r⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨h1, h2⟩ := h.symm.subset (mem_image_of_mem _ hr)
    exact ⟨Or.inr ⟨pushPoints φ r, ⟨h1, hsub h2⟩, (hd r).symm⟩, r.1, hr.2, rfl⟩

/-- Strips with loops that agree outside a smaller cube give tangles that agree there. -/
theorem agreeOff_insert {m' : ℕ} {S' : ℝ × ℝ → E3} {ℓ' : Fin m' → ℝ × ℝ → E3}
    (hS : IsStripOn 0 S ℓ) (hS' : IsStripOn 0 S' ℓ') {φ : E3 → E3}
    (h : AgreeOff φ (ofStrips S ℓ) (ofStrips S' ℓ')) :
    AgreeOff (fun p => ψ (φ p)) (insert ψ L S ℓ) (insert ψ L S' ℓ') := by
  have key : ∀ {q : E3}, ψ q ∈ (fun p => ψ (φ p)) '' standardBall ↔ q ∈ φ '' standardBall :=
    fun {q} => ⟨fun ⟨c, hc, he⟩ => ⟨c, hc, hψ.injective he⟩, fun ⟨c, hc, he⟩ => ⟨c, hc, he ▸ rfl⟩⟩
  rw [AgreeOff, points_insert hL hψ hS, points_insert hL hψ hS', union_sdiff_distrib,
    union_sdiff_distrib]
  refine congrArg _ (Set.ext fun q => ⟨?_, ?_⟩)
  · rintro ⟨⟨p, hp, rfl⟩, hm⟩
    have := h.subset ⟨hp.1, fun hm' => hm (key.2 hm')⟩
    exact ⟨⟨p, ⟨this.1, hp.2⟩, rfl⟩, hm⟩
  · rintro ⟨⟨p, hp, rfl⟩, hm⟩
    have := h.symm.subset ⟨hp.1, fun hm' => hm (key.2 hm')⟩
    exact ⟨⟨p, ⟨this.1, hp.2⟩, rfl⟩, hm⟩

/-- Isotopic strips with loops give isotopic tangles. -/
theorem isotopic_insert {S₀ S₁ : ℝ × ℝ → E3} {ℓ₀ ℓ₁ : Fin m → ℝ × ℝ → E3}
    (h : StripIsotopic S₀ ℓ₀ S₁ ℓ₁) (h₀ : IsStripOn 0 S₀ ℓ₀) (h₁ : IsStripOn 0 S₁ ℓ₁) :
    FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)
      ⟨_, isSurfaceTangle_insert hL hψ h₀⟩ ⟨_, isSurfaceTangle_insert hL hψ h₁⟩ := by
  obtain ⟨S, ℓ, hS, hf, hℓ, hu, rfl, rfl, rfl, rfl⟩ := h
  refine ⟨L.1, L.2.1 + m, fun u i => ((insert ψ L (S u) (ℓ u)).2.2.1 i).1,
    fun u i => ((insert ψ L (S u) (ℓ u)).2.2.1 i).2,
    fun u j => ((insert ψ L (S u) (ℓ u)).2.2.2 j).1,
    fun u j => ((insert ψ L (S u) (ℓ u)).2.2.2 j).2, fun i => ⟨?_, ?_⟩, ?_,
    fun u hu' => isSurfaceTangle_insert hL hψ (hu u hu'), rfl, rfl⟩
  · exact (hψ.isStrand_arc hL i).contDiff_bentCurve hψ.ball hψ.injective hS hf
  · exact (hψ.isStrand_arc hL i).contDiff_bentField hψ.ball hψ.injective hS hf
  · refine Fin.addCases (fun j => ?_) fun j => ?_ <;>
      simp only [insert, Fin.append_left, Fin.append_right]
    · exact ⟨(hψ.isStrand_circle hL j).contDiff_bentCurve hψ.ball hψ.injective hS hf,
        (hψ.isStrand_circle hL j).contDiff_bentField hψ.ball hψ.injective hS hf⟩
    · have hs := hψ.ball.1.contDiff
      have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.1, p.2, 0) : ℝ × ℝ × ℝ) := by fun_prop
      have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => ℓ p.1 j (p.2, 0) :=
        ContDiff.comp (g := fun p : ℝ × ℝ × ℝ => ℓ p.1 j p.2) (hℓ j) hg
      exact ⟨hs.comp hc, ((hs.fderiv_right (m := ∞) le_rfl).comp hc).clm_apply
        (contDiff_coreField_uncurry (S := fun u => ℓ u j) (hℓ j))⟩

end Pictures

end Homfly.SmallCircle
