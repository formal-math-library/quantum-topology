/-
Lemmas only: the left circles in a slide of lower circles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.BandCores
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.BandAdjust
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Proofs.LowerRegions
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Proofs.RotatedThin
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleConfined
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Map
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Setting

/-!
# The left circles in a slide

In a slide of lower circles the band sum leaves the glued lower circles unchanged on the fixed
side.  The right half of the other arc leaves the left band core and reaches the right core along
a segment off the upper circles and off the band sum.  At each crossing of the left circles with
the left upper circles, for a narrow band sum and then a small wave, there is one crossing of the
wave with two small regions in windows away from the opposite zeros, and the wave meets the left
upper circles only there.  Disjoint regions have a class of index zero that is zero exactly off
them.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.mem_range_slid_iff`: the band sum on the fixed side.
* `FloerTheory.BorderedUniqueness.Lower.exists_arcSegment`: the segment.
* `FloerTheory.BorderedUniqueness.Lower.exists_leftRegions`: the regions at the crossings.
* `FloerTheory.BorderedUniqueness.Lower.exists_regionsClass`: the class of regions.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Manifold3
open BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave)
open FarFloer.Based hiding MultiDiagram
open FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedUniqueness.Glue (fixedSide)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A region for a set of strands is one for every closed part of it. -/
theorem isTranslateRegion_subset {A A' : Set S} {a b c : Circle → S} {R F : Set S} {Φ : S → ℂ}
    {Ψ : ℂ → S} {φ : OpenPartialHomeomorph S ℂ} (h : HS.IsTranslateRegion A a b c R F Φ Ψ φ)
    (hA : A' ⊆ A) (hA' : IsClosed A') : HS.IsTranslateRegion A' a b c R F Φ Ψ φ :=
  { h with
    isClosed_rest := by
      have he : (A' ∩ R) \ F = A' ∩ ((A ∩ R) \ F) := by
        refine Subset.antisymm ?_ fun p hp => ⟨⟨hp.1, hp.2.1.2⟩, hp.2.2⟩
        rintro p ⟨⟨hp, hpR⟩, hpF⟩
        exact ⟨hp, ⟨hA hp, hpR⟩, hpF⟩
      rw [he]
      exact hA'.inter h.isClosed_rest }

/-- Off the band path, its foot and the band of the circle at its end the band sum is the core. -/
theorem mem_range_bandSum_iff {n : Type*} {K : Set S} {G : n → ℝ × ℝ → S} (hG : IsBandFamily K G)
    {B : Set S} {s j : n} {ψ : ℝ × ℝ → S} {u₀ w₀ δ ε η : ℝ} (hψ : IsBandPath G B s j ψ u₀ w₀ δ)
    {c : n → Circle → S} (hc : IsBandSum G s j ψ u₀ w₀ ε η c) (hε : ε < δ) (hη : η < δ) {q : S}
    (hpath : q ∉ pathRect ψ δ 1) (hfoot : ∀ x ∈ Icc (-δ) δ, G s (u₀ + x, 0) ≠ q)
    (hend : ∀ p : ℝ × ℝ, |p.2| ≤ δ → G j p ≠ q) (k : n) :
    q ∈ range (c k) ↔ q ∈ range fun u => G k (u, 0) := by
  by_cases hk : k = s
  swap
  · rw [hc.range_other k hk]
  subst hk
  obtain ⟨g, -, -, -, hg, -, hslid⟩ := hc.range_slid
  rw [hslid]
  refine ⟨?_, ?_⟩
  · rintro ((⟨u, -, rfl⟩ | ⟨u, -, rfl⟩) | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨u, rfl⟩
    · exact absurd rfl (hend (u, η) (by show |η| ≤ δ; rw [abs_of_pos hc.pos.2]; exact hη.le))
    all_goals
      refine absurd ⟨(_, y), ⟨?_, hy.1, by linarith [hy.2, hc.pos.2]⟩, rfl⟩ hpath
      have := hg y hy
      constructor <;> linarith
  · rintro ⟨u, rfl⟩
    left; left
    set t := toIcoMod Real.two_pi_pos (u₀ - δ) u with ht
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos (u₀ - δ) u
    have he : G k (t, 0) = G k (u, 0) := by
      rw [ht, toIcoMod, zsmul_eq_mul]
      exact (show Periodic (fun x => G k (x, (0 : ℝ))) (2 * π) from
        fun x => (hG.isBand k).periodic x _).sub_int_mul_eq _
    refine ⟨t, ⟨le_of_lt (lt_of_not_ge fun h => hfoot (t - u₀) ⟨by linarith [hmem.1], by linarith⟩
      (by rwa [add_sub_cancel])), by linarith [hmem.2]⟩, he⟩

variable [RiemannSurface S] [Nonempty S] [CompactSpace S] {m : ℕ} {a b c : Fin m → Circle → S}
  {K E : Fin m → Set S} {Φ : Fin m → S → ℂ} {Ψ : Fin m → ℂ → S}
  {φ : Fin m → OpenPartialHomeomorph S ℂ}

omit [CompactSpace S] in
/-- **The class of regions** has index zero and a non-negative domain that is zero exactly off
them. -/
theorem exists_regionsClass
    (hreg : ∀ k,
      HS.IsTranslateRegion (circleSet c) (c k) (a k) (b k) (K k) (E k) (Φ k) (Ψ k) (φ k))
    (hdisj : Pairwise (Function.onFun Disjoint K))
    (hother : ∀ k, ∀ p ∈ K k, p ∈ circleSet a ∪ circleSet b → p ∈ range (a k) ∪ range (b k))
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hsmooth : ∀ k, ∀ e ∈ ({a k, b k, c k} : Set (Circle → S)),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => e (Circle.exp θ))
    (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (h3 : circleSet a ∩ circleSet b ∩ circleSet c = ∅) :
    (SymmetricProductSpace.mk (fun k => Ψ k (-1)) ∈ torus (range ∘ a) ∩ torus (range ∘ b) ∧
      SymmetricProductSpace.mk (fun k => Ψ k Complex.I) ∈ torus (range ∘ b) ∩ torus (range ∘ c) ∧
      SymmetricProductSpace.mk (fun k => Ψ k (-Complex.I)) ∈
        torus (range ∘ a) ∩ torus (range ∘ c)) ∧
    ∃ (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
        (SymmetricProductSpace.mk fun k => Ψ k (-1))
        (SymmetricProductSpace.mk fun k => Ψ k Complex.I)
        (SymmetricProductSpace.mk fun k => Ψ k (-Complex.I))) (f : S → ℤ),
      IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ 0 ∧
      HS.IsTriangleMultiplicities a b c ψ f ∧
      ∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c →
        0 ≤ f p ∧ (f p = 0 ↔ ∀ k, p ∉ K k) := by
  have hKc : ∀ k, IsCompact (K k) := fun k => (hreg k).region.image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hreg k).region.inv_continuousOn
  set D := ((⋃ k, K k) ∪ (circleSet a ∪ circleSet b ∪ circleSet c))ᶜ with hD
  have hdense : (⋃ k, K k)ᶜ ⊆ closure D := by
    refine ((dense_compl_iUnion_curves ha hb hc).open_subset_closure_inter
      (isClosed_iUnion_of_finite fun k => (hKc k).isClosed).isOpen_compl).trans
      (closure_mono fun q hq => ?_)
    simp only [hD, circleSet, comp_apply, mem_inter_iff, mem_compl_iff, mem_union, mem_iUnion,
      not_or, not_exists] at hq ⊢
    exact ⟨hq.1, ⟨fun j => (hq.2 j).1.1, fun j => (hq.2 j).1.2⟩, fun j => (hq.2 j).2⟩
  have hthin := isThinTriangles_of_rotatedRegions hreg hdisj hother ha hb hc hsmooth hab hbc hac h3
    (U := univ) (P := (⋃ k, K k)ᶜ) (fun _ => subset_univ _)
    (fun k => disjoint_compl_right.mono_left (subset_iUnion K k)) hdense
    (fun p hp h => hp (Or.inr h))
    fun p hp => ⟨p, Or.inl fun h => hp (Or.inl h),
      mem_connectedComponentIn fun h => hp (Or.inr h)⟩
  obtain ⟨ψ, f, hμ, hf, -, hzero⟩ := hthin.exists_class
  have hW := hthin.triangle
  refine ⟨⟨?_, ?_, ?_⟩, ψ, f, hμ, hf, fun p h₁ h₂ h₃ => ?_⟩
  · have hk : ∀ k, Ψ k (-1) ∈ range (a k) ∩ range (b k) := fun k => by
      rw [← (hW k).1 ⟨-Complex.I, by simp⟩ rfl]
      exact ⟨(hW k).2.2.2.1 _ (by simp) (by simp),
        (hW k).2.2.2.2.1 _ (by simp) (by simp) (by simp)⟩
    exact ⟨⟨_, fun k => (hk k).1, rfl⟩, _, fun k => (hk k).2, rfl⟩
  · have hk : ∀ k, Ψ k Complex.I ∈ range (b k) ∩ range (c k) := fun k => by
      rw [← (hW k).2.1 ⟨-1, by simp⟩ rfl]
      exact ⟨(hW k).2.2.2.2.1 _ (by simp) (by simp) (by simp),
        (hW k).2.2.2.2.2 _ (by simp) (by simp) (by simp)⟩
    exact ⟨⟨_, fun k => (hk k).1, rfl⟩, _, fun k => (hk k).2, rfl⟩
  · have hk : ∀ k, Ψ k (-Complex.I) ∈ range (a k) ∩ range (c k) := fun k => by
      rw [← (hW k).2.2.1 ⟨Complex.I, by simp⟩ rfl]
      exact ⟨(hW k).2.2.2.1 _ (by simp) (by simp),
        (hW k).2.2.2.2.2 _ (by simp) (by simp) (by simp)⟩
    exact ⟨⟨_, fun k => (hk k).1, rfl⟩, _, fun k => (hk k).2, rfl⟩
  obtain ⟨h0, hiff⟩ := hzero p h₁ h₂ h₃
  refine ⟨h0, hiff.trans ⟨fun h k hk => ?_, fun h k ⟨z, hz⟩ => h k ?_⟩⟩
  · rw [← (hreg k).region.image_eq] at hk
    obtain ⟨w, hw, rfl⟩ := hk
    refine h k ⟨vertexShift ⟨w, hw⟩, ?_⟩
    rw [rotateTriangle_apply, rotateTriangle_apply, vertexShift_iterate_three]
    rfl
  · rw [← hz]
    exact (hreg k).region.inv_mapsTo (vertexShift (vertexShift z)).2

end Surface

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

/-- A point outside the interior of the right core is on the fixed side. -/
theorem mem_fixedSide_of_notMem_interior {p : GluedSurface L H}
    (hp : p ∉ interior (rightCore L H)) : p ∈ fixedSide L H := by
  rintro ⟨y, hy, rfl⟩
  refine hp (right_mem_interior_rightCore L H ?_)
  rintro ⟨z, hz, rfl⟩
  exact hy (subset_closure (H.endChart.map_target (mem_endChart_target H
    ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num)))))

variable {Q : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}
  {s j : Fin (L.genus + H.genus)} {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ : ℝ}

/-- **The band sum is the cores on the fixed side.** -/
theorem mem_range_slid_iff (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ) {ε η : ℝ} (hε : ε < δ)
    (hη : η < δ) {c : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
    (hc : IsBandSum G s j ψ u₀ w₀ ε η c) {q : GluedSurface L H} (hq : q ∈ fixedSide L H)
    (k : Fin (L.genus + H.genus)) : q ∈ range (c k) ↔ q ∈ range fun u => G k (u, 0) :=
  mem_range_bandSum_iff hS.bands.bands hS.path hc hε hη
    (fun h => disjoint_left.1 hS.path_off h (Or.inl hq))
    (fun x hx he => hS.window_off x hx (he ▸ hq))
    (fun p hp he => hS.band_off p (hp.trans_lt (by linarith [hS.path.lt])) (he ▸ hq)) k

/-- Every arc reaches the right core on its right half. -/
theorem exists_mem_rightCore (hG : IsNeckBands L H Q G) (l : Fin (2 * 1)) :
    ∃ θ ∈ Ioo π (2 * π), G (arcPlace L H l) (θ, 0) ∈ rightCore L H := by
  obtain ⟨q, hq, -, -⟩ := hG.crossing l
  have hmem : neckPoint L H q (1 / 8) ∈ range fun t => G (arcPlace L H l) (t, 0) := by
    rw [hG.core, show lowerIndex L H (arcPlace L H l) = Sum.inr l from
      (lowerIndex L H).apply_symm_apply _]
    show neckPoint L H q (1 / 8) ∈ range (gluedArcCircle L H l)
    rw [range_gluedArcCircle]
    exact Or.inr ⟨q, hq, 1 / 8, ⟨le_rfl, by norm_num⟩, rfl⟩
  obtain ⟨t, ht⟩ := hmem
  simp only at ht
  set θ := toIcoMod Real.two_pi_pos 0 t with hθdef
  have hθ := toIcoMod_mem_Ico Real.two_pi_pos 0 t
  have he : G (arcPlace L H l) (θ, 0) = neckPoint L H q (1 / 8) := by
    rw [← ht, hθdef, toIcoMod, zsmul_eq_mul]
    exact (show Periodic (fun x => G (arcPlace L H l) (x, (0 : ℝ))) (2 * π) from
      fun x => (hG.bands.isBand _).periodic x _).sub_int_mul_eq _
  have hR : G (arcPlace L H l) (θ, 0) ∈ rightCore L H := by
    rw [he, neckPoint_eq_right L H q ⟨by norm_num, by norm_num⟩]
    refine mem_image_of_mem _ fun h => ?_
    rw [show 1 / (16 * (1 / 8 : ℝ)) = 1 / 2 by norm_num] at h
    exact (rayPoint_half_mem H q.rev).2 (image_mono (ball_subset_ball (by norm_num)) h)
  refine ⟨θ, ⟨lt_of_not_ge fun h => hG.notMem_rightCore ⟨hθ.1, h⟩ l hR, ?_⟩, hR⟩
  linarith [hθ.2]

/-- **The segment on the right half of the other arc.** -/
theorem exists_arcSegment (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ) (i : Fin 2) {ρ κ : ℝ}
    (hρ : 0 < ρ) (hκ : 0 < κ) {U V : Set (GluedSurface L H)} (hV : IsOpen V) (hUV : Disjoint U V)
    (hLU : leftBandCore L H G i ρ κ ⊆ U) (hRV : rightBandCore L H G i ρ κ ⊆ V) :
    ∃ θa θb r : ℝ, π < θa ∧ θa ≤ θb ∧ θb < 2 * π ∧ r ∈ Ioc (0 : ℝ) 1 ∧
      (∀ t : ℝ, |t| < r → G (arcPlace L H (Fin.rev i)) (θa, t) ∈ U ∧
        G (arcPlace L H (Fin.rev i)) (θb, t) ∈ V) ∧
      ∀ θ ∈ Icc θa θb, ∀ t : ℝ, |t| < r →
        G (arcPlace L H (Fin.rev i)) (θ, t) ∉ circleSet (gluedBased L H).upper ∧
        G (arcPlace L H (Fin.rev i)) (θ, t) ∉ pathRect ψ δ 1 ∧
        (∀ x ∈ Icc (-δ) δ, G s (u₀ + x, 0) ≠ G (arcPlace L H (Fin.rev i)) (θ, t)) ∧
        ∀ p : ℝ × ℝ, |p.2| ≤ δ → G j p ≠ G (arcPlace L H (Fin.rev i)) (θ, t) := by
  classical
  set a := arcPlace L H (Fin.rev i) with hadef
  have hcont : Continuous (G a) := (hS.bands.bands.isBand a).contMDiff.continuous
  have hcl : IsClosed (rightCore L H) :=
    (isCompact_cores (L := L) (H := H)).2.isClosed
  set T := Icc π (2 * π) ∩ (fun θ => G a (θ, 0)) ⁻¹' rightCore L H with hT
  have hTc : IsClosed T :=
    isClosed_Icc.inter (hcl.preimage (hcont.comp (continuous_id.prodMk continuous_const)))
  obtain ⟨θ₁, hθ₁, hR₁⟩ := exists_mem_rightCore hS.bands (Fin.rev i)
  have hbdd : BddBelow T := ⟨π, fun θ h => h.1.1⟩
  have hmem : sInf T ∈ T := hTc.csInf_mem ⟨θ₁, Ioo_subset_Icc_self hθ₁, hR₁⟩ hbdd
  set θb := sInf T with hθb
  obtain ⟨hθbI, hθbR⟩ := hmem
  have hθbV : G a (θb, 0) ∈ V := hRV (Or.inl hθbR)
  have hθb2 : θb < 2 * π := (csInf_le hbdd ⟨Ioo_subset_Icc_self hθ₁, hR₁⟩).trans_lt hθ₁.2
  set θa := π + ρ / 2 with hθa
  have hU : ∀ θ ∈ Icc π (π + ρ), ∀ t : ℝ, |t| ≤ κ → G a (θ, t) ∈ U := fun θ hθ t ht =>
    hLU (Or.inr ⟨(θ, t), ⟨⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩, abs_le.1 ht⟩, rfl⟩)
  have hab : θa ≤ θb := le_of_lt <| lt_of_not_ge fun h =>
    disjoint_left.1 hUV (hU θb ⟨hθbI.1, by linarith⟩ 0 (by simp [hκ.le])) hθbV
  -- before the first hit the segment is off the interior of the right core
  have hint : ∀ θ ∈ Icc π θb, G a (θ, 0) ∉ interior (rightCore L H) := by
    intro θ hθ h
    have hlt : π < θ := lt_of_le_of_ne hθ.1 fun e =>
      hS.bands.notMem_rightCore ⟨Real.pi_pos.le, le_rfl⟩ (Fin.rev i) (interior_subset (e ▸ h))
    have hev : ∀ᶠ x in 𝓝 θ, G a (x, 0) ∈ interior (rightCore L H) ∧ x ∈ Ioi π :=
      ((hcont.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually_mem
        (isOpen_interior.mem_nhds h)).and (Ioi_mem_nhds hlt)
    obtain ⟨x, ⟨hx, hxπ⟩, hxθ⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Iio θ ∈ 𝓝[<] θ)).exists
    have hxθ' : x < θ := hxθ
    exact absurd (csInf_le hbdd
      (⟨⟨(mem_Ioi.1 hxπ).le, by linarith [hθ.2]⟩,
        show G a (x, 0) ∈ rightCore L H from interior_subset hx⟩ : x ∈ T))
      (not_le.2 (lt_of_lt_of_le hxθ' hθ.2))
  -- the closed set to avoid
  set X : Set (GluedSurface L H) := circleSet (gluedBased L H).upper ∪ pathRect ψ δ 1 ∪
    (fun x => G s (u₀ + x, 0)) '' Icc (-δ) δ ∪ G j '' (Icc 0 (2 * π) ×ˢ Icc (-δ) δ) with hX
  have hXc : IsClosed X := by
    obtain ⟨U₁, -, hbox, hψc, -⟩ := hS.path.chart
    refine ((IsClosed.union (isClosed_iUnion_of_finite
      (gluedBased L H).isCurveFamily_upper.isClosed_range) ?_).union ?_).union ?_
    · exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (hψc.continuousOn.mono hbox)).isClosed
    · exact (isCompact_Icc.image ((hS.bands.bands.isBand s).contMDiff.continuous.comp
        (by fun_prop))).isClosed
    · exact ((isCompact_Icc.prod isCompact_Icc).image
        (hS.bands.bands.isBand j).contMDiff.continuous).isClosed
  have hcoreX : ∀ θ ∈ Icc θa θb, G a (θ, 0) ∉ X := by
    intro θ hθ
    have hθI : θ ∈ Icc π θb := ⟨by linarith [hθ.1], hθ.2⟩
    have hfix := mem_fixedSide_of_notMem_interior (hint θ hθI)
    rintro (((h | h) | ⟨x, hx, he⟩) | ⟨p, ⟨-, hp⟩, he⟩)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      obtain ⟨k', rfl⟩ := (pieceUpper L H).surjective k
      rw [upper_pieceUpper] at hk
      rcases k' with m | m
      · exact hS.bands.notMem_leftCore ⟨hθI.1, by linarith [hθ.2]⟩ (Fin.rev i)
          ((upper_subset_cores L H i).2 m hk)
      · exact hint θ hθI ((isSplitPiece_cappedBased L H i).upper_subset m hk)
    · exact disjoint_left.1 hS.path_off h (Or.inl hfix)
    · exact hS.window_off x hx ((show G s (u₀ + x, 0) = _ from he) ▸ hfix)
    · exact hS.band_off p ((abs_le.2 hp).trans_lt (by linarith [hS.path.lt])) (he ▸ hfix)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ θ ∈ Icc θa θb, G a (θ, t) ∉ X :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ =>
      (hcont.comp continuous_swap).continuousAt.eventually_mem (x := ((0 : ℝ), θ))
        (hXc.isOpen_compl.mem_nhds (hcoreX θ hθ))
  have hev' : ∀ᶠ t in 𝓝 (0 : ℝ), G a (θa, t) ∈ U ∧ G a (θb, t) ∈ V := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hκ,
      (hcont.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually_mem
        (hV.mem_nhds hθbV)] with t ht htV
    exact ⟨hU θa ⟨by linarith, by linarith⟩ t (by simpa using ht), htV⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and hev')
  refine ⟨θa, θb, min r 1, by linarith, hab, hθb2, ⟨lt_min hr one_pos, min_le_right _ _⟩,
    fun t ht => (hball (y := t) (by simpa using ht.trans_le (min_le_left _ _))).2,
    fun θ hθ t ht => ?_⟩
  have h := (hball (y := t) (by simpa using ht.trans_le (min_le_left _ _))).1 θ hθ
  refine ⟨fun h' => h (Or.inl (Or.inl (Or.inl h'))), fun h' => h (Or.inl (Or.inl (Or.inr h'))),
    fun x hx he => h (Or.inl (Or.inr ⟨x, hx, he⟩)), fun p hp he => h (Or.inr ?_)⟩
  refine ⟨(toIcoMod Real.two_pi_pos 0 p.1, p.2), ⟨⟨(toIcoMod_mem_Ico Real.two_pi_pos 0 p.1).1,
    by linarith [(toIcoMod_mem_Ico Real.two_pi_pos 0 p.1).2]⟩, abs_le.1 hp⟩, ?_⟩
  rw [toIcoMod, zsmul_eq_mul, ← he]
  exact (show Periodic (fun x => G j (x, p.2)) (2 * π) from
    fun x => (hS.bands.bands.isBand j).periodic x _).sub_int_mul_eq _

/-- **The regions at the crossings** of the left circles with the left upper circles, in windows
away from the opposite zeros and, at crossings in the first half, near it. -/
theorem exists_leftRegions (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ) (i : Fin 2) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    ∃ (ν : ℝ) (N : Fin L.genus → Fin L.genus → ℝ → Set (GluedSurface L H)), 0 < ν ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, IsBandSum G s j ψ u₀ w₀ ε η c →
    ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      (∀ l m, ∀ q ∈ range (bandCurve G (τ, 0) (pieceLower L H i (.inl l))) ∩ range (leftUpper L H m),
        ∃ u ∈ Ioo 0 (2 * π), G (pieceLower L H i (.inl l)) (u, 0) ∈ range (leftUpper L H m) ∧
          q ∈ N l m u) ∧
      ∀ l m, ∀ u ∈ Ioo 0 (2 * π),
        G (pieceLower L H i (.inl l)) (u, 0) ∈ range (leftUpper L H m) →
      let k := pieceLower L H i (.inl l)
      ∃ y, range (bandCurve G (τ, 0) k) ∩ range (leftUpper L H m) ∩ N l m u = {y} ∧
        (∃ K E Φ Ψ φ, HS.IsTranslateRegion (circleSet (leftUpper L H)) (leftUpper L H m)
            (bandCurve G (τ, 0) k) (c k) K E Φ Ψ φ ∧
          K ⊆ G k '' ({t | ν - 1 < Real.cos (t - π) ∧ (u < π → t ∈ Icc (-r₀) (π + r₀))} ×ˢ
            Icc (-(3 * τ)) (3 * τ)) ∧
          (∀ k', (K ∩ range (c k')).Nonempty → k' = k) ∧
          Ψ (-Complex.I) = y ∧ Ψ Complex.I = G k (u, 0) ∧ Ψ (-1) = G k (π, 0)) ∧
        ∃ K E Φ Ψ φ, HS.IsTranslateRegion (circleSet (leftUpper L H)) (leftUpper L H m)
            ((gluedBased L H).lower k) (bandCurve G (τ, 0) k) K E Φ Ψ φ ∧
          K ⊆ G k '' ({t | ν - 1 < Real.cos t ∧ (u < π → t ∈ Icc (-r₀) (π + r₀))} ×ˢ
            Icc (-(3 * τ)) (3 * τ)) ∧
          Ψ (-Complex.I) = G k (u, 0) ∧ Ψ Complex.I = y ∧ Ψ (-1) = G k (0, 0) := by
  classical
  set k : Fin L.genus → Fin (L.genus + H.genus) := fun l => pieceLower L H i (.inl l) with hk
  have hG := hS.bands.bands
  have hup : ∀ m, (gluedBased L H).upper (pieceUpper L H (Sum.inl m)) = leftUpper L H m :=
    fun m => upper_pieceUpper L H _
  have hleft : circleSet (leftUpper L H) ⊆ circleSet (gluedBased L H).upper :=
    iUnion_subset fun a p hp =>
      mem_iUnion.2 ⟨_, (congrArg range (upper_pieceUpper L H (Sum.inl a)).symm).subset hp⟩
  have hcore : ∀ k, range ((gluedBased L H).lower k) = range fun t => G k (t, 0) :=
    fun k => (hS.bands.core k).symm
  set P : Set (Fin L.genus × Fin L.genus × ℝ) :=
    {p | p.2.2 ∈ Ioo 0 (2 * π) ∧ G (k p.1) (p.2.2, 0) ∈ range (leftUpper L H p.2.1)}
  have hPfin : P.Finite := by
    refine ((finite_univ.prod (finite_curves_inter (gluedBased L H).isCurveFamily_lower
      (gluedBased L H).isCurveFamily_upper (gluedBased L H).crosses)).of_injOn
      (f := fun p => ((p.1, p.2.1), G (k p.1) (p.2.2, 0))) ?_ ?_)
    · rintro ⟨l, m, u⟩ ⟨-, hu⟩
      exact ⟨mem_univ _, mem_iUnion.2 ⟨k l, (hcore (k l)).symm.subset ⟨u, rfl⟩⟩,
        hleft (mem_iUnion.2 ⟨m, hu⟩)⟩
    · rintro ⟨l, m, u⟩ ⟨hu, -⟩ ⟨l', m', u'⟩ ⟨hu', -⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨rfl, rfl⟩, he⟩ := he
      obtain ⟨-, z, hz⟩ := (hG.isBand (k l)).injective (u, 0) (u', 0) (by simp) (by simp) he
      have h1 : -(2 * π) < (z : ℝ) * (2 * π) ∧ (z : ℝ) * (2 * π) < 2 * π := by
        rw [← show u - u' = z * (2 * π) from hz]
        exact ⟨by linarith [hu.1, hu'.2], by linarith [hu.2, hu'.1]⟩
      have h2 : (-1 : ℝ) < z ∧ (z : ℝ) < 1 :=
        ⟨by nlinarith [h1.1, Real.pi_pos], by nlinarith [h1.2, Real.pi_pos]⟩
      norm_cast at h2
      obtain rfl : z = 0 := by omega
      simp only [Int.cast_zero, zero_mul, sub_eq_zero] at hz
      rw [show u = u' from hz]
  have : Finite P := hPfin.to_subtype
  have hne : ∀ p ∈ P, p.2.2 ≠ π := fun p hp he =>
    (hS.zeros (k p.1)).2 (hleft (mem_iUnion.2 ⟨p.2.1, he ▸ hp.2⟩))
  -- one margin at all crossings
  obtain ⟨r, hr, hrP, hr4, hrr⟩ : ∃ r : ℝ, 0 < r ∧
      (∀ p : P, 2 * r ≤ p.1.2.2 ∧ 2 * r ≤ 2 * π - p.1.2.2 ∧ 2 * r ≤ |p.1.2.2 - π|) ∧
      r ≤ 1 ∧ r ≤ r₀ := by
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ p : P,
        2 * r ≤ p.1.2.2 ∧ 2 * r ≤ 2 * π - p.1.2.2 ∧ 2 * r ≤ |p.1.2.2 - π|) ∧ r ≤ 1 ∧ r ≤ r₀ := by
      refine (eventually_all.2 fun p => ?_).and (((eventually_le_nhds one_pos).and
        (eventually_le_nhds hr₀)).filter_mono nhdsWithin_le_nhds)
      have h0 : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      exact (h0.eventually_le_const p.2.1.1).and ((h0.eventually_le_const
        (sub_pos.2 p.2.1.2)).and (h0.eventually_le_const (abs_pos.2 (sub_ne_zero.2 (hne _ p.2)))))
    obtain ⟨r, ⟨hrP, hr4, hrr⟩, hr⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨r, hr, hrP, hr4, hrr⟩
  set ν := (1 - Real.cos r) / 2 with hνdef
  have hν : 0 < ν := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl
      (by linarith [Real.pi_gt_three]) hr
    rw [Real.cos_zero] at this
    rw [hνdef]
    linarith
  have hcos : ∀ x : ℝ, |x| ≤ π - r → ν - 1 < Real.cos x := fun x hx => by
    have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith) hx
    rw [Real.cos_abs, Real.cos_pi_sub] at this
    rw [hνdef] at *
    linarith
  choose N₁ hN₁ _ hev using fun p : P => exists_slideRegions (D := gluedBased L H) hG hcore hS.path
    (k p.1.1) (pieceUpper L H (Sum.inl p.1.2.1)) p.2.1 (hne _ p.2)
    (by rw [hup]; exact p.2.2) (W := univ) univ_mem hr
  set N : Fin L.genus → Fin L.genus → ℝ → Set (GluedSurface L H) :=
    fun l m u => if h : (l, m, u) ∈ P then N₁ ⟨_, h⟩ else ∅ with hNdef
  have hNeq : ∀ p : P, N p.1.1 p.1.2.1 p.1.2.2 = N₁ p := fun p => dif_pos p.2
  refine ⟨ν, N, hν, ?_⟩
  filter_upwards [eventually_all.2 hev] with ε hε
  filter_upwards [eventually_all.2 hε] with η hη c hc
  -- the wave meets the upper circles in the neighbourhoods only
  have hwave : ∀ l m, ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 (2 * π),
      G (k l) (t, τ * Real.sin t) ∈ range (leftUpper L H m) →
      ∃ u, (l, m, u) ∈ P ∧ G (k l) (t, τ * Real.sin t) ∈ N l m u := fun l m => by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hc' : Continuous fun z : ℝ × ℝ => G (k l) (z.2, z.1 * Real.sin z.2) :=
      (hG.isBand (k l)).contMDiff.continuous.comp (by fun_prop)
    by_cases hup' : G (k l) (t, 0) ∈ range (leftUpper L H m)
    · set u := toIcoMod Real.two_pi_pos 0 t with hu
      have he : G (k l) (u, 0) = G (k l) (t, 0) := by
        rw [hu, toIcoMod, zsmul_eq_mul]
        exact (show Periodic (fun x => G (k l) (x, (0 : ℝ))) (2 * π) from
          fun x => (hG.isBand (k l)).periodic x _).sub_int_mul_eq _
      have hu0 : u ≠ 0 := fun h0 => by
        rw [← he, h0] at hup'
        exact (hS.zeros (k l)).1 (hleft (mem_iUnion.2 ⟨m, hup'⟩))
      have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 t
      have hp : (l, m, u) ∈ P :=
        ⟨⟨lt_of_le_of_ne hmem.1 (Ne.symm hu0), by linarith [hmem.2]⟩, he.symm ▸ hup'⟩
      have hN : N l m u ∈ 𝓝 (G (k l) (t, (0 : ℝ) * Real.sin t)) := by
        rw [zero_mul, ← he, hNeq ⟨_, hp⟩]
        exact hN₁ ⟨_, hp⟩
      exact (hc'.continuousAt.preimage_mem_nhds (x := ((0 : ℝ), t)) hN : _ ∈ 𝓝 ((0 : ℝ), t))
        |> Filter.Eventually.mono <| fun z hz _ => ⟨u, hp, hz⟩
    · have hop := ((gluedBased L H).isCurveFamily_upper.isClosed_range
        (pieceUpper L H (Sum.inl m))).isOpen_compl
      rw [hup] at hop
      filter_upwards [hc'.continuousAt.preimage_mem_nhds (x := ((0 : ℝ), t))
        (hop.mem_nhds (show G (k l) (t, (0 : ℝ) * Real.sin t) ∈ _ by
          rwa [zero_mul]))] with z hz h
      exact absurd h hz
  filter_upwards [eventually_all.2 fun p => hη p c hc,
    (eventually_all.2 fun l => eventually_all.2 fun m => hwave l m).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with τ hτ hτw hτ0
  refine ⟨fun l m q ⟨hq, hqm⟩ => ?_, fun l m u hu hum => ?_⟩
  · rw [hG.range_bandCurve] at hq
    obtain ⟨t, rfl⟩ := hq
    set t' := toIcoMod Real.two_pi_pos 0 t with ht'
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 t
    have he : G (k l) (t', τ * Real.sin t') = G (k l) (t, wave (τ, 0) t) := by
      rw [show wave (τ, 0) t = τ * Real.sin t by simp [wave], ht', toIcoMod, zsmul_eq_mul]
      exact (show Periodic (fun x => G (k l) (x, τ * Real.sin x)) (2 * π) from fun x => by
        simp only [Real.sin_add_two_pi]
        exact (hG.isBand (k l)).periodic x _).sub_int_mul_eq _
    obtain ⟨u, hp, hN⟩ := hτw l m t' ⟨hmem.1, by linarith [hmem.2]⟩ (he ▸ hqm)
    refine ⟨u, hp.1, hp.2, ?_⟩
    show G (k l) (t, wave (τ, 0) t) ∈ _
    rwa [← he]
  intro k'
  have hp : (l, m, u) ∈ P := ⟨hu, hum⟩
  obtain ⟨y, -, hy, ⟨K₁, E₁, Φ₁, Ψ₁, φ₁, hR₁, hK₁, hc₁, hx₁, hv₁, hz₁⟩,
    K₂, E₂, Φ₂, Ψ₂, φ₂, hR₂, hK₂, hx₂, hv₂, hz₂⟩ := hτ ⟨_, hp⟩
  have hupc : IsClosed (circleSet (leftUpper L H)) := isClosed_iUnion_of_finite fun a => by
    rw [← hup a]
    exact (gluedBased L H).isCurveFamily_upper.isClosed_range _
  rw [hup] at hy hR₁ hR₂
  refine ⟨y, by rw [hNeq ⟨_, hp⟩]; exact hy,
    ⟨K₁, E₁, Φ₁, Ψ₁, φ₁, isTranslateRegion_subset hR₁ hleft hupc,
      hK₁.trans (image_mono (prod_mono (fun t ht => ⟨hcos _ ?_, fun hlt => ?_⟩) subset_rfl)),
      hc₁, hx₁, hv₁, hz₁⟩,
    K₂, E₂, Φ₂, Ψ₂, φ₂, isTranslateRegion_subset hR₂ hleft hupc,
      hK₂.trans (image_mono (prod_mono (fun t ht => ?_) subset_rfl)), hx₂, hv₂, hz₂⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hrP ⟨_, hp⟩
    simp only at h₁ h₂
    obtain ⟨hlo, hhi⟩ := ht
    rw [abs_le]
    constructor
    · rcases min_choice u π with h | h <;> simp only [h] at hlo <;> linarith
    · rcases max_choice u π with h | h <;> simp only [h] at hhi <;> linarith
  · obtain ⟨h₁, -, -⟩ := hrP ⟨_, hp⟩
    simp only at h₁
    rw [min_eq_left hlt.le, max_eq_right hlt.le] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hrP ⟨_, hp⟩
    simp only at h₁ h₂ h₃
    simp only [mem_ofPred_eq]
    split_ifs at ht with hlt
    · rw [abs_of_neg (sub_neg.2 hlt)] at h₃
      exact ⟨hcos t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩),
        fun _ => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    · rw [abs_of_nonneg (by linarith [not_lt.1 hlt])] at h₃
      refine ⟨?_, fun h => absurd h hlt⟩
      rw [← Real.cos_sub_two_pi]
      exact hcos _ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)

end FloerTheory.BorderedUniqueness.Lower

end
