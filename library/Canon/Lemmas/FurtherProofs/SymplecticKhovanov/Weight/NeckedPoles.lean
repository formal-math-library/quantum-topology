/-
Structures with necks near the middle line of the bigon.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckedStructure
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleDiscs

/-!
# Structures with necks near the middle line

The structures with necks are multiplication by `i` over the points of the bigon that are near the
middle line, compared with their distance from the two points with the necks.

## Main definitions

* `SeidelSmith.middleStrip`: these points of the strip.
* `SeidelSmith.middleRegion`: the pairs of a place in the strip and a point of the planes.

## Main results

* `SeidelSmith.isOpen_middleRegion`, `SeidelSmith.planeBigon_mem_middleRegion`: the region is a
  neighbourhood of these points of the bigon.
* `SeidelSmith.neckedStructure_of_mem`: the structures are multiplication by `i` there.
* `SeidelSmith.exists_isComplexAt`: and so the discs over the bigon are holomorphic for it near a
  segment of poles.
-/

open Set EmbeddedKahler HeegaardFloer Function FloerAnalysis SymplecticKhovanov
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- The points near the middle line of the strip, compared with their distance from the points `0`
and `1` of the edges. -/
def middleStrip : Set ℂ := {β | |β.im| < 1 / 16 ∧ ∀ b, 5 * |β.im| < ‖edgeCoordinate b β‖}

/-- The pairs of a place in the strip and a point of the planes, near these points of the bigon. -/
def middleRegion : Set (ℝ × PlanePair) :=
  {q | (bend q.2 ∈ Ioo (0 : ℝ) 1 ∧ q.2.2 ∈ bigonDomain) ∧
    q.1 + stripTime (bend q.2) * Complex.I ∈ middleStrip ∧ bigonCoordinate q.2.2 ∈ middleStrip}

theorem isOpen_middleStrip : IsOpen middleStrip := by
  have h := Complex.continuous_im.abs
  refine (isOpen_lt h continuous_const).inter ?_
  change IsOpen {β : ℂ | ∀ b, 5 * |β.im| < ‖edgeCoordinate b β‖}
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun b => isOpen_lt (continuous_const.mul h)
    (contDiff_edgeCoordinate b).continuous.norm

theorem isOpen_middleRegion : IsOpen middleRegion := by
  have h1 : IsOpen {q : ℝ × PlanePair | bend q.2 ∈ Ioo (0 : ℝ) 1 ∧ q.2.2 ∈ bigonDomain} :=
    (isOpen_Ioo.preimage (contMDiff_bend.continuous.comp continuous_snd)).inter
      (isOpen_bigonDomain.preimage (continuous_snd.comp continuous_snd))
  have h2 : ContinuousOn (fun q : ℝ × PlanePair =>
      ((q.1 + stripTime (bend q.2) * Complex.I : ℂ), bigonCoordinate q.2.2))
      {q | bend q.2 ∈ Ioo (0 : ℝ) 1 ∧ q.2.2 ∈ bigonDomain} := by
    refine ContinuousOn.prodMk ?_ (contMDiffOn_bigonCoordinate.continuousOn.comp
      (continuous_snd.comp continuous_snd).continuousOn fun q hq => hq.2)
    exact (Complex.continuous_ofReal.comp continuous_fst).continuousOn.add
      ((Complex.continuous_ofReal.comp_continuousOn (contDiffOn_stripTime.continuousOn.comp
        (contMDiff_bend.continuous.comp continuous_snd).continuousOn fun q hq => hq.1)).mul
          continuousOn_const)
  exact h2.isOpen_inter_preimage h1 (isOpen_middleStrip.prod isOpen_middleStrip)

/-- The region is a neighbourhood of these points of the bigon. -/
theorem planeBigon_mem_middleRegion {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip)
    (h : q.1 + q.2 * Complex.I ∈ middleStrip) :
    (q.1, rightCorner, stripForm planeBigon q) ∈ middleRegion := by
  have h1 : |q.2| ≤ 1 / 3 := by simpa using h.1.le.trans (by norm_num : (1 / 16 : ℝ) ≤ 1 / 3)
  have h2 := bend_planeBigon_mem hq h1
  have h3 := bigonCoordinate_planeBigon hq
  exact ⟨⟨h2, h3.1⟩, by rwa [stripTime_bend hq h2], by rwa [h3.2]⟩

theorem abs_im_edgeCoordinate (b : Bool) (β : ℂ) : |(edgeCoordinate b β).im| = |β.im| := by
  cases b <;> simp [edgeCoordinate]

variable {β : ℂ} {a r s : ℝ} {b : Bool}

/-- Near the middle line nothing is pushed. -/
theorem neckPush_of_mem_middleStrip (hβ : β ∈ middleStrip) :
    neckPush a r (edgeCoordinate b β) = 0 := by
  have h1 := hβ.2 b
  have h2 : 0 < ‖edgeCoordinate b β‖ := (by positivity : 0 ≤ 5 * |β.im|).trans_lt h1
  have h3 := (le_abs_self _).trans_eq (abs_im_edgeCoordinate b β)
  rw [neckPush, Real.smoothTransition.zero_of_nonpos, mul_zero]
  have h4 : (edgeCoordinate b β).im / ‖edgeCoordinate b β‖ ≤ 1 / 2 := by
    rw [div_le_iff₀ h2]
    linarith [abs_nonneg β.im]
  linarith

/-- Near the middle line the angle is small. -/
theorem abs_neckAngle_le_of_mem_middleStrip (hβ : β ∈ middleStrip) (hre : β.re ∈ Icc (0 : ℝ) 1) :
    |neckAngle a r (edgeCoordinate b β)| ≤ 1 / 10 := by
  have h1 := hβ.2 b
  have h2 : 0 < ‖edgeCoordinate b β‖ := (by positivity : 0 ≤ 5 * |β.im|).trans_lt h1
  rw [neckAngle, abs_mul, abs_of_nonneg neckCutoff_mem.1, abs_div, abs_of_pos Real.pi_pos]
  refine (mul_le_of_le_one_left (by positivity) neckCutoff_mem.2).trans ?_
  have h3 := Complex.abs_arg_le_pi_div_two_iff.2 (re_edgeCoordinate_nonneg (b := b) hre)
  have h4 := Real.mul_le_sin (abs_nonneg (edgeCoordinate b β).arg) h3
  rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (h3.trans (by linarith [Real.pi_pos])),
    Complex.sin_arg, abs_div, abs_norm, abs_im_edgeCoordinate, le_div_iff₀ h2] at h4
  rw [div_le_iff₀ Real.pi_pos]
  have h5 : 2 / Real.pi * |(edgeCoordinate b β).arg| ≤ 1 / 5 := by nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at h5
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {P Z : Type*} [TopologicalSpace P] [ChartedSpace (Fin d → ℂ) P] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ P]
  [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [Nonempty Z]
  {ι : Z → E} {C : Set Z} {j : Z → P} (hj : Manifold.IsChartExtension (Fin d → ℂ) j)
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z} {O : Set (P × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (P × PlanePair)} {N : Bool → NeckData d Z}

/-- Where a suspension is not sheared and the structures on the fibres are multiplication by `i`, so
is it. -/
theorem IsSuspension.eq_complexStructurePath
    (hA : IsSuspension (fun t => hj.extendPath (J t)) O A) (hs : s ∈ Icc (0 : ℝ) 1)
    {p : P × PlanePair} (hp : p ∉ O) (hJ : J (bend p.2) = complexStructurePath (d := d) Z) :
    A s p = complexStructurePath (d := d + (1 + 1)) _ s p :=
  (hA.eq_product s hs p hp).trans ((congrArg
    (fun T : (Fin d → ℂ) →L[ℝ] Fin d → ℂ => shearedMap T 0) (hj.extendPath_eq (K := ∅)
      (fun s _ x _ => by rw [hJ]) hs (by simp))).trans (shearedMap_complexStructurePath s p))

/-- **The structure with necks is multiplication by `i`** near the middle line, if the structures of
the necks are so at the angles near it. -/
theorem neckedStructure_of_mem (hA : IsSuspension (fun t => hj.extendPath (J t)) O A)
    (hO : ∀ p ∈ O, bend p.2 ∉ Icc (1 / 4 : ℝ) (3 / 4))
    (hJ : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), J t = complexStructurePath (d := d) Z)
    (hN : ∀ b, (N b).IsTamed ι C) (hNi : ∀ b c, ∀ s ∈ Icc (2 / 5 : ℝ) (3 / 5),
      (N b).family c s = complexStructurePath (d := d) Z s)
    (ha : 0 < a) (hr : 0 < r) (hr' : r ≤ 1 / 16) (hs : s ∈ Icc (0 : ℝ) 1) {p : P × PlanePair}
    (hp : (s, p.2) ∈ middleRegion) :
    neckedStructure hj J N a r A s p = complexStructurePath (d := d + (1 + 1)) _ s p := by
  obtain ⟨⟨ht, -⟩, hβ, hβ'⟩ := hp
  have ht' := mem_Icc_of_abs_stripTime_le ht (by simpa using hβ.1.le)
  refine (neckedStructure_eq hj ha (fun b =>
    bigonFunction_eq_zero (.inr (.inr (neckPush_of_mem_middleStrip hβ')))) fun x => ?_).trans ?_
  · rw [hJ _ ht']
    by_cases h : ∃ b, ‖edgeCoordinate b (s + stripTime (bend p.2) * Complex.I)‖ ≤ 1 / 16
    · obtain ⟨b, hb⟩ := h
      have h1 {W : Type} [Zero W] (k : ℂ → W) : bendFunction k (bend p.2, s) =
          k (s + stripTime (bend p.2) * Complex.I) := if_pos ht
      have h2 := abs_le.1 (abs_neckAngle_le_of_mem_middleStrip (a := a) (r := r) (b := b) hβ
        (by simpa using hs))
      refine (neckedFamily_of_mem hN hr hr' hJ ht hb x).trans
        (((hN b).isSymplecticFlow.bigonFamily_of_eq_zero ?_ x).trans ?_)
      · rw [h1, NeckData.time, neckPush_of_mem_middleStrip hβ]
        simp
      · rw [h1 fun β => neckAngle a r (edgeCoordinate b β),
          hNi b _ _ ⟨by linarith [h2.1], by linarith [h2.2]⟩]
        rfl
    · push Not at h
      rw [neckedFamily_of_le hN hr (fun b _ => hr'.trans (h b).le), hJ _ ht']
  · exact hA.eq_complexStructurePath hj hs (fun h => hO p h ht') (hJ _ ht')

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ P] in
/-- If the structures are multiplication by `i` near the middle line, then the discs over the bigon
are holomorphic for it near a segment there. -/
theorem exists_isComplexAt (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, (s, p.2) ∈ middleRegion →
      A s p = complexStructurePath (d := d + (1 + 1)) _ s p)
    (hA' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p v, A s p (A s p v) = -v) {Q : Set ℝ} (hQ : IsCompact Q)
    {τ : ℝ} (hτ : ∀ s ∈ Q, s + τ * Complex.I ∈ middleStrip) {Tα Tβ : Set (P × PlanePair)} :
    ∃ ε > 0, ∀ s ∈ Q, ∀ x y u, IsDiscBetween Tα Tβ A x y u → IsOverBigon 0 u →
      ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → dist z (s + τ * Complex.I) < ε →
        IsComplexAt (d := d + (1 + 1)) (stripForm u) (Complex.equivRealProdCLM z) := by
  obtain ⟨ε, hε, h1⟩ := (hQ.image (f := fun s : ℝ => (s + τ * Complex.I : ℂ))
    (by fun_prop)).exists_thickening_subset_open isOpen_middleStrip (image_subset_iff.2 hτ)
  refine ⟨ε, hε, fun s hs x y u hu hub z hz hza => ?_⟩
  have h2 := planeBigon_mem_middleRegion (q := (z.re, z.im)) ⟨Ioo_subset_Icc_self hz, mem_univ _⟩
    (by simpa using h1 (Metric.mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hs, hza⟩))
  have h3 := hub (z.re, z.im) ⟨Ioo_subset_Icc_self hz, mem_univ _⟩
  rw [add_zero] at h3
  exact isComplexAt_stripForm hA' hu.isHolomorphicDisk hz
    (hA _ (Ioo_subset_Icc_self hz) _ (h3 ▸ h2))

end SeidelSmith
