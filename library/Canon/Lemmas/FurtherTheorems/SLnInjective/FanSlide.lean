/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.GermMove

/-!
# Parts of a web that move along a braid

In coordinates, parts of a web are at every distance `z` from the bottom at the places that moving
discs in a plane have at the time `u z`.  The web is isotopic to the one for another function `u`.
So a web whose bottom is a braid of such parts is isotopic to one in which they stand at the upper
places of the braid.

## Main definitions

* `FurtherTheorems.SLnInjective.levelShift`: the space moved, at every distance from the bottom by a
  vector.

## Main statement

* `FurtherTheorems.SLnInjective.exists_isotopic_unbraid`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Skein FramedWeb Metric

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The map that moves the points at the distance `z` from the bottom by the vector `g z`. -/
def levelShift (g : ℝ → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  p + g (p 0)

theorem levelShift_apply (g : ℝ → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : levelShift g p i = p i + g (p 0) i :=
  rfl

/-- The space is moved smoothly. -/
theorem contDiff_levelShift {g : ℝ → EuclideanSpace ℝ (Fin 3)} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (levelShift g) :=
  contDiff_id.add (hg.comp
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff)

/-- The differential of the map that moves the points at every distance from the bottom. -/
theorem fderiv_levelShift {g : ℝ → EuclideanSpace ℝ (Fin 3)} (hg : Differentiable ℝ g)
    (p v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (levelShift g) p v = v + v 0 • deriv g (p 0) := by
  have h : HasFDerivAt (levelShift g) _ p := (hasFDerivAt_id p).add
    ((hg (p 0)).hasDerivAt.hasFDerivAt.comp p
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt)
  rw [h.fderiv]
  simp

/-- If the points keep their distance from the bottom, the differentials are bijective. -/
theorem bijective_fderiv_levelShift {g : ℝ → EuclideanSpace ℝ (Fin 3)} (hg : Differentiable ℝ g)
    (h0 : ∀ z, g z 0 = 0) (p : EuclideanSpace ℝ (Fin 3)) :
    Bijective (fderiv ℝ (levelShift g) p) := by
  have hd0 : deriv g (p 0) 0 = 0 := by
    have h1 := (EuclideanSpace.proj 0 :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (p 0) (hg (p 0)).hasDerivAt
    have h2 : ⇑(EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∘ g = fun _ => 0 :=
      funext h0
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const _ _)
  refine ⟨fun v w hvw => ?_, fun v => ⟨v - v 0 • deriv g (p 0), ?_⟩⟩
  · rw [fderiv_levelShift hg, fderiv_levelShift hg] at hvw
    have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hvw
    simp only [PiLp.add_apply, PiLp.smul_apply, hd0, smul_zero, add_zero] at h1
    rw [h1] at hvw
    exact add_right_cancel hvw
  · rw [fderiv_levelShift hg]
    simp [hd0]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ}

/-- A picture depends only on the part over the region. -/
theorem hasPicture_congr {W : FramedWeb (𝓡∂ 2) S n} {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    {B V V' : Set (EuclideanSpace ℝ (Fin 3))} {T : Fin n → Set (EuclideanSpace ℝ (Fin 3))}
    {A A' : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))} (h : W.HasPicture φ B A V T)
    (hA : A ∩ pairsOver B = A' ∩ pairsOver B) (hV : V ∩ B = V' ∩ B) :
    W.HasPicture φ B A' V' T :=
  ⟨h.1.trans (by rw [hA]), h.2.1.trans (by rw [hV]), h.2.2⟩

variable {ι : Type*} [Finite ι]

/-- **Parts of a web shifted at every level.**  The parts of the web `W` in the disjoint open sets
`N i` are shifted, at the distance `z` from the bottom, by the vectors `d i s z`, without meeting
each other or the rest.  The motion takes place between the levels `z₁` and `z₂`. -/
theorem exists_isotopic_shift [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S}
    {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hφ : IsOrientedChart o φ Q) {z₀ z₁ z₂ z₃ : ℝ} (h01 : z₀ < z₁) (h23 : z₂ < z₃)
    (hQ : {p | p 0 ∈ Ioo z₀ z₃} ⊆ Q) (W : FramedWeb (𝓡∂ 2) S n)
    {N C : ι → Set (EuclideanSpace ℝ (Fin 3))} (hN : ∀ i, IsOpen (N i))
    (hC : ∀ i, _root_.IsClosed (C i)) (hNC : ∀ i, N i ⊆ C i)
    (hCC : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hC1 : ∀ i, ∀ p ∈ C i, z₁ ≤ p 0) {M : ℝ} (hC2 : ∀ i, ∀ p ∈ C i, |p 1| < M ∧ |p 2| < M)
    (hWC : ∀ i, ∀ p ∈ C i, p 0 ∈ Ioo z₀ z₃ → φ p ∈ W.carrier → p ∈ N i)
    {d : ι → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (hd : ∀ i, ContDiff ℝ ∞ (uncurry (d i)))
    (hd0 : ∀ i z, d i 0 z = 0) (hd1 : ∀ i s z, d i s z 0 = 0) (hd2 : ∀ i s z, z₂ ≤ z → d i s z = 0)
    (hmeet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ∀ p ∈ N i, ∀ q ∈ N j, φ p ∈ W.carrier →
      φ q ∈ W.carrier → p 0 ∈ Ioo z₀ z₃ → p + d i s (p 0) ≠ q + d j s (q 0))
    (havoid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ p ∈ N i, ∀ q, (∀ j, q ∉ N j) → φ p ∈ W.carrier →
      φ q ∈ W.carrier → p 0 ∈ Ioo z₀ z₃ → p + d i s (p 0) ≠ q)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ p ∈ N i, φ p ∈ W.carrier → p 0 ∈ Ioo z₀ z₃ →
      |(p + d i s (p 0)) 1| < M ∧ |(p + d i s (p 0)) 2| < M) :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (W' : FramedWeb (𝓡∂ 2) S n),
      (∀ i, ∀ p ∈ N i, f p = p + d i 1 (p 0)) ∧ (∀ p, (∀ i, p ∉ N i) → f p = p) ∧ W.Isotopic W' ∧
      (∀ k, W'.states k = W.states k) ∧ AgreeOutside (φ '' {p | p 0 ∈ Ioo z₀ z₃}) W W' ∧
      ∀ (A : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))))
        (V : Set (EuclideanSpace ℝ (Fin 3))),
        W.HasPicture φ {p | p 0 ∈ Ioo z₀ z₃} A V (fun _ => ∅) →
        W'.HasPicture φ {p | p 0 ∈ Ioo z₀ z₃}
          (tangentPairMap (J' := 𝓡 3) f '' (A ∩ pairsOver {p | p 0 ∈ Ioo z₀ z₃}))
          (f '' (V ∩ {p | p 0 ∈ Ioo z₀ z₃})) fun _ => ∅ := by
  classical
  have hc : ∀ i : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  let f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s p =>
    if h : ∃ i, p ∈ N i then p + d h.choose s (p 0) else p
  have hfN : ∀ s i, ∀ p ∈ N i, f s p = p + d i s (p 0) := fun s i p hp => by
    have h : ∃ i, p ∈ N i := ⟨i, hp⟩
    have hi : h.choose = i := by_contra fun hne =>
      disjoint_left.1 (hCC _ _ hne) (hNC _ h.choose_spec) (hNC i hp)
    show (if h : ∃ i, p ∈ N i then p + d h.choose s (p 0) else p) = _
    rw [dif_pos h, hi]
  have hfN' : ∀ s p, (∀ i, p ∉ N i) → f s p = p := fun s p hp => dif_neg fun ⟨i, hi⟩ => hp i hi
  let O : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 0 ∈ Ioo ((z₀ + z₁) / 2) ((z₂ + z₃) / 2) ∧
    |p 1| < M ∧ |p 2| < M}
  have hO : IsOpen O := (isOpen_Ioo.preimage (hc 0)).inter
    ((isOpen_lt (hc 1).abs continuous_const).inter (isOpen_lt (hc 2).abs continuous_const))
  have hOB : closure O ⊆ {p | p 0 ∈ Ioo z₀ z₃} := by
    have h1 : _root_.IsClosed {p : EuclideanSpace ℝ (Fin 3) |
        p 0 ∈ Icc ((z₀ + z₁) / 2) ((z₂ + z₃) / 2)} := isClosed_Icc.preimage (hc 0)
    have h2 : O ⊆ {p | p 0 ∈ Icc ((z₀ + z₁) / 2) ((z₂ + z₃) / 2)} := fun p hp =>
      Ioo_subset_Icc_self hp.1
    intro p hp
    have h3 := closure_minimal h2 h1 hp
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hOb : Bornology.IsBounded O := by
    have h1 : Bornology.IsBounded (Set.pi univ fun i : Fin 3 =>
        Icc (![z₀, -M, -M] i) (![z₃, M, M] i)) := Bornology.IsBounded.pi fun i => isBounded_Icc _ _
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).antilipschitz.isBounded_preimage h1).subset ?_
    rintro p hp i -
    have hp0 := hOB (subset_closure hp)
    have hp1 := abs_lt.1 hp.2.1
    have hp2 := abs_lt.1 hp.2.2
    have h2 : p i ∈ Icc (![z₀, -M, -M] i) (![z₃, M, M] i) := by
      fin_cases i
      exacts [⟨hp0.1.le, hp0.2.le⟩, ⟨hp1.1.le, hp1.2.le⟩, ⟨hp2.1.le, hp2.2.le⟩]
    exact h2
  have hCO : ∀ i, C i ∩ {p | p 0 ≤ z₂} ⊆ O := fun i p hp => by
    have h1 := hC1 i p hp.1
    have h2 : p 0 ≤ z₂ := hp.2
    exact ⟨⟨by linarith, by linarith⟩, hC2 i p hp.1⟩
  have hU : IsOpen ((⋃ i, N i) ∪ (⋃ i, C i)ᶜ) :=
    (isOpen_iUnion hN).union (isClosed_iUnion_of_finite hC).isOpen_compl
  have hWU : ∀ p ∈ closure O, φ p ∈ W.carrier → p ∈ (⋃ i, N i) ∪ (⋃ i, C i)ᶜ := fun p hp hpW => by
    by_cases hpC : p ∈ ⋃ i, C i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hpC
      exact Or.inl (mem_iUnion.2 ⟨i, hWC i p hi (hOB hp) hpW⟩)
    · exact Or.inr hpC
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ ((⋃ i, N i) ∪ (⋃ i, C i)ᶜ)) := by
    rintro ⟨s, p⟩ ⟨-, hp | hp⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      have h1 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
          q.2 + uncurry (d i) (q.1, q.2 0) :=
        contDiff_snd.add ((hd i).comp (contDiff_fst.prodMk
          ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp contDiff_snd)))
      refine (h1.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [((hN i).preimage continuous_snd).mem_nhds hi] with q hq using hfN q.1 i q.2 hq
    · refine (contDiff_snd.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [((isClosed_iUnion_of_finite hC).isOpen_compl.preimage continuous_snd).mem_nhds
        hp] with q hq using hfN' q.1 q.2 fun i h => hq (mem_iUnion.2 ⟨i, hNC i h⟩)
  have h0 : ∀ p, f 0 p = p := fun p => by
    by_cases hpN : ∃ i, p ∈ N i
    · obtain ⟨i, hi⟩ := hpN
      rw [hfN 0 i p hi, hd0, add_zero]
    · exact hfN' 0 p fun i hi => hpN ⟨i, hi⟩
  have hfix : ∀ s, ∀ p ∉ ⋃ i, C i ∩ {p | p 0 ≤ z₂}, f s p = p := fun s p hp => by
    by_cases hpN : ∃ i, p ∈ N i
    · obtain ⟨i, hi⟩ := hpN
      have hpz : z₂ < p 0 := not_le.1 fun h => hp (mem_iUnion.2 ⟨i, hNC i hi, h⟩)
      rw [hfN s i p hi, hd2 i s _ hpz.le, add_zero]
    · exact hfN' s p fun i hi => hpN ⟨i, hi⟩
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) {p ∈ closure O | φ p ∈ W.carrier} := by
    rintro s hs p ⟨hp, hpW⟩ q ⟨hq, hqW⟩ hpq
    by_cases hpN : ∃ i, p ∈ N i <;> by_cases hqN : ∃ j, q ∈ N j
    · obtain ⟨i, hi⟩ := hpN
      obtain ⟨j, hj⟩ := hqN
      rw [hfN s i p hi, hfN s j q hj] at hpq
      by_cases hij : i = j
      · subst hij
        have h1 := congrArg (fun r : EuclideanSpace ℝ (Fin 3) => r 0) hpq
        simp only [PiLp.add_apply, hd1, add_zero] at h1
        rw [h1] at hpq
        exact add_right_cancel hpq
      · exact absurd hpq (hmeet s hs i j hij p hi q hj hpW hqW (hOB hp))
    · obtain ⟨i, hi⟩ := hpN
      have hqN' : ∀ j, q ∉ N j := fun j hj => hqN ⟨j, hj⟩
      rw [hfN s i p hi, hfN' s q hqN'] at hpq
      exact absurd hpq (havoid s hs i p hi q hqN' hpW hqW (hOB hp))
    · obtain ⟨j, hj⟩ := hqN
      have hpN' : ∀ i, p ∉ N i := fun i hi => hpN ⟨i, hi⟩
      rw [hfN' s p hpN', hfN s j q hj] at hpq
      exact absurd hpq.symm (havoid s hs j q hj p hpN' hqW hpW (hOB hq))
    · rwa [hfN' s p fun i hi => hpN ⟨i, hi⟩, hfN' s q fun j hj => hqN ⟨j, hj⟩] at hpq
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ ⋃ i, C i ∩ {p | p 0 ≤ z₂}, φ p ∈ W.carrier →
      Bijective (fderiv ℝ (f s) p) := by
    rintro s - p hp hpW
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    have hpN : p ∈ N i := hWC i p hi.1 (hOB (subset_closure (hCO i hi))) hpW
    have h1 : f s =ᶠ[𝓝 p] levelShift fun z => uncurry (d i) (s, z) := by
      filter_upwards [(hN i).mem_nhds hpN] with q hq using hfN s i q hq
    rw [h1.fderiv_eq]
    exact bijective_fderiv_levelShift (((hd i).comp (contDiff_const.prodMk
      contDiff_id)).differentiable (by simp)) (hd1 i s) p
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ ⋃ i, C i ∩ {p | p 0 ≤ z₂}, φ p ∈ W.carrier →
      f s p ∈ O := by
    rintro s hs p hp hpW
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    have hp0 := hOB (subset_closure (hCO i hi))
    have hpN : p ∈ N i := hWC i p hi.1 hp0 hpW
    rw [hfN s i p hpN]
    refine ⟨?_, hbd s hs i p hpN hpW hp0⟩
    rw [PiLp.add_apply, hd1, add_zero]
    exact (hCO i hi).1
  obtain ⟨W', h1, h2, h3, h4⟩ := exists_isotopic_germ hφ hO hOb (hOB.trans hQ)
    (isClosed_iUnion_of_finite fun i => (hC i).inter (isClosed_le (hc 0) continuous_const))
    (iUnion_subset hCO) W hU hWU hf (fun p _ => h0 p) hfix hinj hder hmaps
  have hOB' : O ⊆ {p | p 0 ∈ Ioo z₀ z₃} := subset_closure.trans hOB
  exact ⟨f 1, W', hfN 1, hfN' 1, h1, h2, agreeOutside_mono h3 (image_mono hOB'), h4 _ hOB' hQ⟩

/-- The points of a part that is moved from the place `0`, above the level `z`. -/
def IsMoving (z : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  z < p 0 ∧ |p 1| < 3 / 8 ∧ p 2 = 0

/-- The points that are never met by the discs moving along the paths `g`. -/
def IsResting (g : ι → ℝ → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ i t, 3 / 8 < |p 1 - g i t 1| ∨ 1 / 8 < |p 2 - g i t 2|

/-- **A web whose bottom is a braid.**  Between the levels `z₀` and `z₃` let the web `W` consist of
the parts `X i`, at the distance `z` from the bottom moved to the place of the path `g i` at the
time `u z`, and of a part `A` which is never met by the paths.  The time `u` may be changed below
the level `z₂`. -/
theorem exists_isotopic_unbraid [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S}
    {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hφ : IsOrientedChart o φ Q) {z₀ z₁ z₂ z₃ : ℝ} (h01 : z₀ < z₁) (h23 : z₂ < z₃)
    (hQ : {p | p 0 ∈ Ioo z₀ z₃} ⊆ Q) {g : ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hg0 : ∀ i t, g i t 0 = 0) {M : ℝ}
    (hM : ∀ i t, |g i t 1| ≤ M ∧ |g i t 2| ≤ M)
    (hgg : ∀ i j, i ≠ j → ∀ t, 3 / 4 < |g i t 1 - g j t 1| ∨ 1 / 4 < |g i t 2 - g j t 2|)
    {u u' : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hu' : ContDiff ℝ ∞ u') (huu' : ∀ z, z₂ ≤ z → u z = u' z)
    {W : FramedWeb (𝓡∂ 2) S n} {X : ι → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    {A : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    {V : ι → Set (EuclideanSpace ℝ (Fin 3))} {V' : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : ∀ i, ∀ x ∈ X i, IsMoving z₁ x.1) (hV : ∀ i, ∀ p ∈ V i, IsMoving z₁ p)
    (hA : ∀ x ∈ A, x.1 0 ∈ Ioo z₀ z₃ → IsResting g x.1)
    (hV' : ∀ p ∈ V', p 0 ∈ Ioo z₀ z₃ → IsResting g p)
    (hW : W.HasPicture φ {p | p 0 ∈ Ioo z₀ z₃}
      ((⋃ i, tangentPairMap (J' := 𝓡 3) (levelShift (g i ∘ u)) '' X i) ∪ A)
      ((⋃ i, levelShift (g i ∘ u) '' V i) ∪ V') fun _ => ∅) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧ (∀ k, W'.states k = W.states k) ∧
      AgreeOutside (φ '' {p | p 0 ∈ Ioo z₀ z₃}) W W' ∧ W'.HasPicture φ {p | p 0 ∈ Ioo z₀ z₃}
        ((⋃ i, tangentPairMap (J' := 𝓡 3) (levelShift (g i ∘ u')) '' X i) ∪ A)
        ((⋃ i, levelShift (g i ∘ u') '' V i) ∪ V') fun _ => ∅ := by
  have hc : ∀ i : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  have hc' : ∀ i (k : Fin 3), Continuous fun p : EuclideanSpace ℝ (Fin 3) =>
      |p k - g i (u (p 0)) k| := fun i k =>
    ((hc k).sub ((hc k).comp ((hg i).continuous.comp (hu.continuous.comp (hc 0))))).abs
  have h00 : ∀ i (v : ℝ → ℝ) p, levelShift (g i ∘ v) p 0 = p 0 := fun i v p => by
    rw [levelShift_apply, comp_apply, hg0, add_zero]
  -- the points of the web
  have hclass : ∀ p, p 0 ∈ Ioo z₀ z₃ → φ p ∈ W.carrier →
      (∃ i x, IsMoving z₁ x ∧ levelShift (g i ∘ u) x = p) ∨ IsResting g p := by
    rintro p hp ⟨y, hy, hyp⟩
    have hyB : y ∈ pairsOver (φ '' {p | p 0 ∈ Ioo z₀ z₃}) := ⟨p, hp, hyp.symm⟩
    obtain ⟨z, ⟨hz, hzB⟩, rfl⟩ := hW.1.subset ⟨hy, hyB⟩
    obtain rfl : z.1 = p := hφ.injOn (hQ hzB) (hQ hp) hyp
    rcases hz with hz | hz
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hz
      exact Or.inl ⟨i, x.1, hX i x hx, rfl⟩
    · exact Or.inr (hA z hz hp)
  -- the regions of the moved parts
  let N : ι → Set (EuclideanSpace ℝ (Fin 3)) := fun i => {p | z₁ < p 0 ∧
    |p 1 - g i (u (p 0)) 1| < 3 / 8 ∧ |p 2 - g i (u (p 0)) 2| < 1 / 8}
  let C : ι → Set (EuclideanSpace ℝ (Fin 3)) := fun i => {p | z₁ ≤ p 0 ∧
    |p 1 - g i (u (p 0)) 1| ≤ 3 / 8 ∧ |p 2 - g i (u (p 0)) 2| ≤ 1 / 8}
  have hN : ∀ i, IsOpen (N i) := fun i => (isOpen_lt continuous_const (hc 0)).inter
    ((isOpen_lt (hc' i 1) continuous_const).inter (isOpen_lt (hc' i 2) continuous_const))
  have hC : ∀ i, _root_.IsClosed (C i) := fun i => (isClosed_le continuous_const (hc 0)).inter
    ((isClosed_le (hc' i 1) continuous_const).inter (isClosed_le (hc' i 2) continuous_const))
  have hNC : ∀ i, N i ⊆ C i := fun i p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  have hCC : ∀ i j, i ≠ j → Disjoint (C i) (C j) := fun i j hij => disjoint_left.2 fun p hi hj => by
    have h1 := abs_le.1 hi.2.1
    have h2 := abs_le.1 hi.2.2
    have h3 := abs_le.1 hj.2.1
    have h4 := abs_le.1 hj.2.2
    rcases hgg i j hij (u (p 0)) with h | h
    · exact h.not_ge (abs_le.2 ⟨by linarith, by linarith⟩)
    · exact h.not_ge (abs_le.2 ⟨by linarith, by linarith⟩)
  have hmN : ∀ i x, IsMoving z₁ x → levelShift (g i ∘ u) x ∈ N i := fun i x hx => by
    refine ⟨by rw [h00]; exact hx.1, ?_, ?_⟩
    · rw [h00, levelShift_apply, comp_apply, add_sub_cancel_right]
      exact hx.2.1
    · rw [h00, levelShift_apply, comp_apply, add_sub_cancel_right, hx.2.2]
      norm_num
  have hrC : ∀ p, IsResting g p → ∀ i, p ∉ C i := fun p hp i h =>
    (hp i (u (p 0))).elim (fun h' => h'.not_ge h.2.1) fun h' => h'.not_ge h.2.2
  obtain ⟨d, hd⟩ : ∃ d : ι → ℝ → ℝ → EuclideanSpace ℝ (Fin 3), ∀ i s z,
      d i s z = g i (u z + s * (u' z - u z)) - g i (u z) := ⟨_, fun _ _ _ => rfl⟩
  have hdx : ∀ i s x, levelShift (g i ∘ u) x + d i s (levelShift (g i ∘ u) x 0) =
      x + g i (u (x 0) + s * (u' (x 0) - u (x 0))) := fun i s x => by
    rw [h00, hd]
    simp [levelShift]
  have hC2 : ∀ i, ∀ p ∈ C i, |p 1| < M + 1 ∧ |p 2| < M + 1 := by
    rintro i p ⟨-, hp1, hp2⟩
    obtain ⟨h1, h2⟩ := hM i (u (p 0))
    rw [abs_le] at h1 h2 hp1 hp2
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have hmem : ∀ i, ∀ p ∈ C i, p 0 ∈ Ioo z₀ z₃ → φ p ∈ W.carrier →
      ∃ x, IsMoving z₁ x ∧ levelShift (g i ∘ u) x = p := fun i p hpC hp hpW => by
    rcases hclass p hp hpW with ⟨j, x, hx, rfl⟩ | h
    · obtain rfl : j = i := by_contra fun hji =>
        disjoint_left.1 (hCC j i hji) (hNC j (hmN j x hx)) hpC
      exact ⟨x, hx, rfl⟩
    · exact absurd hpC (hrC p h i)
  have hds : ∀ i, ContDiff ℝ ∞ (uncurry (d i)) := fun i => by
    rw [show uncurry (d i) = fun q : ℝ × ℝ => g i (u q.2 + q.1 * (u' q.2 - u q.2)) -
      g i (u q.2) from funext fun q => hd i q.1 q.2]
    exact ((hg i).comp ((hu.comp contDiff_snd).add (contDiff_fst.mul ((hu'.comp contDiff_snd).sub
      (hu.comp contDiff_snd))))).sub ((hg i).comp (hu.comp contDiff_snd))
  obtain ⟨f, W', hfN, hfN', h1, h2, h3, h4⟩ := exists_isotopic_shift hφ h01 h23 hQ W hN hC hNC hCC
    (fun i p hp => hp.1) hC2
    (fun i p hpC hp hpW => by
      obtain ⟨x, hx, rfl⟩ := hmem i p hpC hp hpW
      exact hmN i x hx) hds (fun i z => by rw [hd]; simp)
    (fun i s z => by rw [hd]; simp [hg0]) (fun i s z hz => by rw [hd, huu' z hz]; simp)
    (by
      rintro s - i j hij p hpN q hqN hpW hqW hp hpq
      obtain ⟨x, hx, rfl⟩ := hmem i p (hNC i hpN) hp hpW
      have h5 := congrArg (fun r : EuclideanSpace ℝ (Fin 3) => r 0) hpq
      simp only [PiLp.add_apply, hd, PiLp.sub_apply, hg0, sub_zero, add_zero] at h5
      rw [h5] at hp
      obtain ⟨y, hy, rfl⟩ := hmem j q (hNC j hqN) hp hqW
      rw [h00, h00] at h5
      rw [hdx, hdx, h5] at hpq
      have h6 := congrArg (fun r : EuclideanSpace ℝ (Fin 3) => r 1) hpq
      have h7 := congrArg (fun r : EuclideanSpace ℝ (Fin 3) => r 2) hpq
      simp only [PiLp.add_apply, hx.2.2, hy.2.2, zero_add] at h6 h7
      have h8 := abs_lt.1 hx.2.1
      have h9 := abs_lt.1 hy.2.1
      rcases hgg i j hij (u (y 0) + s * (u' (y 0) - u (y 0))) with h | h
      · exact h.not_gt (abs_lt.2 ⟨by linarith, by linarith⟩)
      · rw [h7, sub_self, abs_zero] at h
        norm_num at h)
    (by
      rintro s - i p hpN q hqN hpW hqW hp hpq
      obtain ⟨x, hx, rfl⟩ := hmem i p (hNC i hpN) hp hpW
      rw [hdx] at hpq
      have hq0 : q 0 = x 0 := by rw [← hpq]; simp [hg0]
      rw [h00, ← hq0] at hp
      rcases hclass q hp hqW with ⟨j, y, hy, rfl⟩ | hq
      · exact hqN j (hmN j y hy)
      · have h5 := hq i (u (x 0) + s * (u' (x 0) - u (x 0)))
        rw [← hpq, PiLp.add_apply, PiLp.add_apply, add_sub_cancel_right, add_sub_cancel_right,
          hx.2.2] at h5
        rcases h5 with h5 | h5
        · exact h5.not_gt hx.2.1
        · norm_num at h5)
    (by
      rintro s - i p hpN hpW hp
      obtain ⟨x, hx, rfl⟩ := hmem i p (hNC i hpN) hp hpW
      obtain ⟨h5, h6⟩ := hM i (u (x 0) + s * (u' (x 0) - u (x 0)))
      have h7 := abs_lt.1 hx.2.1
      rw [abs_le] at h5 h6
      rw [hdx, PiLp.add_apply, PiLp.add_apply, hx.2.2]
      exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩)
  refine ⟨W', h1, h2, h3, ?_⟩
  -- the image of the picture
  have hfd : ∀ i x, IsMoving z₁ x → f ∘ levelShift (g i ∘ u) =ᶠ[𝓝 x] levelShift (g i ∘ u') :=
    fun i x hx => by
      filter_upwards [((hN i).preimage (contDiff_levelShift ((hg i).comp hu)).continuous).mem_nhds
        (hmN i x hx)] with y hy
      rw [comp_apply, hfN i _ hy, hdx]
      simp [levelShift]
  have hfd' : ∀ x, IsResting g x → f =ᶠ[𝓝 x] id := fun x hx => by
    filter_upwards [(isClosed_iUnion_of_finite hC).isOpen_compl.mem_nhds
      fun h => (mem_iUnion.1 h).elim (hrC x hx)] with y hy using
        hfN' y fun i h => hy (mem_iUnion.2 ⟨i, hNC i h⟩)
  have hfX : ∀ i (x : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))), IsMoving z₁ x.1 →
      tangentPairMap (J' := 𝓡 3) f (tangentPairMap (J' := 𝓡 3) (levelShift (g i ∘ u)) x) =
        tangentPairMap (levelShift (g i ∘ u')) x := fun i x hx => by
    have h5 : f =ᶠ[𝓝 (levelShift (g i ∘ u) x.1)] levelShift fun z => uncurry (d i) (1, z) := by
      filter_upwards [(hN i).mem_nhds (hmN i x.1 hx)] with q hq using hfN i q hq
    have h6 := contDiff_levelShift ((hds i).comp (contDiff_const.prodMk contDiff_id) :
      ContDiff ℝ ∞ fun z : ℝ => uncurry (d i) ((1 : ℝ), z))
    rw [← tangentPairMap_comp_apply, tangentPairMap_congr (hfd i x.1 hx)]
    · exact ((h6.differentiable (by simp) _).congr_of_eventuallyEq h5).mdifferentiableAt
    · exact ((contDiff_levelShift ((hg i).comp hu)).differentiable (by simp) _).mdifferentiableAt
  have hfA : ∀ x : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)), IsResting g x.1 →
      tangentPairMap (J' := 𝓡 3) f x = x := fun x hx => by
    rw [tangentPairMap_congr (hfd' x.1 hx), tangentPairMap, mfderiv_id]
    rfl
  have hlev : ∀ i x, levelShift (g i ∘ u') x 0 ∈ Ioo z₀ z₃ →
      levelShift (g i ∘ u) x 0 ∈ Ioo z₀ z₃ := fun i x hx => by rwa [h00] at hx ⊢
  refine hasPicture_congr (h4 _ _ hW) (Subset.antisymm ?_ ?_) (Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨y, ⟨hy | hy, hyB⟩, rfl⟩, hB⟩
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
      exact ⟨Or.inl (mem_iUnion.2 ⟨i, x, hx, (hfX i x (hX i x hx)).symm⟩), hB⟩
    · rw [hfA y (hA y hy hyB)]
      exact ⟨Or.inr hy, hyB⟩
  · rintro _ ⟨hy | hy, hyB⟩
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
      exact ⟨⟨_, ⟨Or.inl (mem_iUnion.2 ⟨i, x, hx, rfl⟩), hlev i x.1 hyB⟩, hfX i x (hX i x hx)⟩, hyB⟩
    · exact ⟨⟨_, ⟨Or.inr hy, hyB⟩, hfA _ (hA _ hy hyB)⟩, hyB⟩
  · rintro _ ⟨⟨y, ⟨hy | hy, hyB⟩, rfl⟩, hB⟩
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
      exact ⟨Or.inl (mem_iUnion.2 ⟨i, x, hx, (hfd i x (hV i x hx)).eq_of_nhds.symm⟩), hB⟩
    · rw [(hfd' y (hV' y hy hyB)).eq_of_nhds]
      exact ⟨Or.inr hy, hyB⟩
  · rintro _ ⟨hy | hy, hyB⟩
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
      exact ⟨⟨_, ⟨Or.inl (mem_iUnion.2 ⟨i, x, hx, rfl⟩), hlev i x hyB⟩,
        (hfd i x (hV i x hx)).eq_of_nhds⟩, hyB⟩
    · exact ⟨⟨_, ⟨Or.inr hy, hyB⟩, (hfd' _ (hV' _ hy hyB)).eq_of_nhds⟩, hyB⟩

end FurtherTheorems.SLnInjective
