/-
Multi-periodic domains of a triple with a family beside the translates of a winding frame.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.ISO.BandModelExists
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FloerAnalysis.ISO.BandSplit
import Canon.Lemmas.FloerAnalysis.ISO.BandTriangleModel
import Canon.Lemmas.FloerAnalysis.ISO.MultiSplit
import Canon.Lemmas.FloerAnalysis.SURG.BandScale
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingFrame

/-!
# Triples with a family beside the translates

Let the middle family of a triple of the lower circles and the cores of a winding frame consist
of the graphs of one small wave over the cores, its translates, and one curve that misses their
bands and the segment between the two basepoints.  A multi-periodic domain that vanishes at both
basepoints does not jump across the meridian, so taking away the chains between the translates and
their cores leaves a periodic domain of the first pair.  If that pair is admissible a nowhere
negative one is left with the chains alone, and each of them takes both signs.  At every common
point of the middle family and the cores there are classes of index zero with any jumps across
the translates.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.IsTranslateTriple`: the position of the middle family.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsTranslateTriple.exists_isSplit_add_chainSum`.
* `FloerAnalysis.Surgery.WindingFrame.IsTranslateTriple.eq_zero_of_nonneg`: admissibility.
* `FloerAnalysis.Surgery.WindingFrame.IsTranslateTriple.exists_periodicClass`: the classes.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)

/-- The height of the middle of the narrow band about the graph of the wave `ν` over a core, and of
a reference circle beside the meridian in the band of the meridian. -/
def midHeight (ν : ℝ × ℝ) (j : Fin d) : ℝ → ℝ :=
  if j = F.μ then fun _ => 3 / 8 else Isotopy.wave ν

/-- The narrow band about the middle height, which still contains the core. -/
def shearBand (ν : ℝ × ℝ) (j : Fin d) (q : ℝ × ℝ) : S :=
  F.band j (q.1, F.midHeight ν j q.1 + q.2 / 2)

/-- The height of the core in the narrow band. -/
def coreHeight (ν : ℝ × ℝ) (j : Fin d) (s : ℝ) : ℝ :=
  -(2 * F.midHeight ν j s)

/-- The translate of a core is the graph of the wave of a quarter of the sine. -/
theorem wave_quarter : Isotopy.wave (1 / 4, 0) = translateHeight := funext fun s => by
  simp [Isotopy.wave, translateHeight]
  ring

variable {ν : ℝ × ℝ} (hν : |ν.1| + |ν.2| ≤ 1 / 4)

include hν in
/-- The middle height is continuous, periodic and at most three eighths. -/
theorem midHeight_spec (j : Fin d) :
    Continuous (F.midHeight ν j) ∧ Periodic (F.midHeight ν j) (2 * π) ∧
      ∀ s, |F.midHeight ν j s| ≤ 3 / 8 := by
  unfold midHeight
  split_ifs
  · exact ⟨continuous_const, fun _ => rfl, fun _ => (abs_of_pos (by norm_num)).le⟩
  · exact ⟨(Isotopy.contDiff_wave ν).continuous, Isotopy.periodic_wave ν,
      fun s => (Isotopy.abs_wave_le ν s).trans (by linarith)⟩

include hν in
/-- The core's height in the narrow band is continuous, periodic and inside it. -/
theorem coreHeight_spec (j : Fin d) :
    Continuous (F.coreHeight ν j) ∧ Periodic (F.coreHeight ν j) (2 * π) ∧
      ∀ s, F.coreHeight ν j s ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨hc, hp, hb⟩ := F.midHeight_spec hν j
  refine ⟨(continuous_const.mul hc).neg, fun s => by simp [coreHeight, hp s], fun s => ?_⟩
  obtain ⟨h1, h2⟩ := abs_le.1 (hb s)
  constructor <;> simp only [coreHeight] <;> linarith

include hν in
/-- The narrow band is inside the band. -/
theorem abs_midHeight_add_lt (j : Fin d) {q : ℝ × ℝ} (hq : q ∈ bandStrip) :
    |F.midHeight ν j q.1 + q.2 / 2| < 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ((F.midHeight_spec hν j).2.2 q.1)
  rw [abs_lt]
  constructor <;> linarith [hq.2.1, hq.2.2]

include hν in
/-- The narrow bands form a system of bands. -/
theorem isBandSystem_shearBand : IsBandSystem (F.shearBand ν) := by
  have hB := Isotopy.isBandSystem F.isBand F.band_disjoint
  have hc := fun j => (F.midHeight_spec hν j).1
  refine ⟨fun j => (F.isBand j).contMDiff.continuous.comp
      (continuous_fst.prodMk (((hc j).comp continuous_fst).add (continuous_snd.div_const 2))),
    fun j y θ => ?_, fun j O hO hOs => ?_, fun i j p q hp hq h => ?_⟩
  · simp only [shearBand, (F.midHeight_spec hν j).2.1 θ, (F.isBand j).periodic]
  · have h : F.shearBand ν j '' O = F.band j ''
        ((fun p : ℝ × ℝ => (p.1, 2 * (p.2 - F.midHeight ν j p.1))) ⁻¹' O) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨q, hq, rfl⟩
        exact ⟨_, by simpa [mul_div_cancel₀] using hq, rfl⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨_, hp, by simp [shearBand]⟩
    rw [h]
    refine hB.isOpen_image j _ (hO.preimage (continuous_fst.prodMk
      (continuous_const.mul (continuous_snd.sub ((hc j).comp continuous_fst))))) fun p hp => ?_
    have hm := F.abs_midHeight_add_lt hν j (hOs hp)
    exact ⟨mem_univ _, abs_lt.1 (by
      rwa [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), add_sub_cancel] at hm)⟩
  · obtain rfl := F.band_disjoint i j _ _ (F.abs_midHeight_add_lt hν i hp)
      (F.abs_midHeight_add_lt hν j hq) h
    obtain ⟨h2, k, hk⟩ := (F.isBand i).injective _ _ (F.abs_midHeight_add_lt hν i hp)
      (F.abs_midHeight_add_lt hν i hq) h
    refine ⟨rfl, ?_, k, hk⟩
    simp only at h2 hk
    rw [show p.1 = q.1 + k * (2 * π) by linarith, ((F.midHeight_spec hν i).2.1.int_mul k) q.1] at h2
    linarith

/-- In the narrow bands the cores are the graphs of their heights. -/
theorem bandGraph_coreHeight : bandGraph (F.shearBand ν) (F.coreHeight ν) = circleSet F.core := by
  have h : ∀ j s, F.shearBand ν j (s, F.coreHeight ν j s) = F.core j (Circle.exp s) := fun j s => by
    rw [F.core_exp]
    simp only [shearBand, coreHeight]
    congr 2
    ring
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨j, Circle.exp s, (h j s).symm⟩
  · intro x hx
    obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    exact mem_iUnion.2 ⟨j, s, h j s⟩

include hν in
/-- The lower circles are vertical in the bands. -/
theorem shearBand_notMem_lower {j : Fin d} {s y y' : ℝ} (hy : (s, y) ∈ bandStrip)
    (hy' : (s, y') ∈ bandStrip) (h : F.shearBand ν j (s, y) ∉ circleSet F.lower) :
    F.shearBand ν j (s, y') ∉ circleSet F.lower := fun h' => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 h'
  exact h (mem_iUnion.2
    ⟨i, ((F.isRadial j).mem_iff i (s, F.midHeight ν j s + y / 2) (F.abs_midHeight_add_lt hν j hy)).2
      (((F.isRadial j).mem_iff i (s, F.midHeight ν j s + y' / 2)
        (F.abs_midHeight_add_lt hν j hy')).1 hi)⟩)

/-- The combination of the chains between the middles and the cores in the narrow bands. -/
def chainSum (ν : ℝ × ℝ) (c : Fin d → ℤ) (x : S) : ℤ :=
  ∑ j, c j * bandWeight (F.shearBand ν) j (F.coreHeight ν j) x

include hν in
/-- The combination at a point of a narrow band. -/
theorem chainSum_apply (c : Fin d → ℤ) {l : Fin d} {q : ℝ × ℝ} (hq : q ∈ bandStrip) :
    F.chainSum ν c (F.shearBand ν l q) = c l * graphWeight (F.coreHeight ν l q.1) q.2 := by
  rw [chainSum, Finset.sum_eq_single l (fun j _ hj => by
    rw [(F.isBandSystem_shearBand hν).bandWeight_apply_of_ne hj hq, mul_zero])
    fun h => absurd (Finset.mem_univ l) h,
    (F.isBandSystem_shearBand hν).bandWeight_apply (F.coreHeight_spec hν l).2.1 hq]

/-- The combination vanishes where every chain of non-zero coefficient does. -/
theorem chainSum_eq_zero {c : Fin d → ℤ} {x : S}
    (h : ∀ j, c j ≠ 0 → bandWeight (F.shearBand ν) j (F.coreHeight ν j) x = 0) :
    F.chainSum ν c x = 0 :=
  Finset.sum_eq_zero fun j _ => by
    rcases eq_or_ne (c j) 0 with hc | hc
    · rw [hc, zero_mul]
    · rw [h j hc, mul_zero]

include hν in
/-- The chains other than that of the reference circle stay in a compact part of their band. -/
theorem bandWeight_eq_zero_of_notMem {j : Fin d} (hj : j ≠ F.μ) {x : S}
    (h : x ∉ F.shearBand ν j '' Icc 0 (2 * π) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    bandWeight (F.shearBand ν) j (F.coreHeight ν j) x = 0 := by
  by_cases hx : ∃ q ∈ bandStrip, F.shearBand ν j q = x
  swap
  · rw [bandWeight, dif_neg hx]
  obtain ⟨⟨θ, y⟩, hq, rfl⟩ := hx
  rw [(F.isBandSystem_shearBand hν).bandWeight_apply (F.coreHeight_spec hν j).2.1 hq]
  by_contra hne
  refine h ?_
  obtain ⟨θ', hθ', e⟩ :=
    ((F.isBandSystem_shearBand hν).periodic j y).exists_mem_Ico₀ Real.two_pi_pos θ
  refine ⟨(θ', y), ⟨Ico_subset_Icc_self hθ', ?_⟩, e.symm⟩
  have hb : |F.coreHeight ν j θ| ≤ 1 / 2 := by
    have := Isotopy.abs_wave_le ν θ
    simp only [coreHeight, midHeight, if_neg hj, abs_neg, abs_mul, abs_two]
    linarith
  obtain ⟨h1, h2⟩ := abs_le.1 hb
  simp only [graphWeight] at hne
  show y ∈ _
  split_ifs at hne <;> first | (constructor <;> linarith) | simp at hne

variable {T : MultiDiagram 3}

/-- *A triple beside the translates* by the small wave `ν`: the lower circles, a family of the
graphs of the wave over the cores and one curve that misses their bands and the segment between
the two basepoints, and the cores. -/
structure IsTranslateTriple (T : MultiDiagram 3) (F : WindingFrame T.Surface T.d) (ν : ℝ × ℝ) :
    Prop where
  /-- The first family. -/
  lower : T.curve 0 = F.lower
  /-- The third family. -/
  core : T.curve 2 = F.core
  /-- Beside a core other than the meridian there is its translate. -/
  translate : ∀ j, j ≠ F.μ → ∀ s, T.curve 1 j (Circle.exp s) = F.band j (s, Isotopy.wave ν s)
  /-- The wave is small. -/
  small : |ν.1| + |ν.2| ≤ 1 / 4
  /-- The wave is not zero. -/
  ne : ν ≠ 0
  /-- The curve misses the other bands. -/
  band_only : ∀ j, j ≠ F.μ → ∀ (p : ℝ × ℝ) u, |p.2| ≤ 3 / 4 → T.curve 1 F.μ u ≠ F.band j p
  /-- The family misses the segment between the basepoints. -/
  segment : ∀ y : ℝ, |y| ≤ 1 / 4 → F.band F.μ (F.s₀, y) ∉ circleSet (T.curve 1)

variable {F : WindingFrame T.Surface T.d} {ν : ℝ × ℝ} (hT : IsTranslateTriple T F ν)

include hT

/-- The middles of the narrow bands other than the reference circle are in the middle family. -/
theorem IsTranslateTriple.shearBand_zero_mem {j : Fin T.d} (hj : j ≠ F.μ) (s : ℝ) :
    F.shearBand ν j (s, 0) ∈ circleSet (T.curve 1) :=
  mem_iUnion.2 ⟨j, Circle.exp s, by simp [shearBand, midHeight, hj, hT.translate j hj]⟩

/-- A narrow band other than that of the meridian meets the middle family only in its middle. -/
theorem IsTranslateTriple.snd_eq_zero {j : Fin T.d} (hj : j ≠ F.μ) {q : ℝ × ℝ}
    (hq : q ∈ bandStrip) (hmem : F.shearBand ν j q ∈ circleSet (T.curve 1)) : q.2 = 0 := by
  have hb := F.abs_midHeight_add_lt hT.small j hq
  obtain ⟨i, u, hu⟩ := mem_iUnion.1 hmem
  rcases eq_or_ne i F.μ with rfl | hi
  · refine absurd hu (hT.band_only j hj _ u ?_)
    obtain ⟨h1, h2⟩ := abs_le.1 (Isotopy.abs_wave_le ν q.1)
    simp only [midHeight, if_neg hj]
    exact abs_le.2 ⟨by linarith [hq.2.1, hT.small], by linarith [hq.2.2, hT.small]⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  rw [hT.translate i hi] at hu
  have hs1 : |Isotopy.wave ν s| < 1 := (Isotopy.abs_wave_le ν s).trans_lt (by linarith [hT.small])
  obtain rfl := F.band_disjoint i j _ _ hs1 hb hu
  obtain ⟨h2, k, hk⟩ := (F.isBand i).injective _ _ hs1 hb hu
  simp only [midHeight, if_neg hj] at h2 hk
  rw [show s = q.1 + k * (2 * π) by linarith, ((Isotopy.periodic_wave ν).int_mul k) q.1] at h2
  linarith

/-- The middles of all the narrow bands lie in the middle family and on the reference circle. -/
theorem IsTranslateTriple.eq_μ_of_mem_bandGraph_zero {x : T.Surface}
    (hx : x ∈ bandGraph (F.shearBand ν) fun _ _ => 0) (hγ : x ∉ circleSet (T.curve 1)) :
    ∃ s, F.shearBand ν F.μ (s, 0) = x := by
  obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
  obtain rfl : j = F.μ := not_not.1 fun hj => hγ (hT.shearBand_zero_mem hj s)
  exact ⟨s, rfl⟩

/-- A point is on no circle of the triple when it is on none of the three families. -/
theorem IsTranslateTriple.notMem_curves_iff {x : T.Surface} :
    x ∉ (⋃ i, ⋃ c, range (T.curve i c) : Set T.Surface) ↔
      x ∉ circleSet F.lower ∧ x ∉ circleSet (T.curve 1) ∧ x ∉ circleSet F.core := by
  rw [← hT.lower, ← hT.core]
  simp [circleSet, Fin.forall_fin_succ, not_exists]

/-- A multi-periodic domain that vanishes at both basepoints is, off all the circles, a function
split along the lower circles and the middle family plus chains in the narrow bands other than
that of the meridian. -/
theorem IsTranslateTriple.exists_isSplit_add_chainSum {φ : T.Surface → ℤ}
    (hφ : T.IsMultiPeriodicDomain φ)
    (hw : φ F.wPoint = 0) (hz : φ F.zPoint = 0) :
    ∃ (c : Fin T.d → ℤ) (ψ : T.Surface → ℤ), c F.μ = 0 ∧
      IsSplit (circleSet F.lower) (circleSet (T.curve 1)) ψ ∧
      ∀ x, x ∉ circleSet F.lower → x ∉ circleSet (T.curve 1) → x ∉ circleSet F.core →
        φ x = ψ x + F.chainSum ν c x := by
  classical
  have : T2Space T.Surface := F.isOfType.t2Space
  set α := circleSet F.lower
  set γ := circleSet (T.curve 1)
  set β := circleSet F.core with hβdef
  have hαc : IsClosed α := DomainBoundary.isClosed_curves F.isCurveFamily_lower
  have hγc : IsClosed γ := DomainBoundary.isClosed_curves (T.isCurveFamily_curve 1)
  have hβc : IsClosed β := DomainBoundary.isClosed_curves F.isCurveFamily_core
  have e0 : (⋃ c, range (T.curve 0 c)) = α := congrArg circleSet hT.lower
  have e2 : (⋃ c, range (T.curve 2 c)) = β := congrArg circleSet hT.core
  have hG := F.isBandSystem_shearBand hT.small
  set f : Fin T.d → Unit → ℝ → ℝ := fun j _ => F.coreHeight ν j with hf
  have hcores : ∀ j : Unit, (bandGraph (F.shearBand ν) fun i => f i j) = β :=
    fun _ => F.bandGraph_coreHeight
  have hβA : (⋃ j ∈ {j : Fin 3 | j ≠ 2}, ⋃ c, range (T.curve j c) : Set T.Surface) ⊆
      α ∪ γ :=
    iUnion₂_subset fun j hj => by
      fin_cases j
      exacts [e0.le.trans subset_union_left, subset_union_right, absurd rfl hj]
  have hsplit : IsGraphSplit (F.shearBand ν) (α ∪ γ) f φ := fun p => by
    have h2 := hφ.isSplit 2
    rw [e2] at h2
    obtain ⟨U, hU, hpU, u, v, hu, hv, huv⟩ := h2 p
    refine ⟨U, hU, hpU, v, fun _ => 0, fun _ => u,
      hv.mono fun x hx => ⟨hx.1, fun h => hx.2 (hβA h)⟩,
      continuousOn_const, fun j => (hcores j).symm ▸ hu, fun x hx hxA hx0 hxj => ?_⟩
    have hxβ : x ∉ β := fun h => hxj () ((hcores ()).symm ▸ h)
    rw [huv x ⟨hx, fun h => h.elim hxβ fun h' => hxA (hβA h')⟩]
    simp [add_comm]
  have hd : ∀ j k, Dense (clearAngles (F.shearBand ν) (α ∪ γ) f j k) := fun j k => by
    have hAc : {θ | F.shearBand ν j (θ, f j k θ) ∈ α ∪ γ}.Countable := by
      have hfin : (β ∩ (α ∪ γ)).Finite := by
        rw [inter_union_distrib_left]
        rw [← e0, ← e2]
        exact (T.finite_inter (i := 2) (j := 0) (by decide)).union
          (T.finite_inter (i := 2) (j := 1) (by decide))
      refine ((F.isBand j).countable_preimage_core hfin.countable).mono fun θ hθ => ?_
      have he : F.shearBand ν j (θ, f j k θ) = F.band j (θ, 0) := by
        simp only [shearBand, hf, coreHeight]
        congr 2
        ring
      refine ⟨?_, he ▸ hθ⟩
      rw [← F.core_exp]
      exact mem_iUnion.2 ⟨j, mem_range_self _⟩
    refine FloerAnalysis.dense_clearAngles hAc ?_ fun l hl => absurd (Subsingleton.elim l k) hl
    rcases eq_or_ne j F.μ with rfl | hj
    · refine countable_empty.mono fun θ hθ => ?_
      norm_num [hf, coreHeight, midHeight] at hθ
    · refine hAc.mono fun θ hθ => Or.inr ?_
      rw [show f j k θ = 0 from hθ]
      exact hT.shearBand_zero_mem hj θ
  have hAd : Dense (α ∪ γ)ᶜ := T.dense_compl_curves.mono fun x hx h => by
    obtain ⟨h1, h2, -⟩ := hT.notMem_curves_iff.1 hx
    exact h.elim h1 h2
  obtain ⟨c', ψ₀, hψ₀, hφψ⟩ := exists_isSplit_sub_bandWeight hG
    (fun j _ => (F.coreHeight_spec hT.small j).1) (fun j _ => (F.coreHeight_spec hT.small j).2.1)
    (fun j _ => (F.coreHeight_spec hT.small j).2.2) (hαc.union hγc) hAd hsplit hd
  set c : Fin T.d → ℤ := fun j => c' j () with hc
  have hval : ∀ x, x ∉ α → x ∉ γ → x ∉ β → x ∉ (bandGraph (F.shearBand ν) fun _ _ => 0) →
      φ x = ψ₀ x + F.chainSum ν c x := fun x h1 h2 h3 h4 => by
    rw [hφψ x (fun h => h.elim h1 h2) h4 fun j => (hcores j).symm ▸ h3]
    simp [chainSum, hc]
  -- the coefficient of the meridian
  set seg : Set T.Surface := (fun y => F.band F.μ (F.s₀, y)) '' Icc (-(1 / 4) : ℝ) (1 / 4)
  have hseg : seg ⊆ ((α ∪ γ) ∪ bandGraph (F.shearBand ν) fun _ _ => 0)ᶜ := by
    rintro _ ⟨y, hy, rfl⟩ ((h | h) | h)
    · exact F.notMem_lower ((abs_le.2 hy).trans_lt (by norm_num)) h
    · exact hT.segment _ (abs_le.2 hy) h
    · obtain ⟨s, hs⟩ := hT.eq_μ_of_mem_bandGraph_zero h (hT.segment _ (abs_le.2 hy))
      obtain ⟨h2, -⟩ := (F.isBand F.μ).injective _ (F.s₀, y)
        (F.abs_midHeight_add_lt hT.small F.μ (q := (s, 0)) ⟨mem_univ _, by norm_num⟩)
        ((abs_le.2 hy).trans_lt (by norm_num)) hs
      simp [midHeight] at h2
      linarith [hy.2]
  have hwz : ψ₀ F.zPoint = ψ₀ F.wPoint := eq_of_continuousOn_of_isPreconnected hψ₀.continuousOn
    (isPreconnected_Icc.image _ (((F.isBand F.μ).contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn)) hseg
    ⟨1 / 4, by norm_num, rfl⟩ ⟨-(1 / 4), by norm_num, rfl⟩
  have hcμ : c F.μ = 0 := by
    have hzq : F.zPoint = F.shearBand ν F.μ (F.s₀, -(1 / 4)) := by
      norm_num [zPoint, shearBand, midHeight]
    have hgood : ∀ y : ℝ, |y| ≤ 1 / 4 → y ≠ 0 →
        φ (F.band F.μ (F.s₀, y)) = ψ₀ (F.band F.μ (F.s₀, y)) +
          F.chainSum ν c (F.band F.μ (F.s₀, y)) := fun y hy hy0 =>
      hval _ (F.notMem_lower (hy.trans_lt (by norm_num))) (hT.segment _ hy)
        (F.notMem_core (hy.trans_lt (by norm_num)) hy0)
        fun h => hseg ⟨y, abs_le.1 hy, rfl⟩ (Or.inr h)
    have hwsum : F.chainSum ν c F.wPoint = 0 := F.chainSum_eq_zero fun j _ => by
      rw [bandWeight, dif_neg]
      rintro ⟨q, hq, h⟩
      obtain rfl := F.band_disjoint j F.μ _ _ (F.abs_midHeight_add_lt hT.small j hq) (by norm_num) h
      obtain ⟨h2, -⟩ := (F.isBand F.μ).injective _ _ (F.abs_midHeight_add_lt hT.small F.μ hq)
        (by norm_num) h
      simp [midHeight] at h2
      linarith [hq.2.1]
    have ez := hgood (1 / 4) (by norm_num) (by norm_num)
    have ew := hgood (-(1 / 4)) (by norm_num) (by norm_num)
    rw [← show F.zPoint = F.band F.μ (F.s₀, 1 / 4) from rfl, hz] at ez
    rw [← show F.wPoint = F.band F.μ (F.s₀, -(1 / 4)) from rfl, hw, hwsum, add_zero] at ew
    rw [hzq, F.chainSum_apply hT.small c ⟨mem_univ _, by norm_num⟩, ← hzq, hwz, ← ew] at ez
    norm_num [coreHeight, midHeight, graphWeight] at ez
    linarith
  -- continuation across the cores and the reference circle
  set ψ : T.Surface → ℤ := fun x => if x ∈ β then ψ₀ x else φ x - F.chainSum ν c x with hψdef
  have hψg : ∀ x, x ∉ β → ψ x = φ x - F.chainSum ν c x := fun x hx => by simp [hψdef, hx]
  have hψeq : ∀ x, x ∉ α → x ∉ γ → x ∉ (bandGraph (F.shearBand ν) fun _ _ => 0) → ψ x = ψ₀ x :=
    fun x h1 h2 h4 => by
      by_cases h3 : x ∈ β
      · simp [hψdef, h3]
      · rw [hψg x h3, hval x h1 h2 h3 h4, add_sub_cancel_right]
  have hR : IsClosed (bandGraph (F.shearBand ν) fun _ _ => 0) := by
    refine isClosed_iUnion_of_finite fun i => ?_
    rw [← (hG.periodic i 0).image_Icc Real.two_pi_pos 0]
    exact (isCompact_Icc.image ((hG.continuous i).comp
      (continuous_id.prodMk continuous_const))).isClosed
  have hφc : ContinuousOn φ ((β ∪ (α ∪ γ))ᶜ) :=
    (hφ.isSplit 2).continuousOn.mono
      (compl_subset_compl.2 (union_subset_union e2.le hβA))
  have hψc : ContinuousOn ψ (α ∪ γ)ᶜ := by
    intro x hx
    by_cases hxR : x ∈ bandGraph (F.shearBand ν) fun _ _ => 0
    swap
    · have hO : IsOpen ((α ∪ γ) ∪ bandGraph (F.shearBand ν) fun _ _ => 0)ᶜ :=
        ((hαc.union hγc).union hR).isOpen_compl
      have hxO : x ∈ ((α ∪ γ) ∪ bandGraph (F.shearBand ν) fun _ _ => 0)ᶜ :=
        fun h => h.elim hx hxR
      refine ((hψ₀.continuousOn.continuousAt (hO.mem_nhds hxO)).congr ?_).continuousWithinAt
      filter_upwards [hO.mem_nhds hxO] with y hy
      exact (hψeq y (fun h => hy (Or.inl (Or.inl h))) (fun h => hy (Or.inl (Or.inr h)))
        fun h => hy (Or.inr h)).symm
    obtain ⟨s, rfl⟩ := hT.eq_μ_of_mem_bandGraph_zero hxR fun h => hx (Or.inr h)
    set O := F.shearBand ν F.μ '' (univ ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2))
    have hOo : IsOpen O := hG.isOpen_image F.μ _ (isOpen_univ.prod isOpen_Ioo)
      (prod_mono_right (Ioo_subset_Ioo (by norm_num) (by norm_num)))
    have hxO : F.shearBand ν F.μ (s, 0) ∈ O := ⟨(s, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
    have hOβ : ∀ y ∈ O, y ∉ β ∧ F.chainSum ν c y = 0 := by
      rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
      have hqs : q ∈ bandStrip := ⟨mem_univ _, by constructor <;> linarith [hq.1, hq.2]⟩
      refine ⟨fun h => ?_, by rw [F.chainSum_apply hT.small c hqs, hcμ, zero_mul]⟩
      rw [hβdef, ← F.bandGraph_coreHeight, hG.mem_bandGraph_iff
        (fun j => (F.coreHeight_spec hT.small j).2.1)
        (fun j => (F.coreHeight_spec hT.small j).2.2) hqs] at h
      norm_num [coreHeight, midHeight] at h
      linarith [hq.1]
    refine ((hφc.mono (s := (β ∪ (α ∪ γ))ᶜ) subset_rfl).continuousAt
      (((hβc.union (hαc.union hγc)).isOpen_compl).mem_nhds
        fun h => h.elim (hOβ _ hxO).1 hx)).congr ?_ |>.continuousWithinAt
    filter_upwards [hOo.mem_nhds hxO] with y hy
    rw [hψg y (hOβ y hy).1, (hOβ y hy).2, sub_zero]
  refine ⟨c, ψ, hcμ, fun p => ?_, fun x _ _ h3 => by rw [hψg x h3, sub_add_cancel]⟩
  by_cases hpα : p ∈ α
  swap
  · exact ⟨αᶜ, hαc.isOpen_compl, hpα, 0, ψ, continuousOn_const,
      hψc.mono fun x hx h => h.elim hx.1 hx.2, fun x _ => (zero_add _).symm⟩
  by_cases hpγ : p ∈ γ
  swap
  · exact ⟨γᶜ, hγc.isOpen_compl, hpγ, ψ, 0, hψc.mono fun x hx h => h.elim hx.2 hx.1,
      continuousOn_const, fun x _ => (add_zero _).symm⟩
  -- a crossing of the lower circles and the middle family
  have hpβ : p ∉ β := fun hpβ => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hpα
    obtain ⟨j, hj⟩ := mem_iUnion.1 hpγ
    obtain ⟨l, hl⟩ := mem_iUnion.1 hpβ
    rw [← hT.lower] at hi
    rw [← hT.core] at hl
    exact (T.no_triple_point 0 1 2 (by decide) (by decide) (by decide)
      i j l).le ⟨⟨hi, hj⟩, hl⟩
  have hαA : (⋃ j ∈ {j : Fin 3 | j ≠ 0}, ⋃ c, range (T.curve j c) : Set T.Surface) ⊆
      γ ∪ β :=
    iUnion₂_subset fun j hj => by
      fin_cases j
      exacts [absurd rfl hj, subset_union_left, e2.le.trans subset_union_right]
  have h0 := hφ.isSplit 0
  rw [e0] at h0
  obtain ⟨U, hU, hpU, u, v, hu, hv, huv⟩ := h0 p
  have hglue : ∀ (V : Set T.Surface) (w : T.Surface → ℤ), IsOpen V → p ∈ V → Disjoint V β →
      ContinuousOn w (V \ γ) → (∀ x ∈ V \ (α ∪ γ), F.chainSum ν c x = w x) →
      ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ f g : T.Surface → ℤ, ContinuousOn f (U \ α) ∧
        ContinuousOn g (U \ γ) ∧ ∀ x ∈ U \ (α ∪ γ), ψ x = f x + g x := by
    intro V w hV hpV hVβ hwc hw'
    refine ⟨U ∩ V, hU.inter hV, ⟨hpU, hpV⟩, u, fun x => v x - w x,
      hu.mono fun x hx => ⟨hx.1.1, hx.2⟩,
      (hv.mono fun x hx => ⟨hx.1.1, fun h => (hαA h).elim hx.2
        (disjoint_left.1 hVβ hx.1.2)⟩).sub (hwc.mono fun x hx => ⟨hx.1.2, hx.2⟩), fun x hx => ?_⟩
    rw [hψg x (disjoint_left.1 hVβ hx.1.2), hw' x ⟨hx.1.2, hx.2⟩, huv x ⟨hx.1.1, fun h =>
      h.elim (fun h' => hx.2 (Or.inl h')) fun h' => (hαA h').elim (fun h'' => hx.2 (Or.inr h''))
        (disjoint_left.1 hVβ hx.1.2)⟩]
    ring
  by_cases hp : ∃ j, j ≠ F.μ ∧ ∃ q ∈ bandStrip, F.shearBand ν j q = p
  · obtain ⟨j, hj, q, hq, rfl⟩ := hp
    have hq0 : q.2 = 0 := hT.snd_eq_zero hj hq hpγ
    have hq1 : F.coreHeight ν j q.1 ≠ 0 := fun h => hpβ (by
      rw [hβdef, ← F.bandGraph_coreHeight, hG.mem_bandGraph_iff
        (fun j => (F.coreHeight_spec hT.small j).2.1)
        (fun j => (F.coreHeight_spec hT.small j).2.2) hq, hq0, h])
    obtain ⟨V, hV, hVo, hqV⟩ := eventually_nhds_iff.1 (show ∀ᶠ r : ℝ × ℝ in 𝓝 q,
        r ∈ bandStrip ∧ r.2 ≠ F.coreHeight ν j r.1 ∧
          (r.2 < F.coreHeight ν j r.1 ↔ 0 < F.coreHeight ν j q.1) by
      have hc := (F.coreHeight_spec hT.small j).1.comp continuous_fst (X := ℝ × ℝ)
      refine ((isOpen_univ.prod isOpen_Ioo).eventually_mem hq).and ?_
      rcases hq1.lt_or_gt with h | h
      · filter_upwards [(isOpen_lt hc continuous_snd).mem_nhds
          (show F.coreHeight ν j q.1 < q.2 by rw [hq0]; exact h)] with r hr
        exact ⟨ne_of_gt hr, iff_of_false (not_lt.2 (le_of_lt hr)) h.asymm⟩
      · filter_upwards [(isOpen_lt continuous_snd hc).mem_nhds
          (show q.2 < F.coreHeight ν j q.1 by rw [hq0]; exact h)] with r hr
        exact ⟨ne_of_lt hr, iff_of_true hr h⟩)
    refine hglue _ (fun x => c j * ((if 0 < F.coreHeight ν j q.1 then 1 else 0) -
      belowCore (F.shearBand ν) j x)) (hG.isOpen_image j V hVo fun r hr => (hV r hr).1)
      ⟨q, hqV, rfl⟩ (disjoint_left.2 ?_) ?_ ?_
    · rintro _ ⟨r, hr, rfl⟩ h
      rw [hβdef, ← F.bandGraph_coreHeight, hG.mem_bandGraph_iff
        (fun j => (F.coreHeight_spec hT.small j).2.1)
        (fun j => (F.coreHeight_spec hT.small j).2.2) (hV r hr).1] at h
      exact (hV r hr).2.1 h
    · refine continuousOn_const.mul (continuousOn_const.sub
        ((hG.continuousOn_belowCore j fun r hr => (hV r hr).1).mono
          fun x hx => ⟨hx.1, fun h => ?_⟩))
      obtain ⟨s, hs⟩ := hT.eq_μ_of_mem_bandGraph_zero h hx.2
      obtain ⟨r, hr, hrx⟩ := hx.1
      exact hj (hG.eq_of_apply_eq j F.μ r (s, 0) (hV r hr).1 ⟨mem_univ _, by norm_num⟩
        (hrx.trans hs.symm)).1
    · rintro _ ⟨⟨r, hr, rfl⟩, -⟩
      rw [F.chainSum_apply hT.small c (hV r hr).1, hG.belowCore_apply (hV r hr).1, graphWeight,
        if_congr (hV r hr).2.2 rfl rfl]
  · refine hglue (β ∪ ⋃ j ∈ {j | j ≠ F.μ},
        F.shearBand ν j '' Icc 0 (2 * π) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))ᶜ 0
      (hβc.union ((Set.toFinite _).isClosed_biUnion fun j _ =>
        ((isCompact_Icc.prod isCompact_Icc).image (hG.continuous j)).isClosed)).isOpen_compl
      (fun h => h.elim hpβ fun h' => ?_) (disjoint_left.2 fun x hx h => hx (Or.inl h))
      continuousOn_const fun x hx => ?_
    · obtain ⟨j, hj, q, hq, rfl⟩ := mem_iUnion₂.1 h'
      exact hp ⟨j, hj, q, ⟨mem_univ _, by constructor <;> linarith [hq.2.1, hq.2.2]⟩, rfl⟩
    · exact F.chainSum_eq_zero fun j hj => F.bandWeight_eq_zero_of_notMem hT.small
        (fun e : j = F.μ => hj (e ▸ hcμ)) fun h => hx.1 (Or.inr (mem_biUnion
          (show j ∈ {j | j ≠ F.μ} from fun e => hj (e ▸ hcμ)) h))

/-- **Admissibility at both basepoints.**  If the first pair is admissible, a multi-periodic
domain that vanishes at both basepoints and is nowhere negative off the circles vanishes there. -/
theorem IsTranslateTriple.eq_zero_of_nonneg
    (hadm : IsAdmissibleDiagram univ F.lower (T.curve 1) (range fun _ : Fin 1 => F.zPoint))
    {φ : T.Surface → ℤ} (hφ : T.IsMultiPeriodicDomain φ) (hw : φ F.wPoint = 0)
    (hz : φ F.zPoint = 0)
    (hpos : ∀ p ∉ (⋃ i, ⋃ c, range (T.curve i c) : Set T.Surface), 0 ≤ φ p) :
    ∀ p ∉ (⋃ i, ⋃ c, range (T.curve i c) : Set T.Surface), φ p = 0 := by
  classical
  obtain ⟨c, ψ, hcμ, hψ, hval⟩ := hT.exists_isSplit_add_chainSum hφ hw hz
  have hG := F.isBandSystem_shearBand hT.small
  have hdense := T.dense_compl_curves
  have hAo : IsOpen (circleSet F.lower ∪ circleSet (T.curve 1))ᶜ :=
    ((DomainBoundary.isClosed_curves F.isCurveFamily_lower).union
      (DomainBoundary.isClosed_curves (T.isCurveFamily_curve 1))).isOpen_compl
  -- every region of the surgery's diagram reaches a point off the chains
  have hgood : ∀ x ∉ (⋃ i, ⋃ c, range (T.curve i c) : Set T.Surface), 0 ≤ ψ x := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hT.notMem_curves_iff.1 hx
    by_cases hq : ∃ j, j ≠ F.μ ∧ ∃ q ∈ bandStrip, F.shearBand ν j q = x
    swap
    · have hs : F.chainSum ν c x = 0 := F.chainSum_eq_zero fun j hj => by
        rw [bandWeight, dif_neg fun h => hq ⟨j, fun e => hj (e ▸ hcμ), h⟩]
      linarith [hpos x hx, hval x h1 h2 h3]
    obtain ⟨j, hj, ⟨s, y⟩, hsy, rfl⟩ := hq
    have hy0 : y ≠ 0 := fun h => h2 (h ▸ hT.shearBand_zero_mem hj s)
    set y' : ℝ := if 0 < y then 9 / 10 else -(9 / 10) with hy'
    have hy's : (s, y') ∈ bandStrip := ⟨mem_univ _, by rw [hy']; split_ifs <;> norm_num⟩
    have hside : ∀ z ∈ uIcc y y', (s, z) ∈ bandStrip ∧ z ≠ 0 := fun z hz => by
      rcases hy0.lt_or_gt with h | h
      · rw [hy', if_neg h.not_gt, mem_uIcc] at hz
        refine ⟨⟨mem_univ _, ?_⟩, ?_⟩
        · rcases hz with hz | hz <;> constructor <;> linarith [hsy.2.1]
        · intro e; rcases hz with hz | hz <;> linarith
      · rw [hy', if_pos h, mem_uIcc] at hz
        refine ⟨⟨mem_univ _, ?_⟩, ?_⟩
        · rcases hz with hz | hz <;> constructor <;> linarith [hsy.2.2]
        · intro e; rcases hz with hz | hz <;> linarith
    set seg : Set T.Surface := (fun z => F.shearBand ν j (s, z)) '' uIcc y y'
    have hseg : seg ⊆ (circleSet F.lower ∪ circleSet (T.curve 1))ᶜ := by
      rintro _ ⟨z, hz, rfl⟩ (h | h)
      · exact F.shearBand_notMem_lower hT.small hsy (hside z hz).1 h1 h
      · exact (hside z hz).2 (hT.snd_eq_zero hj (hside z hz).1 h)
    rw [eq_of_continuousOn_of_isPreconnected hψ.continuousOn
      (isPreconnected_uIcc.image _ (((hG.continuous j).comp
        (continuous_const.prodMk continuous_id)).continuousOn)) hseg
      (x := F.shearBand ν j (s, y)) (y := F.shearBand ν j (s, y')) ⟨y, left_mem_uIcc, rfl⟩
      ⟨y', right_mem_uIcc, rfl⟩]
    have hb : |F.coreHeight ν j s| ≤ 1 / 2 := by
      have := Isotopy.abs_wave_le ν s
      simp only [coreHeight, midHeight, if_neg hj, abs_neg, abs_mul, abs_two]
      linarith [hT.small]
    have hend : F.shearBand ν j (s, y') ∉ circleSet F.core := fun h => by
      rw [← F.bandGraph_coreHeight, hG.mem_bandGraph_iff
        (fun j => (F.coreHeight_spec hT.small j).2.1)
        (fun j => (F.coreHeight_spec hT.small j).2.2) hy's] at h
      obtain ⟨b1, b2⟩ := abs_le.1 hb
      simp only [hy'] at h
      split_ifs at h <;> linarith
    have hmem := hseg ⟨y', right_mem_uIcc, rfl⟩
    have hs : F.chainSum ν c (F.shearBand ν j (s, y')) = 0 := by
      rw [F.chainSum_apply hT.small c hy's, graphWeight]
      obtain ⟨b1, b2⟩ := abs_le.1 hb
      simp only [hy']
      split_ifs <;> simp <;> linarith
    have := hval _ (fun h => hmem (Or.inl h)) (fun h => hmem (Or.inr h)) hend
    linarith [hpos _ (hT.notMem_curves_iff.2
      ⟨fun h => hmem (Or.inl h), fun h => hmem (Or.inr h), hend⟩)]
  have hψpos : ∀ x ∈ univ \ (circleSet F.lower ∪ circleSet (T.curve 1)), 0 ≤ ψ x := by
    intro x hx
    have hev := (hψ.continuousOn.continuousAt (hAo.mem_nhds hx.2)).eventually_mem
      ((isOpen_discrete {ψ x}).mem_nhds rfl)
    obtain ⟨y, hy, hyc⟩ := mem_closure_iff_nhds.1 (hdense x) _ hev
    exact (show ψ y = ψ x from hy) ▸ hgood y hyc
  have hψz : ∀ y ∈ range fun _ : Fin 1 => F.zPoint, ψ y = 0 := by
    rintro _ ⟨m, rfl⟩
    change ψ F.zPoint = 0
    have h1 : F.zPoint ∉ circleSet F.lower := F.notMem_lower (by norm_num)
    have h2 : F.zPoint ∉ circleSet (T.curve 1) := hT.segment _ (by norm_num)
    have hs : F.chainSum ν c F.zPoint = 0 := F.chainSum_eq_zero fun j hj => by
      rw [bandWeight, dif_neg]
      rintro ⟨q, hq, h⟩
      obtain rfl := F.band_disjoint j F.μ _ _ (F.abs_midHeight_add_lt hT.small j hq) (by norm_num) h
      exact hj hcμ
    linarith [hval _ h1 h2 (F.notMem_core (by norm_num) (by norm_num))]
  have hψ0 := hadm ψ (isPeriodicDomain_of_isSplit hψ hψz) hψpos
  -- each chain takes both signs
  have hc : ∀ j, c j = 0 := by
    intro j
    rcases eq_or_ne j F.μ with rfl | hj
    · exact hcμ
    have hbox : ∀ θ₀ y₀ : ℝ, y₀ ∈ Ioo (-1 : ℝ) 1 → y₀ ≠ 0 → y₀ ≠ F.coreHeight ν j θ₀ →
        0 ≤ c j * graphWeight (F.coreHeight ν j θ₀) y₀ := by
      intro θ₀ y₀ hy hy0 hne
      have hev : ∀ᶠ r : ℝ × ℝ in 𝓝 (θ₀, y₀), r ∈ bandStrip ∧
          graphWeight (F.coreHeight ν j r.1) r.2 = graphWeight (F.coreHeight ν j θ₀) y₀ := by
        have key : ∀ g : ℝ → ℝ, Continuous g → y₀ ≠ g θ₀ →
            ∀ᶠ r : ℝ × ℝ in 𝓝 (θ₀, y₀), (r.2 < g r.1 ↔ y₀ < g θ₀) := fun g hg hne => by
          rcases hne.lt_or_gt with h | h
          · filter_upwards [(isOpen_lt continuous_snd (hg.comp continuous_fst)).mem_nhds
              (show (θ₀, y₀) ∈ {r : ℝ × ℝ | r.2 < g r.1} from h)] with r hr
            exact iff_of_true hr h
          · filter_upwards [(isOpen_lt (hg.comp continuous_fst) continuous_snd).mem_nhds
              (show (θ₀, y₀) ∈ {r : ℝ × ℝ | g r.1 < r.2} from h)] with r hr
            exact iff_of_false (not_lt.2 (le_of_lt hr)) h.asymm
        filter_upwards [(isOpen_univ.prod isOpen_Ioo).eventually_mem
          (show (θ₀, y₀) ∈ bandStrip from ⟨mem_univ _, hy⟩),
          key _ (F.coreHeight_spec hT.small j).1 hne, key (fun _ => 0) continuous_const hy0]
          with r h1 h2 h3
        exact ⟨h1, by simp only [graphWeight, h2, h3]⟩
      obtain ⟨V, hV, hVo, hqV⟩ := eventually_nhds_iff.1 hev
      obtain ⟨_, ⟨r, hr, rfl⟩, hrc⟩ := hdense.inter_open_nonempty _
        (hG.isOpen_image j V hVo fun r hr => (hV r hr).1) ⟨_, (θ₀, y₀), hqV, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hT.notMem_curves_iff.1 hrc
      have h := hpos _ hrc
      rw [hval _ h1 h2 h3, hψ0 _ ⟨mem_univ _, fun e => e.elim h1 h2⟩, zero_add,
        F.chainSum_apply hT.small c (hV r hr).1, (hV r hr).2] at h
      exact h
    obtain ⟨θ₁, hθ₁⟩ : ∃ θ, 0 < Isotopy.wave ν θ := by
      by_contra! h
      have key : ∀ θ, Isotopy.wave ν θ = 0 := fun θ => le_antisymm (h θ) (by
        linarith [h (θ + π), Isotopy.wave_add_pi ν θ])
      exact hT.ne (Prod.ext (by simpa [Isotopy.wave] using key (π / 2))
        (by simpa [Isotopy.wave] using key 0))
    have hπ := Isotopy.wave_add_pi ν θ₁
    have hw := abs_le.1 ((Isotopy.abs_wave_le ν θ₁).trans hT.small)
    have hh : ∀ θ, F.coreHeight ν j θ = -(2 * Isotopy.wave ν θ) := fun θ => by
      simp [coreHeight, midHeight, hj]
    have e1 := hbox θ₁ (-Isotopy.wave ν θ₁) ⟨by linarith, by linarith⟩ (by linarith)
      (by rw [hh]; linarith)
    have e2 := hbox (θ₁ + π) (Isotopy.wave ν θ₁) ⟨by linarith, by linarith⟩ (by linarith)
      (by rw [hh]; linarith)
    rw [hh, graphWeight] at e1 e2
    rw [hπ] at e2
    rw [if_neg (by linarith), if_pos (by linarith)] at e1
    rw [if_pos (by linarith), if_neg (by linarith)] at e2
    linarith
  intro p hp
  obtain ⟨h1, h2, h3⟩ := hT.notMem_curves_iff.1 hp
  rw [hval p h1 h2 h3, hψ0 p ⟨mem_univ _, fun e => e.elim h1 h2⟩,
    F.chainSum_eq_zero fun j hj => absurd (hc j) hj, add_zero]

/-- **Periodic classes.**  At every common point of the middle family and the cores there are
classes of index zero that vanish at both basepoints, with any jumps across the translates and
none across the curve beside them. -/
theorem IsTranslateTriple.exists_periodicClass [Nonempty T.Surface]
    {y : SymmetricProductSpace T.Surface T.d}
    (hy : y ∈ torus (range ∘ T.curve 1) ∩ torus (range ∘ F.core))
    {n : Fin T.d → ℤ} (hμ : n F.μ = 0) :
    ∃ (φ : WhitneyClass (torus (range ∘ T.curve 1)) (torus (range ∘ F.core)) y y)
      (g : T.Surface → ℤ), IsMaslovIndex (range ∘ T.curve 1) (range ∘ F.core) φ 0 ∧
      FloerAnalysis.IsDomain (range ∘ T.curve 1) (range ∘
          F.core) φ g ∧ g F.wPoint = 0 ∧ g F.zPoint = 0 ∧
      ∀ k θ, (∀ j, T.curve 1 k (Circle.exp θ) ∉ range (F.core j)) →
        HasJump g (T.curve 1 k) θ (n k) := by
  classical
  set G : {j : Fin T.d // j ≠ F.μ} → ℝ × ℝ → T.Surface := fun i p => F.band i.1 (p.1, 3 / 4 * p.2)
  have hG : Isotopy.IsBandFamily (∅ : Set T.Surface) G :=
    ⟨fun i => isBand_scale (F.isBand i.1) (by norm_num) (by norm_num),
      fun i j p q hp hq e => Subtype.ext (F.band_disjoint i.1 j.1 _ _
        (abs_mul_lt (by norm_num) (by norm_num) hp) (abs_mul_lt (by norm_num) (by norm_num) hq) e),
      fun _ _ _ => notMem_empty _⟩
  set v : ℝ × ℝ := (4 / 3 : ℝ) • ν
  have hwave : ∀ s, 3 / 4 * Isotopy.wave v s = Isotopy.wave ν s := fun s => by
    simp [v, Isotopy.wave]
    ring
  have hsmall : |v.1| + |v.2| < 1 := by
    simp only [v, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]
    norm_num
    linarith [hT.small]
  have hsmall0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hb : CurveFamily.IsCurveFamily (T.curve 1) := T.isCurveFamily_curve 1
  have hcross : CurveFamily.Crosses (T.curve 1) F.core := fun k l s u he =>
    hT.core ▸ T.transverse 1 2 (by decide) k l s u (hT.core.symm ▸ he)
  obtain ⟨φ, g, hg, hφ, hout, hjump, -⟩ := hG.exists_periodicClass_of_bands
    (v := v) (v' := 0) hsmall hsmall0 hb F.isCurveFamily_core hcross
    (e := Subtype.val) Subtype.val_injective
    (fun i => funext fun u => by
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [hT.translate i.1 i.2, hG.bandCurve_exp hsmall]
      simp only [G, hwave])
    (fun i => funext fun u => by
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [F.core_exp, hG.bandCurve_exp hsmall0]
      simp [G, Isotopy.wave])
    (fun k hk i q hq => by
      obtain rfl : k = F.μ := not_not.1 fun h => hk ⟨⟨k, h⟩, rfl⟩
      rintro (⟨u, hu⟩ | ⟨u, hu⟩)
      · refine hT.band_only i.1 i.2 _ u ?_ hu
        show |3 / 4 * q.2| ≤ 3 / 4
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
        exact mul_le_of_le_one_right (by norm_num) hq.le
      · obtain ⟨s, -, hs⟩ := F.exists_core_eq F.μ u
        exact i.2 (F.band_disjoint i.1 F.μ _ (s, 0) (abs_mul_lt (by norm_num) (by norm_num) hq)
          (by simp) (hu.symm.trans hs)))
    hy.1 hy.2 n fun k hk => by
      obtain rfl : k = F.μ := not_not.1 fun h => hk ⟨⟨k, h⟩, rfl⟩
      exact hμ
  have hzero : ∀ r : ℝ, |r| ≤ 1 / 4 → r ≠ 0 → g (F.band F.μ (F.s₀, r)) = 0 := fun r hr hr0 => by
    refine hout _ ?_ fun i q hq e => i.2 (F.band_disjoint i.1 F.μ _ _
      (abs_mul_lt (by norm_num) (by norm_num) hq) (hr.trans_lt (by norm_num)) e)
    simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
    exact ⟨fun k h => hT.segment r hr (mem_iUnion.2 ⟨k, h⟩),
      fun k h => F.notMem_core (hr.trans_lt (by norm_num)) hr0 (mem_iUnion.2 ⟨k, h⟩)⟩
  exact ⟨φ, g, hφ, hg, hzero _ (by norm_num) (by norm_num), hzero _ (by norm_num) (by norm_num),
    hjump⟩

end WindingFrame

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
