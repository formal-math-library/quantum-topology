/-
The lower circles and three families of waves.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.DegreeRelation
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductFamilies
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedClosure

/-!
# Quadruples of waves

Three families, each of one wave over the cores of the tunnels and one curve in place of the
meridian, are in general position with the lower circles when the curves are, the waves are
different and no crossing of two waves is on a lower circle or on the third wave.  They are then
a quadruple about every basepoint off them.  A multi-periodic domain has one jump along each of
the curves, and the jumps along the three curves weighted by the degrees of the map of the frame
sum to zero, since the map is constant on the lower circles and has degree zero on the waves.

## Main definitions

* `KnotFloer.SurgeryFormula.waveFamilies`: the four families.
* `KnotFloer.SurgeryFormula.IsWaveQuadruple`: their position, with the quadruple
  `IsWaveQuadruple.diagram`.

## Main results

* `KnotFloer.SurgeryFormula.IsWaveQuadruple.exists_hasJump`,
  `IsWaveQuadruple.sum_jump_mul_degree`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy (wave periodic_wave abs_wave_le contDiff_wave)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : WindingFrame S (t + 1)}
  {v : Fin 3 → ℝ × ℝ} {γ : Fin 3 → Circle → S}

/-- The lower circles and three families of waves. -/
def waveFamilies (F : WindingFrame S (t + 1)) (v : Fin 3 → ℝ × ℝ) (γ : Fin 3 → Circle → S) :
    Fin 4 → Fin (t + 1) → Circle → S :=
  Fin.cons F.lower fun i => waveFamily F (v i) (γ i)

/-- The lower circles come first. -/
theorem waveFamilies_zero : waveFamilies F v γ 0 = F.lower :=
  rfl

/-- Then the three families. -/
theorem waveFamilies_succ (i : Fin 3) :
    waveFamilies F v γ i.succ = waveFamily F (v i) (γ i) :=
  rfl

/-- *Three families of waves in general position* with each other and the lower circles, none
disconnecting the surface. -/
structure IsWaveQuadruple (F : WindingFrame S (t + 1)) (v : Fin 3 → ℝ × ℝ)
    (γ : Fin 3 → Circle → S) : Prop where
  /-- The waves are small. -/
  small : ∀ i, |(v i).1| + |(v i).2| ≤ 1 / 4
  /-- They are different. -/
  injective : Injective v
  /-- The curves are embedded. -/
  smooth : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i)
  /-- They keep out of the tunnels. -/
  misses : ∀ i, MissesTunnels F (γ i)
  /-- They cross each other. -/
  crosses : ∀ i j, i ≠ j → ∀ u w, γ i u = γ j w →
    ((starRingEnd ℂ) (velocity (γ i) u) * velocity (γ j) w).im ≠ 0
  /-- They cross the lower circles. -/
  crosses_lower : ∀ i k u w, F.lower k u = γ i w →
    ((starRingEnd ℂ) (velocity (F.lower k) u) * velocity (γ i) w).im ≠ 0
  /-- A crossing of two waves is off the lower circles. -/
  wave_level : ∀ i j, i ≠ j → ∀ l, l ≠ F.μ → ∀ s, wave (v i) s = wave (v j) s →
    ∀ k, s ∉ F.level l k
  /-- The three waves have no common point. -/
  wave_three : ∀ s, ¬(wave (v 0) s = wave (v 1) s ∧ wave (v 1) s = wave (v 2) s)
  /-- A crossing of two curves is off the lower circles. -/
  curve_lower : ∀ i j, i ≠ j → ∀ u w, γ i u = γ j w → γ i u ∉ circleSet F.lower
  /-- The three curves have no common point. -/
  curve_three : range (γ 0) ∩ range (γ 1) ∩ range (γ 2) = ∅
  /-- No family disconnects the surface. -/
  preconnected : ∀ i, IsPreconnected (circleSet (waveFamily F (v i) (γ i)))ᶜ

namespace IsWaveQuadruple

variable (W : IsWaveQuadruple F v γ)

include W

/-- The waves are at most a half. -/
theorem small_half (i : Fin 3) : |(v i).1| + |(v i).2| ≤ 1 / 2 :=
  (W.small i).trans (by norm_num)

/-- The crossings of two of the three families are off the lower circles and the third. -/
theorem inter_cases {i j : Fin 3} (hij : i ≠ j) {l l' : Fin (t + 1)} {u w : Circle}
    (he : waveFamily F (v i) (γ i) l u = waveFamily F (v j) (γ j) l' w) :
    waveFamily F (v i) (γ i) l u ∉ circleSet F.lower ∧ ∀ o, o ≠ i → o ≠ j →
      waveFamily F (v i) (γ i) l u ∉ circleSet (waveFamily F (v o) (γ o)) := by
  obtain ⟨rfl, h⟩ := waveFamily_cases (W.small_half i) (W.small_half j) (W.misses i) (W.misses j) he
  rcases h with ⟨hl, s, rfl, -, hs⟩ | ⟨rfl, hγ⟩
  · rw [waveFamily_exp _ _ hl]
    have h1 : |wave (v i) s| < 1 :=
      ((abs_wave_le _ s).trans (W.small i)).trans_lt (by norm_num)
    refine ⟨fun hm => ?_, fun o hi hj hm => ?_⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      exact W.wave_level i j hij l hl s hs k (((F.isRadial l).mem_iff k (s, _) h1).1 hk)
    · obtain ⟨r, x, hx⟩ := mem_iUnion.1 hm
      rw [← waveFamily_exp (v i) (γ i) hl] at hx
      obtain ⟨rfl, h⟩ :=
        waveFamily_cases (W.small_half i) (W.small_half o) (W.misses i) (W.misses o) hx.symm
      rcases h with ⟨-, s', hs', -, he'⟩ | ⟨hμ, -⟩
      swap
      · exact hl hμ
      obtain ⟨n, rfl⟩ := Circle.exp_eq_exp.1 hs'
      rw [(periodic_wave _).int_mul, (periodic_wave _).int_mul] at hs
      have hall : ∀ a b, wave (v a) s' = wave (v b) s' := by
        have : ∀ a, wave (v a) s' = wave (v i) s' := fun a => by
          rcases (by decide : ∀ a i j o : Fin 3, i ≠ j → o ≠ i → o ≠ j →
            a = i ∨ a = j ∨ a = o) a i j o hij hi hj with rfl | rfl | rfl
          exacts [rfl, hs.symm, he'.symm]
        exact fun a b => (this a).trans (this b).symm
      exact W.wave_three s' ⟨hall 0 1, hall 1 2⟩
  · rw [waveFamily_self]
    refine ⟨W.curve_lower i j hij u w hγ, fun o hi hj hm => ?_⟩
    obtain ⟨r, x, hx⟩ := mem_iUnion.1 hm
    rcases eq_or_ne r F.μ with rfl | hr
    · rw [waveFamily_self] at hx
      have hall : ∀ a, γ i u ∈ range (γ a) := fun a => by
        rcases (by decide : ∀ a i j o : Fin 3, i ≠ j → o ≠ i → o ≠ j →
          a = i ∨ a = j ∨ a = o) a i j o hij hi hj with rfl | rfl | rfl
        exacts [mem_range_self u, ⟨w, hγ.symm⟩, ⟨x, hx⟩]
      exact W.curve_three.subset ⟨⟨hall 0, hall 1⟩, hall 2⟩
    · obtain ⟨s', rfl⟩ := Circle.exp_surjective x
      rw [waveFamily_exp _ _ hr] at hx
      exact W.misses i r hr _ ((abs_wave_le _ s').trans (W.small_half o)) u hx

variable [RiemannSurface S]

/-- The four families are curve families. -/
theorem isCurveFamily (i : Fin 4) : CurveFamily.IsCurveFamily (waveFamilies F v γ i) := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  exacts [F.isCurveFamily_lower,
    isCurveFamily_waveFamily (W.small_half i) (W.smooth i) (W.misses i)]

/-- The families are closed. -/
theorem isClosed_families : IsClosed (⋃ i, circleSet (waveFamilies F v γ i)) :=
  isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun k =>
    (isCompact_range ((W.isCurveFamily i).continuous k)).isClosed

/-- Two families cross. -/
theorem crosses_families (i j : Fin 4) (hij : i ≠ j) :
    CurveFamily.Crosses (waveFamilies F v γ i) (waveFamilies F v γ j) := by
  have hs : ∀ {a b : Fin (t + 1) → Circle → S}, CurveFamily.Crosses a b →
      CurveFamily.Crosses b a := fun h i j u v e hne => h j i v u e.symm <| by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hne ⊢
    linarith
  have h0 : ∀ i : Fin 3, CurveFamily.Crosses F.lower (waveFamily F (v i) (γ i)) := fun i =>
    crosses_lower_waveFamily ((W.small i).trans_lt (by norm_num)) (W.crosses_lower i)
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · exact absurd rfl hij
  · exact h0 j
  · exact hs (h0 i)
  · have h : i ≠ j := fun e => hij (congrArg Fin.succ e)
    exact crosses_waveFamily (W.small_half i) (W.small_half j) (W.injective.ne h) (W.misses i)
      (W.misses j) (W.crosses i j h)

omit [RiemannSurface S] in
/-- No point is on three of the families. -/
theorem disjoint_three {i j l : Fin 4} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    circleSet (waveFamilies F v γ i) ∩ circleSet (waveFamilies F v γ j) ∩
      circleSet (waveFamilies F v γ l) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  -- two of the three are among the waves
  obtain ⟨a, b, o, hab, hao, hbo, h⟩ := (by decide : ∀ i j l : Fin 4, i ≠ j → j ≠ l → i ≠ l →
    ∃ (a b : Fin 3) (o : Fin 4), a ≠ b ∧ a.succ ≠ o ∧ b.succ ≠ o ∧
      ∀ k, k = a.succ ∨ k = b.succ ∨ k = o → k = i ∨ k = j ∨ k = l) i j l hij hjl hil
  have hmem : ∀ k, k = a.succ ∨ k = b.succ ∨ k = o →
      x ∈ circleSet (waveFamilies F v γ k) := fun k hk => by
    rcases h k hk with rfl | rfl | rfl
    exacts [hx.1.1, hx.1.2, hx.2]
  obtain ⟨r, u, rfl⟩ := mem_iUnion.1 (hmem a.succ (Or.inl rfl))
  obtain ⟨r', w, hw⟩ := mem_iUnion.1 (hmem b.succ (Or.inr (Or.inl rfl)))
  obtain ⟨hlow, hthird⟩ := W.inter_cases hab hw.symm
  have ho := hmem o (Or.inr (Or.inr rfl))
  rcases Fin.eq_zero_or_eq_succ o with rfl | ⟨o, rfl⟩
  · exact hlow ho
  · exact hthird o (fun e => hao (congrArg Fin.succ e.symm))
      (fun e => hbo (congrArg Fin.succ e.symm)) ho

/-- **The quadruple** about a basepoint off the four families. -/
def diagram [Nonempty S] (x : S) (hx : ∀ i, x ∉ circleSet (waveFamilies F v γ i)) :
    MultiDiagram 4 where
  two_le := by norm_num
  genus := t + 1
  k := 1
  d := t + 1
  d_add_one := rfl
  d_pos := Nat.succ_pos t
  Surface := S
  isOfType := F.isOfType
  curve := waveFamilies F v γ
  w := fun _ => x
  curve_isSmoothEmbedding := fun i => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    exacts [F.lower_isSmoothEmbedding,
      isSmoothEmbedding_waveFamily ((W.small i).trans_lt (by norm_num)) (W.smooth i)]
  curve_disjoint := fun i => (W.isCurveFamily i).disjoint
  transverse := fun i j hij m₀ m₁ s u he => W.crosses_families i j hij m₀ m₁ s u he
  no_triple_point := fun i j l hij hjl hil m₀ m₁ m₂ =>
    eq_empty_of_forall_notMem fun y hy => (W.disjoint_three hij hjl hil).subset
      ⟨⟨mem_iUnion.2 ⟨m₀, hy.1.1⟩, mem_iUnion.2 ⟨m₁, hy.1.2⟩⟩, mem_iUnion.2 ⟨m₂, hy.2⟩⟩
  w_injective := fun _ _ _ => Subsingleton.elim _ _
  w_notMem := fun _ i => hx i
  component := by
    intro i y hy
    refine ⟨0, ?_, fun m _ => Subsingleton.elim _ _⟩
    have hC : IsPreconnected (circleSet (waveFamilies F v γ i))ᶜ := by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      exacts [F.lower_isPreconnected, W.preconnected i]
    exact hC.subset_connectedComponentIn hy subset_rfl (hx i)

variable [Nonempty S] {x : S} {hx : ∀ i, x ∉ circleSet (waveFamilies F v γ i)} {f : S → ℤ}
  (hf : (W.diagram x hx).IsMultiPeriodicDomain f)

include hf

/-- A multi-periodic domain is constant on the regions of the four families. -/
theorem apply_eq_of_mem_component :
    ∀ u ∈ (⋃ i, circleSet (waveFamilies F v γ i))ᶜ,
      ∀ w ∈ connectedComponentIn (⋃ i, circleSet (waveFamilies F v γ i))ᶜ u, f w = f u := by
  have hset : (univ \ ((⋃ k, range ((W.diagram x hx).curve 0 k)) ∪
      ⋃ j ∈ {j : Fin 4 | j ≠ 0}, ⋃ k, range ((W.diagram x hx).curve j k))) =
      (⋃ i, circleSet (waveFamilies F v γ i))ᶜ := by
    ext u
    refine ⟨fun hu hm => ?_, fun hu => ⟨trivial, fun hm => hu ?_⟩⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      rcases eq_or_ne i 0 with rfl | hne
      exacts [hu.2 (Or.inl hi), hu.2 (Or.inr (mem_biUnion hne hi))]
    · rcases hm with hm | hm
      · exact mem_iUnion.2 ⟨0, hm⟩
      · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hm
        exact mem_iUnion.2 ⟨i, hi⟩
  intro u hu w hw
  exact (hf 0).1 u (hset ▸ hu) w (hset ▸ hw)

/-- One jump along a member of a family. -/
theorem exists_hasJump (i : Fin 4) (k : Fin (t + 1)) :
    ∃ M : ℤ, ∀ y, waveFamilies F v γ i k (Circle.exp y) ∉
        ⋃ j ∈ {j : Fin 4 | j ≠ i}, circleSet (waveFamilies F v γ j) →
      HasJump f (waveFamilies F v γ i k) y M := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  refine exists_hasJump_of_isSplit (W.isCurveFamily i)
    ((toFinite _).isClosed_biUnion fun j _ => isClosed_iUnion_of_finite fun k =>
      (isCompact_range ((W.isCurveFamily j).continuous k)).isClosed) ?_ (hf.isSplit i) k
  rw [inter_iUnion₂]
  exact (toFinite _).biUnion fun l hl => (W.diagram x hx).finite_inter (Ne.symm hl)

/-- One jump along each of the three curves. -/
theorem exists_hasJump_curve (i : Fin 3) :
    ∃ M : ℤ, ∀ y, γ i (Circle.exp y) ∉
        ⋃ j ∈ {j : Fin 4 | j ≠ i.succ}, circleSet (waveFamilies F v γ j) →
      HasJump f (γ i) y M := by
  obtain ⟨M, hM⟩ := W.exists_hasJump hf i.succ F.μ
  rw [waveFamilies_succ, waveFamily_self] at hM
  exact ⟨M, hM⟩

/-- **The degree relation**: the jumps along the three curves weighted by the degrees of the map
of the frame sum to zero. -/
theorem sum_jump_mul_degree {A : Fin 3 → ℤ}
    (hA : ∀ i y, γ i (Circle.exp y) ∉
        ⋃ j ∈ {j : Fin 4 | j ≠ i.succ}, circleSet (waveFamilies F v γ j) →
      HasJump f (γ i) y (A i))
    {H : Fin 3 → ℝ → ℝ} (hH : ∀ i, IsCircleLift F.map (γ i) (H i)) {n : Fin 3 → ℤ}
    (hn : ∀ i y, H i (y + 2 * π) = H i y + n i * (2 * π)) : ∑ i, A i * n i = 0 := by
  classical
  have := F.isOfType.compactSpace
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨M, hM⟩ := exists_isBandLifts F
  choose B hB using W.exists_hasJump hf
  set lifts : Fin 4 → Fin (t + 1) → ℝ → ℝ := Fin.cons (fun _ _ => 0)
    (fun i k y => if k = F.μ then H i y else M k (y, wave (v i) y)) with hlifts
  set deg : Fin 4 → Fin (t + 1) → ℤ := Fin.cons (fun _ => 0)
    (fun i k => if k = F.μ then n i else 0) with hdeg
  set J : Fin 4 → Fin (t + 1) → ℤ := Fin.cons (fun k => B 0 k)
    (fun i k => if k = F.μ then A i else B i.succ k) with hJ
  have key := sum_jump_mul_degree_eq_zero (c := waveFamilies F v γ) W.isCurveFamily
    (fun i j hij k l => ((W.diagram x hx).finite_inter hij).subset
      (inter_subset_inter (subset_iUnion (fun k => range (waveFamilies F v γ i k)) k)
        (subset_iUnion (fun k => range (waveFamilies F v γ j k)) l)))
    (f := f) (fun p hp => HS.eventually_eq_of_components W.isClosed_families
      (W.apply_eq_of_mem_component hf) hp)
    (A := J) (fun i k y hy => ?_) F.map (H := lifts) (fun i k => ?_) (n := deg)
    (fun i k y => ?_)
  · rw [Fin.sum_univ_succ] at key
    simpa [hJ, hdeg] using key
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · simpa [hJ] using hB 0 k y hy
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [waveFamilies_succ, waveFamily_self] at hy ⊢
      simpa [hJ] using hA i y hy
    · simpa [hJ, hk] using hB i.succ k y hy
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · refine ⟨by simpa [hlifts] using continuous_const, fun y => ?_⟩
      simp [hlifts, waveFamilies_zero, F.map_lower]
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [waveFamilies_succ, waveFamily_self]
      simpa [hlifts] using hH i
    · refine ⟨?_, fun y => ?_⟩
      · simp only [hlifts, Fin.cons_succ, hk, if_false]
        exact (hM.continuous k).comp (continuous_id.prodMk (contDiff_wave (v i)).continuous)
      · simp [hlifts, hk, waveFamilies_succ, waveFamily_exp _ _ hk, hM.lift]
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · simp [hlifts, hdeg]
    rcases eq_or_ne k F.μ with rfl | hk
    · simpa [hlifts, hdeg] using hn i y
    · simp [hlifts, hdeg, hk, periodic_wave (v i) y, hM.period]

end IsWaveQuadruple

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
