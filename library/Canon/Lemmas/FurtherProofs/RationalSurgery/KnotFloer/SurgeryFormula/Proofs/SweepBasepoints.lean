/-
The basepoints of a sweep avoid the circles of its level.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelSetting
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepRow

/-!
# Basepoints of a sweep off the circles of a level

A circle of a level meets the row of the second basepoint in countably many points: in the band of
the meridian a curve of a system has there the heights of its strands, a lower circle its levels,
and the other members stay in the other bands.  The points of the band of a push beside the first
slot move along that row with their parameter, so some pair of them, as close to the slot as
wanted, is off all the circles and may be marked in the data of the level.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.LevelChains.countable_row`: the circles on the row.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.LevelChains.exists_notMem_circles`: the two points.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry.LevelChains

open FurtherProofs.RationalSurgery

variable {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K₀}
  {q : ℕ} {n : ℤ} {G : SurgeryGeometry T q n} {m a : ℕ} {r : ℤ} (C : G.LevelChains m a r)

/-- **The circles of a level meet the row** in a countable set of heights. -/
theorem countable_row : {s : ℝ | G.F.band G.F.μ (s, 1 / 4) ∈ C.circles}.Countable := by
  have h4 : |(1 / 4 : ℝ)| < 1 := by norm_num
  have hsys : ∀ {N : ℤ} {b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → G.S}
      {fam : Fin (G.t + 1) → Circle → G.S}, IsFractionalSystem T G.φT (level G.collar ∘ G.Φ) G.F
        G.a₀ G.δ₀ G.σ q N G.ε b η L γ → fam G.F.μ = γ →
      (∀ j ≠ G.F.μ, ∀ s, G.F.band G.F.μ (s, 1 / 4) ∉ range (fam j)) →
      {s : ℝ | G.F.band G.F.μ (s, 1 / 4) ∈ circleSet fam}.Countable := by
    intro N b η L γ fam E hfam hne
    refine (countable_range fun j => L j (1 / 4)).mono fun s hs => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hs
    rcases eq_or_ne j G.F.μ with rfl | hne'
    · obtain ⟨i, hi⟩ := (E.curve.band_mem_middle_iff E.strands E.frame E.injective
        (by norm_num)).1 (hfam ▸ hj)
      exact ⟨i, hi.symm⟩
    · exact absurd hj (hne j hne' s)
  have hwave : ∀ {v : ℝ × ℝ} {γ : Circle → G.S} {N : ℤ} {b η : ℝ} {L : ℤ → ℝ → ℝ},
      IsFractionalSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q N G.ε b η L γ →
      |v.1| + |v.2| ≤ 1 / 4 →
      {s : ℝ | G.F.band G.F.μ (s, 1 / 4) ∈ circleSet (waveFamily G.F v γ)}.Countable :=
    fun E hv => hsys E (waveFamily_self _ _) fun j hj s =>
      band_notMem_wave (hv.trans (by norm_num)) _ hj h4
  have hlow : {s : ℝ | G.F.band G.F.μ (s, 1 / 4) ∈ circleSet G.F.lower}.Countable := by
    refine (countable_iUnion fun j => countable_level G.F G.F.μ j).mono fun s hs => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hs
    exact mem_iUnion.2 ⟨j, ((G.F.isRadial G.F.μ).mem_iff j (s, 1 / 4) h4).1 hj⟩
  have hcore : {s : ℝ | G.F.band G.F.μ (s, 1 / 4) ∈ circleSet G.F.core}.Countable := by
    refine countable_empty.mono fun s hs => ?_
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hs
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    rw [G.F.core_exp] at hu
    obtain rfl := G.F.band_disjoint j G.F.μ _ _ (by simp) h4 hu
    have := ((G.F.isBand G.F.μ).injective (x, 0) (s, 1 / 4) (by simp) h4 hu).1
    norm_num at this
  have hshift : {s : ℝ | G.F.band G.F.μ (s, 1 / 4) ∈
      circleSet (shiftedFamily G.F G.φ G.γ)}.Countable := by
    refine hsys C.bottomSystem.first (shiftedFamily_self _ _) fun j hj s => ?_
    rintro ⟨u, hu⟩
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    rw [shiftedFamily_exp _ _ hj] at hu
    exact hj (G.F.band_disjoint j G.F.μ _ _
      (((shiftHeight_spec G.φ).2.2 x).trans_lt (by norm_num)) h4 hu)
  have hbridge : ∀ i ≤ a * q + 1, {s : ℝ | G.F.band G.F.μ (s, 1 / 4) ∈
      circleSet (waveFamily G.F (C.bridgeWave i) (C.bridgeCurve i))}.Countable := by
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · exact hwave (C.bridge.step i h).upper (C.bridge.step i h).waves.small'
    · exact hwave (C.bridge.step (a * q) (Nat.lt_succ_self _)).lower
        (C.bridge.step (a * q) (Nat.lt_succ_self _)).waves.small
  have hseam : ∀ k, ∀ p ≤ a * q + 1, {s : ℝ | G.F.band G.F.μ (s, 1 / 4) ∈
      circleSet (waveFamily G.F (C.seamWave k p) (C.seamCurve k p))}.Countable := by
    intro k p hp
    rcases Nat.lt_or_eq_of_le hp with h | rfl
    · exact hwave ((C.seam k).step p (Nat.lt_succ_iff.1 h)).lower
        ((C.seam k).step p (Nat.lt_succ_iff.1 h)).waves.small
    · exact hwave ((C.seam k).step (a * q) le_rfl).upper
        ((C.seam k).step (a * q) le_rfl).waves.small'
  refine ((((hlow.union hcore).union hshift).union
    ((to_countable (Iic (a * q + 1))).biUnion fun i hi => hbridge i hi)).union
    (countable_iUnion fun k =>
      (to_countable (Iic (a * q + 1))).biUnion fun p hp => hseam k p hp)).mono fun s hs => ?_
  rcases hs with (((hs | hs) | hs) | hs) | hs
  · exact Or.inl (Or.inl (Or.inl (Or.inl hs)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hs)))
  · exact Or.inl (Or.inl (Or.inr hs))
  · obtain ⟨i, hi, hs⟩ := mem_iUnion₂.1 hs
    exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, hi, hs⟩))
  · obtain ⟨k, hs⟩ := mem_iUnion.1 hs
    obtain ⟨p, hp, hs⟩ := mem_iUnion₂.1 hs
    exact Or.inr (mem_iUnion.2 ⟨k, mem_iUnion₂.2 ⟨p, hp, hs⟩⟩)

/-- **Two basepoints of a sweep off the circles of the level**, as close to the first slot as
wanted, if the band of the push follows the row there. -/
theorem exists_notMem_circles {m' a' : ℕ} {c φ ρ ρ' : ℝ} {γ δ : Circle → G.S} {ε b η : ℝ}
    {Gb : ℝ × ℝ → G.S}
    (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m' a' ε b c η φ γ δ)
    (hG : IsCurveBand T (level G.collar ∘ G.Φ) q
      (stackedLevel (n + q * m') G.a₀ G.δ₀ (angleStrands G.σ (twistLevel q n m' a' ε (b + c)))) ρ'
      Gb)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hrow : ∀ v : ℝ, v ≠ 0 → |v| ≤ ρ →
      ∃ s, Gb (windowParam G.a₀ G.δ₀ q 0 (1 / 4), v) = G.F.band G.F.μ (s, 1 / 4)) :
    ∃ v ∈ Ioc 0 ρ, ∀ p ∈ ({Gb (windowParam G.a₀ G.δ₀ q 0 (1 / 4), v),
      Gb (windowParam G.a₀ G.δ₀ q 0 (1 / 4), -v)} : Set G.S), p ∉ C.circles := by
  set f : ℝ × ℤ → ℝ := fun x => (G.σ (x.1, 1 / 4) -
    G.σ (twistLevel q n m' a' ε (b + c) ((n + q * m') * 0) (1 / 4), 1 / 4) - x.2 * (2 * π)) / ρ'
  set bad : Set ℝ := f '' ({s | G.F.band G.F.μ (s, 1 / 4) ∈ C.circles} ×ˢ univ) with hbad
  have hcount : bad.Countable := (C.countable_row.prod countable_univ).image f
  have hmem : ∀ v : ℝ, v ≠ 0 → |v| ≤ ρ →
      Gb (windowParam G.a₀ G.δ₀ q 0 (1 / 4), v) ∈ C.circles → v ∈ bad := by
    intro v hv0 hv hm
    obtain ⟨s, hs⟩ := hrow v hv0 hv
    obtain ⟨l, hl⟩ := (D.band_eq_windowParam_iff hG (hv.trans_lt hρ.2) 0).1 hs
    refine ⟨(s, l), ⟨show G.F.band G.F.μ (s, 1 / 4) ∈ C.circles from hs ▸ hm, mem_univ _⟩, ?_⟩
    show (G.σ (s, 1 / 4) - _ - l * (2 * π)) / ρ' = v
    rw [hl, div_eq_iff hG.pos.ne']
    ring
  have hneg : ((fun v => -v) ⁻¹' bad).Countable := hcount.preimage neg_injective
  obtain ⟨v, hv, hv'⟩ := ((hcount.union hneg).dense_compl ℝ).inter_open_nonempty (Ioo 0 ρ)
    isOpen_Ioo (nonempty_Ioo.2 hρ.1)
  have habs : |v| ≤ ρ := by rw [abs_of_pos hv.1]; exact hv.2.le
  refine ⟨v, Ioo_subset_Ioc_self hv, ?_⟩
  rintro p (rfl | rfl) h
  · exact hv' (Or.inl (hmem v hv.1.ne' habs h))
  · exact hv' (Or.inr (hmem (-v) (neg_ne_zero.2 hv.1.ne') (by rwa [abs_neg]) h))

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry.LevelChains

end
