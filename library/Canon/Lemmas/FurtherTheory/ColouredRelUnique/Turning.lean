/-
The velocities on the edge of a family of arcs of the plane have a continuous logarithm.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The turning of the two ends of a family of arcs

A family `G (u, ·)`, `u ∈ [0, 1]`, of paths of the plane is given on `[a, b]`; the first and the
last one are injective and immersed, all of them are immersed at `a` and at `b`, and none returns
to one of its two ends.  Then the velocity, restricted to the edge of the square `[0, 1] × [a, b]`,
has a continuous logarithm.  Indeed the mean velocities between two times `s ≤ t` do not vanish
on the contractible set made of the two triangles of the times at `u = 0, 1` and of the pairs
with `s = a` or `t = b` at every `u`, and the edge of the square lies in it as diagonal.

## Main results

* `FurtherTheory.ColouredRelUnique.hasLogOn_velocity`.
-/

open Set ContinuousLog
open scoped Interval

noncomputable section

namespace FurtherTheory.ColouredRelUnique

/-- **The velocity on the edge has a logarithm.** -/
theorem hasLogOn_velocity {a b : ℝ} (hab : a < b) {G V : ℝ × ℝ → ℂ}
    (hV : ContinuousOn V (Icc 0 1 ×ˢ Icc a b))
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a b,
      HasDerivWithinAt (fun r => G (u, r)) (V (u, s)) (Icc a b) s)
    (h0 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, q.1 = 0 ∨ q.1 = 1 ∨ q.2 = a ∨ q.2 = b → V q ≠ 0)
    (hi : ∀ u ∈ ({0, 1} : Set ℝ), InjOn (fun r => G (u, r)) (Icc a b))
    (hl : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc a b, G (u, s) ≠ G (u, a))
    (hr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ico a b, G (u, s) ≠ G (u, b)) :
    HasLogOn V {q ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b | q.1 = 0 ∨ q.1 = 1 ∨ q.2 = a ∨ q.2 = b} := by
  let I : Set ℝ := Icc 0 1
  let W : ℝ × ℝ → ℂ := fun q =>
    V ((projIcc 0 1 zero_le_one q.1 : ℝ), (projIcc a b hab.le q.2 : ℝ))
  have hW : Continuous W :=
    hV.comp_continuous (by fun_prop) fun q => ⟨(projIcc 0 1 zero_le_one q.1).2,
      (projIcc a b hab.le q.2).2⟩
  have hWV : ∀ u ∈ I, ∀ s ∈ Icc a b, W (u, s) = V (u, s) := fun u hu s hs => by
    simp [W, projIcc_of_mem _ hu, projIcc_of_mem _ hs]
  let M : ℝ × ℝ × ℝ → ℂ := fun p =>
    ∫ θ in (0 : ℝ)..1, W (p.1, p.2.1 + θ * (p.2.2 - p.2.1))
  have hM : Continuous M :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ × ℝ) θ => W (p.1, p.2.1 + θ * (p.2.2 - p.2.1)))
      (hW.comp (f := fun q : (ℝ × ℝ × ℝ) × ℝ => (q.1.1, q.1.2.1 + q.2 * (q.1.2.2 - q.1.2.1)))
        (by fun_prop)) 0 1
  have hMdiag : ∀ u ∈ I, ∀ s ∈ Icc a b, M (u, s, s) = V (u, s) := fun u hu s hs => by
    simp [M, hWV u hu s hs]
  have hMsub : ∀ u ∈ I, ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      (t - s) • M (u, s, t) = G (u, t) - G (u, s) := by
    intro u hu s t hs hst ht
    have h1 : (t - s) • M (u, s, t) = ∫ x in s..t, W (u, x) := by
      have h := intervalIntegral.smul_integral_comp_mul_add (fun x => W (u, x)) (a := (0 : ℝ))
        (b := 1) (c := t - s) (d := s)
      simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at h
      rw [← h]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ => ?_
      show W (u, s + θ * (t - s)) = W (u, (t - s) * θ + s)
      rw [add_comm s, mul_comm θ]
    rw [h1]
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs ht
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
      (fun x hx => ((hd u hu x (hsub hx)).continuousWithinAt).mono hsub) (fun x hx => ?_)
      ((hW.comp (Continuous.prodMk_right u)).intervalIntegrable _ _)
    rw [hWV u hu x (hsub (Ioo_subset_Icc_self hx))]
    exact (hd u hu x (hsub (Ioo_subset_Icc_self hx))).hasDerivAt
      (Icc_mem_nhds (hs.trans_lt hx.1) (hx.2.trans_le ht))
  -- the pieces
  let T : Set (ℝ × ℝ) := {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b}
  let A1 : Set (ℝ × ℝ × ℝ) := I ×ˢ ({a} ×ˢ Icc a b)
  let A2 : Set (ℝ × ℝ × ℝ) := I ×ˢ (Icc a b ×ˢ {b})
  have hTc : IsCompact T := by
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_
      (fun p hp => ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, hp.1.trans hp.2.1, hp.2.2⟩ :
        T ⊆ Icc a b ×ˢ Icc a b)
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have hTconv : Convex ℝ T := by
    rintro p ⟨h1, h2, h3⟩ q ⟨g1, g2, g3⟩ α β hα hβ hαβ
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    · calc a = α * a + β * a := by rw [← add_mul, hαβ, one_mul]
        _ ≤ _ := by gcongr
    · gcongr
    · calc α * p.2 + β * q.2 ≤ α * b + β * b := by gcongr
        _ = b := by rw [← add_mul, hαβ, one_mul]
  have hne : ∀ u ∈ I, ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      (s = t → V (u, s) ≠ 0) → (s ≠ t → G (u, t) ≠ G (u, s)) → M (u, s, t) ≠ 0 := by
    intro u hu s t hs hst ht h1 h2
    rcases eq_or_ne s t with rfl | hne
    · rw [hMdiag u hu s ⟨hs, ht⟩]
      exact h1 rfl
    · intro h
      have := hMsub u hu s t hs hst ht
      rw [h, smul_zero, eq_comm, sub_eq_zero] at this
      exact h2 hne this
  have hl1 : HasLogOn M A1 := by
    refine hasLogOn_of_isCompact_convex (isCompact_Icc.prod (isCompact_singleton.prod isCompact_Icc))
      ((convex_Icc _ _).prod ((convex_singleton a).prod (convex_Icc _ _))) hM.continuousOn ?_
    rintro ⟨u, s, t⟩ ⟨hu, rfl : s = a, ht⟩
    exact hne u hu s t le_rfl ht.1 ht.2
      (fun _ => h0 (u, s) ⟨hu, le_rfl, hab.le⟩ (.inr (.inr (.inl rfl))))
      fun h => hl u hu t ⟨lt_of_le_of_ne ht.1 h, ht.2⟩
  have hl2 : HasLogOn M A2 := by
    refine hasLogOn_of_isCompact_convex (isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton))
      ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_singleton b))) hM.continuousOn ?_
    rintro ⟨u, s, t⟩ ⟨hu, hs, rfl : t = b⟩
    refine hne u hu s t hs.1 hs.2 le_rfl (fun h => ?_) fun h => ?_
    · subst h
      exact h0 (u, s) ⟨hu, hab.le, le_rfl⟩ (.inr (.inr (.inr rfl)))
    · exact (hr u hu s ⟨hs.1, lt_of_le_of_ne hs.2 h⟩).symm
  have hlT : ∀ j ∈ ({0, 1} : Set ℝ), HasLogOn M ({j} ×ˢ T) := by
    intro j hj
    have hjI : j ∈ I := by rcases hj with rfl | rfl <;> simp [I]
    refine hasLogOn_of_isCompact_convex (isCompact_singleton.prod hTc)
      ((convex_singleton j).prod hTconv) hM.continuousOn ?_
    rintro ⟨u, s, t⟩ ⟨rfl : u = j, hs, hst, ht⟩
    refine hne u hjI s t hs hst ht (fun _ => h0 (u, s) ⟨hjI, hs, hst.trans ht⟩ ?_) fun h => ?_
    · rcases hj with rfl | rfl <;> simp
    · exact fun he => h (hi u hj ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ he.symm)
  have hA1 : IsClosed A1 := isClosed_Icc.prod (isClosed_singleton.prod isClosed_Icc)
  have hA2 : IsClosed A2 := isClosed_Icc.prod (isClosed_Icc.prod isClosed_singleton)
  have hlegs : ∀ j ∈ I, IsPreconnected ((A1 ∪ A2) ∩ {j} ×ˢ T) := by
    intro j hj
    have he : (A1 ∪ A2) ∩ {j} ×ˢ T =
        {j} ×ˢ (({a} ×ˢ Icc a b) ∪ (Icc a b ×ˢ {b})) := by
      ext ⟨u, s, t⟩
      simp only [A1, A2, T, mem_inter_iff, mem_union, mem_prod, mem_singleton_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨-, h⟩ | ⟨-, h⟩, rfl, -⟩ <;> exact ⟨rfl, by tauto⟩
      · rintro ⟨rfl, ⟨rfl, h1, h2⟩ | ⟨⟨h1, h2⟩, rfl⟩⟩
        · exact ⟨.inl ⟨hj, rfl, h1, h2⟩, rfl, le_rfl, h1, h2⟩
        · exact ⟨.inr ⟨hj, ⟨h1, h2⟩, rfl⟩, rfl, h1, h2, le_rfl⟩
    rw [he]
    exact isPreconnected_singleton.prod (IsPreconnected.union ((a, b) : ℝ × ℝ)
      ⟨rfl, hab.le, le_rfl⟩ ⟨⟨le_rfl, hab.le⟩, rfl⟩
      (isPreconnected_singleton.prod isPreconnected_Icc)
      (isPreconnected_Icc.prod isPreconnected_singleton))
  have h12 : HasLogOn M (A1 ∪ A2) := by
    refine hl1.union hA1 hA2 ?_ hl2
    simp only [A1, A2, prod_inter_prod, inter_self]
    rw [inter_eq_left.2 (singleton_subset_iff.2 (left_mem_Icc.2 hab.le)),
      inter_eq_right.2 (singleton_subset_iff.2 (right_mem_Icc.2 hab.le))]
    exact isPreconnected_Icc.prod (isPreconnected_singleton.prod isPreconnected_singleton)
  have hT0 : IsClosed ({(0 : ℝ)} ×ˢ T) := isClosed_singleton.prod hTc.isClosed
  have h120 : HasLogOn M (A1 ∪ A2 ∪ {(0 : ℝ)} ×ˢ T) :=
    h12.union (hA1.union hA2) hT0 (hlegs 0 ⟨le_rfl, zero_le_one⟩) (hlT 0 (by simp))
  have hK : HasLogOn M (A1 ∪ A2 ∪ {(0 : ℝ)} ×ˢ T ∪ {(1 : ℝ)} ×ˢ T) := by
    refine h120.union ((hA1.union hA2).union hT0) (isClosed_singleton.prod hTc.isClosed) ?_
      (hlT 1 (by simp))
    rw [union_inter_distrib_right, prod_inter_prod,
      show ({(0 : ℝ)} : Set ℝ) ∩ {1} = ∅ by simp, empty_prod, union_empty]
    exact hlegs 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨φ, hφ, hMφ⟩ := hK
  have hmem : MapsTo (fun q : ℝ × ℝ => (q.1, q.2, q.2))
      {q ∈ I ×ˢ Icc a b | q.1 = 0 ∨ q.1 = 1 ∨ q.2 = a ∨ q.2 = b}
      (A1 ∪ A2 ∪ {(0 : ℝ)} ×ˢ T ∪ {(1 : ℝ)} ×ˢ T) := by
    rintro ⟨u, s⟩ ⟨⟨hu, hs⟩, (rfl : u = 0) | (rfl : u = 1) | (rfl : s = a) | (rfl : s = b)⟩
    · exact .inl (.inr ⟨rfl, hs.1, le_rfl, hs.2⟩)
    · exact .inr ⟨rfl, hs.1, le_rfl, hs.2⟩
    · exact .inl (.inl (.inl ⟨hu, rfl, hs⟩))
    · exact .inl (.inl (.inr ⟨hu, hs, rfl⟩))
  refine ⟨fun q => φ (q.1, q.2, q.2), hφ.comp (by fun_prop) hmem, fun q hq => ?_⟩
  rw [← hMdiag q.1 hq.1.1 q.2 hq.1.2]
  exact hMφ _ (hmem hq)

end FurtherTheory.ColouredRelUnique
