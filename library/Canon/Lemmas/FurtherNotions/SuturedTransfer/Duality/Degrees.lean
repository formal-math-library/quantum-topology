/-
The jumps of dual domains across the lower circles, and signs of integer vectors.
-/
import Canon.Lemmas.FloerAnalysis.CLS.NoJumpConstant
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.DualDomain
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.Orientations.FramedTori

/-!
# Jumps of dual domains

The domain dual to a map to the circle jumps by one number across each lower circle.  If all these
numbers are even the domain is even, as each component of the surface off the upper circles reaches
the boundary, where it is zero; so half of it is a periodic domain.  Signs of integer vectors that
multiply and are one on even vectors are given by one number for each entry.

## Main results

* `FurtherNotions.SuturedTransfer.IsDualDomain.exists_jumps`: the jumps.
* `FurtherNotions.SuturedTransfer.IsDualDomain.even_of_even_jumps`: even jumps give an even domain.
* `FurtherNotions.SuturedTransfer.exists_sign_coefficients`: signs of integer vectors.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology Sutured Manifold3 HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherNotions.SuturedTransfer

/-- **Signs of integer vectors.**  A set of vectors with signs that is closed under sums, and in
which even vectors have sign one, has its signs given by one number for each entry. -/
theorem exists_sign_coefficients {d : ℕ} {T : Set ((Fin d → ℤ) × ℤˣ)} (h0 : (0, 1) ∈ T)
    (hadd : ∀ v s w t, (v, s) ∈ T → (w, t) ∈ T → (v + w, s * t) ∈ T)
    (heven : ∀ v s, (v, s) ∈ T → (∀ i, Even (v i)) → s = 1) :
    ∃ n : Fin d → ℤ, ∀ v s, (v, s) ∈ T → s = (-1) ^ (∑ i, n i * v i) := by
  obtain ⟨sg, hmul, hone, hneg⟩ : ∃ sg : ℤˣ → ZMod 2, (∀ s t, sg (s * t) = sg s + sg t) ∧
      sg 1 = 0 ∧ sg (-1) = 1 :=
    ⟨fun s => if s = 1 then 0 else 1, by decide, by decide, by decide⟩
  let f : (Fin d → ℤ) × ℤˣ → (Fin d → ZMod 2) × ZMod 2 := fun p =>
    (fun i => (p.1 i : ZMod 2), sg p.2)
  have hf0 : f (0, 1) = 0 := Prod.ext (funext fun i => by simp [f]) hone
  let p : Submodule (ZMod 2) ((Fin d → ZMod 2) × ZMod 2) :=
    { carrier := f '' T
      add_mem' := by
        rintro _ _ ⟨⟨v, s⟩, hv, rfl⟩ ⟨⟨w, t⟩, hw, rfl⟩
        exact ⟨_, hadd v s w t hv hw, Prod.ext (funext fun i => by simp [f]) (hmul s t)⟩
      zero_mem' := ⟨_, h0, hf0⟩
      smul_mem' := by
        rintro c _ ⟨⟨v, s⟩, hv, rfl⟩
        rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
        · exact ⟨_, h0, by rw [zero_smul, hf0]⟩
        · exact ⟨_, hv, (one_smul _ _).symm⟩ }
  have hnot : ((0 : Fin d → ZMod 2), (1 : ZMod 2)) ∉ p := by
    rintro ⟨⟨v, s⟩, hv, he⟩
    have h1 : s = 1 := heven v s hv fun i =>
      (ZMod.intCast_eq_zero_iff_even).1 (congrFun (congrArg Prod.fst he) i)
    have h2 : sg s = 1 := congrArg Prod.snd he
    rw [h1, hone] at h2
    exact zero_ne_one h2
  obtain ⟨φ, hφ, hp⟩ := Submodule.exists_le_ker_of_notMem hnot
  have hφ1 : φ (0, 1) = 1 := (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ hφ
  choose n hn using fun i => ZMod.intCast_surjective (φ (Pi.single i 1, 0))
  refine ⟨n, fun v s hv => ?_⟩
  have hker : φ (f (v, s)) = 0 := hp ⟨_, hv, rfl⟩
  have hsum : f (v, s) = (∑ i, (v i : ZMod 2) • ((Pi.single i 1 : Fin d → ZMod 2), (0 : ZMod 2))) +
      sg s • ((0 : Fin d → ZMod 2), (1 : ZMod 2)) := by
    refine Prod.ext (funext fun j => ?_) ?_
    · simp [f, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [f, Prod.snd_sum]
  have hcast : ((∑ i, n i * v i : ℤ) : ZMod 2) = sg s := by
    rw [hsum, map_add, map_sum, map_smul, hφ1, smul_eq_mul, mul_one] at hker
    refine CharTwo.add_eq_zero.1 (Eq.trans (congrArg (· + sg s) ?_) hker)
    simp only [Int.cast_sum, Int.cast_mul, hn, map_smul, smul_eq_mul, mul_comm]
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [hone, ZMod.intCast_eq_zero_iff_even] at hcast
    exact hcast.neg_one_zpow.symm
  · rw [hneg] at hcast
    refine (Odd.neg_one_zpow (Int.not_even_iff_odd.1 fun h => ?_)).symm
    rw [ZMod.intCast_eq_zero_iff_even.2 h] at hcast
    exact zero_ne_one hcast

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {θ : C(M, Circle)} {P : D.Surface → ℤ}

/-- **The jumps of a dual domain**: one number for each lower circle. -/
theorem IsDualDomain.exists_jumps (hP : IsDualDomain D θ P) : ∃ a : Fin D.size → ℤ,
    ∀ i s, D.lower i (Circle.exp s) ∉ circleSet D.upper → HasJump P (D.lower i) s (a i) := by
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hac : IsClosed (circleSet D.lower) := isClosed_iUnion_of_finite ha.isClosed_range
  have hbc : IsClosed (circleSet D.upper) := isClosed_iUnion_of_finite hb.isClosed_range
  choose a h using Surgery.exists_hasJump_of_isSplit ha hbc (finite_curves_inter ha hb D.crosses)
    (isSplit_of_isPeriodicDomain hac hbc
      (fun p hp => MOV.exists_isCrossingChart_of_crosses ha hb D.crosses hp) hP.isPeriodicDomain)
  exact ⟨a, h⟩

/-- **Even jumps give an even domain.** -/
theorem IsDualDomain.even_of_even_jumps (hP : IsDualDomain D θ P)
    (h : ∀ i s, D.lower i (Circle.exp s) ∉ circleSet D.upper →
      ∃ n, Even n ∧ HasJump P (D.lower i) s n) {z : D.Surface}
    (hz : z ∉ circleSet D.lower ∪ circleSet D.upper) : Even (P z) := by
  classical
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hoff : offCurves (range ∘ D.lower) (range ∘ D.upper) =
      (circleSet D.lower ∪ circleSet D.upper)ᶜ := rfl
  have hopen : IsOpen (univ \ (circleSet D.lower ∪ circleSet D.upper)) := isOpen_univ.sdiff
    ((isClosed_iUnion_of_finite ha.isClosed_range).union
      (isClosed_iUnion_of_finite hb.isClosed_range))
  -- the parity is constant near every point off the upper circles
  have hloc : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ᶠ z in 𝓝 p,
      P z % 2 = P p % 2 := fun p hp => by
    have hp' : p ∈ univ \ (circleSet D.lower ∪ circleSet D.upper) := ⟨trivial, hoff.subset hp⟩
    filter_upwards [hopen.connectedComponentIn.mem_nhds (mem_connectedComponentIn hp')] with z hz
    rw [hP.isPeriodicDomain.1 p hp' z hz]
  have hnear : ∀ x ∉ circleSet D.upper,
      ∃ c, HasValueNear D.lower D.upper (fun z => P z % 2) x c := fun x hx => by
    by_cases hxl : x ∈ circleSet D.lower
    · obtain ⟨i, s, rfl⟩ : ∃ i s, D.lower i s = x := by simpa [circleSet] using hxl
      obtain ⟨t, rfl⟩ := Circle.exp_surjective s
      obtain ⟨n, hn, hj⟩ := h i t hx
      refine exists_hasValueNear_of_mem_lower ha hb hloc i t
        (fun j hj => hx (mem_iUnion.2 ⟨j, hj⟩)) ?_
      filter_upwards [hj] with e he
      obtain ⟨k, rfl⟩ := hn
      omega
    · have hxo : x ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
        hoff ▸ fun h => h.elim hxl hx
      exact ⟨_, (hloc x hxo).mono fun z hz _ => hz, subset_closure hxo⟩
  choose! c hc using hnear
  have hzu : z ∉ circleSet D.upper := fun h => hz (Or.inr h)
  have hcz : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper, c x = P x % 2 := fun x hx =>
    ((hc x fun h => hx (Or.inr h)).1.self_of_nhds hx).symm
  -- it is constant on the components, which reach the boundary
  have hcont : ContinuousOn c (connectedComponentIn (circleSet D.upper)ᶜ z) := fun x hx => by
    have hx' := connectedComponentIn_subset _ _ hx
    refine (tendsto_nhds_of_eventually_eq ?_).mono_left nhdsWithin_le_nhds
    filter_upwards [(hc x hx').1.eventually_nhds,
      (isClosed_iUnion_of_finite hb.isClosed_range).isOpen_compl.mem_nhds hx'] with y hy hyu
    obtain ⟨w, hw, hwo⟩ := mem_closure_iff_nhds.1 (hc y hyu).2 _ (inter_mem hy (hc y hyu).1)
    exact (hw.2 hwo).symm.trans (hw.1 hwo)
  have hconst : ∀ x ∈ connectedComponentIn (circleSet D.upper)ᶜ z, (c x : ℝ) = c z :=
    fun x hx => by
      rw [isPreconnected_connectedComponentIn.constant hcont hx (mem_connectedComponentIn hzu)]
  have hlim : Tendsto (fun x => (c x : ℝ)) (cocompact D.Surface) (𝓝 0) := by
    obtain ⟨f, g, hf, hg, hfg⟩ := hP
    have hK : IsCompact (circleSet D.lower ∪ circleSet D.upper) :=
      (isCompact_iUnion fun i => isCompact_range (ha.continuous i)).union
        (isCompact_iUnion fun i => isCompact_range (hb.continuous i))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hK.compl_mem_cocompact,
      (hf.2.2.sub hg.2.2).eventually (Metric.ball_mem_nhds _ one_pos)] with x hx hx'
    rw [← hfg x hx, sub_zero, Real.dist_0_eq_abs, ← Int.cast_abs] at hx'
    have h0 : P x = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hx')
    rw [hcz x hx, h0, Int.zero_emod, Int.cast_zero]
  have h0 := eq_zero_of_reaches (D.upper_reaches z hzu) hlim hconst
  rw [hcz z hz] at h0
  exact Int.even_iff.2 (by exact_mod_cast h0)

/-- Half an even dual domain is a periodic domain. -/
theorem IsDualDomain.isPeriodicDomain_half (hP : IsDualDomain D θ P)
    (h : ∀ z ∉ circleSet D.lower ∪ circleSet D.upper, Even (P z)) :
    IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) D.outerRegions
      fun z => P z / 2 := by
  obtain ⟨h1, h2, h3⟩ := hP.isPeriodicDomain
  refine ⟨fun x hx y hy => congrArg (· / 2) (h1 x hx y hy),
    fun y hy => (congrArg (· / 2) (h2 y hy)).trans (Int.zero_ediv 2), fun p hp c hc q hq => ?_⟩
  have h4 := h3 p hp c hc q hq
  have h5 : ∀ j, P (q j) = 2 * (P (q j) / 2) := fun j =>
    (Int.mul_ediv_cancel' (h _ (notMem_of_mem_cornerSet hc (hq j))).two_dvd).symm
  rw [Finset.sum_congr rfl fun j _ => by rw [h5 j, mul_left_comm], ← Finset.mul_sum] at h4
  exact (mul_eq_zero.1 h4).resolve_left two_ne_zero

end FurtherNotions.SuturedTransfer

end
