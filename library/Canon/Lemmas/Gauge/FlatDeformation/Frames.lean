/-
Group-valued functions that conjugate one cocycle into a nearby one.
-/
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.ShrinkingLemma

/-!
# Frames for a deformation of a cocycle

Let `U i` be a finite open cover of a compact manifold `X` and `g i j : V × X → G` a smooth family,
with parameter `v ∈ V`, of cocycles with values in a Lie group on the overlaps.  For `v` near a
parameter `v₀` there are, on a smaller cover, smooth functions `f i` with
`g i j (v₀, x) * f j (v, x) = f i (v, x) * g i j (v, x)`, equal to `1` where the cocycle does not
depend on the parameter.  They are built member by member, the prescribed values being extended in
the chart at the identity, whose range is convex.

## Main results

* `LieGroup.exists_nhds_one_interpolation`: joining points near `1` to `1` in the chart.
* `LieGroup.exists_extension_of_eq_one`: extension of a family of maps to `G` that is near `1`.
* `LieGroup.exists_cocycle_frames`: the functions `f i`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- Near `1` a smooth operation `k c a` on `c ∈ [0, 1]` that moves `a` to `1`: it is the affine
segment of the chart at `1`, whose range is convex. -/
theorem exists_nhds_one_interpolation :
    ∃ (N : Set G) (k : ℝ → G → G), IsOpen N ∧ (1 : G) ∈ N ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (uncurry k) (Icc 0 1 ×ˢ N) ∧
      (∀ a, k 0 a = 1) ∧ (∀ a ∈ N, k 1 a = a) ∧ ∀ c, k c 1 = 1 := by
  set φ := extChartAt I (1 : G)
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) (1 : G))
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ 1) r, fun c a => φ.symm (φ 1 + c • (φ a - φ 1)),
    isOpen_extChartAt_preimage' _ Metric.isOpen_ball,
    ⟨mem_extChartAt_source _, Metric.mem_ball_self hr⟩, ?_, fun a => ?_, fun a ha => ?_,
    fun c => ?_⟩
  · have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ (fun z : ℝ × G => φ z.2)
        (Icc 0 1 ×ˢ (φ.source ∩ φ ⁻¹' Metric.ball (φ 1) r)) := by
      refine (contMDiffOn_extChartAt (n := ∞) (x := (1 : G))).comp contMDiffOn_snd fun z hz => ?_
      rw [← extChartAt_source I]
      exact hz.2.1
    refine (contMDiffOn_extChartAt_symm (1 : G)).comp
      (contMDiffOn_const.add (contMDiffOn_fst.smul (h2.sub contMDiffOn_const))) fun z hz => ?_
    have ha : φ z.2 ∈ Metric.ball (φ 1) r ∩ range I :=
      ⟨hz.2.2, extChartAt_target_subset_range _ (φ.map_source hz.2.1)⟩
    exact hball (((convex_ball _ _).inter I.convex_range).add_smul_sub_mem
      ⟨Metric.mem_ball_self hr, extChartAt_target_subset_range _ (mem_extChartAt_target _)⟩ ha hz.1)
  · simp only [zero_smul, add_zero]
    exact φ.left_inv (mem_extChartAt_source _)
  · simp only [one_smul, add_sub_cancel]
    exact φ.left_inv ha.1
  · simp only [sub_self, smul_zero, add_zero]
    exact φ.left_inv (mem_extChartAt_source _)

variable {I}
variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {J : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold J ∞ X] [T2Space X]
  [CompactSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A family `f` of maps to a Lie group on an open `D`, equal to `1` for the parameter `v₀`, has
for parameters near `v₀` a smooth extension to the whole manifold from a compact subset of `D`,
equal to `1` wherever `f` is and outside a compact subset of `D`. -/
theorem exists_extension_of_eq_one {O : Set V} (hO : IsOpen O) {v₀ : V} (hv₀ : v₀ ∈ O)
    {D K : Set X} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D) {f : V × X → G}
    (hf : ContMDiffOn (𝓘(ℝ, V).prod J) I ∞ f (O ×ˢ D)) (h1 : ∀ x ∈ D, f (v₀, x) = 1) :
    ∃ (O' : Set V) (F : V × X → G), IsOpen O' ∧ v₀ ∈ O' ∧ O' ⊆ O ∧
      ContMDiffOn (𝓘(ℝ, V).prod J) I ∞ F (O' ×ˢ univ) ∧
      (∀ v x, (x ∈ D → f (v, x) = 1) → F (v, x) = 1) ∧
      (∀ v ∈ O', ∀ x ∈ K, F (v, x) = f (v, x)) ∧
      ∃ L, IsCompact L ∧ L ⊆ D ∧ ∀ v, ∀ x ∉ L, F (v, x) = 1 := by
  obtain ⟨N, k, hN, hN1, hk, hk0, hk1, hkone⟩ := exists_nhds_one_interpolation I (G := G)
  obtain ⟨L, hL, hKL, hLD⟩ := exists_compact_between hK hD hKD
  obtain ⟨L₁, hL₁, hKL₁, hL₁L⟩ := exists_compact_between hK isOpen_interior hKL
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) J
    (isOpen_interior (s := L₁)).isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.2 hKL₁)
  have hev : ∀ᶠ v in 𝓝 v₀, ∀ x ∈ L, (v, x) ∈ O ×ˢ D ∧ f (v, x) ∈ N := by
    refine hL.eventually_forall_of_forall_eventually fun x hx => ?_
    have hmem : (v₀, x) ∈ O ×ˢ D := ⟨hv₀, hLD hx⟩
    have hc : ContinuousAt f (v₀, x) :=
      (hf.contMDiffAt ((hO.prod hD).mem_nhds hmem)).continuousAt
    exact inter_mem ((hO.prod hD).mem_nhds hmem) (hc.preimage_mem_nhds (hN.mem_nhds (by
      rw [h1 x (hLD hx)]; exact hN1)))
  obtain ⟨O', hO'sub, hO'o, hv₀'⟩ := mem_nhds_iff.1 (hev.and (hO.mem_nhds hv₀))
  refine ⟨O', fun z => k (χ z.2) (f z), hO'o, hv₀', fun v hv => (hO'sub hv).2, ?_,
    fun v x hfx => ?_, fun v hv x hx => ?_, ⟨L, hL, hLD, fun v x hx => ?_⟩⟩
  · intro z hz
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hzL : z.2 ∈ interior L
    · have hnhds : O' ×ˢ interior L ∈ 𝓝 z := (hO'o.prod isOpen_interior).mem_nhds ⟨hz.1, hzL⟩
      have hsub : O' ×ˢ interior L ⊆ O ×ˢ D := fun w hw =>
        ⟨(hO'sub hw.1).2, hLD (interior_subset hw.2)⟩
      exact (ContMDiffOn.comp (g := uncurry k) (f := fun w : V × X => (χ w.2, f w)) hk
        ((χ.contMDiff.comp contMDiff_snd).contMDiffOn.prodMk (hf.mono hsub))
        fun w hw => ⟨hχI _, ((hO'sub hw.1).1 w.2 (interior_subset hw.2)).2⟩).contMDiffAt hnhds
    · refine contMDiffAt_const (c := (1 : G)).congr_of_eventuallyEq ?_
      have hz' : z.2 ∈ L₁ᶜ := fun h => hzL (hL₁L h)
      filter_upwards [(hL₁.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hz'] with w hw
      rw [show χ w.2 = 0 from hχ0 fun h => hw (interior_subset h), hk0]
  · by_cases hx : x ∈ D
    · exact (congrArg _ (hfx hx)).trans (hkone _)
    · have h0 : χ x = 0 := hχ0 fun h => hx (hLD (interior_subset (hL₁L (interior_subset h))))
      simp only [h0, hk0]
  · have h1' : χ x = 1 := hχ1 hx
    simp only [h1']
    exact hk1 _ ((hO'sub hv).1 x (interior_subset (hKL hx))).2
  · have h0 : χ x = 0 := hχ0 fun h => hx (interior_subset (hL₁L (interior_subset h)))
    simp only [h0, hk0]

variable {ι : Type*} {U : ι → Set X} {g : ι → ι → V × X → G} {v₀ : V}

omit [TopologicalSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] in
/-- A cocycle is `1` on each member, and its two orders are inverse to each other. -/
theorem cocycle_self_and_inv
    (hgc : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, ∀ v, g i j (v, x) * g j k (v, x) = g i k (v, x))
    {i j : ι} {x : X} (hi : x ∈ U i) (hj : x ∈ U j) (v : V) :
    g i i (v, x) = 1 ∧ g j i (v, x) = (g i j (v, x))⁻¹ := by
  have h : ∀ l, x ∈ U l → g l l (v, x) = 1 := fun l hl =>
    mul_eq_left.1 (hgc l l l x ⟨⟨hl, hl⟩, hl⟩ v)
  refine ⟨h i hi, eq_inv_of_mul_eq_one_right ?_⟩
  rw [hgc i j i x ⟨⟨hi, hj⟩, hi⟩ v, h i hi]

/-- **Frames for a deformation of a cocycle.** For a smooth family `g` of cocycles on a finite
open cover of a compact manifold there are, for parameters near `v₀` and on a smaller cover,
smooth functions `f i` with `g i j (v₀) * f j = f i * g i j`, equal to `1` wherever the cocycles of
the parameter and of `v₀` agree. -/
theorem exists_cocycle_frames [Finite ι] (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i)
    (hg : ∀ i j, ContMDiffOn (𝓘(ℝ, V).prod J) I ∞ (g i j) (univ ×ˢ (U i ∩ U j)))
    (hgc : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, ∀ v, g i j (v, x) * g j k (v, x) = g i k (v, x)) :
    ∃ (O : Set V) (W : ι → Set X) (f : ι → V × X → G), IsOpen O ∧ v₀ ∈ O ∧
      (∀ i, IsOpen (W i) ∧ W i ⊆ U i) ∧ (∀ x, ∃ i, x ∈ W i) ∧
      (∀ i, ContMDiffOn (𝓘(ℝ, V).prod J) I ∞ (f i) (O ×ˢ W i)) ∧
      (∀ v x, (∀ i j, x ∈ U i ∩ U j → g i j (v, x) = g i j (v₀, x)) → ∀ i, f i (v, x) = 1) ∧
      ∀ i j, ∀ v ∈ O, ∀ x ∈ W i ∩ W j,
        g i j (v₀, x) * f j (v, x) = f i (v, x) * g i j (v, x) := by
  classical
  cases nonempty_fintype ι
  suffices ∀ S : Finset ι, ∃ (O : Set V) (W : ι → Set X) (f : ι → V × X → G), IsOpen O ∧
      v₀ ∈ O ∧ (∀ i, IsOpen (W i) ∧ W i ⊆ U i) ∧ (∀ x, ∃ i, x ∈ W i) ∧
      (∀ i ∈ S, ContMDiffOn (𝓘(ℝ, V).prod J) I ∞ (f i) (O ×ˢ W i)) ∧
      (∀ v x, (∀ i j, x ∈ U i ∩ U j → g i j (v, x) = g i j (v₀, x)) → ∀ i, f i (v, x) = 1) ∧
      ∀ i ∈ S, ∀ j ∈ S, ∀ v ∈ O, ∀ x ∈ W i ∩ W j,
        g i j (v₀, x) * f j (v, x) = f i (v, x) * g i j (v, x) by
    obtain ⟨O, W, f, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := this Finset.univ
    exact ⟨O, W, f, h₁, h₂, h₃, h₄, fun i => h₅ i (Finset.mem_univ i), h₆,
      fun i j => h₇ i (Finset.mem_univ i) j (Finset.mem_univ j)⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨univ, U, fun _ _ => 1, isOpen_univ, mem_univ _, fun i => ⟨hU i, Subset.rfl⟩,
      hcov, by simp⟩
  | insert a S ha ih =>
    obtain ⟨O, W, f, hO, hv₀, hW, hWcov, hfs, hf1, hfg⟩ := ih
    -- the prescribed values of the new function
    set D : Set X := U a ∩ ⋃ i ∈ S, W i
    have hD : IsOpen D := (hU a).inter (isOpen_biUnion fun i _ => (hW i).1)
    let h : V × X → G := fun z =>
      if hz : ∃ i ∈ S, z.2 ∈ W i then
        (g hz.choose a (v₀, z.2))⁻¹ * f hz.choose z * g hz.choose a z else 1
    have hval : ∀ i ∈ S, ∀ v ∈ O, ∀ x ∈ W i ∩ U a,
        h (v, x) = (g i a (v₀, x))⁻¹ * f i (v, x) * g i a (v, x) := by
      intro i hi v hv x hx
      have hz : ∃ l ∈ S, (v, x).2 ∈ W l := ⟨i, hi, hx.1⟩
      simp only [h, dif_pos hz]
      obtain ⟨hlS, hlW⟩ := hz.choose_spec
      set l := hz.choose
      have hxl := (hW l).2 hlW
      have hxi := (hW i).2 hx.1
      have e := hfg l hlS i hi v hv x ⟨hlW, hx.1⟩
      rw [← hgc l i a x ⟨⟨hxl, hxi⟩, hx.2⟩ v, ← hgc l i a x ⟨⟨hxl, hxi⟩, hx.2⟩ v₀]
      have e' : f i (v, x) = (g l i (v₀, x))⁻¹ * (f l (v, x) * g l i (v, x)) :=
        eq_inv_mul_of_mul_eq e
      rw [e']
      group
    have hhs : ContMDiffOn (𝓘(ℝ, V).prod J) I ∞ h (O ×ˢ D) := by
      intro z hz
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hz.2.2
      refine ContMDiffAt.contMDiffWithinAt ?_
      have hn : O ×ˢ (W i ∩ U a) ∈ 𝓝 z :=
        (hO.prod ((hW i).1.inter (hU a))).mem_nhds ⟨hz.1, hxi, hz.2.1⟩
      have hs : ContMDiffOn (𝓘(ℝ, V).prod J) I ∞
          (fun w : V × X => (g i a (v₀, w.2))⁻¹ * f i w * g i a w) (O ×ˢ (W i ∩ U a)) :=
        ((((hg i a).comp (contMDiffOn_const.prodMk contMDiffOn_snd)
          fun w hw => ⟨mem_univ _, (hW i).2 hw.2.1, hw.2.2⟩).inv).mul
            ((hfs i hi).mono fun w hw => ⟨hw.1, hw.2.1⟩)).mul
              ((hg i a).mono fun w hw => ⟨mem_univ _, (hW i).2 hw.2.1, hw.2.2⟩)
      refine (hs.contMDiffAt hn).congr_of_eventuallyEq ?_
      filter_upwards [hn] with w hw
      exact hval i hi w.1 hw.1 w.2 hw.2
    have hh1 : ∀ v x, x ∈ D → (∀ i j, x ∈ U i ∩ U j → g i j (v, x) = g i j (v₀, x)) →
        h (v, x) = 1 := by
      intro v x hx hgx
      have hz : ∃ l ∈ S, (v, x).2 ∈ W l := by simpa using hx.2
      simp only [h, dif_pos hz]
      rw [hf1 v x hgx, mul_one, hgx _ _ ⟨(hW _).2 hz.choose_spec.2, hx.1⟩, inv_mul_cancel]
    -- a smaller cover
    obtain ⟨W', hW'cov, hW'o, hW'cl⟩ := exists_subset_iUnion_closure_subset
      (isClosed_univ (X := X)) (fun i => (hW i).1) (fun x _ => toFinite _)
      (fun x _ => mem_iUnion.2 (hWcov x))
    have hsub : ∀ i, W' i ⊆ W i := fun i => subset_closure.trans (hW'cl i)
    set K : Set X := closure (W' a) ∩ ⋃ i ∈ S, closure (W' i)
    have hK : IsCompact K := isClosed_closure.isCompact.inter_right
      (isClosed_biUnion_finset fun _ _ => isClosed_closure)
    have hKD : K ⊆ D := inter_subset_inter ((hW'cl a).trans (hW a).2)
      (iUnion₂_mono fun i _ => hW'cl i)
    obtain ⟨O', F, hO'o, hv₀', hO'O, hFs, hF1, hFK, -⟩ :=
      exists_extension_of_eq_one hO hv₀ hD hK hKD hhs fun x hx => hh1 v₀ x hx fun _ _ _ => rfl
    have hne : ∀ i ∈ S, i ≠ a := fun i hi he => ha (he ▸ hi)
    -- the relation between an old and the new member
    have key : ∀ i ∈ S, ∀ v ∈ O', ∀ x ∈ W' i ∩ W' a,
        g i a (v₀, x) * F (v, x) = f i (v, x) * g i a (v, x) := by
      intro i hi v hv x hx
      rw [hFK v hv x ⟨subset_closure hx.2, mem_iUnion₂.2 ⟨i, hi, subset_closure hx.1⟩⟩,
        hval i hi v (hO'O hv) x ⟨hsub i hx.1, (hW a).2 (hsub a hx.2)⟩]
      group
    refine ⟨O', W', Function.update f a F, hO'o, hv₀',
      fun i => ⟨hW'o i, (hsub i).trans (hW i).2⟩, fun x => mem_iUnion.1 (hW'cov (mem_univ x)),
      fun i hi => ?_, fun v x hgx i => ?_, fun i hi j hj v hv x hx => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hiS
      · simpa only [Function.update_self] using hFs.mono (prod_mono_right (subset_univ _))
      · simpa only [Function.update_of_ne (hne i hiS)] using
          (hfs i hiS).mono (prod_mono hO'O (hsub i))
    · rcases eq_or_ne i a with rfl | hia
      · rw [Function.update_self]
        exact hF1 v x fun hx => hh1 v x hx hgx
      · rw [Function.update_of_ne hia]
        exact hf1 v x hgx i
    · have hxi := (hW i).2 (hsub i hx.1)
      have hxj := (hW j).2 (hsub j hx.2)
      rcases Finset.mem_insert.1 hi with hia | hiS <;> rcases Finset.mem_insert.1 hj with hja | hjS
      · subst hia; subst hja
        simp only [Function.update_self, (cocycle_self_and_inv hgc hxi hxi _).1, one_mul, mul_one]
      · subst hia
        rw [Function.update_self, Function.update_of_ne (hne j hjS),
          (cocycle_self_and_inv hgc hxj hxi v).2, (cocycle_self_and_inv hgc hxj hxi v₀).2]
        have e := key j hjS v hv x ⟨hx.2, hx.1⟩
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, inv_mul_eq_iff_eq_mul]
        exact e.symm
      · subst hja
        rw [Function.update_self, Function.update_of_ne (hne i hiS)]
        exact key i hiS v hv x hx
      · rw [Function.update_of_ne (hne i hiS), Function.update_of_ne (hne j hjS)]
        exact hfg i hiS j hjS v (hO'O hv) x ⟨hsub i hx.1, hsub j hx.2⟩

end LieGroup
