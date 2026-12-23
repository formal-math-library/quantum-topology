/-
Two lifts of one bundle over a simply connected set are compatible.
-/
import Canon.Lemmas.GaugeAnalysis.Irreducible.LocalCocycle
import Canon.Lemmas.GaugeAnalysis.Marking.Comparison

/-!
# Lifts over simply connected sets

Two lifts of one bundle to `SU(2)` differ locally by a sign, and the signs form a locally constant
cocycle.  Over a simply connected, locally path connected open set the cocycle has a potential, so
the two lifts are compatible there.

## Main results

* `GaugeAnalysis.Marking.exists_isComparison_of_simplyConnected`: the comparison.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb FloerAnalysis

noncomputable section

namespace GaugeAnalysis.Marking

/-- The sign of a residue modulo two. -/
def paritySign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

/-- The residue of a sign. -/
def signParity (r : ℝ) : ZMod 2 := if r = 1 then 0 else 1

/-- The sign turns sums into products. -/
theorem paritySign_add (a b : ZMod 2) : paritySign (a + b) = paritySign a * paritySign b := by
  have h : ∀ a b : ZMod 2, (a + b = 0 ↔ (a = 0 ↔ b = 0)) := by decide
  unfold paritySign
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, h]

/-- A sign is the sign of its residue. -/
theorem paritySign_signParity {r : ℝ} (h : r = 1 ∨ r = -1) : paritySign (signParity r) = r := by
  rcases h with rfl | rfl <;> norm_num [paritySign, signParity]

/-- The residue turns products of signs into sums. -/
theorem signParity_mul {r t : ℝ} (hr : r = 1 ∨ r = -1) (ht : t = 1 ∨ t = -1) :
    signParity (r * t) = signParity r + signParity t := by
  rcases hr with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num [signParity]
  all_goals decide

/-- A continuous sign is locally constant. -/
theorem eventually_eq_of_continuousOn_sign {X : Type*} [TopologicalSpace X] {T : Set X}
    {ε : X → ℝ} (hε : ContinuousOn ε T) (hε' : ∀ x ∈ T, ε x = 1 ∨ ε x = -1) {x : X} (hx : x ∈ T) :
    ∀ᶠ y in 𝓝[T] x, ε y = ε x := by
  filter_upwards [(hε x hx).preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ one_pos),
    self_mem_nhdsWithin] with y hy hyT
  rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at hy
  rcases hε' x hx with e | e <;> rcases hε' y hyT with e' | e' <;> rw [e, e'] at hy ⊢ <;>
    norm_num at hy

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {A : BifoldAtlas n I M (∅ : Set M)} {P : BifoldBundle A}
  {R R' : Set M}

/-- **Lifts over a simply connected set.**  Over a simply connected, locally path connected open
set inside both their sets two lifts of one bundle have a comparison. -/
theorem exists_isComparison_of_simplyConnected (L : SpinLift P R) (L' : SpinLift P R') {O : Set M}
    (hO : IsOpen O) [SimplyConnectedSpace O] [LocallyPathConnectedSpace O] (hR : O ⊆ R)
    (hR' : O ⊆ R') : ∃ u, IsComparison L L' O u := by
  classical
  choose N u hNo hxN hu using fun a : O => exists_isComparison_nhds L L' (hR a.2) (hR' a.2)
  let W : O → Set M := fun a => O ∩ N a
  have hW : ∀ a, IsComparison L L' (W a) (u a) := fun a => (hu a).mono inter_subset_right
  choose ε hεc hε' hε using fun a b : O =>
    ((hW a).mono (inter_subset_left : W a ∩ W b ⊆ _)).exists_relSign
      ((hW b).mono inter_subset_right) (fun z hz => hR hz.1.1) (fun z hz => hR' hz.1.1)
  have hcoc : ∀ a b c : O, ∀ z ∈ W a ∩ W b ∩ W c,
      signParity (ε b c z) + signParity (ε a b z) = signParity (ε a c z) := by
    intro a b c z hz
    obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece z (hR hz.1.1.1)
    obtain ⟨q, hq, y, hy, e⟩ := L'.exists_piece _ (hR' hz.1.1.1)
    have kab := hε a b p hp q hq x hx y hy e.symm ⟨hz.1.1, hz.1.2⟩
    have kac := hε a c p hp q hq x hx y hy e.symm ⟨hz.1.1, hz.2⟩
    have kbc := hε b c p hp q hq x hx y hy e.symm ⟨hz.1.2, hz.2⟩
    rw [kab, smul_smul, kac] at kbc
    have hne : u a p q x y ≠ 0 := fun h0 => by
      simpa [h0] using ((hW a).liftsRotation p hp q hq x hx y hy e.symm hz.1.1).1
    rw [smul_left_injective ℝ hne kbc, signParity_mul (hε' b c _ ⟨hz.1.2, hz.2⟩)
      (hε' a b _ ⟨hz.1.1, hz.1.2⟩)]
  obtain ⟨Θ, χ, hΘ, hχ, hpot⟩ := exists_pathInvariant_of_cocycle (X := O)
    (V := fun a : O => ((↑) : O → M) ⁻¹' N a) (g := fun a b (z : O) => signParity (ε a b z))
    (fun a => (hNo a).preimage continuous_subtype_val) (fun z => ⟨z, hxN z⟩)
    (fun a b => (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
      have hop : IsOpen (W a ∩ W b) := (hO.inter (hNo a)).inter (hO.inter (hNo b))
      have hzm : (z.1 : M) ∈ W a ∩ W b := ⟨⟨z.1.2, z.2.1⟩, z.1.2, z.2.2⟩
      have hev := eventually_eq_of_continuousOn_sign (hεc a b) (hε' a b) hzm
      rw [hop.nhdsWithin_eq hzm] at hev
      filter_upwards [((continuous_subtype_val.comp continuous_subtype_val).tendsto z).eventually
        hev] with y hy
      simp only [Function.comp_apply] at hy
      simp only [Set.domRestrict_apply, hy])
    (fun a b c z hz => hcoc a b c z
      ⟨⟨⟨z.2, hz.1.1⟩, z.2, hz.1.2⟩, z.2, hz.2⟩)
  obtain ⟨o⟩ := (inferInstance : Nonempty O)
  let F : O → ZMod 2 := fun z => Θ (PathConnectedSpace.somePath o z)
  let c : O → M → ℝ := fun a m => if h : m ∈ O then paritySign (χ a ⟨m, h⟩ - F ⟨m, h⟩) else 1
  have hc' : ∀ a m, c a m = 1 ∨ c a m = -1 := fun a m => by
    simp only [c, paritySign]
    split_ifs <;> simp
  have hc : ∀ a, ContinuousOn (c a) (W a) := fun a m hm => by
    obtain ⟨V, ⟨hV, hVp⟩, hVN⟩ := (path_connected_basis (⟨m, hm.1⟩ : O)).mem_iff.1
      (((hNo a).preimage continuous_subtype_val).mem_nhds
        (show (⟨m, hm.1⟩ : O) ∈ ((↑) : O → M) ⁻¹' N a from hm.2))
    refine continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => c a m) ?_ rfl
    have hV' : ((↑) : O → M) '' V ∈ 𝓝 m := hO.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hV
    filter_upwards [mem_nhdsWithin_of_mem_nhds hV'] with z hz
    obtain ⟨z, hzV, rfl⟩ := hz
    obtain ⟨γ, hγ⟩ := hVp.joinedIn _ (mem_of_mem_nhds hV) z hzV
    have e1 := hpot a _ _ γ fun t => hVN (hγ t)
    have e2 : F z = F ⟨m, hm.1⟩ + Θ γ := by
      rw [← hΘ.trans]
      exact hΘ.homotopic (SimplyConnectedSpace.paths_homotopic _ _)
    simp only [c, dif_pos z.2, dif_pos hm.1]
    rw [e2, e1]
    congr 1
    abel
  refine exists_isComparison_glue (O := N) hNo (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hxN _⟩)
    (v := fun a p q x y => c a (A.chart p.1 x) • u a p q x y)
    (fun a => (hW a).smul (hc a) fun m _ => hc' a m) fun a b p hp q hq x hx y hy e hz => ?_
  obtain ⟨⟨hzO, hza⟩, hzb⟩ := hz
  have kχ := hχ a b ⟨_, hzO⟩ ⟨hza, hzb⟩
  have k := hε a b p hp q hq x hx y hy e ⟨⟨hzO, hza⟩, hzO, hzb⟩
  have hsym : signParity (ε b a (A.chart p.1 x)) = signParity (ε a b (A.chart p.1 x)) := by
    have h0 := hcoc a a a _ ⟨⟨⟨hzO, hza⟩, hzO, hza⟩, hzO, hza⟩
    have h1 := hcoc a b a _ ⟨⟨⟨hzO, hza⟩, hzO, hzb⟩, hzO, hza⟩
    rw [add_eq_left.1 h0] at h1
    rw [eq_neg_of_add_eq_zero_left h1, CharTwo.neg_eq]
  simp only [c, dif_pos hzO]
  rw [k, smul_smul, kχ, hsym, add_sub_right_comm, paritySign_add,
    paritySign_signParity (hε' a b _ ⟨⟨hzO, hza⟩, hzO, hzb⟩), mul_assoc]
  rcases hε' a b _ ⟨⟨hzO, hza⟩, hzO, hzb⟩ with e' | e' <;> rw [e'] <;> simp

end GaugeAnalysis.Marking
