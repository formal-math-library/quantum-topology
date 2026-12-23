/-
Limits of gauge transformations.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.GaugeEquivalence
import Canon.Lemmas.FurtherNotions.NahmPole.GlobalGaugeSupported

/-!
# Limits of gauge transformations

Automorphisms of a bundle that become stationary near every point have a limit.  So have the partial
products of a sequence of gauge transformations whose supports are locally finite off a closed set
of boundary points and whose distances from the identity are summable.

## Main definitions

* `FurtherNotions.NahmPole.partialProduct`: the partial products of a sequence of automorphisms.

## Main results

* `FurtherNotions.NahmPole.exists_stationary_limit`: the limit of automorphisms.
* `FurtherNotions.NahmPole.exists_limit_fields`: the fields to which infinitely many gauge
  transformations carry given ones.
-/

open Set Filter Gauge KapustinWitten
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.NahmPole

universe w

section Limit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {G : Submonoid 𝔸}
  {Q : MatrixBundle.{w} I M G}

/-- **Limits of automorphisms.**  Automorphisms of a bundle that become stationary near every point
have a limit. -/
theorem exists_stationary_limit {p : ℕ → Q.IsomorphismOn Q univ}
    (hp : ∀ x, ∃ V ∈ 𝓝 x, ∃ N, ∀ n ≥ N, ∀ i, ∀ y ∈ V, y ∈ Q.baseSet i →
      (p n).toFun i i y = (p N).toFun i i y) :
    ∃ h : Q.IsomorphismOn Q univ, ∀ x, ∃ V ∈ 𝓝 x, ∃ N, ∀ n ≥ N, ∀ i, ∀ y ∈ V,
      y ∈ Q.baseSet i → h.toFun i i y = (p n).toFun i i y := by
  choose V hV N hN using hp
  let a : Q.ι → M → 𝔸 := fun i x => (p (N x)).toFun i i x
  have ha : ∀ x, ∀ n ≥ N x, ∀ i, ∀ y ∈ V x, y ∈ Q.baseSet i → a i y = (p n).toFun i i y :=
    fun x n hn i y hy hi => by
      have h1 := hN x (max (N x) (N y)) (le_max_left _ _) i y hy hi
      have h2 := hN y (max (N x) (N y)) (le_max_right _ _) i y (mem_of_mem_nhds (hV y)) hi
      exact (h2.symm.trans h1).trans (hN x n hn i y hy hi).symm
  have hev : ∀ i, ∀ x ∈ Q.baseSet i, a i =ᶠ[𝓝 x] (p (N x)).toFun i i := fun i x hx => by
    filter_upwards [hV x, (Q.isOpen_baseSet i).mem_nhds hx] with y hy hi
      using ha x _ le_rfl i y hy hi
  have hu : ∀ i, ∀ x ∈ Q.baseSet i, x ∈ Q.baseSet i ∩ Q.baseSet i ∩ univ := fun i x hx => by
    simpa using hx
  refine ⟨ofLocal a (fun i x => Ring.inverse (a i x)) (fun i x hx => ?_) (fun i x hx => ?_)
    fun i j x hx => ?_, fun x => ⟨V x, hV x, N x, fun n hn i y hy hi =>
      (ofLocal_toFun hi).trans (ha x n hn i y hy hi)⟩⟩
  · exact ((contMDiffAt_toFun (p (N x)) hx).1.congr_of_eventuallyEq
      (hev i x hx)).contMDiffWithinAt
  · exact ⟨(p (N x)).mem i i x (hu i x hx), (p (N x)).inverse_mem i i x (hu i x hx),
      Ring.mul_inverse_cancel _ ((p (N x)).isUnit i i x (hu i x hx)),
      Ring.inverse_mul_cancel _ ((p (N x)).isUnit i i x (hu i x hx))⟩
  · show (p (N x)).toFun j j x = _ * (p (N x)).toFun i i x * _
    rw [mul_assoc, ← (transition_mul_toFun (p (N x)) i j hx).1, ← mul_assoc,
      transition_inverse j i hx.symm, one_mul]

end Limit

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- Automorphisms with the same values near a point carry fields to the same values there. -/
theorem Carries.eq_of_eventuallyEq {h h' : (interiorBundle P).IsomorphismOn (interiorBundle P) univ}
    {F F' F'' : Fields P} (hF : Carries h F F') (hF' : Carries h' F F'') {y : interiorOpens W}
    (he : ∀ i, y ∈ (interiorBundle P).baseSet i → h.toFun i i =ᶠ[𝓝 y] h'.toFun i i) (i : P.ι) :
    F'.connection.form i y = F''.connection.form i y ∧ F'.higgs.1 i y = F''.higgs.1 i y := by
  by_cases hy : y ∈ (interiorBundle P).baseSet i
  · have hv : ∀ v : Fin 1 → TangentSpace (𝓡∂ 4) y, v = ![v 0] := fun v =>
      funext fun l => by rw [Subsingleton.elim l 0]; rfl
    have h1 := carries_iff.1 hF i y hy
    have h2 := carries_iff.1 hF' i y hy
    constructor <;> refine ContinuousAlternatingMap.ext fun v => ?_ <;> rw [hv v]
    · rw [(h1 (v 0)).1, (h2 (v 0)).1, gauged_congr (he i hy), (he i hy).eq_of_nhds]
    · rw [(h1 (v 0)).2, (h2 (v 0)).2, (he i hy).eq_of_nhds]
  · rw [F'.connection.form_eq_zero i y hy, F''.connection.form_eq_zero i y hy,
      F'.higgs.2.2.2.1 i y hy, F''.higgs.2.2.2.1 i y hy]
    exact ⟨rfl, rfl⟩

/-- The product of the first automorphisms of a sequence. -/
def partialProduct (h : ℕ → (interiorBundle P).IsomorphismOn (interiorBundle P) univ) :
    ℕ → (interiorBundle P).IsomorphismOn (interiorBundle P) univ
  | 0 => h 0
  | m + 1 => product (partialProduct h m) (h (m + 1))

section Products

variable {o : Manifold.Orientation (𝓡∂ 4) W} {𝒰 : Atlas P o}
  {h : ℕ → (interiorBundle P).IsomorphismOn (interiorBundle P) univ} {F : ℕ → Fields P}
  {M : ℕ → Set W} {η : ℕ → ℝ}

/-- A partial product carries the first fields to the last. -/
theorem carries_partialProduct (hF : ∀ m, Carries (h m) (F m) (F (m + 1))) (m : ℕ) :
    Carries (partialProduct h m) (F 0) (F (m + 1)) := by
  induction m with
  | zero => exact hF 0
  | succ m ih => exact ih.product (hF (m + 1))

variable (hh : ∀ m, IsSmallGauge 𝒰 (h m) (M m) (η m))

include hh

/-- A partial product is the identity at the boundary. -/
theorem isTrivialAt_partialProduct [CompleteSpace 𝔸] (m : ℕ) {x : W}
    (hx : x ∈ (𝓡∂ 4).boundary W) : IsTrivialAt (partialProduct h m) x := by
  induction m with
  | zero => exact (hh 0).isTrivialAt x hx
  | succ m ih => exact ih.product ((hh (m + 1)).isTrivialAt x hx)

/-- A partial product is stationary where the later automorphisms are the identity. -/
theorem partialProduct_eq {N m : ℕ} (hm : N ≤ m) {i : P.ι} {x : interiorOpens W}
    (hx : x ∈ (interiorBundle P).baseSet i) (hM : ∀ l, N < l → (x : W) ∉ M l) :
    (partialProduct h m).toFun i i x = (partialProduct h N).toFun i i x := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    show (partialProduct h m).toFun i i x * (h (m + 1)).toFun i i x = _
    rw [ih, (hh (m + 1)).eq_one i x hx (hM _ (Nat.lt_succ_of_le hm)), mul_one]

/-- A partial product is the identity off the supports. -/
theorem partialProduct_eq_one {m : ℕ} {i : P.ι} {x : interiorOpens W}
    (hx : x ∈ (interiorBundle P).baseSet i) (hM : ∀ l ≤ m, (x : W) ∉ M l) :
    (partialProduct h m).toFun i i x = 1 := by
  induction m with
  | zero => exact (hh 0).eq_one i x hx (hM 0 le_rfl)
  | succ m ih =>
    show (partialProduct h m).toFun i i x * (h (m + 1)).toFun i i x = _
    rw [ih fun l hl => hM l (hl.trans m.le_succ), (hh (m + 1)).eq_one i x hx (hM _ le_rfl), mul_one]

/-- Off the supports of the first automorphisms the size of a partial product is at most a multiple
of the sum of the sizes of the later ones. -/
theorem gaugeSize_partialProduct_le [CompleteSpace 𝔸] {B : ℝ} (hB : ∀ a ∈ G, ‖a‖ ≤ B)
    (hM : ∀ m, IsClosed (M m)) {N m : ℕ} (hm : N ≤ m) {c : Fin 𝒰.size} {z : Coord}
    (hz : z ∈ 𝒰.region c) (hzM : ∀ l ≤ N, param (𝒰.chart c) z ∉ M l) :
    gaugeSize (𝒰.chart c) (𝒰.triv c) (partialProduct h m) z ≤
      (B + B * B) * ∑ l ∈ Finset.Ioc N m, η l := by
  have hφ := (𝒰.isOrientedChart c).1
  obtain ⟨⟨hzd, hzc⟩, hpos⟩ := id hz
  set φ := 𝒰.chart c
  set i := 𝒰.triv c
  have hz3 : 0 < z 3 := hpos
  have hi : param φ z ∈ P.baseSet i := 𝒰.source_subset c (param_mem_source hzd)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 G.one_mem)
  have hr := fun k : (interiorBundle P).IsomorphismOn (interiorBundle P) univ =>
    readIn_toFun k hφ hzd hpos hi
  have hd := fun k : (interiorBundle P).IsomorphismOn (interiorBundle P) univ =>
    (hr k).1.1.differentiableAt (by simp)
  have key : ∀ m ≥ N, ‖readIn φ ((partialProduct h m).toFun i i) z - 1‖ ≤
      B * ∑ l ∈ Finset.Ioc N m, η l ∧ ∀ a ∈ G, z 3 * ∑ μ,
        ‖fderiv ℝ (readIn φ ((partialProduct h m).toFun i i)) z (Pi.single μ 1) * a‖ ≤
          B * B * ∑ l ∈ Finset.Ioc N m, η l := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base =>
      have hU : IsClosed (⋃ l ∈ Finset.range (N + 1), M l) :=
        isClosed_biUnion_finset fun l _ => hM l
      have hne : param φ z ∉ ⋃ l ∈ Finset.range (N + 1), M l := by
        simp only [mem_iUnion, not_exists]
        exact fun l hl => hzM l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
      have h0 := gaugeSize_eq_zero (h := partialProduct h N) hφ hU (fun x hx hxM =>
        partialProduct_eq_one hh hx fun l hl hlM => hxM (mem_biUnion
          (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hl))) hlM)) hzd hpos hi hne
      have h1 : 0 ≤ ∑ μ, ‖fderiv ℝ (readIn φ ((partialProduct h N).toFun i i)) z
          (Pi.single μ 1)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      obtain ⟨h2, h3⟩ := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (mul_nonneg hz3.le h1)).1 h0
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).1
        ((mul_eq_zero.1 h3).resolve_left hz3.ne')
      refine ⟨by simp [h2], fun a _ => ?_⟩
      simp [fun μ => norm_eq_zero.1 (h4 μ (Finset.mem_univ μ))]
    | succ m hm ih =>
      have hη := (hh (m + 1)).gaugeSize_le c z hz
      have he : readIn φ ((partialProduct h (m + 1)).toFun i i) = fun w =>
          readIn φ ((partialProduct h m).toFun i i) w * readIn φ ((h (m + 1)).toFun i i) w :=
        funext fun w => by
          unfold readIn
          split_ifs
          · rfl
          · rw [mul_one]
      have hd1 := hd (partialProduct h m)
      have hd2 := hd (h (m + 1))
      have hf := hB _ (hr (partialProduct h m)).2.1
      have hg := (hr (h (m + 1))).2.1
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hm, Finset.sum_insert (by simp), he]
      unfold gaugeSize edgeSize at hη
      generalize readIn φ ((partialProduct h m).toFun i i) = f at *
      generalize readIn φ ((h (m + 1)).toFun i i) = g at *
      have h0 : 0 ≤ z 3 * ∑ μ, ‖fderiv ℝ g z (Pi.single μ 1)‖ :=
        mul_nonneg hz3.le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      refine ⟨?_, fun a ha => ?_⟩
      · rw [show f z * g z - 1 = f z * (g z - 1) + (f z - 1) by noncomm_ring, mul_add]
        exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans (mul_le_mul hf
          (by linarith) (norm_nonneg _) hB0)) ih.1)
      · have h1 : ∀ μ, ‖fderiv ℝ (fun w => f w * g w) z (Pi.single μ 1) * a‖ ≤
            B * B * ‖fderiv ℝ g z (Pi.single μ 1)‖ +
              ‖fderiv ℝ f z (Pi.single μ 1) * (g z * a)‖ := fun μ => by
          rw [fderiv_fun_mul' hd1 hd2]
          simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, add_mul, mul_assoc]
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [← mul_assoc]
          refine norm_mul₃_le.trans ?_
          calc _ ≤ B * ‖fderiv ℝ g z (Pi.single μ 1)‖ * B := by gcongr; exact hB a ha
            _ = _ := by ring
        calc _ ≤ z 3 * ∑ μ, (B * B * ‖fderiv ℝ g z (Pi.single μ 1)‖ +
              ‖fderiv ℝ f z (Pi.single μ 1) * (g z * a)‖) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ => h1 μ) hz3.le
          _ = B * B * (z 3 * ∑ μ, ‖fderiv ℝ g z (Pi.single μ 1)‖) +
              z 3 * ∑ μ, ‖fderiv ℝ f z (Pi.single μ 1) * (g z * a)‖ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              ring
          _ ≤ B * B * η (m + 1) + B * B * ∑ l ∈ Finset.Ioc N m, η l := by
              refine add_le_add (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB0 hB0))
                (ih.2 _ (mul_mem hg ha))
              linarith [norm_nonneg (g z - 1)]
          _ = _ := by ring
  have h1 := (key m hm).2 1 G.one_mem
  simp only [mul_one] at h1
  rw [add_mul]
  exact add_le_add (key m hm).1 h1

/-- **Limits of gauge transformations.**  Let gauge transformations carry `F 0` to `F 1`, `F 1` to
`F 2` and so on, and let their supports be locally finite off a closed set `Z` of boundary points
and their sizes be summable.  Then some fields gauge equivalent to `F 0` are near every point off
`Z` equal to `F m` for all large `m`. -/
theorem exists_limit_fields [CompleteSpace 𝔸] (hG : HasCurves G)
    (hF : ∀ m, Carries (h m) (F m) (F (m + 1))) (hη : Summable η) (hη0 : ∀ m, 0 ≤ η m) {B : ℝ}
    (hB : ∀ a ∈ G, ‖a‖ ≤ B) {Z : Set W} (hZ : Z ⊆ (𝓡∂ 4).boundary W) (hM : ∀ m, IsClosed (M m))
    (hMZ : ∀ m, Disjoint (M m) Z)
    (hloc : ∀ x ∉ Z, ∃ V ∈ 𝓝 x, {m | (M m ∩ V).Nonempty}.Finite) :
    ∃ F' : Fields P, IsGaugeEquivalent (F 0) F' ∧ ∀ x ∉ Z, ∃ V, IsOpen V ∧ x ∈ V ∧
      ∃ N, ∀ m ≥ N, ∀ i, ∀ y : interiorOpens W, (y : W) ∈ V →
        F'.connection.form i y = (F m).connection.form i y ∧
          F'.higgs.1 i y = (F m).higgs.1 i y := by
  have hst : ∀ x ∉ Z, ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ N, ∀ m, N < m → ∀ y ∈ V, y ∉ M m := by
    intro x hx
    obtain ⟨V, hV, hfin⟩ := hloc x hx
    obtain ⟨N, hN⟩ := hfin.bddAbove
    obtain ⟨U, hUV, hU, hxU⟩ := mem_nhds_iff.1 hV
    exact ⟨U, hU, hxU, N, fun m hm y hy hyM => hm.not_ge (hN ⟨y, hyM, hUV hy⟩)⟩
  choose! V hV hxV N hN using hst
  have hint : ∀ x : interiorOpens W, (x : W) ∉ Z := fun x hx =>
    (𝓡∂ 4).disjoint_interior_boundary.le_bot ⟨x.2, hZ hx⟩
  obtain ⟨k, hk⟩ := exists_stationary_limit (p := partialProduct h) fun x =>
    ⟨Subtype.val ⁻¹' V x, (hV x (hint x)).preimage continuous_subtype_val |>.mem_nhds
      (hxV x (hint x)), N x, fun m hm i y hy hi => partialProduct_eq hh hm hi fun l hl =>
        hN x (hint x) l hl y hy⟩
  have hk' : ∀ x ∉ Z, ∀ m ≥ N x, ∀ i, ∀ y : interiorOpens W, (y : W) ∈ V x →
      y ∈ (interiorBundle P).baseSet i → k.toFun i i y = (partialProduct h m).toFun i i y :=
    fun x hx m hm i y hy hi => by
      obtain ⟨U, hU, L, hL⟩ := hk y
      rw [hL (max L m) (le_max_left _ _) i y (mem_of_mem_nhds hU) hi]
      exact partialProduct_eq hh (le_max_right _ _) hi fun l hl => hN x hx l (hm.trans_lt hl) y hy
  have hk0 : ∀ x ∈ (𝓡∂ 4).boundary W, IsTrivialAt k x := fun x hx => by
    by_cases hxZ : x ∈ Z
    · obtain ⟨c, hc⟩ := 𝒰.exists_mem_core x
      have hxs := 𝒰.closure_core_subset c (subset_closure hc)
      refine isTrivialAt_of_chart (𝒰.isOrientedChart c).1 hxs (𝒰.source_subset c hxs) ?_
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 G.one_mem)
      have hS : Tendsto (fun m => (B + B * B) * (∑' l, η l - ∑ l ∈ Finset.range (m + 1), η l)) atTop
          (𝓝 0) := by
        have h1 := ((hη.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_sub
          (∑' l, η l)).const_mul (B + B * B)
        rwa [sub_self, mul_zero] at h1
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨L, hL⟩ := (hS.eventually (gt_mem_nhds hε)).exists
      have hcl : IsClosed (⋃ l ∈ Finset.range (L + 1), M l) :=
        isClosed_biUnion_finset fun l _ => hM l
      have hxc : x ∉ ⋃ l ∈ Finset.range (L + 1), M l := by
        simp only [mem_iUnion, not_exists]
        exact fun l _ hl => (hMZ l).le_bot ⟨hl, hxZ⟩
      filter_upwards [preimage_mem_comap ((𝒰.isOpen_core c).mem_nhds hc),
        preimage_mem_comap (hcl.isOpen_compl.mem_nhds hxc)] with y hy hyc
      have hys := 𝒰.closure_core_subset c (subset_closure hy)
      have hyp := param_coords hys
      have hyd := coords_mem_domain hys
      have hy3 := (readIn_coords (𝒰.isOrientedChart c).1 k hys (𝒰.source_subset c hys)).1
      have h1 := gaugeSize_partialProduct_le hh hB hM (le_max_left L (N y)) (c := c)
        (z := coords (𝒰.chart c) y) ⟨⟨hyd, by rwa [mem_preimage, hyp]⟩, hy3⟩ fun l hl hlM => hyc
          (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hl)))
            (by rwa [hyp] at hlM))
      have h2 := gaugeSize_congr (h := k) (h' := partialProduct h (max L (N y))) (i := 𝒰.triv c)
        (𝒰.isOrientedChart c).1 (hV y (hint y)) (fun w hw hwV =>
          hk' y (hint y) _ (le_max_right _ _) _ w hwV hw) hyd hy3
        (by rw [hyp]; exact 𝒰.source_subset c hys) (by rw [hyp]; exact hxV y (hint y))
      rw [Real.dist_eq, sub_zero]
      refine ((abs_of_nonneg (edgeSize_nonneg _ hy3.le)).trans_le (h2.trans_le h1)).trans_lt
        ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_lt hL)
      have hd : Disjoint (Finset.Ioc L (max L (N y))) (Finset.range (L + 1)) := by
        refine Finset.disjoint_left.2 fun l h1 h2 => ?_
        have h3 := (Finset.mem_Ioc.1 h1).1
        have h4 := Finset.mem_range.1 h2
        omega
      rw [le_sub_iff_add_le, ← Finset.sum_union hd]
      exact hη.sum_le_tsum _ fun l _ => hη0 l
    · intro φ hφ hxφ i hi
      refine (isTrivialAt_partialProduct hh (N x) hx φ hφ hxφ i hi).congr' ?_
      filter_upwards [preimage_mem_comap (φ.open_source.mem_nhds hxφ),
        preimage_mem_comap ((P.isOpen_baseSet i).mem_nhds hi),
        preimage_mem_comap ((hV x hxZ).mem_nhds (hxV x hxZ))] with y hy hyi hyV
      have hyp := param_coords hy
      exact (gaugeSize_congr hφ (hV x hxZ) (fun w hw hwV => hk' x hxZ (N x) le_rfl i w hwV hw)
        (coords_mem_domain hy) (readIn_coords hφ k hy hyi).1 (by rwa [hyp]) (by rwa [hyp])).symm
  obtain ⟨F', hF'⟩ := exists_carries hG k (F 0)
  refine ⟨F', hF'.isGaugeEquivalent hk0, fun x hx => ⟨V x, hV x hx, hxV x hx, N x + 1,
    fun m hm i y hy => ?_⟩⟩
  obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  refine Carries.eq_of_eventuallyEq hF' (carries_partialProduct hF m) (fun i hi => ?_) i
  filter_upwards [((hV x hx).preimage continuous_subtype_val).mem_nhds hy,
    ((interiorBundle P).isOpen_baseSet i).mem_nhds hi] with z hz hzi
  exact hk' x hx m (by omega) i z hz hzi

end Products

end FurtherNotions.NahmPole

end
