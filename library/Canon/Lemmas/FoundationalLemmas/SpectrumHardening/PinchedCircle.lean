import Canon.Lemmas.Topology.WeakHomotopyEquivComponents
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# A weakly contractible space that is not contractible

The pinched circle is the graph of `t ↦ sin (π / (1 - t))`, `0 ≤ t < 1`, over the circle: the points
of the graph at the zeros of the sine tend to the point over `0` as `t` tends to `1`, but no path
arrives there from the left, since the sine would have to take the value `1` arbitrarily near. So
its continuous images of cubes are images of cubes in `[0, 1)`, and its map to a point is a weak
homotopy equivalence, while its projection to the circle does not lift to the line, so that it is
not contractible. It can stand in front of a sequence of points, where homotopy equivalences are
needed and weak homotopy equivalences would not do.

## Main definitions

* `FoundationalLemmas.SpectrumHardening.PinchedCircle`: the space.

## Main results

* `FoundationalLemmas.SpectrumHardening.PinchedCircle.isWeakHomotopyEquiv_toUnique`
* `FoundationalLemmas.SpectrumHardening.PinchedCircle.not_contractibleSpace`
-/

noncomputable section

open scoped unitInterval Topology.Homotopy
open Topology Filter

namespace FoundationalLemmas.SpectrumHardening

/-- The pinched circle: the numbers `t` in `[0, 1)`, with the topology of the points
`(t mod 1, sin (π / (1 - t)))`. -/
def PinchedCircle : Type :=
  {t : ℝ // 0 ≤ t ∧ t < 1}

namespace PinchedCircle

/-- The number of a point. -/
def val (a : PinchedCircle) : ℝ :=
  Subtype.val a

/-- The parameter lies in the half-open interval. -/
theorem val_mem (a : PinchedCircle) : a.val ∈ Set.Ico (0 : ℝ) 1 :=
  Subtype.property a

/-- The point of a number in `[0, 1)`. -/
def ofMem (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : PinchedCircle :=
  ⟨t, ht⟩

/-- The parameter of the point with a given parameter. -/
@[simp] theorem val_ofMem (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : (ofMem t ht).val = t :=
  rfl

/-- A point is determined by its parameter. -/
theorem val_injective : Function.Injective val :=
  fun _ _ h => Subtype.ext h

/-- The point over `0`. -/
def zero : PinchedCircle :=
  ofMem 0 ⟨le_rfl, one_pos⟩

/-- The height of the graph over `t`. -/
def height (t : ℝ) : ℝ :=
  Real.sin (Real.pi / (1 - t))

/-- The position of a point in the product of the circle and the line. -/
def position (a : PinchedCircle) : UnitAddCircle × ℝ :=
  ((a.val : UnitAddCircle), height a.val)

/-- The topology of the pinched circle. -/
instance : TopologicalSpace PinchedCircle :=
  .induced position inferInstance

/-- The position is continuous. -/
theorem continuous_position : Continuous position :=
  continuous_induced_dom

/-- The inclusion of the interval `[0, 1)` is continuous. -/
theorem continuous_of_continuous_val {A : Type*} [TopologicalSpace A] {f : A → PinchedCircle}
    (hf : Continuous fun a => (f a).val) : Continuous f :=
  continuous_induced_rng.2 (((AddCircle.continuous_mk' (1 : ℝ)).comp hf).prodMk
    (Real.continuous_sin.comp (continuous_const.div (continuous_const.sub hf)
      fun a => sub_ne_zero.2 (f a).val_mem.2.ne')))

/-- The height is `0` at `1 - 1 / k`. -/
theorem height_one_sub (k : ℕ) : height (1 - 1 / k) = 0 := by
  rw [height, show (1 : ℝ) - (1 - 1 / k) = 1 / k by ring, div_div_eq_mul_div, div_one, mul_comm]
  exact Real.sin_nat_mul_pi k

/-- The height is `1` at `1 - 2 / (4 m + 1)`. -/
theorem height_peak (m : ℕ) : height (1 - 2 / (4 * m + 1)) = 1 := by
  have h : (4 * m + 1 : ℝ) ≠ 0 := by positivity
  rw [height, show Real.pi / (1 - (1 - 2 / (4 * (m : ℝ) + 1))) =
    Real.pi / 2 + m * (2 * Real.pi) by field_simp; ring, Real.sin_add_nat_mul_two_pi,
    Real.sin_pi_div_two]

/-- Numbers with the same class in the circle differ by an integer. -/
theorem exists_int_of_coe_eq {x y : ℝ} (h : (x : UnitAddCircle) = (y : UnitAddCircle)) :
    ∃ j : ℤ, x - y = j := by
  obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 h)
  exact ⟨j, by simpa using hj.symm⟩

/-- A continuous lift `g` to the line of a path of the pinched circle stays in every interval
`[k, ∞)` that it meets, `k` an integer. -/
theorem le_of_lift {γ : C(I, PinchedCircle)} {g : C(I, ℝ)}
    (hg : ∀ s, (g s : UnitAddCircle) = ((γ s).val : UnitAddCircle)) {k : ℤ} {u : I}
    (hu : (k : ℝ) ≤ g u) (v : I) : (k : ℝ) ≤ g v := by
  by_contra hv
  rw [not_le] at hv
  have hclop : ¬IsClopen {s | g s < k} := fun h => by
    rcases isClopen_iff.1 h with h | h
    · exact (Set.eq_empty_iff_forall_notMem.1 h v) hv
    · exact (Set.eq_univ_iff_forall.1 h u).not_ge hu
  obtain ⟨s, hs, hs'⟩ : ∃ s ∈ closure {s | g s < k}, s ∉ {s | g s < k} := by
    by_contra h
    push Not at h
    exact hclop ⟨closure_subset_iff_isClosed.1 h, isOpen_lt g.continuous continuous_const⟩
  have hsk : g s = k := le_antisymm
    (closure_lt_subset_le g.continuous continuous_const hs) (not_lt.1 hs')
  have hfract : ∀ r, (γ r).val = Int.fract (g r) := fun r => by
    obtain ⟨j, hj⟩ := exists_int_of_coe_eq (hg r)
    exact (Int.fract_eq_iff.2 ⟨(γ r).val_mem.1, (γ r).val_mem.2, j, by linarith⟩).symm
  have hF : Continuous fun r => height (Int.fract (g r)) := by
    simpa only [Function.comp_def, position, hfract] using
      (continuous_position.comp γ.continuous).snd
  have hF0 : height (Int.fract (g s)) < 1 := by
    simp [hsk, height]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hF continuous_const) s hF0
  obtain ⟨w, hw, hwk⟩ := mem_closure_iff_nhds.1 hs _ (Metric.ball_mem_nhds s hε)
  change g w < k at hwk
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / min ((k : ℝ) - g w) 1)
  have hpos : 0 < min ((k : ℝ) - g w) 1 := lt_min (sub_pos.2 hwk) one_pos
  let t : ℝ := 2 / (4 * m + 1)
  have ht0 : 0 < t := by positivity
  have ht : t < min ((k : ℝ) - g w) 1 := by
    rw [div_lt_iff₀ hpos] at hm
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hconn : IsPreconnected (Metric.ball s ε) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have : ((↑) : I → ℝ) '' Metric.ball s ε = Metric.ball (s : ℝ) ε ∩ I := by
      ext x
      simp
    rw [this, Real.ball_eq_Ioo]
    exact (Set.OrdConnected.inter Set.ordConnected_Ioo Set.ordConnected_Icc).isPreconnected
  obtain ⟨r, hr, hgr⟩ := hconn.intermediate_value hw (Metric.mem_ball_self hε)
    g.continuous.continuousOn (show (k : ℝ) - t ∈ Set.Icc (g w) (g s) from
      ⟨by have := min_le_left ((k : ℝ) - g w) 1; linarith, by linarith⟩)
  have h1 : Int.fract (g r) = 1 - t := Int.fract_eq_iff.2
    ⟨by have := min_le_right ((k : ℝ) - g w) 1; linarith, by linarith, k - 1,
      by rw [hgr]; push_cast; ring⟩
  have h2 : height (Int.fract (g r)) < 1 := hball hr
  rw [h1, height_peak m] at h2
  exact lt_irrefl _ h2

/-- A continuous lift to the line of a path that starts in `[0, 1)` is the path itself. -/
theorem eq_val_of_lift {γ : C(I, PinchedCircle)} {g : C(I, ℝ)}
    (hg : ∀ s, (g s : UnitAddCircle) = ((γ s).val : UnitAddCircle)) (h0 : g 0 = (γ 0).val) (s : I) :
    g s = (γ s).val := by
  obtain ⟨j, hj⟩ := exists_int_of_coe_eq (hg s)
  have hlow : (0 : ℝ) ≤ g s := by
    simpa using le_of_lift hg (k := 0) (u := 0) (by simpa [h0] using (γ 0).val_mem.1) s
  have hhigh : g s < 1 := by
    by_contra h
    rw [not_lt] at h
    have := le_of_lift hg (k := 1) (u := s) (by simpa using h) 0
    rw [h0, Int.cast_one] at this
    exact this.not_gt (γ 0).val_mem.2
  have h1 : (-1 : ℝ) < j ∧ (j : ℝ) < 1 :=
    ⟨by linarith [(γ s).val_mem.2], by linarith [(γ s).val_mem.1]⟩
  norm_cast at h1
  rw [show j = 0 by omega, Int.cast_zero] at hj
  linarith

/-- On a cube a continuous map to the pinched circle is a continuous map to `[0, 1)`. -/
theorem continuous_val_comp {m : ℕ} (γ : C(Fin m → I, PinchedCircle)) :
    Continuous fun a => (γ a).val := by
  let scale : C(I × (Fin m → I), Fin m → I) := ⟨fun p i => p.1 * p.2 i, by fun_prop⟩
  let H : C(I × (Fin m → I), UnitAddCircle) :=
    ⟨fun p => (position (γ (scale p))).1,
      (continuous_position.comp (γ.continuous.comp scale.continuous)).fst⟩
  let o : Fin m → I := fun _ => 0
  have hcov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have h0 : ∀ a, H (0, a) = ((γ o).val : UnitAddCircle) := fun a => by
    simp [H, scale, o, position]
  let L := hcov.liftHomotopy H (ContinuousMap.const _ (γ o).val) h0
  have hL : ∀ a, L (1, a) = (γ a).val := fun a => by
    let η : C(I, Fin m → I) := ⟨fun t => scale (t, a), by fun_prop⟩
    have hlift : ∀ t, (L (t, a) : UnitAddCircle) = H (t, a) := fun t =>
      congrFun (hcov.liftHomotopy_lifts H (ContinuousMap.const _ (γ o).val) h0) (t, a)
    have := eq_val_of_lift (γ := γ.comp η) (g := ⟨fun t => L (t, a), by fun_prop⟩)
      hlift (by
        show L (0, a) = (γ (scale (0, a))).val
        rw [show scale (0, a) = o from funext fun i => by simp [scale, o]]
        exact hcov.liftHomotopy_zero H _ h0 a) 1
    simpa [η, scale] using this
  exact (L.continuous.comp (continuous_const.prodMk continuous_id)).congr hL

/-- Two points of the pinched circle are joined by a path. -/
instance : PathConnectedSpace PinchedCircle where
  nonempty := ⟨zero⟩
  joined a b := by
    let f : I → PinchedCircle := fun s => ofMem ((1 - (s : ℝ)) * a.val + s * b.val)
      (convex_Ico (𝕜 := ℝ) (0 : ℝ) 1 a.val_mem b.val_mem (sub_nonneg.2 s.2.2) s.2.1 (by ring))
    exact ⟨⟨⟨f, continuous_of_continuous_val (by simp only [f, val_ofMem]; fun_prop)⟩,
      val_injective (by simp [f]), val_injective (by simp [f])⟩⟩

/-- The homotopy groups of the pinched circle are trivial at every point. -/
theorem subsingleton_homotopyGroup (m : ℕ) (x : PinchedCircle) :
    Subsingleton (π_ m PinchedCircle x) := by
  have key : ∀ γ : Ω^ (Fin m) PinchedCircle x, GenLoop.Homotopic γ GenLoop.const := fun γ => by
    let f : I × (Fin m → I) → PinchedCircle := fun p =>
      ofMem ((1 - (p.1 : ℝ)) * (γ p.2).val + p.1 * x.val) (convex_Ico (𝕜 := ℝ) (0 : ℝ) 1
        (γ p.2).val_mem x.val_mem (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring))
    have hval : Continuous fun p : I × (Fin m → I) => (γ p.2).val :=
      (continuous_val_comp γ.1).comp continuous_snd
    exact ⟨{ toFun := f
             continuous_toFun := continuous_of_continuous_val
               (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul hval).add
                 ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
             map_zero_left := fun a => val_injective (by simp [f])
             map_one_left := fun a => val_injective (by simp [f])
             prop' := fun s a ha => val_injective (by
               show (1 - (s : ℝ)) * (γ a).val + s * x.val = (γ a).val
               rw [show γ a = x from γ.property a ha]
               ring) }⟩
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with | _ γ => ?_
  induction b using Quotient.inductionOn with | _ δ => ?_
  exact Quotient.sound ((key γ).trans (key δ).symm)

/-- The map of the pinched circle to a one-point space is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_toUnique {Y : Type} [TopologicalSpace Y] [Subsingleton Y]
    (f : C(PinchedCircle, Y)) : f.IsWeakHomotopyEquiv := by
  have : PathConnectedSpace Y :=
    ⟨⟨f zero⟩, fun y z => Subsingleton.elim y z ▸ Joined.refl y⟩
  obtain ⟨hX, hX'⟩ := pathConnectedSpace_iff_zerothHomotopy.1
    (inferInstance : PathConnectedSpace PinchedCircle)
  obtain ⟨-, hY⟩ := pathConnectedSpace_iff_zerothHomotopy.1 this
  refine ⟨⟨fun _ _ _ => Subsingleton.elim _ _,
    fun y => ⟨ZerothHomotopy.mk zero, Subsingleton.elim _ y⟩⟩, fun m x => ?_⟩
  have := subsingleton_homotopyGroup m x
  have : Subsingleton (π_ m Y (f x)) := ⟨fun p q => by
    induction p using Quotient.inductionOn with | _ γ => ?_
    induction q using Quotient.inductionOn with | _ δ => ?_
    exact congrArg _ (GenLoop.ext _ _ fun _ => Subsingleton.elim _ _)⟩
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨default, Subsingleton.elim _ y⟩⟩

/-- The pinched circle is not contractible: its projection to the circle is not null homotopic. -/
theorem not_contractibleSpace : ¬ContractibleSpace PinchedCircle := by
  intro h
  obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic PinchedCircle
  have hcov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let K : C(I × PinchedCircle, UnitAddCircle) :=
    ⟨fun p => (position (H (σ p.1, p.2))).1,
      (continuous_position.comp (H.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))).fst⟩
  have hK0 : ∀ a, K (0, a) = (c.val : UnitAddCircle) := fun a => by
    simp [K, position]
  let L := hcov.liftHomotopy K (ContinuousMap.const _ c.val) hK0
  let g : C(PinchedCircle, ℝ) := L.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  have hg : ∀ a, (g a : UnitAddCircle) = (a.val : UnitAddCircle) := fun a => by
    have := congrFun (hcov.liftHomotopy_lifts K (ContinuousMap.const _ c.val) hK0) (1, a)
    refine Eq.trans this ?_
    show (position (H (σ (1 : I), a))).1 = _
    rw [unitInterval.symm_one, H.apply_zero]
    rfl
  let o : PinchedCircle := zero
  let e : Set.Ico (0 : ℝ) 1 → PinchedCircle := fun t => ofMem t.1 t.2
  have he : Continuous e := continuous_of_continuous_val continuous_subtype_val
  have hconst : ∀ t, g (e t) - t.1 = g o := fun t => by
    have hd : Continuous fun t => g (e t) - t.1 :=
      (g.continuous.comp he).sub continuous_subtype_val
    have hint : ∀ t, g (e t) - t.1 ∈ Set.range ((↑) : ℤ → ℝ) := fun t => by
      obtain ⟨j, hj⟩ := exists_int_of_coe_eq (hg (e t))
      exact ⟨j, by simp only [e, val_ofMem] at hj ⊢; linarith⟩
    have : PreconnectedSpace (Set.Ico (0 : ℝ) 1) :=
      Subtype.preconnectedSpace isPreconnected_Ico
    choose j hj using hint
    have hjc : Continuous j := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2
      (by simpa only [Function.comp_def, hj] using hd)
    have := congrArg (fun i : ℤ => (i : ℝ))
      (PreconnectedSpace.constant ‹_› hjc (x := t) (y := ⟨0, le_rfl, one_pos⟩))
    simp only [hj] at this
    simpa [e, o, zero] using this
  let p : ℕ → PinchedCircle := fun k =>
    ofMem (1 - 1 / (k + 1))
      ⟨sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith [k.cast_nonneg (α := ℝ)])),
        sub_lt_self _ (by positivity)⟩
  have hlim : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / (k + 1)) atTop (𝓝 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)
  have hp : Tendsto p atTop (𝓝 o) := by
    rw [IsInducing.tendsto_nhds_iff (g := position) ⟨rfl⟩]
    refine Tendsto.prodMk_nhds ?_ ?_
    · show Tendsto (fun k => ((p k).val : UnitAddCircle)) atTop (𝓝 ((o.val : ℝ) : UnitAddCircle))
      rw [show ((o.val : ℝ) : UnitAddCircle) = ((1 : ℝ) : UnitAddCircle) from
        (AddCircle.coe_period (1 : ℝ)).symm]
      exact ((AddCircle.continuous_mk' (1 : ℝ)).tendsto (1 : ℝ)).comp hlim
    · refine (tendsto_const_nhds (x := height o.val)).congr fun k => ?_
      show height o.val = height (1 - 1 / ((k : ℝ) + 1))
      rw [← Nat.cast_succ, height_one_sub]
      rw [show o.val = 0 from rfl, height, sub_zero, div_one, Real.sin_pi]
  have h1 : Tendsto (fun k => g (p k)) atTop (𝓝 (g o)) := (g.continuous.tendsto o).comp hp
  have h2 : Tendsto (fun k => g (p k)) atTop (𝓝 (1 + g o)) :=
    (hlim.add_const (g o)).congr fun k => by
      have : g (p k) - (1 - 1 / ((k : ℝ) + 1)) = g o := hconst ⟨(p k).val, (p k).val_mem⟩
      linarith
  linarith [tendsto_nhds_unique h1 h2]

end PinchedCircle

end FoundationalLemmas.SpectrumHardening
