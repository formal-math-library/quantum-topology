/-
The part of a Seifert surface outside of a tube of the knot.
-/
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.FibreSequence
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.Surface.CollarEuler
import Canon.Lemmas.Surface.PlanarHomotopy
import Canon.Lemmas.Surface.TypeEuler
import Canon.Lemmas.Surface.UnionDisc

/-!
# Seifert surfaces outside of a tube

Let a Seifert surface meet a tube of the knot in one radius at each point of the core. Its part
outside of the tube is connected, and has the Euler characteristic of the whole surface: a collar of
the boundary is removed.

## Main results

* `Knot.IsSeifertSurface.eulerCharacteristic_diff_closedTube`
* `Knot.IsSeifertSurface.isConnected_inter_exterior`
-/

open Set Function Topology AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Link (𝓡 3) M 1} {T : Tube K} {F : Set M} {σ : ℝ → Circle}

omit [T2Space M] in
/-- The knot lies in its tubes. -/
theorem Tube.carrier_subset_closedTube (T : Tube K) : K.carrier ⊆ T.closedTube :=
  iUnion_subset fun i => range_subset_iff.2 fun t => by
    rw [← T.core, T.apply_mem_closedTube_iff, norm_zero]
    exact zero_le_one

/-- **A Seifert surface outside of a tube** has the Euler characteristic of the whole surface. -/
theorem IsSeifertSurface.eulerCharacteristic_diff_closedTube (hF : IsSeifertSurface K F) {g : ℕ}
    (hg : Surface.IsOfType F g 1 0) (hσ : Continuous σ) (hσp : Periodic σ (2 * Real.pi))
    (hσF : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → (T 0 (t, w) ∈ F ↔ w = (‖w‖ : ℂ) * (σ t : ℂ))) :
    (∃ N, IsHomologyFinite ↥(F \ T.closedTube) N) ∧
      eulerCharacteristic ↥(F \ T.closedTube) = 1 - 2 * g := by
  obtain ⟨⟨N, hN⟩, hχ⟩ := hg.eulerCharacteristic_eq_of_compact
  obtain ⟨e⟩ := hg.nonempty_homotopyEquiv_planar
  have hP (x : {x : F // Surface.IsPlanarAt x}) : Surface.IsPlanarAt x :=
    (Surface.isPlanarAt_subtype_iff Surface.isOpen_setOf_isPlanarAt).1 x.2
  choose c hc using hP
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) {x : F // Surface.IsPlanarAt x} :=
    { atlas := range c, chartAt := c, mem_chart_source := hc, chart_mem_atlas := mem_range_self }
  -- the part of the surface in the tube
  have hσe (t : ℝ) : σ (Complex.arg (Circle.exp t)) = σ t := by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    rw [hm]
    exact hσp.int_mul m t
  have hσ' : Continuous fun z : Circle => σ (Complex.arg z) :=
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.2
      (hσ.congr fun t => (hσe t).symm)
  let w (p : Circle × ℝ) : ℂ := (Real.exp (-max 0 p.2) : ℝ) * (σ (Complex.arg p.1) : ℂ)
  have hw : Continuous w := by
    have := hσ'.comp (continuous_fst (X := Circle) (Y := ℝ))
    exact (by fun_prop : Continuous fun p : Circle × ℝ => ((Real.exp (-max 0 p.2) : ℝ) : ℂ)).mul
      (continuous_subtype_val.comp this)
  have hn (p : Circle × ℝ) : ‖w p‖ = Real.exp (-max 0 p.2) := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hwF (p : Circle × ℝ) : T 0 (Complex.arg p.1, w p) ∈ F :=
    (hσF _ _ (by rw [hn]; exact Real.exp_le_one_iff.2 (by simp))).2 (by rw [hn])
  have hwK (p : Circle × ℝ) : Surface.IsPlanarAt (⟨_, hwF p⟩ : F) := by
    refine (hF.isPlanarAt_iff _).2 (T.mem_complement 0 _ ?_)
    rw [← norm_ne_zero_iff, hn]
    exact (Real.exp_pos _).ne'
  let κ (p : Circle × ℝ) : {x : F // Surface.IsPlanarAt x} := ⟨⟨_, hwF p⟩, hwK p⟩
  have hκ : Continuous κ := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have h := (T.continuous_apply_int_mul_arg 0 1).comp (continuous_fst.prodMk hw)
    simpa [comp_def] using h
  have hi : InjOn κ (univ ×ˢ Ici 0) := by
    rintro ⟨z, s⟩ ⟨-, hs⟩ ⟨z', s'⟩ ⟨-, hs'⟩ h
    obtain ⟨-, h1, k, hk⟩ := T.injective (congrArg (fun x => x.1.1) h)
    refine Prod.ext ?_ ?_
    · rw [← Circle.exp_arg z, ← Circle.exp_arg z']
      exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
    · have h2 := congrArg norm h1
      rw [hn, hn] at h2
      simpa [max_eq_right (mem_Ici.1 hs), max_eq_right (mem_Ici.1 hs')] using h2
  have hr : κ '' (univ ×ˢ Ici 0) = {x | x.1.1 ∈ T.closedTube} := by
    ext x
    constructor
    · rintro ⟨p, -, rfl⟩
      exact T.apply_mem_closedTube_iff.2 (by rw [hn]; exact Real.exp_le_one_iff.2 (by simp))
    · intro hx
      obtain ⟨i, ⟨t, v⟩, ⟨-, hv⟩, h⟩ := mem_iUnion.1 hx
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [mem_closedBall_zero_iff] at hv
      have hv0 : 0 < ‖v‖ := by
        refine norm_pos_iff.2 fun h0 => (hF.isPlanarAt_iff _).1 x.2 ?_
        rw [← h, h0, T.core]
        exact mem_iUnion.2 ⟨0, t, rfl⟩
      refine ⟨(Circle.exp t, -Real.log ‖v‖), ⟨trivial, ?_⟩, Subtype.ext (Subtype.ext ?_)⟩
      · exact neg_nonneg.2 (Real.log_nonpos hv0.le hv)
      · refine Eq.trans ?_ h
        show T 0 (_, w _) = _
        have hwv : w (Circle.exp t, -Real.log ‖v‖) = v := by
          simp only [w]
          rw [hσe, max_eq_right (neg_nonneg.2 (Real.log_nonpos hv0.le hv)), neg_neg,
            Real.exp_log hv0]
          exact ((hσF t v hv).1 (h ▸ x.1.2)).symm
        rw [hwv]
        simpa using T.apply_arg_exp 0 t v
  have hcl : IsClosed (κ '' (univ ×ˢ Ici 0)) := by
    rw [hr]
    exact T.isClosed_closedTube.preimage (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨-, ⟨N', hN'⟩, h⟩ := Surface.lowersEuler_halfOpenAnnulus (hN.of_homotopyEquiv e)
    hκ.continuousOn hi hcl
  rw [hr] at hN' h
  have hKT := T.carrier_subset_closedTube
  let f : ↥{x : {x : F // Surface.IsPlanarAt x} | x.1.1 ∈ T.closedTube}ᶜ ≃ₜ ↥(F \ T.closedTube) :=
    { toFun := fun x => ⟨x.1.1, x.1.1.2, x.2⟩
      invFun := fun y => ⟨⟨⟨y, y.2.1⟩, (hF.isPlanarAt_iff _).2 fun hy => y.2.2 (hKT hy)⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨⟨N', hN'.of_homeomorph f⟩, ?_⟩
  rw [← eulerCharacteristic_eq_of_homeomorph f, h, eulerCharacteristic_eq_of_homotopyEquiv e, hχ]
  push_cast
  ring

/-- **A Seifert surface outside of a tube** is connected. -/
theorem IsSeifertSurface.isConnected_inter_exterior (hF : IsSeifertSurface K F)
    (hσF : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → (T 0 (t, w) ∈ F ↔ w = (‖w‖ : ℂ) * (σ t : ℂ))) :
    IsConnected (F ∩ T.exterior) := by
  have hs : ContinuousOn (T.shrink 1) (F \ K.carrier) := fun x hx =>
    ((T.continuousAt_shrink 1 (x := x) hx.2).comp (f := fun x => (1, x))
      (by fun_prop)).continuousWithinAt
  convert hF.isPathConnected_diff.isConnected.image _ hs using 1
  refine Subset.antisymm (fun x hx => ⟨x, ⟨hx.1, T.exterior_subset_coe_complement hx.2⟩,
    T.shrink_of_mem_exterior le_rfl hx.2⟩) ?_
  rintro _ ⟨x, ⟨hx, hxK⟩, rfl⟩
  refine ⟨?_, T.shrink_one_mem_exterior hxK⟩
  by_cases h : x ∈ T.exterior
  · rwa [T.shrink_of_mem_exterior le_rfl h]
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 (not_not.1 h)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [mem_ball_zero_iff] at hw
  have h1 := (hσF t w hw.le).1 hx
  have hw0 : (‖w‖ : ℂ) ≠ 0 := by
    rintro h0
    rw [Complex.ofReal_eq_zero, norm_eq_zero] at h0
    refine hxK (mem_iUnion.2 ⟨0, t, ?_⟩)
    rw [h0, T.core]
  have h2 : Tube.radial (fun r => max r 1) w = σ t := by
    rw [Tube.radial, max_eq_right hw.le, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one, one_div, inv_mul_eq_iff_eq_mul₀ hw0]
    exact h1
  rw [T.shrink_apply, h2, hσF t _ (σ t).norm_coe.le, (σ t).norm_coe]
  simp

end Knot
