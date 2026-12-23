/-
Maps of marked surfaces that extend over the marked points.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Meridians

/-!
# Maps that extend over marked points

If a map in the class of a marked surface is defined in the marked points as well, the loops around
them have trivial images.

## Main results

* `MarkedSurface.elem_eq_one`: the elements `μ_γ` of all paths are `1`.
-/

open Set Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT.MarkedSurface

variable {X : Type*} [TopologicalSpace X] {x : X} {M : MarkedSurface X x} {p : M.Point}
  {a : M.marks} {r : ℝ}

/-- The loop around a marked point can be contracted across this point. -/
theorem spin_homotopic_refl (hr : IsSmall a r) {b : ↥M.marksᶜ} (hb : (b : M.M) ∈ punctured a r) :
    ((spin hr hb).map continuous_subtype_val).Homotopic (.refl (b : M.M)) := by
  let c := extChartAt (𝓡 2) (a : M.M)
  let q (s : I) : EuclideanSpace ℝ (Fin 2) :=
    c a + rot (spinSign a * (2 * Real.pi * s)) (c b - c a)
  let l (p : I × I) : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap (q p.2) (c b) (p.1 : ℝ)
  have hq : Continuous q := continuous_const.add (continuous_rot.comp
    (f := fun s : I => (spinSign a * (2 * Real.pi * s), c b - c a)) (by fun_prop))
  have hl : ∀ p, l p ∈ Metric.ball (c a) r := fun p => (convex_ball _ _).lineMap_mem
    (by rw [mem_ball_iff_norm, add_sub_cancel_left]; exact (norm_rot _ _).trans_lt hb.2.2)
    (mem_ball_iff_norm.2 hb.2.2) p.1.2
  exact ⟨
    { toFun := fun p => c.symm (l p)
      continuous_toFun := (continuousOn_extChartAt_symm (a : M.M)).comp_continuous
        (by fun_prop) fun p => (hr.2 _ (hl p)).1
      map_zero_left := fun s => congrArg c.symm (AffineMap.lineMap_apply_zero _ _)
      map_one_left := fun s => (congrArg c.symm (AffineMap.lineMap_apply_one _ _)).trans
        (c.left_inv hb.1)
      prop' := fun u s hs => by
        have hq : q s = c b := by
          have hc : Real.cos (spinSign a * (2 * Real.pi * s)) = 1 := by
            rw [cos_spinSign_mul]
            rcases hs with rfl | rfl <;> simp
          exact (congrArg (c a + ·) (rot_of_cos_eq_one hc _)).trans (add_sub_cancel _ _)
        refine congrArg c.symm (Eq.trans ?_ hq.symm)
        show AffineMap.lineMap (q s) (c b) (u : ℝ) = _
        rw [hq, AffineMap.lineMap_same_apply] }⟩

/-- If the map of a marked surface extends over its marked points, these have the degree `1`. -/
theorem elem_eq_one {G : Type*} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)
    (g : M.mapClass.Rep) (f : C(M.M, X)) (hf : ∀ m, g.1.1 m = f m) {γ : M.Arrival p a}
    {μ : M.Loop p} (h : γ.IsMeridian μ) : elem φ μ = 1 := by
  have := nhdsLT_neBot_of_exists_lt (b := (1 : I)) ⟨0, zero_lt_one⟩
  obtain ⟨r, hr⟩ := exists_isSmall a
  obtain ⟨t, ht⟩ := (γ.eventually_isLate hr).exists
  obtain rfl := h.eq_around hr ht
  let β : Path p.1 p.1 := ((γ.cut t ht.1).trans (spin hr (ht.2 t le_rfl ht.1))).trans
    (γ.cut t ht.1).symm
  have h₁ : Path.Homotopic.Quotient.mk (β.map continuous_subtype_val) = .refl _ := by
    rw [Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.2 (spin_homotopic_refl hr (ht.2 t le_rfl ht.1)),
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
    exact Path.Homotopic.Quotient.trans_symm (.mk ((γ.cut t ht.1).map continuous_subtype_val))
  have e : x = f p.1 := (g.1.2 p.1 p.2).symm.trans (hf p.1)
  have h₂ : Path.Homotopic.Quotient.mk ((β.map g.1.1.continuous).cast (g.1.2 p.1 p.2).symm
      (g.1.2 p.1 p.2).symm) = .refl x := by
    have h : (β.map g.1.1.continuous).cast (g.1.2 p.1 p.2).symm (g.1.2 p.1 p.2).symm =
        ((β.map continuous_subtype_val).map f.continuous).cast e e :=
      Path.ext (funext fun s => hf (β s))
    refine (congrArg Path.Homotopic.Quotient.mk h).trans
      ((congrArg (fun c => (Path.Homotopic.Quotient.map c f).cast e e) h₁).trans ?_)
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ => e.symm))
  have h₃ : elem φ (p := p) (.mk β) = φ (.op (FundamentalGroup.fromPath
      (.mk ((β.map g.1.1.continuous).cast (g.1.2 p.1 p.2).symm (g.1.2 p.1 p.2).symm)))) :=
    congrArg (Quotient.lift _ _) g.2.symm
  exact h₃.trans ((congrArg (fun c => φ (.op (FundamentalGroup.fromPath c))) h₂).trans (map_one φ))

end FurtherTheory.GraphHQFT.MarkedSurface
