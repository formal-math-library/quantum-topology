/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Colouring

/-!
# `G`-graphs with a map of the whole manifold

## Main results

* `FurtherTheory.GraphHQFT.GGraph.degree_eq_one`: if the map of a `G`-graph extends over the graph,
  its arcs have the degree `1`.
-/

open Set
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

/-- A loop around an arc can be contracted across the arc. -/
theorem RibbonGraph.meridian_homotopic_refl {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)
    (r : Fin Γ.arcs) :
    ((Γ.meridian r).map continuous_subtype_val).Homotopic (.refl (Γ.copy (.inl r) : W.W)) := by
  let q (s : I) : ℝ × ℝ × ℝ :=
    (1 / 2 - Real.sin (2 * Real.pi * s) / 2, 1 / 2, Real.cos (2 * Real.pi * s))
  let l (p : I × I) : ℝ × ℝ × ℝ := AffineMap.lineMap (q p.2) (1 / 2, 1 / 2, 1) (p.1 : ℝ)
  have hbox : Convex ℝ box := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have hl : ∀ p, l p ∈ box := fun p =>
    hbox.lineMap_mem (meridian_mem_box p.2) ⟨by norm_num, by norm_num, by norm_num⟩ p.1.2
  have h₀ : ∀ s, l (0, s) = q s := fun s => AffineMap.lineMap_apply_zero _ _
  exact ⟨
    { toFun := fun p => Γ.arc r (l p)
      continuous_toFun := (Γ.continuousOn_thick (.inl r)).comp_continuous (by fun_prop) hl
      map_zero_left := fun s => congrArg (Γ.arc r) (h₀ s)
      map_one_left := fun s => congrArg (Γ.arc r) (AffineMap.lineMap_apply_one _ _)
      prop' := fun u s hs => by
        have hq : q s = (1 / 2, 1 / 2, 1) := by rcases hs with rfl | rfl <;> simp [q]
        refine congrArg (Γ.arc r) (Eq.trans ?_ hq.symm)
        show AffineMap.lineMap (q s) (1 / 2, 1 / 2, 1) (u : ℝ) = _
        rw [hq, AffineMap.lineMap_same_apply] }⟩

variable {X : Type*} [TopologicalSpace X] {x : X} {G : Type*} [Group G]

/-- If the map of a `G`-graph extends over the graph, its arcs have the degree `1`. -/
theorem GGraph.degree_eq_one (φ : FundamentalGroup.Concat X x ≃* G) {P : GGraph X x}
    (g : P.mapClass.Rep) (f : C(P.space.W, X)) (hf : ∀ w, g.1.1 w = f w) {p : P.Point}
    {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) : degree φ γ = 1 := by
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  let β : Path p.1 p.1 := (δ.trans (P.graph.meridian r)).trans δ.symm
  have h₁ : Path.Homotopic.Quotient.mk (β.map continuous_subtype_val) = .refl _ := by
    rw [Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.2 (P.graph.meridian_homotopic_refl r),
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
    exact Path.Homotopic.Quotient.trans_symm (.mk (δ.map continuous_subtype_val))
  have e : x = f p.1 := (g.1.2 p.1 p.2).symm.trans (hf p.1)
  have h₂ : Path.Homotopic.Quotient.mk ((β.map g.1.1.continuous).cast (g.1.2 p.1 p.2).symm
      (g.1.2 p.1 p.2).symm) = .refl x := by
    have h : (β.map g.1.1.continuous).cast (g.1.2 p.1 p.2).symm (g.1.2 p.1 p.2).symm =
        ((β.map continuous_subtype_val).map f.continuous).cast e e :=
      Path.ext (funext fun s => hf (β s))
    refine (congrArg Path.Homotopic.Quotient.mk h).trans
      ((congrArg (fun c => (Path.Homotopic.Quotient.map c f).cast e e) h₁).trans ?_)
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ => e.symm))
  have h₃ : elem φ (p := p) (q := p) (.mk β) = φ (.op (FundamentalGroup.fromPath
      (.mk ((β.map g.1.1.continuous).cast (g.1.2 p.1 p.2).symm (g.1.2 p.1 p.2).symm)))) :=
    congrArg (Quotient.lift _ _) g.2.symm
  exact h₃.trans ((congrArg (fun c => φ (.op (FundamentalGroup.fromPath c))) h₂).trans (map_one φ))

end FurtherTheory.GraphHQFT
