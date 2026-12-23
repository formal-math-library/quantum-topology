/-
Naturality on a fundamental groupoid is a local property.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval

/-!
# Natural transformations from local squares

Two functors on a fundamental groupoid with a morphism at every point: if near each point these
morphisms commute with the images of the paths that stay there, they commute with all paths.

## Main statements

* `FundamentalGroupoid.naturality_of_local`: the square of every path commutes.
-/

open CategoryTheory Set unitInterval Topology

namespace FundamentalGroupoid

universe u v w

variable {X : Type u} [TopologicalSpace X] {C : Type v} [Category.{w} C]

/-- **Naturality is local.** -/
theorem naturality_of_local (F G : FundamentalGroupoid X ⥤ C) (η : ∀ x : X, F.obj ⟨x⟩ ⟶ G.obj ⟨x⟩)
    (h : ∀ x : X, ∃ W ∈ 𝓝 x, ∀ {y z : X} (γ : Path y z), (∀ t, γ t ∈ W) →
      F.map (X := ⟨y⟩) (Y := ⟨z⟩) (Path.Homotopic.Quotient.mk γ) ≫ η z =
        η y ≫ G.map (X := ⟨y⟩) (Y := ⟨z⟩) (Path.Homotopic.Quotient.mk γ))
    {p q : FundamentalGroupoid X} (f : p ⟶ q) : F.map f ≫ η q.as = η p.as ≫ G.map f := by
  induction f using Quotient.inductionOn with | h γ => ?_
  let P : I → I → Prop := fun s t =>
    F.map (X := ⟨γ s⟩) (Y := ⟨γ t⟩) (Path.Homotopic.Quotient.mk (γ.subpath s t)) ≫ η (γ t) =
      η (γ s) ≫ G.map (X := ⟨γ s⟩) (Y := ⟨γ t⟩) (Path.Homotopic.Quotient.mk (γ.subpath s t))
  have hP : ∀ r s t, P r s → P s t → P r t := fun r s t h₁ h₂ => by
    have e : (Path.Homotopic.Quotient.mk (γ.subpath r t) :
        (⟨γ r⟩ : FundamentalGroupoid X) ⟶ ⟨γ t⟩) =
        Path.Homotopic.Quotient.mk ((γ.subpath r s).trans (γ.subpath s t)) :=
      Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.subpathTransSubpath γ r s t).symm⟩
    show _ ≫ _ = _
    rw [e]
    have hc := F.map_comp (X := ⟨γ r⟩) (Y := ⟨γ s⟩) (Z := ⟨γ t⟩)
      (Path.Homotopic.Quotient.mk (γ.subpath r s)) (Path.Homotopic.Quotient.mk (γ.subpath s t))
    have hc' := G.map_comp (X := ⟨γ r⟩) (Y := ⟨γ s⟩) (Z := ⟨γ t⟩)
      (Path.Homotopic.Quotient.mk (γ.subpath r s)) (Path.Homotopic.Quotient.mk (γ.subpath s t))
    simp only [FundamentalGroupoid.comp_eq, ← Path.Homotopic.Quotient.mk_trans] at hc hc'
    rw [hc, hc', Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc]
  have hloc : ∀ s₀ : I, ∀ᶠ s in 𝓝 s₀, P s₀ s ∧ P s s₀ := fun s₀ => by
    obtain ⟨W, hW, hn⟩ := h (γ s₀)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (γ.continuous.continuousAt.preimage_mem_nhds hW)
    filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
    have key : ∀ {t t' : I}, (∀ r ∈ uIcc t t', dist r s₀ < ε) → P t t' := fun {t t'} ht =>
      hn (γ.subpath t t') fun u => by
        have hu := mem_range_self (f := γ.subpath t t') u
        rw [Path.range_subpath] at hu
        obtain ⟨r, hr, e⟩ := hu
        exact e ▸ hb (ht r hr)
    have hd : ∀ r ∈ uIcc s₀ s, dist r s₀ < ε := fun r hr => by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hs
      rw [Subtype.dist_eq, Real.dist_eq]
      have hr' : (r : ℝ) ∈ uIcc (s₀ : ℝ) s := hr
      exact (abs_sub_left_of_mem_uIcc hr').trans_lt hs
    exact ⟨key hd, key fun r hr => hd r (uIcc_comm s₀ s ▸ hr)⟩
  have hconst : IsLocallyConstant fun t => P 0 t := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => ?_
    filter_upwards [hloc s₀] with s hs
    exact propext ⟨fun h => hP 0 s s₀ h hs.2, fun h => hP 0 s₀ s h hs.1⟩
  have h01 : P 0 1 := cast (hconst.apply_eq_of_preconnectedSpace 0 1) (hloc 0).self_of_nhds.1
  obtain ⟨x⟩ := p
  obtain ⟨y⟩ := q
  have key : ∀ {a b : X} (δ : Path a b) (ha : a = x) (hb : b = y),
      F.map (X := ⟨a⟩) (Y := ⟨b⟩) (Path.Homotopic.Quotient.mk δ) ≫ η b =
        η a ≫ G.map (X := ⟨a⟩) (Y := ⟨b⟩) (Path.Homotopic.Quotient.mk δ) →
      F.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk (δ.cast ha.symm hb.symm)) ≫ η y =
        η x ≫ G.map (X := ⟨x⟩) (Y := ⟨y⟩)
          (Path.Homotopic.Quotient.mk (δ.cast ha.symm hb.symm)) := by
    intro a b δ ha hb he
    subst ha hb
    simpa using he
  have hγ := key (γ.subpath 0 1) γ.source γ.target h01
  rwa [show (γ.subpath 0 1).cast γ.source.symm γ.target.symm = γ from
    Path.ext (funext fun u => by simp)] at hγ

end FundamentalGroupoid
