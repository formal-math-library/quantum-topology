import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# Simplicial sets over the vertex `⟨0⟩`

`⟨0⟩` is a zero object of the category of finite pointed sets, alone in its isomorphism class, so
a quasicategory placed over it is an isofibration over `N(Fin∗)`. The point is the localization
of itself at every class of edges.

## Main results

* `FoundationalLemmas.LocalizationFibre.isIsofibration_zero`.
* `FoundationalLemmas.LocalizationFibre.isLocalizationAt_point`.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

noncomputable section

namespace FoundationalLemmas.LocalizationFibre

/-- Two simplices of `N(Fin∗)` all of whose vertices are `⟨0⟩` are equal. -/
theorem eq_of_obj_zero {n : ℕ} (s t : finPointedNerve.{u} _⦋n⦌)
    (hs : ∀ i, s.down.obj i = FinPointed.of 0) (ht : ∀ i, t.down.obj i = FinPointed.of 0) :
    s = t := by
  refine ULift.ext _ _ (ComposableArrows.ext (fun i => (hs i).trans (ht i).symm) fun i hi => ?_)
  have sub : ∀ (a b : FinPointed) (f g : a ⟶ b), a = FinPointed.of 0 → f = g := by
    rintro a b f g rfl
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_))
    rcases x with _ | x
    · exact f.hom.map_point.trans g.hom.map_point.symm
    · exact Fin.elim0 x
  exact sub _ _ _ _ (hs _)

/-- A composite `⟨a⟩ → ⟨0⟩ → ⟨c⟩` of `Fin∗` sends every point to the base point. -/
theorem comp_through_zero (s : ComposableArrows FinPointed 2) (h1 : s.obj 1 = FinPointed.of 0)
    (v : Option (Fin (s.obj 0))) : (s.map' 0 2).hom.toFun v = none := by
  rw [s.map'_comp 0 1 2]
  change (s.map' 1 2).hom.toFun ((s.map' 0 1).hom.toFun v) = none
  generalize (s.map' 0 1).hom.toFun v = w
  cases w with
  | none => exact (s.map' 1 2).hom.map_point
  | some k => exact Fin.elim0 (Fin.cast h1 k)

/-- An invertible edge of `N(Fin∗)` out of `⟨0⟩` ends at `⟨0⟩`. -/
theorem target_eq_zero {e : finPointedNerve.{u} _⦋1⦌} (he : finPointedNerve.IsInvertibleEdge e)
    (h0 : e.down.obj 0 = FinPointed.of 0) : e.down.obj 1 = FinPointed.of 0 := by
  by_contra h1
  obtain ⟨I⟩ := he
  have hσ1 : I.invHomId.simplex.down.obj 1 = FinPointed.of 0 :=
    (congrArg (fun τ : finPointedNerve.{u} _⦋1⦌ => τ.down.obj 0) I.invHomId.d₀).trans h0
  have hcomp : ∀ v, ((finPointedNerve.δ 1 I.invHomId.simplex).down.hom.hom.toFun v) = none :=
    fun v => comp_through_zero I.invHomId.simplex.down hσ1 v
  rw [I.invHomId.d₁] at hcomp
  have hid : ∀ y : finPointedNerve.{u} _⦋0⦌, (Edge.id y).edge.down.hom = 𝟙 _ :=
    fun y => y.down.map_id _
  have := hcomp (some ⟨0, Nat.pos_of_ne_zero h1⟩)
  rw [hid] at this
  exact Option.some_ne_none _ this

/-- A quasi-category over the vertex `⟨0⟩` is an isofibration over `N(Fin∗)`. -/
theorem isIsofibration_zero (X : SSet.{u}) [X.Quasicategory] :
    IsIsofibration (const (finStarVertex.{u} 0) : X ⟶ finPointedNerve.{u}) := by
  refine ⟨fun _ _ _ hi => ?_, fun x e hx he => ?_⟩
  · cases hi with
    | intro i h₀ hn =>
      refine ⟨fun {f g} sq => ?_⟩
      obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h₀ hn f
      refine ⟨⟨{ l := σ, fac_left := hσ.symm, fac_right := ?_ }⟩⟩
      apply yonedaEquiv.injective
      refine eq_of_obj_zero _ _ (fun _ => rfl) fun j => ?_
      have hv : (stdSimplex.obj₀Equiv.symm j) ∈ (horn _ i).obj (op ⦋0⦌) := by
        rw [horn_obj_zero]
        trivial
      have hg := congrArg (fun t : finPointedNerve.{u} _⦋0⦌ => t.down.obj 0)
        (congrArg (fun φ => φ.app (op ⦋0⦌) ⟨_, hv⟩) sq.w).symm
      have hj := congrArg (fun t : finPointedNerve.{u} _⦋0⦌ => t.down.obj 0)
        (NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ _ j).op
          (stdSimplex.objEquiv.symm (𝟙 _)))
      exact hj.symm.trans hg
  · have h0 : e.down.obj 0 = FinPointed.of 0 :=
      congrArg (fun t : finPointedNerve.{u} _⦋0⦌ => t.down.obj 0) hx
    exact ⟨(Edge.id x).edge, (Edge.id x).src_eq,
      eq_of_obj_zero _ _ (fun _ => rfl) (Fin.forall_fin_two.2 ⟨h0, target_eq_zero he h0⟩),
      ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩⟩

/-- A map sends every edge of `Δ[0]` to an invertible edge. -/
theorem isInvertibleEdge_point {E : SSet.{u}} (G : (Δ[0] : SSet.{u}) ⟶ E)
    (e : (Δ[0] : SSet.{u}) _⦋1⦌) : E.IsInvertibleEdge (G.app _ e) := by
  have h : e = (Edge.id ((Δ[0] : SSet.{u}).δ 1 e)).edge :=
    yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [h]
  exact ⟨((Edge.InvStruct.invStructId _).map G).ofEq rfl⟩

/-- The identity of `Δ[0]` localizes at every class of edges. -/
theorem isLocalizationAt_point (S : (Δ[0] : SSet.{u}) _⦋1⦌ → Prop) :
    IsLocalizationAt S (𝟙 (Δ[0] : SSet.{u})) := by
  refine ⟨fun e _ => isInvertibleEdge_point (𝟙 _) e, fun E _ => ?_⟩
  simp only [MonoidalClosed.pre_id, NatTrans.id_app, CategoryTheory.Functor.map_id,
    Cat.Hom.id_toFunctor]
  exact ⟨inferInstance, inferInstance, fun G => ⟨fun _ e _ => isInvertibleEdge_point _ e,
    fun _ => Functor.obj_mem_essImage (𝟭 _) (SSet.hoObj G)⟩⟩

end FoundationalLemmas.LocalizationFibre
