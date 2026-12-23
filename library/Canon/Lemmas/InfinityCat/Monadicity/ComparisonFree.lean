/-
The values of the comparison functor of an adjunction at the values of the left adjoint.
-/
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonAction
import Canon.Lemmas.InfinityCat.Monadicity.ModuleNaturality

/-!
# The comparison at the values of the left adjoint

By a triangle equality the monad of `F ⊣ G` carries the unit at `x` to a section of the action on
the value of the comparison at `F x`; this is what makes that module free on `x`.

## Main results

* `InfinityCat.Adjunction.exists_unit_action`
* `InfinityCat.Adjunction.exists_free_comparison`: that module is free on `x` for the action.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat.Adjunction

open Monadicity

attribute [local instance] Adjunction.quasicategory_obj

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- The unit at `x` is a universal arrow to `G`, and the monad carries it to a section of the
action on the value of the comparison at `F x`. -/
theorem exists_unit_action (adj : InfinityCat.Adjunction F G) (x : C.obj _⦋0⦌) :
    ∃ (e : Edge x (G.hom.app _ (F.hom.app _ x)))
      (a : Edge (G.hom.app _ (F.hom.app _ (G.hom.app _ (F.hom.app _ x))))
        (G.hom.app _ (F.hom.app _ x))),
      IsUniversalArrow G.hom e ∧
      a.edge = moduleActionSimplex adj.monad (adj.comparison.app _ (F.hom.app _ x)) ∧
      Truncated.HomotopyCategory.homMk ((e.map F.hom).map G.hom).toTruncated ≫
          Truncated.HomotopyCategory.homMk a.toTruncated =
        𝟙 _ := by
  obtain ⟨e, he, hu⟩ := adj.isUnitTransformation.2.2 x
  obtain ⟨a, c, ha, hc, hac⟩ := adj.exists_comparison_action (F.hom.app _ x)
  obtain ⟨σ, t₂, t₀, t₁⟩ := adj.left_triangle
  let τ : Δ[2] ⟶ D.obj := lift (SSet.const x) (𝟙 _) ≫ σ
  have hδ : ∀ (i : Fin 3) (φ : C.obj ⊗ Δ[1] ⟶ D.obj), (C.obj ◁ SSet.stdSimplex.δ i) ≫ σ = φ →
      D.obj.δ i (SSet.yonedaEquiv τ) =
        SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ φ) := by
    intro i φ hφ
    subst hφ
    refine (yonedaEquiv_δ_comp i τ).symm.trans (congrArg SSet.yonedaEquiv ?_)
    rw [← Category.assoc, ← Category.assoc, comp_lift, comp_const, lift_whiskerLeft,
      Category.comp_id, Category.id_comp]
  have h₁ : D.obj.δ 1 (SSet.yonedaEquiv τ) = (Edge.id (F.hom.app _ x)).edge := by
    rw [hδ 1 _ t₁, lift_fst_assoc, const_comp]
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => D.obj.map g.op (F.hom.app _ x)) (Subsingleton.elim _ _)
  have h₂ : D.obj.δ 2 (SSet.yonedaEquiv τ) = (e.map F.hom).edge := by
    rw [hδ 2 _ t₂]
    exact (SSet.yonedaEquiv_comp (lift (SSet.const x) (𝟙 Δ[1]) ≫ adj.unit) F.hom).trans
      (congrArg (F.hom.app _) he.symm)
  let k : Edge (F.hom.app _ (G.hom.app _ (F.hom.app _ x))) (F.hom.app _ x) := Edge.mk
    (SSet.yonedaEquiv (lift (SSet.const (F.hom.app _ x)) (𝟙 Δ[1]) ≫ adj.counit))
    ((δ_one_component _ _).trans (by rw [adj.ι₀_counit]; rfl))
    ((δ_zero_component _ _).trans (by rw [adj.ι₁_counit]; rfl))
  have h₀ : D.obj.δ 0 (SSet.yonedaEquiv τ) = k.edge := by
    rw [hδ 0 _ t₀, lift_whiskerRight_assoc, const_comp]
    rfl
  have s : Edge.CompStruct (e.map F.hom) k (Edge.id _) :=
    Edge.CompStruct.mk (SSet.yonedaEquiv τ) h₂ h₀ h₁
  have hk : c = k.map G.hom := Edge.ext hc
  refine ⟨e, a, hu, ha, ?_⟩
  rw [hac, hk]
  refine (Truncated.HomotopyCategory.homMk_comp_homMk (s.map G.hom).toTruncated).trans ?_
  exact (congrArg (fun w : Edge _ _ => Truncated.HomotopyCategory.homMk w.toTruncated)
    (Edge.map_id _ _)).trans (Truncated.HomotopyCategory.homMk_id _)

/-- The value of the comparison at `F x` is free on `x` for the action, with the unit as its
unit: the unit lifts along the edge at the last vertex to an edge whose image under the monad,
followed by the action, is invertible. -/
theorem exists_free_comparison (adj : InfinityCat.Adjunction F G) (x : C.obj _⦋0⦌) :
    ∃ (e : Edge x (G.hom.app _ (F.hom.app _ x)))
      (η : Edge x ((monadModulesForget C.obj adj.monad).app _
        (adj.comparison.app _ (F.hom.app _ x))))
      (η₁ : Edge x (moduleInnerObject adj.monad (adj.comparison.app _ (F.hom.app _ x)))),
      IsUniversalArrow G.hom e ∧ η.edge = e.edge ∧
      Nonempty (Edge.CompStruct η₁ (moduleLast adj.monad _) η) ∧
      IsIso (Truncated.HomotopyCategory.homMk
          (η₁.map (monadEndofunctor C.obj adj.monad)).toTruncated ≫
        Truncated.HomotopyCategory.homMk
          (moduleAction adj.monad (adj.comparison.app _ (F.hom.app _ x))).toTruncated) := by
  obtain ⟨e, a, he, ha, hea⟩ := adj.exists_unit_action x
  obtain ⟨l, hl, hl'⟩ := adj.exists_comparison_last (F.hom.app _ x)
  let d := F.hom.app _ x
  let m := adj.comparison.app _ d
  have hU : (monadModulesForget C.obj adj.monad).app _ m = G.hom.app _ d :=
    congrArg (fun φ : D.obj ⟶ C.obj => φ.app _ d) adj.comparison_forget
  have hI : moduleInnerObject adj.monad m = G.hom.app _ d :=
    (moduleLast adj.monad m).src_eq.symm.trans ((congrArg (C.obj.δ 1) hl.symm).trans l.src_eq)
  let η : Edge x ((monadModulesForget C.obj adj.monad).app _ m) := e.ofEq rfl hU.symm
  let η₁ : Edge x (moduleInnerObject adj.monad m) := e.ofEq rfl hI.symm
  refine ⟨e, η, η₁, he, rfl, ?_, ?_⟩
  · have key : ∀ {i v : C.obj _⦋0⦌} (hi : i = G.hom.app _ d) (hv : v = G.hom.app _ d)
        (b : Edge i v), b.edge = l.edge →
        Nonempty (Edge.CompStruct (e.ofEq rfl hi.symm) b (e.ofEq rfl hv.symm)) := by
      rintro i v rfl rfl b hb
      obtain rfl : b = l := Edge.ext hb
      refine (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_
      exact (congrArg (_ ≫ ·) (hl'.trans (Truncated.HomotopyCategory.homMk_id _))).trans
        (Category.comp_id _)
    exact key hI hU _ hl.symm
  · have key : ∀ {i v : C.obj _⦋0⦌} (hi : i = G.hom.app _ d) (_ : v = G.hom.app _ d)
        (H : C.obj ⟶ C.obj) (_ : H = F.hom ≫ G.hom) (b : Edge (H.app _ i) v), b.edge = a.edge →
        IsIso (Truncated.HomotopyCategory.homMk ((e.ofEq rfl hi.symm).map H).toTruncated ≫
          Truncated.HomotopyCategory.homMk b.toTruncated) := by
      rintro i v rfl rfl H rfl b hb
      obtain rfl := (Edge.ext hb : b = a)
      rw [show Truncated.HomotopyCategory.homMk ((e.ofEq rfl rfl).map (F.hom ≫ G.hom)).toTruncated ≫
        Truncated.HomotopyCategory.homMk b.toTruncated = 𝟙 _ from hea]
      exact ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩
    exact key hI hU _ adj.monadEndofunctor_monad _ ha.symm

end InfinityCat.Adjunction
