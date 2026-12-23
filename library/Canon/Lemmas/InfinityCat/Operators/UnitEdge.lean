import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.Operators.TensorUnique

/-!
# Edges out of the empty tuple and maps out of the unit

In a symmetric monoidal infinity-category an edge over the map from `{*}` to `{*, 1}` factors
through a coCartesian one, whose end is a unit, by an edge of the underlying infinity-category.  So
it is a map out of any unit, and a map to a coCartesian fibration that keeps coCartesian edges makes
it coCartesian exactly when it makes the map invertible.

See more: Lurie, *Higher algebra*, Remark 2.1.2.18.

## Main results

* `InfinityCat.exists_edge_of_unit`: the factorisation.
* `InfinityCat.Operators.nonempty_iso_underlyingClass_of_isTensorOf`: tensor products are unique.
* `InfinityCat.Operators.exists_hom_of_edge`: the map out of the unit.
-/

universe w v u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- **An edge out of the empty tuple factors through a unit.**  A map that keeps coCartesian edges
makes it coCartesian exactly when it does so for the edge out of the unit. -/
theorem exists_edge_of_unit {V : SSet.{u}} {p : V ⟶ NFin.{u}} (hp : IsCoCartesianFibration p)
    {s : V _⦋1⦌} (hs : p.app _ s = (NFin.fold.{u} 0).edge) :
    ∃ (o t : (underlying p : SSet.{u}) _⦋0⦌) (γ : Edge o t), IsTensorOf p ![] o.1 ∧
      t.1 = V.δ 0 s ∧ ∀ {E B : SSet.{u}} [Quasicategory B] {q : E ⟶ B} (_ : InnerFibration q)
        (f : V ⟶ E) (_ : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (f.app _ e)),
        IsCoCartesianEdge q (f.app _ γ.edge.1) ↔ IsCoCartesianEdge q (f.app _ s) := by
  obtain ⟨u, hu, hup, huc⟩ := hp.2 (V.δ 1 s) (NFin.fold.{u} 0).edge
    ((congrArg (NFin.{u}.δ 1) hs).symm.trans (δ_naturality_apply p 1 s).symm)
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := huc.exists_two_simplex s hu.symm
    (NFin.{u}.σ 1 (NFin.fold.{u} 0).edge) ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans hup.symm)
    ((δ_comp_σ_self_apply (1 : Fin 2) _).trans hs.symm)
  have hγ : p.app _ (V.δ 0 σ) = NFin.{u}.σ 0 (NFin.pt.{u} 1) := by
    refine (δ_naturality_apply p 0 σ).trans ((congrArg (NFin.{u}.δ 0) hσ).trans ?_)
    exact (ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_σ_of_le NFin.{u} (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl)
        (NFin.fold.{u} 0).edge).trans (congrArg (NFin.{u}.σ 0) (NFin.fold.{u} 0).tgt_eq)
  let γ : (underlying p : SSet.{u}) _⦋1⦌ := ⟨V.δ 0 σ,
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, hγ.symm⟩⟩
  have h₀ : V.δ 1 (V.δ 0 σ) = V.δ 0 u :=
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm.trans
      (congrArg (V.δ 0) hσ₂)
  have h₁ : V.δ 0 (V.δ 0 σ) = V.δ 0 s :=
    (δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans (congrArg (V.δ 0) hσ₁)
  refine ⟨_, _, Edge.mk' γ, ⟨V.δ 1 u, fun i => i.elim0, Edge.mk u rfl h₀.symm, huc, hup⟩, h₁,
    fun {E B} _ {q} hq f hf => ?_⟩
  have e (i : Fin 3) : E.δ i (f.app _ σ) = f.app _ (V.δ i σ) := (δ_naturality_apply f i σ).symm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := IsCoCartesianEdge.long_of_triangle hq (f.app _ σ)
      (by rw [e, hσ₂]; exact hf u huc) (by rw [e]; exact h)
    rwa [e, hσ₁] at this
  · have := IsCoCartesianEdge.second_of_triangle hq (f.app _ σ)
      (by rw [e, hσ₂]; exact hf u huc) (by rw [e, hσ₁]; exact h)
    rwa [e] at this

namespace Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}} {n : ℕ} {a : Fin n → C.total _⦋0⦌}
  {o t : (underlying C.proj : SSet.{u}) _⦋0⦌}

variable (C) in
/-- The objects of the underlying category, in its homotopy category. -/
abbrev underlyingClass (x : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    ((truncation 2).obj (underlying C.proj : SSet.{u})).HomotopyCategory :=
  HomotopyCategory.mk x

/-- Two tensor products of one family are isomorphic objects of the underlying category. -/
theorem nonempty_iso_underlyingClass_of_isTensorOf (h : IsTensorOf C.proj a o.1)
    (h' : IsTensorOf C.proj a t.1) : Nonempty (underlyingClass C o ≅ underlyingClass C t) := by
  obtain ⟨e⟩ := nonempty_iso_of_isTensorOf h h' (underlyingColour o).2 (underlyingColour t).2
  exact ⟨(underlyingToColours C).preimageIso e⟩

/-- **An edge from the empty tuple to a tensor product is a map out of the unit.** -/
theorem exists_hom_of_edge {s : C.total _⦋1⦌} (hs : C.proj.app _ s = (NFin.fold.{u} 0).edge)
    (hs' : IsTensorOf C.proj a (C.total.δ 0 s)) (ho : IsTensorOf C.proj ![] o.1)
    (ht : IsTensorOf C.proj a t.1) :
    ∃ γ : underlyingClass C o ⟶ underlyingClass C t,
      ∀ {E B : SSet.{u}} [Quasicategory B] {q : E ⟶ B} (_ : InnerFibration q) (f : C.total ⟶ E)
        (_ : ∀ e, IsCoCartesianEdge C.proj e → IsCoCartesianEdge q (f.app _ e)) {D : Type w}
        [Category.{v} D]
        (V : ((truncation 2).obj (underlying C.proj : SSet.{u})).HomotopyCategory ⥤ D)
        (_ : ∀ {x y : (underlying C.proj : SSet.{u}) _⦋0⦌} (e : Edge x y),
          IsIso (V.map (HomotopyCategory.homMk e.toTruncated)) ↔
            IsCoCartesianEdge q (f.app _ e.edge.1)),
        IsIso (V.map γ) ↔ IsCoCartesianEdge q (f.app _ s) := by
  obtain ⟨o', t', γ, ho', ht', H⟩ :=
    exists_edge_of_unit C.isSymmetricMonoidal.isCoCartesianFibration hs
  obtain ⟨i⟩ := nonempty_iso_underlyingClass_of_isTensorOf ho ho'
  obtain ⟨j⟩ := nonempty_iso_underlyingClass_of_isTensorOf (ht' ▸ hs') ht
  let γ' : underlyingClass C o' ⟶ underlyingClass C t' := HomotopyCategory.homMk γ.toTruncated
  refine ⟨i.hom ≫ γ' ≫ j.hom, fun {E B} _ {q} hq f hf {D} _ V hV => ?_⟩
  rw [V.map_comp, V.map_comp, isIso_comp_left_iff, isIso_comp_right_iff]
  exact (hV γ).trans (H hq f hf)

end Operators

end InfinityCat
