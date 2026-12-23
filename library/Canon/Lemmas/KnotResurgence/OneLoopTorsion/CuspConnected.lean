/-
Cusps of a connected triangulation are linked by edges.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.OmittedDet
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CuspCollar
import Canon.Lemmas.ThreeDIndex.EdgeLift
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Connected triangulations and their cusps

The cusps linked by edges to those of a tetrahedron are the same for glued tetrahedra, so they
give a locally constant function on the space.  Centres joined by paths see the same cusps.

## Main results

* `TuraevViro.GluedTetrahedra.reflTransGen_cuspAdjacent`: any two cusps are linked.
-/

noncomputable section

open Topology

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

theorem cuspAdjacent_symm {x y : T.Cusp} (h : CuspAdjacent x y) : CuspAdjacent y x := by
  obtain ⟨t, a, b, hx, hy⟩ := h
  exact ⟨t, b, a, hy, hx⟩

/-- **When all centres are joined by paths, all cusps are linked by edges.** -/
theorem reflTransGen_cuspAdjacent {x₀ : M} (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
    (x y : T.Cusp) : Relation.ReflTransGen CuspAdjacent x y := by
  have hsymm : ∀ {u v : T.Cusp}, Relation.ReflTransGen CuspAdjacent u v →
      Relation.ReflTransGen CuspAdjacent v u := fun h => by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact .head (cuspAdjacent_symm h) ih
  let K : T.Tet → Set T.Cusp := fun t =>
    {u | Relation.ReflTransGen CuspAdjacent (T.cuspAt t 0) u}
  have hK : ∀ t a, K t = {u | Relation.ReflTransGen CuspAdjacent (T.cuspAt t a) u} := fun t a =>
    Set.ext fun u =>
      ⟨fun h => .head ⟨t, a, 0, rfl, rfl⟩ h, fun h => .head ⟨t, 0, a, rfl, rfl⟩ h⟩
  have hstep : ∀ p q, GlueStep T.side T.perm T.ideal p q → K p.1 = K q.1 := by
    rintro p q ⟨f, hp, -, hq, -⟩
    have hex : ∀ b : Fin 4, ∃ a, a ≠ b := by decide
    obtain ⟨a, ha⟩ := hex (T.side (f, false)).2
    rw [hp, hq, hK _ a, hK _ (T.perm f a), cuspAt_perm ha]
  let F : GluedSpace T.side T.perm T.ideal → Set T.Cusp :=
    Quot.lift (fun p => K p.1) hstep
  let f : M → Set T.Cusp := fun m => F (T.homeo.symm m)
  have hfK : ∀ (t : T.Tet) (q : truncatedTetrahedron (T.ideal t)),
      f (T.homeo (Quot.mk _ ⟨t, q⟩)) = K t :=
    fun t q => congrArg F (T.homeo.symm_apply_apply _)
  have hf : IsLocallyConstant f := by
    intro s
    rw [← (IdealDeveloping.isQuotientMap_homeo_mk T).isOpen_preimage]
    refine isOpen_sigma_iff.2 fun t => ?_
    have e : Sigma.mk t ⁻¹' ((fun p => T.homeo (Quot.mk _ p)) ⁻¹' (f ⁻¹' s)) =
        {_p | K t ∈ s} := by
      ext p
      exact iff_of_eq (congrArg (· ∈ s) (hfK t p))
    rw [e]
    exact isOpen_const
  have hcentre : ∀ t, f (T.centre t) = K t := fun t => hfK t _
  have hconst : ∀ t, K t = f x₀ := fun t => by
    refine Path.Homotopic.Quotient.ind (motive := fun _ => K t = f x₀) (fun p => ?_) (γ t)
    rw [← hcentre t]
    have := (hf.comp_continuous p.continuous).apply_eq_of_preconnectedSpace
      (1 : unitInterval) 0
    simpa using this
  obtain ⟨⟨t, a⟩, rfl⟩ := Quot.mk_surjective x
  obtain ⟨⟨t', b⟩, rfl⟩ := Quot.mk_surjective y
  have h : T.cuspAt t' b ∈ K t' := by rw [hK t' b]; exact .refl
  rw [hconst t', ← hconst t, hK t a] at h
  exact h

end TuraevViro.GluedTetrahedra

end
