/-
Lifting of the marked source in the right action, without coCartesian lifts of all morphisms.
-/
import Canon.Lemmas.InfinityCat.CoCartesianFunctorEdge
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.RightSelfTensored

/-!
# Lifting of the marked source

Let `p : C ⟶ N(Δᵒᵖ)` be an inner fibration over which the morphisms that forget a marked first
vertex have coCartesian lifts, as over the planar form of a fibration of infinity-operads.  Then
the marked source is a trivial fibration from `rightSelfTensored p` to the objects of `C` over the
base with the marked vertex added.

## Main results

* `FurtherNotions.exists_source_extension`: the lifting property.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat
open MonoidalClosed (curry uncurry)

namespace FurtherNotions

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- A coCartesian edge over the forgetting of the marked first vertex is an object of the right
action. -/
theorem exists_object_of_edge (t : (NDelta.{u} 1) _⦋0⦌) (e : C _⦋1⦌)
    (he : p.app _ e = ihomEdge ((NDelta.markedFirstArrow.{u}).app _ t))
    (hc : IsCoCartesianEdge p e) :
    ∃ x : (rightSelfTensored p : SSet.{u}) _⦋0⦌,
      (rightSelfTensored.toBase p).app _ x = t ∧
        (rightSelfTensored.source p).app _ x = C.δ 1 e := by
  obtain ⟨v, rfl⟩ := exists_ihomEdge_eq e
  have hv : ((ihom (Δ[1] : SSet.{u})).map p).app _ v = (NDelta.markedFirstArrow.{u}).app _ t :=
    ihomEdge_injective ((ihomEdge_map_app p v).trans he)
  have ht : (arrowEnd C 1 ≫ p).app _ v = t := by
    rw [← map_arrowEnd]
    refine (congrArg ((arrowEnd _ 1).app _) hv).trans ?_
    exact congrArg (fun φ => φ.app _ t) NDelta.markedFirstArrow_arrowEnd_one
  refine ⟨⟨v, (vertex_mem_fullSubcomplex_iff _).2 hc, ?_⟩, ht, ?_⟩
  · exact hv.trans (congrArg ((NDelta.markedFirstArrow.{u}).app _) ht.symm)
  · exact (ihomEdge_δ_one_eq v).symm

/-- **The marked source is a trivial fibration** as soon as the morphisms that forget a marked first
vertex have coCartesian lifts. -/
theorem exists_source_extension (hp : InnerFibration p)
    (hlift : ∀ (c : C _⦋0⦌) (t : (NDelta.{u} 1) _⦋0⦌),
      p.app _ c = (NDelta.addMarkedFirst.{u}).app _ t →
        ∃ e : C _⦋1⦌, C.δ 1 e = c ∧ p.app _ e = ihomEdge ((NDelta.markedFirstArrow.{u}).app _ t) ∧
          IsCoCartesianEdge p e)
    {n : ℕ} (σ : (∂Δ[n] : SSet.{u}) ⟶ (rightSelfTensored p : SSet.{u}))
    (τ : Δ[n] ⟶ NDelta.{u} 1) (a : Δ[n] ⟶ C)
    (hσ : σ ≫ rightSelfTensored.toBase p = ∂Δ[n].ι ≫ τ)
    (ha : a ≫ p = τ ≫ NDelta.addMarkedFirst.{u})
    (hia : ∂Δ[n].ι ≫ a = σ ≫ rightSelfTensored.source p) :
    ∃ σ' : Δ[n] ⟶ (rightSelfTensored p : SSet.{u}),
      ∂Δ[n].ι ≫ σ' = σ ∧ σ' ≫ rightSelfTensored.toBase p = τ ∧
        σ' ≫ rightSelfTensored.source p = a := by
  rcases n with _ | n
  · obtain ⟨e, he, hep, hec⟩ := hlift (SSet.yonedaEquiv a) (SSet.yonedaEquiv τ) (by
      rw [← SSet.yonedaEquiv_comp, ha, SSet.yonedaEquiv_comp])
    obtain ⟨x, hx, hx'⟩ := exists_object_of_edge _ e hep hec
    refine ⟨SSet.yonedaEquiv.symm x, boundary.hom_ext₀, ?_, ?_⟩
    · rw [yonedaEquiv_symm_comp, hx, Equiv.symm_apply_apply]
    · rw [yonedaEquiv_symm_comp, hx', he, Equiv.symm_apply_apply]
  · obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_transport_of_vertices hp ∂Δ[n + 1]
      (fun v => by simp [boundary_obj_eq_univ]) a (uncurry (τ ≫ NDelta.markedFirstArrow))
      (uncurry (σ ≫ (rightSelfTensored p).ι))
      (by rw [InfinityCat.lift_const_uncurry, Category.assoc,
        NDelta.markedFirstArrow_arrowEnd_zero, ha])
      (by rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, rightSelfTensored.ι_map,
        ← Category.assoc, hσ, Category.assoc, MonoidalClosed.uncurry_natural_left])
      (by rw [InfinityCat.lift_const_uncurry, Category.assoc, hia, rightSelfTensored.source])
      (fun k => by
        rw [← ihomEdge_app]
        exact rightSelfTensored.isCoCartesianEdge_vertex (σ.app _ k))
    have hmap : curry l ≫ (ihom (Δ[1] : SSet.{u})).map p = τ ≫ NDelta.markedFirstArrow := by
      rw [← MonoidalClosed.curry_natural_right, hl₁, MonoidalClosed.curry_uncurry]
    have htarget : curry l ≫ arrowEnd C 1 ≫ p = τ := by
      rw [← map_arrowEnd, ← Category.assoc, hmap, Category.assoc,
        NDelta.markedFirstArrow_arrowEnd_one, Category.comp_id]
    have hle : Subcomplex.range (curry l) ≤ rightSelfTensored p :=
      rightSelfTensored.range_le (curry l) (by rw [hmap, htarget]) fun k => by
        obtain ⟨z, rfl⟩ := (boundary_ι_app_bijective n.succ_pos).2 k
        rw [← NatTrans.comp_app_apply, ← MonoidalClosed.curry_natural_left, hl₂,
          MonoidalClosed.curry_uncurry]
        exact rightSelfTensored.isCoCartesianEdge_vertex (σ.app _ z)
    refine ⟨Subcomplex.lift (curry l) hle, ?_, ?_, ?_⟩
    · rw [← cancel_mono (rightSelfTensored p).ι, Category.assoc, Subcomplex.lift_ι,
        ← MonoidalClosed.curry_natural_left, hl₂, MonoidalClosed.curry_uncurry]
    · rw [rightSelfTensored.toBase, rightSelfTensored.toOperad, Category.assoc,
        ← Category.assoc _ (rightSelfTensored p).ι, Subcomplex.lift_ι, htarget]
    · rw [rightSelfTensored.source, ← Category.assoc, Subcomplex.lift_ι, curry_arrowEnd, hl₃]

end FurtherNotions
