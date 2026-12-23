/-
Local equivalences out of the delooping of an Ising category, compared at objects.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Restriction
import Canon.Lemmas.FurtherProofs.EmergentFermions.Classes.Transformation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.FermionTransport
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.ProductLines

/-!
# Local equivalences compared at objects

Two linear pseudofunctors from the delooping of an Ising category to a finite semisimple 2-category
that are equivalences on 1-morphisms and have equivalent values at all objects are equivalent: an
equivalence of two values carries the fermion of the one to that of the other.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.exists_trans_of_objects`
-/

universe w w₂ v v₂ u u₂

open CategoryTheory Bicategory HigherFusion
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.FermionDelooping

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {K : Type w} [Group K] {c : CentralInvolution K} {D : Type u₂}
  [Bicategory.{w₂, v₂} D] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)]
  [LocallyLinear ℂ D] (hF : F.IsIsing) (hc : c.elt ≠ 1) (hD : IsFiniteSemisimpleTwoCategory D ℂ)
  (H H' : FermionDelooping F c ⥤ᵖ D) [∀ x y, (H.mapFunctor x y).IsEquivalence]
  [∀ x y, (H'.mapFunctor x y).IsEquivalence] [H.LocallyLinear ℂ] [H'.LocallyLinear ℂ]

include hF hc hD

/-- An equivalence of the values at an object extends to its endomorphisms. -/
theorem exists_pointTrans_of_isEquivalence {x : FermionDelooping F c} {u : H.obj x ⟶ H'.obj x}
    (hu : IsEquivalence u) : ∃ t : PointTrans x H H', t.app = u := by
  have h := isFermion_loop hF hc x
  let i : (loops x).loop 0 ≅ 𝟙 x := homIso F.unit.symm
  have hex (a) : Nonempty (H.map ((loops x).loop a) ≫ u ≅ u ≫ H'.map ((loops x).loop a)) := by
    obtain rfl | rfl := bit_cases a
    · exact ⟨whiskerRightIso (H.map₂Iso i ≪≫ H.mapId x) u ≪≫ λ_ u ≪≫ (ρ_ u).symm ≪≫
        whiskerLeftIso u (H'.map₂Iso i ≪≫ H'.mapId x).symm⟩
    · exact (h.map H).nonempty_square (h.map H') hu
  have hsimple (a) : Simple (H.map ((loops x).loop a) ≫ u) := by
    have := Reduction.isEquivalence_precomp (z := H'.obj x) hu
    have := simple_loops hF hc x a
    have : Simple (H'.map ((loops x).loop a)) := simple_obj (H'.mapFunctor x x) _
    have : Simple (u ≫ H'.map ((loops x).loop a)) := simple_obj (precomp (H'.obj x) u) _
    exact Simple.of_iso (hex a).some
  obtain ⟨n, hn⟩ := LoopProducts.exists_squares_of_bit (k := ℂ) ((loops x).map H)
    ((loops x).map H') (fun a => (hex a).some) (fun a => id_nonzero (H.map ((loops x).loop a) ≫ u))
    (fun a => LineFamily.exists_eq_smul_id hD (H.map ((loops x).loop a) ≫ u))
  have hadd (G : FermionDelooping F c ⥤ᵖ D) [G.LocallyLinear ℂ] : (G.mapFunctor x x).Additive :=
    ⟨fun {_ _ η θ} => Pseudofunctor.LocallyLinear.map₂_add (k := ℂ) η θ⟩
  refine exists_pointTrans_of_squares (k := ℂ) (loops x) (fun f => ?_) (fun a θ => ?_)
    (fun a b hab θ => ?_) n hn
  · obtain ⟨d⟩ := nonempty_decomposition hF hc f
    have := hadd H
    have := hadd H'
    exact ⟨Fin d.n, inferInstance, d.idx, d.π, d.ι, by
      rw [← Functor.map_sum, d.total, CategoryTheory.Functor.map_id], by
      rw [← Functor.map_sum, d.total, CategoryTheory.Functor.map_id]⟩
  · obtain ⟨r, rfl⟩ := exists_eq_smul_id_loop hF hc a θ
    exact ⟨r, by rw [Pseudofunctor.LocallyLinear.map₂_smul, PrelaxFunctor.map₂_id],
      by rw [Pseudofunctor.LocallyLinear.map₂_smul, PrelaxFunctor.map₂_id]⟩
  · rw [loops_hom_eq_zero hF hc hab θ]
    have := hadd H
    have := hadd H'
    exact ⟨(H.mapFunctor x x).map_zero _ _, (H'.mapFunctor x x).map_zero _ _⟩

/-- **Local equivalences with equivalent values at objects are equivalent.** -/
theorem exists_trans_of_objects
    (h : ∀ x, Nonempty (Bicategory.Equivalence (H.obj x) (H'.obj x))) :
    ∃ θ : H ⟶ H', ∀ x, Bicategory.IsEquivalence (θ.app x) := by
  have hid (a b : D) : IsIdempotentComplete (a ⟶ b) :=
    (hD.isFiniteSemisimple a b).1.toIsIdempotentComplete
  have h0 (G : FermionDelooping F c ⥤ᵖ D) [G.LocallyLinear ℂ] {X Y : FermionDelooping F c}
      (f : X ⟶ Y) (hXY : cls X ≠ cls Y) : Limits.IsZero (G.map f) := by
    have : (G.mapFunctor X Y).Additive :=
      ⟨fun {_ _ η θ} => Pseudofunctor.LocallyLinear.map₂_add (k := ℂ) η θ⟩
    exact (G.mapFunctor X Y).map_isZero (isZero_of_cls_ne f hXY)
  have ht (x : FermionDelooping F c) : ∃ t : PointTrans x H H', IsEquivalence t.app := by
    obtain ⟨e⟩ := h x
    have hu : IsEquivalence e.hom := ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
    obtain ⟨t, ht⟩ := exists_pointTrans_of_isEquivalence hF hc hD H H' hu
    exact ⟨t, ht ▸ hu⟩
  choose t ht using ht
  choose r _ _ using exists_pointRetraction (F := F) (c := c) hF
  obtain ⟨θ, e, -⟩ := exists_trans_of_points (cls := cls) (R := point F) cls_point r hid
    (fun f hf _ g => isZero_comp_left ℂ (h0 H f hf) g)
    (fun f hf _ g => isZero_comp_right ℂ g (h0 H' f hf)) fun γ => t (point F γ)
  exact ⟨θ, fun X => Pseudofunctor.StrongTrans.isEquivalence_app_of_retraction θ (r X)
    (.of_iso (e (cls X)).symm (ht _)) hid⟩

end FurtherProofs.EmergentFermions.FermionDelooping
