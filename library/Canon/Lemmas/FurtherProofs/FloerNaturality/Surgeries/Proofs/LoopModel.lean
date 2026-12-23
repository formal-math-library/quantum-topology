/-
Actions of closed curves from those over one surface of each genus.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.LoopAction
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryModel

/-!
# Actions of closed curves from their models

Closed curves act on the objects of a theory of surgeries when they do so over one surface of each
genus.

## Main definitions

* `FurtherProofs.FloerNaturality.LoopModel`: the actions over the models.
* `FurtherProofs.FloerNaturality.LoopModel.toLoopAction`: the actions on all surfaces.

## Main results

* `FurtherProofs.FloerNaturality.SurgeryTheory.IsStep.move`: diffeomorphisms carry the exchange of
  a circle along.
-/

noncomputable section

open CategoryTheory Set Canon Canon.SimpleClosedCurve Bruschlinsky
open FloerAnalysis.BDC
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface}

/-- The class of the image of a curve. -/
theorem degree_curveMap_mapDiffeomorph (g : Diffeo F F') (γ : SimpleClosedCurve (𝓡 2) F) :
    degree (curveMap (γ.mapDiffeomorph g.toDiffeomorph)) = degree (curveMap γ) ∘ₗ g.pullback := by
  have e : curveMap (γ.mapDiffeomorph g.toDiffeomorph) =
      (g.toDiffeomorph.toHomeomorph : C(F, F')).comp (curveMap γ) := by
    ext z
    rw [← Circle.exp_arg z, ContinuousMap.comp_apply, curveMap_exp, curveMap_exp]
    rfl
  rw [e]
  exact LinearMap.ext fun u => (degree_pullback _ _ u).symm

/-- Diffeomorphisms carry exchanges of one circle along. -/
theorem IsCircleExchange.map {X X' : Body F} {γ : SimpleClosedCurve (𝓡 2) F}
    (h : IsCircleExchange X X' γ) (g : Diffeo F F') :
    IsCircleExchange (X.map g.loops) (X'.map g.loops) (γ.mapDiffeomorph g.toDiffeomorph) := by
  obtain ⟨n, b, b', j, rfl, hb, hr, ht, x, hx⟩ := h
  refine ⟨n, _, _, j, rfl, (hb.map inferInstance g).mono le_top, fun i hi => ?_,
    ht.mapDiffeomorph _, g x, ?_⟩
  · rw [range_mapDiffeomorph, range_mapDiffeomorph, hr i hi]
  · rw [range_mapDiffeomorph, range_mapDiffeomorph]
    exact (image_inter g.toDiffeomorph.injective).symm.trans
      ((congrArg _ hx).trans image_singleton)

variable {C : Type u} [Category.{v} C]

/-- Diffeomorphisms carry the exchange of a circle along. -/
theorem SurgeryTheory.IsStep.move {T : SurgeryTheory C} {P Q : T.Pair F}
    {γ : SimpleClosedCurve (𝓡 2) F} (h : T.IsStep P Q γ) (g : Diffeo F F') :
    T.IsStep (T.move g P) (T.move g Q) (γ.mapDiffeomorph g.toDiffeomorph) where
  forth := T.upperSurgery_move g h.forth
  back := T.upperSurgery_move g h.back
  lower_eq := by rw [T.lower_move, T.lower_move, h.lower_eq]
  exchange := by
    rw [T.upper_move, T.upper_move]
    exact h.exchange.map g
  inf_windings_le := by
    rw [T.lower_move, T.upper_move, T.upper_move]
    rintro L ⟨hV, hX⟩
    obtain ⟨L₀, h₀, rfl⟩ := Body.mem_windings_map.1 hV
    obtain ⟨L₁, h₁, e⟩ := Body.mem_windings_map.1 hX
    obtain rfl := (LinearMap.cancel_right g.pullback_surjective).1 e
    exact Body.mem_windings_map.2 ⟨L₁, h.inf_windings_le ⟨h₀, h₁⟩, rfl⟩
  exists_isOfType := by
    obtain ⟨n, hn, hF⟩ := h.exists_isOfType
    exact ⟨n, hn, hF.of_homeomorph g.toDiffeomorph.toHomeomorph⟩

variable [Preadditive C] {T : PairTheory} {S : PairSurgeries T} {M : ModelTheory T C}

/-- Closed curves act on the objects of a theory of surgeries over one surface of each genus. -/
structure LoopModel (N : SurgeryModel S M) where
  /-- The action of a first homology class. -/
  act {g : ℕ} (P : T.Pair (M.surface g)) : (H1 (M.surface g) →ₗ[ℤ] ℤ) →+ End (M.obj P)
  act_lower {g : ℕ} (P : T.Pair (M.surface g)) {L : H1 (M.surface g) →ₗ[ℤ] ℤ}
    (h : L ∈ (T.lower P).windings) : act P L = 0
  act_upper {g : ℕ} (P : T.Pair (M.surface g)) {L : H1 (M.surface g) →ₗ[ℤ] ℤ}
    (h : L ∈ (T.upper P).windings) : act P L = 0
  act_mul_self {g : ℕ} (P : T.Pair (M.surface g)) (L : H1 (M.surface g) →ₗ[ℤ] ℤ) :
    act P L * act P L = 0
  act_comp_upper {g : ℕ} {P Q : T.Pair (M.surface g)} (h : S.Upper P Q)
    (L : H1 (M.surface g) →ₗ[ℤ] ℤ) : act P L ≫ N.upper.hom h = N.upper.hom h ≫ act Q L
  /-- A surgery there and back. -/
  forth_comp_back {g : ℕ} {P Q : T.Pair (M.surface g)} {γ : SimpleClosedCurve (𝓡 2) (M.surface g)}
    (h : N.toSurgeryTheory.IsStep P Q γ) :
    N.upper.hom h.forth ≫ N.upper.hom h.back = act P (degree (curveMap γ))
  /-- The surgeries that take away a sphere and put it back. -/
  isNeck {g : ℕ} {P : T.Pair (M.cut g).base}
    (h : S.Upper (T.sum (M.cut g) P) (T.bend (M.cut g) (M.dual g) P))
    (h' : S.Upper (T.bend (M.cut g) (M.dual g) P) (T.sum (M.cut g) P)) :
    IsNeck (N.upper.hom h) (N.upper.hom h')

namespace LoopModel

variable {N : SurgeryModel S M} (A : LoopModel N)
include A

/-- The surgeries on any surface that take away a sphere and put it back. -/
theorem isNeck_all {K : Cut F} (e : K.Dual) {P : T.Pair K.base}
    (h : S.Upper (T.sum K P) (T.bend K e P)) (h' : S.Upper (T.bend K e P) (T.sum K P)) :
    IsNeck (N.upper.all h) (N.upper.all h') := by
  obtain ⟨g, f, k, hc⟩ := M.exists_isChart K e
  have hs := hc.move_sum (P := P) rfl
  have hb := hc.move_bend (P := P) rfl
  have h₁ := S.upper_move f h
  have h₂ := S.upper_move f h'
  rw [hs, hb] at h₁ h₂
  refine (A.isNeck h₁ h₂).of_square (M.read f hs).symm (M.read f hb).symm ?_ ?_
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, N.upper.all_read f h h₁ hs hb,
      Iso.inv_hom_id_assoc]
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, N.upper.all_read f h' h₂ hb hs,
      Iso.inv_hom_id_assoc]

/-- **The actions of closed curves** on the objects over all surfaces. -/
def toLoopAction : LoopAction N.toSurgeryTheory where
  act {F} P := (A.act (T.move (M.chart F) P)).comp
    (LinearMap.lcomp ℤ ℤ (M.chart F).pullback).toAddMonoidHom
  act_lower {F} P L h := A.act_lower _
    (T.lower_move (M.chart F) P ▸ Body.mem_windings_map.2 ⟨L, h, rfl⟩)
  act_upper {F} P L h := A.act_upper _
    (T.upper_move (M.chart F) P ▸ Body.mem_windings_map.2 ⟨L, h, rfl⟩)
  act_mul_self P L := A.act_mul_self _ _
  act_comp_upperHom h L := A.act_comp_upper _ _
  forth_comp_back {F} P Q γ h := by
    refine (A.forth_comp_back (h.move (M.chart F))).trans ?_
    rw [degree_curveMap_mapDiffeomorph]
    rfl
  isNeck _ e _ h h' := A.isNeck_all e h h'

end LoopModel

end FurtherProofs.FloerNaturality

end
