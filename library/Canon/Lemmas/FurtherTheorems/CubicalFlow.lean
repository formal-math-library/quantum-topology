import Canon.Lemmas.StatementNotions.FlowCategory.Compact
import Canon.StatementNotions.FlowCategory
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Covering.Basic

/-!
# The flow category of a diagram is cubical

The flow category of a diagram on the cube in the Burnside category is a cubical flow category: its
functor to the cube flow category is a covering map on every space of morphisms.  The path
components of the morphisms give the diagram back.

See more: Lawson, Lipshitz and Sarkar, *Khovanov homotopy type, Burnside category, and products*,
Definition 3.21 and Constructions 4.17 and 4.19.

## Main results

* `StatementNotions.isCoveringMap_cubicalFlowCategory_map`: coverings.
* `StatementNotions.exists_equiv_zerothHomotopy`: the diagram from the path components.
-/

universe u

open CategoryTheory Topology

namespace StatementNotions

open FlowCategory

variable {n : ℕ} (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n))
  Burnside.FiniteSet.{u})

/-- **The flow category of a diagram is a cubical flow category**: its functor to the cube flow
category is a covering map on every space of morphisms. -/
theorem isCoveringMap_cubicalFlowCategory_map (x y : FlowCategory F) :
    IsCoveringMap ((cubicalFlowCategory F).map x y) := by
  intro q
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := x.Sheet y) ⟨inferInstance, Set.univ,
    trivial, isOpen_univ, isOpen_univ, ?_⟩
  let H : (x.Sheet y × permutohedron (dropped x.vertex y.vertex)) ≃ₜ
      ((mk (F := pointDiagram.{u} n) x.vertex PUnit.unit).Sheet (mk y.vertex PUnit.unit) ×
        permutohedron (dropped x.vertex y.vertex)) × x.Sheet y :=
    { toFun := fun p => ((pointSheet p.1.1, p.2), p.1)
      invFun := fun p => (p.2, p.1.2)
      left_inv := fun p => rfl
      right_inv := fun p => Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl
      continuous_toFun := (((continuous_pointSheet x y).comp continuous_fst).prodMk
        continuous_snd).prodMk continuous_fst
      continuous_invFun := continuous_snd.prodMk (continuous_snd.comp continuous_fst) }
  exact ⟨(Homeomorph.Set.univ _).trans (H.trans
    ((Homeomorph.Set.univ _).symm.prodCongr (Homeomorph.refl _))), fun _ => rfl⟩

/-- A permutohedron has a point. -/
theorem permutohedron_nonempty {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    (permutohedron S).Nonempty := by
  refine ⟨fun i => if i ∈ S then ((S.card : ℝ) + 1) / 2 else 0, fun i hi => if_neg hi, ?_,
    fun T hT => ?_⟩
  · rw [Finset.sum_congr rfl fun i hi => if_pos hi, Finset.sum_const, nsmul_eq_mul]
    ring
  · rw [Finset.sum_congr rfl fun i hi => if_pos (hT hi), Finset.sum_const, nsmul_eq_mul,
      ← mul_div_assoc]
    have : (T.card : ℝ) ≤ S.card := Nat.cast_le.2 (Finset.card_le_card hT)
    gcongr

variable {F} in
/-- Two morphisms are joined by a path exactly when they lie over one element of the diagram. -/
theorem joined_iff_fst_eq {x y : FlowCategory F} (p q : x ⟶ y) : Joined p q ↔ p.1 = q.1 := by
  refine ⟨fun ⟨γ⟩ => ?_, fun h => ?_⟩
  · have hγ : Continuous fun t => (γ t).1 := continuous_fst.comp γ.continuous
    have := PreconnectedSpace.constant (α := unitInterval) inferInstance hγ (x := 0) (y := 1)
    rwa [γ.source, γ.target] at this
  · obtain ⟨s, v⟩ := p
    obtain ⟨s', v'⟩ := q
    obtain rfl : s = s' := h
    have := isPathConnected_iff_pathConnectedSpace.1
      ((convex_permutohedron (dropped x.vertex y.vertex)).isPathConnected ⟨v, v.2⟩)
    exact (PathConnectedSpace.joined v v').map (continuous_const.prodMk continuous_id)

/-- **The diagram from its flow category**: the path components of the morphisms are the elements of
its correspondences, and they are composed as in the diagram. -/
theorem exists_equiv_zerothHomotopy :
    ∃ e : ∀ x y : FlowCategory F, ZerothHomotopy (x ⟶ y) ≃ x.Sheet y,
      ∀ {x y z : FlowCategory F} (p : x ⟶ y) (q : y ⟶ z),
        e x z (.mk (p ≫ q)) = (e x y (.mk p)).comp (e y z (.mk q)) := by
  refine ⟨fun x y => Equiv.ofBijective (Quotient.lift (fun p => p.1) fun p q =>
    (joined_iff_fst_eq p q).1) ⟨?_, fun s => ?_⟩, fun _ _ => rfl⟩
  · rintro ⟨p⟩ ⟨q⟩ h
    exact Quotient.sound ((joined_iff_fst_eq p q).2 h)
  · obtain ⟨v, hv⟩ := permutohedron_nonempty (dropped x.vertex y.vertex)
    exact ⟨.mk (s, ⟨v, hv⟩), rfl⟩

end StatementNotions
