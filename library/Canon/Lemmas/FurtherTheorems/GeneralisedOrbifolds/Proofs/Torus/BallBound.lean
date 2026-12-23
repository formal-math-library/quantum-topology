/-
The number of independent pairs of a ball.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Pairs.Dimension
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.EndMarks
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.PairBound
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Torus.CouponDimension
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Torus.Genus
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.TensorCat.ImageMultiplicity
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# The number of independent pairs of a ball

A ball is one tetrahedron, whose morphisms are as many as the dimension of the space of the
boundary.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.finrank_strandPairs_ball_le`,
  `FurtherTheorems.GeneralisedOrbifolds.finrank_strandPairs_cap_le`: the bound, for the ball as a
  bordism to the sphere and from it.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set Module
open DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open RibbonDiagramB (signedObj)
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
    (hθ' : IsModular k (orbifoldTwist D)) (hr' : r' ^ 2 = premodularDim k (orbifoldTwist D))
    {Z : RTTheory k θ r} {Z' : RTTheory k (orbifoldTwist D) r'}
    {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} {n : ℤ}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

include hθ hr in
/-- The independent pairs of one tetrahedron are at most as many as its coupons. -/
theorem finrank_strandPairs_le_coupon (hfin : ∀ X Y : D.CrossingObject, Module.Finite k (X ⟶ Y))
    (hor : T.IsOriented V.orientation) (hglue : T.IsGlued) (hT : ∀ a, T.mate a = none)
    {c : Fin T.card} (hc : ∀ t, t = c) {d : T.DualData D.CrossingObject}
    (hd : HasSmoothEnds (S := S) (S' := S') (V := V) d) :
    finrank k (Submodule.span k (strandPairs (S := S) (S' := S') Z Z' n T)) ≤
      finrank k (Coupon d c) := by
  refine (finrank_span_le_sum (n := n) (ι := Unit) (d := fun _ => d) hθ hr hor hglue (fun _ => hd)
    hfin (Submodule.span_mono ?_)).trans (le_of_eq ?_)
  · rintro p ⟨⟨X, hX, f⟩, hp⟩
    obtain rfl : X = d.obj := funext fun a => by
      obtain ⟨-, -, h, -⟩ := hp
      exact obj_eq_of_mate_eq_none hd h (hT a)
    exact ⟨(), f, hp⟩
  · rw [Fintype.sum_unique, Fintype.prod_eq_single c fun t ht => absurd (hc t) ht]

include hθ' hr' in
/-- The invariants of the objects at the marked points of a sphere are at most as many as the
dimension of its space. -/
theorem finrank_tensorList_le_finrank_obj (Z' : RTTheory k (orbifoldTwist D) r')
    (P : DecoratedSurface D.CrossingObject) [ConnectedSpace P.surface.carrier]
    (e : P.surface.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {L : List D.CrossingObject}
    (hL : ∀ {m : ℕ} (enum : Fin m ↪ MarkedPoint D.CrossingObject P.surface), range enum = P.marks →
      L.Perm (List.ofFn fun i => signedObj ((enum i).colour, (enum i).positive))) :
    finrank k (𝟙_ D.CrossingObject ⟶ RibbonGraphB.tensorList L) ≤ finrank k (Z'.obj P) := by
  have := hθ'.1.1
  have := SimpleClass.finite_of_isFiniteAbelian k D.CrossingObject
  let _ := Fintype.ofFinite (TensorCat.SimpleClass D.CrossingObject)
  obtain ⟨g, m, enum, henum, ⟨φ⟩, hle⟩ := exists_sum_finrank_le_finrank_obj hθ'
    (fun X hX => (isSimpleObject_iff_simple_of_isSemisimple k X).2 hX) hr' Z' P
  obtain rfl : g = 0 := genus_eq_zero (φ.toHomeomorph.trans e)
  refine le_trans (le_of_eq ((finrank_tensorList_perm (hL enum henum)).trans ?_)) hle
  rw [Fintype.sum_unique]
  exact (Linear.homCongr k (Iso.refl _) (ρ_ _).symm).finrank_eq

section One

variable (hor : T.IsOriented V.orientation) (hglue : T.IsGlued) (hT : ∀ a, T.mate a = none)
  {c : Fin T.card} (hc : ∀ t, t = c)

include hθ hr hθ' hr' hor hglue hT hc

/-- **The number of independent pairs of a ball** is at most the dimension of the space of its
boundary. -/
theorem finrank_strandPairs_ball_le (hS : S.marks = ∅) [ConnectedSpace S'.surface.carrier]
    (e : S'.surface.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    finrank k (Submodule.span k (strandPairs (S := S) (S' := S') Z Z' n T)) ≤
      finrank k (Z'.obj S') := by
  have := hθ'.1.1
  rcases (strandPairs (S := S) (S' := S') Z Z' n T).eq_empty_or_nonempty with h | ⟨p, d, hp⟩
  · rw [h, Submodule.span_empty, finrank_bot]
    exact Nat.zero_le _
  obtain ⟨-, -, hd, -⟩ := hp
  refine (finrank_strandPairs_le_coupon hθ hr (fun X Y => IsLocallyFinite.finite_hom X Y) hor hglue
    hT hc hd).trans ((finrank_coupon d c (List.Perm.refl _)).le.trans
      (finrank_tensorList_le_finrank_obj hθ' hr' Z' S' e fun enum henum => ?_))
  have h := perm_outMarks hS hd (F := (List.finRange 4).map fun j => (c, j))
    ((List.nodup_finRange 4).map fun j j' h => congrArg Prod.snd h)
    (fun a => iff_of_true (List.mem_map.2 ⟨a.2, List.mem_finRange _, by rw [← hc a.1]⟩) (hT a))
    enum henum
  rwa [List.map_map] at h

/-- **The number of independent pairs of a ball**, as a bordism from the sphere. -/
theorem finrank_strandPairs_cap_le (hS' : S'.marks = ∅) [ConnectedSpace S.surface.carrier]
    (e : S.surface.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    finrank k (Submodule.span k (strandPairs (S := S) (S' := S') Z Z' n T)) ≤
      finrank k (Z'.obj S) := by
  have := hθ'.1.1
  rcases (strandPairs (S := S) (S' := S') Z Z' n T).eq_empty_or_nonempty with h | ⟨p, d, hp⟩
  · rw [h, Submodule.span_empty, finrank_bot]
    exact Nat.zero_le _
  obtain ⟨-, -, hd, -⟩ := hp
  refine (finrank_strandPairs_le_coupon hθ hr (fun X Y => IsLocallyFinite.finite_hom X Y) hor hglue
    hT hc hd).trans ((finrank_coupon_opposite d c (List.Perm.refl _)).le.trans
      (finrank_tensorList_le_finrank_obj hθ' hr' Z' S e fun enum henum => ?_))
  have h := perm_inMarks hS' hd (F := (List.finRange 4).map fun j => (c, j))
    ((List.nodup_finRange 4).map fun j j' h => congrArg Prod.snd h)
    (fun a => iff_of_true (List.mem_map.2 ⟨a.2, List.mem_finRange _, by rw [← hc a.1]⟩) (hT a))
    enum henum
  rwa [List.map_map] at h

end One

end FurtherTheorems.GeneralisedOrbifolds

end
