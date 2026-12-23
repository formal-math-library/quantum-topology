/-
The double of a space by a height function is its double along the points of height zero.
-/
import Canon.Published2.SpaceDouble
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.Double

/-!
# Doubles by a height function

`Manifold3.Weights.Double W side` is the set of the points over a space `M` at plus or minus their
height.  It has points over the points of nonnegative height only.  It is the official double of
this part of `M` along the set where the height is zero; the graph of the height is the first copy
and the graph of its negative the second.

## Main results

* `Published2.Links.SpaceDouble.weightsHomeomorph`: the homeomorphism, for all signs.
* `Published2.Links.SpaceDouble.weightsHomeomorph_fold`: it respects the maps to the space.
* `Published2.Links.SpaceDouble.weightsHomeomorphOfNonneg`: without negative signs the double is one
  of the whole space.
-/

open Set Topology

noncomputable section

namespace Published2.Links.SpaceDouble

/-- Homeomorphic spaces have homeomorphic doubles. -/
def congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (e : X ≃ₜ Y) (h : ∀ x, e x ∈ B ↔ x ∈ A) : SpaceDouble A ≃ₜ SpaceDouble B where
  toFun := Quot.map (Sum.map e e) (by
    rintro _ _ ⟨x, hx, rfl, rfl⟩
    exact ⟨e x, (h x).2 hx, rfl, rfl⟩)
  invFun := Quot.map (Sum.map e.symm e.symm) (by
    rintro _ _ ⟨y, hy, rfl, rfl⟩
    exact ⟨e.symm y, (h _).1 (by rwa [e.apply_symm_apply]), rfl, rfl⟩)
  left_inv := by rintro ⟨x | x⟩ <;> exact congrArg (Quot.mk _) (by simp)
  right_inv := by rintro ⟨x | x⟩ <;> exact congrArg (Quot.mk _) (by simp)
  continuous_toFun := continuous_quot_lift _
    (continuous_quot_mk.comp (e.continuous.sumMap e.continuous))
  continuous_invFun := continuous_quot_lift _
    (continuous_quot_mk.comp (e.symm.continuous.sumMap e.symm.continuous))

variable {M : Type*} [TopologicalSpace M] {V : Type*} (W : Manifold3.Weights M V)
  (side : V → SignType)

/-- The set where the height is zero, in the part of the space where it is not negative. -/
def heightZero : Set {p : M // 0 ≤ W.height side p} :=
  {p | W.height side p = 0}

/-- The two copies of the part of nonnegative height: the graphs of the height and of its
negative. -/
def graphs : {p : M // 0 ≤ W.height side p} ⊕ {p : M // 0 ≤ W.height side p} → W.Double side :=
  Sum.elim (fun p => ⟨(p, W.height side p), abs_of_nonneg p.2⟩)
    fun p => ⟨(p, -W.height side p), by rw [abs_neg, abs_of_nonneg p.2]⟩

/-- The map of the two copies is continuous. -/
theorem continuous_graphs : Continuous (graphs W side) := by
  have h : Continuous fun p : {p : M // 0 ≤ W.height side p} => W.height side p :=
    (Manifold3.Weights.continuous_height side).comp continuous_subtype_val
  exact continuous_sumElim.2 ⟨(continuous_subtype_val.prodMk h).subtype_mk _,
    (continuous_subtype_val.prodMk h.neg).subtype_mk _⟩

/-- The map of the two copies is closed. -/
theorem isClosedMap_graphs : IsClosedMap (graphs W side) := by
  have hπ : Continuous fun x : W.Double side => x.1.1 := continuous_fst.comp continuous_subtype_val
  have ht : Continuous fun x : W.Double side => x.1.2 := continuous_snd.comp continuous_subtype_val
  have hh : Continuous fun x : W.Double side => W.height side x.1.1 :=
    (Manifold3.Weights.continuous_height side).comp hπ
  have hr : Continuous fun x : W.Double side =>
      (⟨x.1.1, (abs_nonneg _).trans_eq x.2⟩ : {p : M // 0 ≤ W.height side p}) := hπ.subtype_mk _
  have hc := continuous_sumElim.1 (continuous_graphs W side)
  refine isClosedMap_sumElim.2 ⟨IsClosedEmbedding.isClosedMap
    ⟨.of_leftInverse (fun _ => rfl) hr hc.1, ?_⟩, IsClosedEmbedding.isClosedMap
      ⟨.of_leftInverse (fun _ => rfl) hr hc.2, ?_⟩⟩
  · convert isClosed_eq ht hh
    ext x
    exact ⟨by rintro ⟨p, rfl⟩; rfl, fun h => ⟨⟨x.1.1, (abs_nonneg _).trans_eq x.2⟩,
      Subtype.ext (Prod.ext rfl h.symm)⟩⟩
  · convert isClosed_eq ht hh.neg
    ext x
    exact ⟨by rintro ⟨p, rfl⟩; rfl, fun h => ⟨⟨x.1.1, (abs_nonneg _).trans_eq x.2⟩,
      Subtype.ext (Prod.ext rfl h.symm)⟩⟩

/-- The two copies cover the double. -/
theorem surjective_graphs : Function.Surjective (graphs W side) := by
  rintro ⟨⟨p, t⟩, h⟩
  have hp : 0 ≤ W.height side p := (abs_nonneg t).trans_eq h
  rcases abs_choice t with ht | ht
  · exact ⟨.inl ⟨p, hp⟩, Subtype.ext (Prod.ext rfl (h.symm.trans ht))⟩
  · exact ⟨.inr ⟨p, hp⟩, Subtype.ext (Prod.ext rfl (by
      show -W.height side p = t
      rw [← h, ht, neg_neg]))⟩

/-- The map of the official double along the points of height zero to the double by the height. -/
def toWeights : SpaceDouble (heightZero W side) → W.Double side :=
  Quot.lift (graphs W side) (by
    rintro _ _ ⟨p, hp, rfl, rfl⟩
    have h0 : W.height side p = 0 := hp
    exact Subtype.ext (Prod.ext rfl (by simp [graphs, h0])))

/-- The copies meet only in the points of height zero. -/
theorem injective_toWeights : Function.Injective (toWeights W side) := by
  have key : ∀ p q : {p : M // 0 ≤ W.height side p},
      graphs W side (.inl p) = graphs W side (.inr q) →
        (Quot.mk _ (.inl p) : SpaceDouble (heightZero W side)) = Quot.mk _ (.inr q) := by
    intro p q h
    have h1 : (p : M) = q := congrArg (fun x : W.Double side => x.1.1) h
    have h2 : W.height side p = -W.height side q := congrArg (fun x : W.Double side => x.1.2) h
    obtain rfl := Subtype.ext h1
    exact Quot.sound ⟨p, show W.height side p = 0 by linarith, rfl, rfl⟩
  rintro ⟨p | p⟩ ⟨q | q⟩ h
  · rw [show p = q from Subtype.ext (congrArg (fun x : W.Double side => x.1.1) h)]
  · exact key p q h
  · exact (key q p h.symm).symm
  · rw [show p = q from Subtype.ext (congrArg (fun x : W.Double side => x.1.1) h)]

/-- **The double by a height function** is the official double, along the points of height zero, of
the part of the space where the height is not negative. -/
def weightsHomeomorph : SpaceDouble (heightZero W side) ≃ₜ W.Double side :=
  (Equiv.ofBijective (toWeights W side) ⟨injective_toWeights W side,
    (surjective_graphs W side).of_comp (g := Quot.mk _)⟩).toHomeomorphOfContinuousClosed
    (continuous_quot_lift _ (continuous_graphs W side)) fun C hC => by
      convert isClosedMap_graphs W side _ (hC.preimage continuous_quot_mk)
      ext x
      constructor
      · rintro ⟨⟨y⟩, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨Quot.mk _ y, hy, rfl⟩

/-- The homeomorphism carries the first copy to the graph of the height and the second one to the
graph of its negative. -/
theorem weightsHomeomorph_inl_inr (p : {p : M // 0 ≤ W.height side p}) :
    (weightsHomeomorph W side (SpaceDouble.inl _ p)).1 = (↑p, W.height side p) ∧
      (weightsHomeomorph W side (SpaceDouble.inr _ p)).1 = (↑p, -W.height side p) :=
  ⟨rfl, rfl⟩

/-- The homeomorphism respects the fold map. -/
theorem weightsHomeomorph_fold (x : SpaceDouble (heightZero W side)) :
    (weightsHomeomorph W side x).1.1 = SpaceDouble.fold _ x := by
  obtain ⟨p | p⟩ := x <;> rfl

/-- When no sign is negative, as in the proof, the double by the height is the official double of
the whole space along the points of height zero. -/
def weightsHomeomorphOfNonneg (h : ∀ u, 0 ≤ side u) :
    SpaceDouble {p : M | W.height side p = 0} ≃ₜ W.Double side :=
  (congr (A := {p : M | W.height side p = 0}) (B := heightZero W side)
    ((Homeomorph.Set.univ M).symm.trans (Homeomorph.setCongr
      (eq_univ_of_forall fun p => Manifold3.Weights.height_nonneg h p).symm))
    fun _ => Iff.rfl).trans (weightsHomeomorph W side)

/-- This homeomorphism, too, carries the first copy to the graph of the height and the second one to
the graph of its negative. -/
theorem weightsHomeomorphOfNonneg_inl_inr (h : ∀ u, 0 ≤ side u) (p : M) :
    (weightsHomeomorphOfNonneg W side h (SpaceDouble.inl _ p)).1 = (p, W.height side p) ∧
      (weightsHomeomorphOfNonneg W side h (SpaceDouble.inr _ p)).1 = (p, -W.height side p) :=
  ⟨rfl, rfl⟩

end Published2.Links.SpaceDouble
