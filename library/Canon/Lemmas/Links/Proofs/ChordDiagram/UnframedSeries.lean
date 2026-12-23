import Canon.Bridge.Proofs.ChordDiagram.Series

/-!
# Unframed chord diagrams and their series

The unframed chord diagrams on circles are defined twice: `ChordDiagram.ReducedSpace` is the space
of the diagrams of all orders, and `Canon.FiniteType.ChordSpace` is the space of the diagrams of one
order. The space of one order is the homogeneous part of the space of all orders, and the completed
algebras `Canon.FiniteType.UnframedCircleSeries` and `ChordDiagram.Completed` of diagrams on one
circle are isomorphic.

## Main definitions

* `Published.Links.ChordDiagram.unframedEquiv`: the diagrams of one order.
* `Published.Links.ChordDiagram.seriesEquiv`: the isomorphism of the completed algebras.

## Main results

* `Published.Links.ChordDiagram.hasIsolatedChord_ofOther_iff`: the one-term relations are the same.
-/

noncomputable section

open ChordDiagram
open Canon.FiniteType (Skeleton FramedChordSpace ChordSpace ChordWord UnframedCircleSeries)

namespace Published.Links.ChordDiagram

attribute [local instance 2000] instBEqOfDecidableEq

variable {k d : ℕ}

/-- A chord diagram has an isolated chord in one sense exactly when it has one in the other. -/
theorem hasIsolatedChord_ofOther_iff
    {D : Canon.FiniteType.ChordDiagram (Skeleton.circles k) d} :
    (OnCircles.ofOther D).HasIsolatedChord ↔ D.HasIsolatedChord := by
  refine ⟨fun h => ?_, OnCircles.hasIsolatedChord_ofOther⟩
  obtain ⟨w, hw, c, a, s, v, hc, hs⟩ := OnCircles.hasIsolatedChord_iff_exists.mp h
  obtain ⟨hcode, hD⟩ := OnCircles.exists_mk_of_mem hw
  have hS : (flat w).toFinset.card = d := by
    have hd := OnCircles.order_ofOther D
    rw [← hD, OnCircles.order_mk, ← length_flat] at hd
    have := hcode.length_flat
    rw [List.card_toFinset]
    omega
  obtain ⟨_, f, hf, hfS, hsurj⟩ := exists_naming hS
  obtain ⟨u, hu⟩ := exists_words (fun a ha => (hsurj a ha).imp fun _ h => h.2) w
    fun a ha => List.mem_toFinset.2 ha
  have hcount : ∀ a, ∑ c, (u c).count a = 2 := fun a => by
    rw [sum_circles, ← isCode_iff_flat.1 hcode (f a) (List.mem_toFinset.1 (hfS a).1), count_flat]
    exact Finset.sum_congr rfl fun c _ => by rw [hu c, List.count_map_of_injective _ _ hf]
  obtain rfl : D = .mk ⟨u, hcount⟩ := OnCircles.ofOther_injective
    (hD.symm.trans (OnCircles.ofOther_mk_eq hcode ⟨u, hcount⟩ f hf hu).symm)
  rw [hu c] at hc
  obtain ⟨b, l, hl, rfl, hl'⟩ := List.map_eq_cons_iff.1 hc
  obtain ⟨s', l', rfl, rfl, h'⟩ := List.map_eq_append_iff.1 hl'
  obtain ⟨b', v', rfl, hb, rfl⟩ := List.map_eq_cons_iff.1 h'
  obtain rfl := hf hb
  refine Canon.FiniteType.ChordDiagram.hasIsolatedChord_mk.2
    ⟨b', Sum.inl c, [], s', v', .of_eq (by simpa using hl), fun x hx => ?_⟩
  rw [← List.count_map_of_injective _ _ hf]
  exact hs _ (List.mem_map_of_mem hx)

variable (R : Type*) [CommRing R] (k d)

/-- The relations among unframed chord diagrams hold in the diagrams of order `d`. -/
theorem relations_le_ker :
    fourTerm R k ⊔ oneTerm R k ≤ LinearMap.ker
      (ChordSpace.ofFramed R ∘ₗ Finsupp.linearCombination R (Space.framedOf k d R)) := by
  refine sup_le ((Space.fourTerm_le_ker_framedOf k d R).trans (LinearMap.ker_le_ker_comp _ _))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Finsupp.linearCombination_single,
    one_smul]
  by_cases h : D.order = d
  · obtain ⟨D, rfl⟩ := OnCircles.exists_ofOther_eq D h
    rw [Space.framedOf_ofOther, ChordSpace.ofFramed_ofDiagram]
    exact ChordSpace.satisfiesOneTerm_ofDiagram R D (hasIsolatedChord_ofOther_iff.1 hD)
  · rw [Space.framedOf, dif_neg h, map_zero]

/-- The projection to the unframed diagrams with `d` chords. -/
def toUnframed : ReducedSpace R k →ₗ[R] ChordSpace R (Skeleton.circles k) d :=
  Submodule.liftQ _ _ (relations_le_ker k d R)

/-- The projection to the diagrams with `d` chords leaves these diagrams as they are. -/
theorem toUnframed_ofUnframed (x : ChordSpace R (Skeleton.circles k) d) :
    toUnframed k d R (Space.ofUnframed k d R x) = x := by
  refine LinearMap.congr_fun (f := toUnframed k d R ∘ₗ Space.ofUnframed k d R) (g := LinearMap.id)
    (ChordSpace.linearMap_ext fun D => ?_) x
  rw [LinearMap.comp_apply, Space.ofUnframed_ofDiagram, LinearMap.id_apply, ReducedSpace.of,
    toUnframed]
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, Space.framedOf_ofOther,
    ChordSpace.ofFramed_ofDiagram]

/-- The unframed diagrams with `d` chords span the part of degree `d`. -/
theorem range_ofUnframed :
    LinearMap.range (Space.ofUnframed k d R) = ReducedSpace.degree R k d := by
  have h : Space.ofUnframed k d R ∘ₗ ChordSpace.ofFramed R =
      Space.toReduced R k ∘ₗ Space.ofFramed k d R :=
    LinearMap.ext (Space.ofUnframed_ofFramed k d R)
  rw [← LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (ChordSpace.ofFramed_surjective R)), h, LinearMap.range_comp,
    Space.range_ofFramed, ReducedSpace.degree_eq_map]

/-- **Unframed chord diagrams of one order.** The space `Canon.FiniteType.ChordSpace` of unframed
chord diagrams with `d` chords on `k` circles is the part `ChordDiagram.ReducedSpace.degree` of
degree `d` of the space of the diagrams of all orders. -/
def unframedEquiv : ChordSpace R (Skeleton.circles k) d ≃ₗ[R] ReducedSpace.degree R k d :=
  (LinearEquiv.ofLeftInverse (toUnframed_ofUnframed k d R)).trans
    (LinearEquiv.ofEq _ _ (range_ofUnframed k d R))

/-- The identification on the class of a diagram. -/
theorem unframedEquiv_ofDiagram (D : Canon.FiniteType.ChordDiagram (Skeleton.circles k) d) :
    (unframedEquiv k d R (ChordSpace.ofDiagram R D) : ReducedSpace R k) =
      ReducedSpace.of R (OnCircles.ofOther D) :=
  Space.ofUnframed_ofDiagram k d R D

/-- A series of unframed diagrams on the circle is given by its terms. -/
def componentEquiv : UnframedCircleSeries R ≃ₗ[R] ∀ m, ChordSpace R Skeleton.circle m where
  toFun z m := UnframedCircleSeries.component R m z
  map_add' x y := funext fun _ => map_add _ x y
  map_smul' r x := funext fun _ => map_smul _ r x
  invFun := UnframedCircleSeries.mk
  left_inv _ := UnframedCircleSeries.ext fun m => UnframedCircleSeries.component_mk _ m
  right_inv Y := funext fun m => UnframedCircleSeries.component_mk Y m

/-- **Series of unframed chord diagrams.** The completed algebra
`Canon.FiniteType.UnframedCircleSeries` of unframed chord diagrams on a circle is isomorphic to
`ChordDiagram.Completed`. -/
def seriesEquiv : UnframedCircleSeries R ≃ₐ[R] Completed R 1 :=
  AlgEquiv.ofLinearEquiv
    ((componentEquiv R).trans (LinearEquiv.piCongrRight fun m => unframedEquiv 1 m R))
    Completed.ofCircleSeries_one Completed.ofCircleSeries_mul

/-- The isomorphism on the series with given terms. -/
theorem seriesEquiv_apply (z : UnframedCircleSeries R) :
    seriesEquiv R z = Completed.ofCircleSeries z :=
  rfl

/-- The terms of the image of a series are the images of its terms. -/
theorem seriesEquiv_apply_apply (z : UnframedCircleSeries R) (m : ℕ) :
    seriesEquiv R z m = unframedEquiv 1 m R (UnframedCircleSeries.component R m z) :=
  rfl

end Published.Links.ChordDiagram

end
