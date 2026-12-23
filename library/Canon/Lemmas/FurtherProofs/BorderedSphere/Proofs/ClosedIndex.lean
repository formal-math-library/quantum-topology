/-
The index of a domain of the closed diagram of a bordered diagram with a sphere as boundary.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.GluedEuler
import Canon.Lemmas.FurtherProofs.BorderedSphere.Proofs.ClosedDiagram

/-!
# The index in the closed diagram

The closed diagram of a diagram with sphere boundary has the same surface, and its circles are the
curves without the puncture.  So a function on its regions that vanishes at the puncture has the
same Euler measure, the same point measures and the same index in both diagrams.

## Main results

* `FurtherProofs.BorderedSphere.isPieceOf_refl`: the diagram is a piece of its surface.
* `FurtherProofs.BorderedSphere.eulerMeasure_closed`: the Euler measures agree.
* `FurtherProofs.BorderedSphere.index_closed`: the indices agree.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerTheory.BorderedPairing

noncomputable section

namespace FurtherProofs.BorderedSphere

variable {Z : PointedMatchedCircle 0} {H : AnalyticBorderedDiagram Z} (hd : 0 < H.genus)

/-- Off the puncture the curves are the lower circles. -/
theorem mem_lower_iff {x : H.Surface} (hx : x ≠ H.puncture) :
    x ∈ circleSet (closedDiagram H hd).lower ↔ x ∈ H.alphaSet := by
  rw [mem_alphaSet_iff H hx]
  exact iff_of_eq (congrArg (x ∈ ·) (alphaUnion_system H H.beta))

/-- **The diagram is a piece of its surface** with the circles. -/
theorem isPieceOf_refl : IsPieceOf H (OpenPartialHomeomorph.refl H.Surface)
    (circleSet (closedDiagram H hd).lower) (circleSet (closedDiagram H hd).upper) where
  mem_source _ _ := trivial
  mem_lower x hx := mem_lower_iff hd (x := x) fun e => hx (e ▸ puncture_mem H (by norm_num))
  mem_upper _ _ := Iff.rfl
  holomorphic := mdifferentiableOn_id
  holomorphic_symm := mdifferentiableOn_id

/-- The crossings are the same. -/
theorem inter_circles_eq : circleSet (closedDiagram H hd).lower ∩
    circleSet (closedDiagram H hd).upper = H.alphaSet ∩ H.betaSet := by
  ext x
  refine and_congr_left fun hx => mem_lower_iff hd ?_
  rintro rfl
  exact (puncture_notMem H).2 hx

/-- The diagram reads a function on its regions off itself. -/
theorem pieceDomain_refl {n : H.Surface → ℤ} (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
    ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (h0 : ∀ a ∈ H.alphaSet ∪ H.betaSet, n a = 0) :
    pieceDomain H (OpenPartialHomeomorph.refl H.Surface) n = n := by
  funext a
  by_cases ha : a ∈ H.alphaSet ∪ H.betaSet
  · rw [pieceDomain_eq_zero ha, h0 a ha]
  · rw [pieceDomain_apply ha]
    exact radialPush_value H hn ha

/-- A region of the circles without the puncture is a region of the diagram. -/
theorem region_eq {x : H.Surface}
    (hx : x ∉ circleSet (closedDiagram H hd).lower ∪ circleSet (closedDiagram H hd).upper)
    (hp : H.puncture ∉ connectedComponentIn
      (circleSet (closedDiagram H hd).lower ∪ circleSet (closedDiagram H hd).upper)ᶜ x) :
    connectedComponentIn
      (circleSet (closedDiagram H hd).lower ∪ circleSet (closedDiagram H hd).upper)ᶜ x =
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x := by
  have hiff : ∀ y, y ≠ H.puncture → (y ∈ circleSet (closedDiagram H hd).lower ∪
      circleSet (closedDiagram H hd).upper ↔ y ∈ H.alphaSet ∪ H.betaSet) := fun y hy =>
    or_congr_left (mem_lower_iff hd hy)
  refine subset_antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hx) fun y hy => ?_) (connectedComponentIn_mono x fun y hy => ?_)
  · exact fun h => connectedComponentIn_subset _ _ hy ((hiff y fun e => hp (e ▸ hy)).2 h)
  · refine fun h => hy ((hiff y ?_).1 h)
    rintro rfl
    exact hy (.inl (.inl (.inl rfl)))

section

variable {f : H.Surface → ℤ}
  (hf : ∀ p ∉ circleSet (closedDiagram H hd).lower ∪ circleSet (closedDiagram H hd).upper,
    ∀ q ∈ connectedComponentIn
      (circleSet (closedDiagram H hd).lower ∪ circleSet (closedDiagram H hd).upper)ᶜ p, f q = f p)
  (h0 : ∀ a ∈ H.alphaSet ∪ H.betaSet, f a = 0)
include hf

/-- A function on the regions of the circles is one on the regions of the diagram. -/
theorem eq_on_regions_of_closed : ∀ a ∉ H.alphaSet ∪ H.betaSet,
    ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, f b = f a := by
  have hsub : (H.alphaSet ∪ H.betaSet)ᶜ ⊆
      (circleSet (closedDiagram H hd).lower ∪ circleSet (closedDiagram H hd).upper)ᶜ :=
    compl_subset_compl.2 (union_subset_union_left _ fun x hx => by
      rw [show circleSet (closedDiagram H hd).lower = _ from alphaUnion_system H H.beta] at hx
      rw [alphaSet_eq]
      exact .inr hx)
  exact fun a ha b hb => hf a (hsub ha) b (connectedComponentIn_mono a hsub hb)

include h0

/-- The point measures agree. -/
theorem pointMeasureAt_closed {p : H.Surface} (hp : p ∈ H.alphaSet ∩ H.betaSet) :
    pointMeasureAt (range ∘ (closedDiagram H hd).lower) (range ∘ (closedDiagram H hd).upper) f p =
      pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) f p := by
  have h := (isPieceOf_refl hd).pointMeasureAt_eq (a := range ∘ (closedDiagram H hd).lower)
    (b := range ∘ (closedDiagram H hd).upper) rfl rfl hp hf
  rw [pieceDomain_refl (eq_on_regions_of_closed hd hf) h0] at h
  exact h.symm

end

/-- A region without the puncture has the same corners. -/
theorem cornerCount_closed {x : H.Surface}
    (hx : x ∉ circleSet (closedDiagram H hd).lower ∪ circleSet (closedDiagram H hd).upper)
    (hp : H.puncture ∉ connectedComponentIn
      (circleSet (closedDiagram H hd).lower ∪ circleSet (closedDiagram H hd).upper)ᶜ x) :
    cornerCount (range ∘ (closedDiagram H hd).lower) (range ∘ (closedDiagram H hd).upper)
        (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) =
      cornerCount (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)
        (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) := by
  have hset : {p | IsCrossing (range ∘ (closedDiagram H hd).lower)
      (range ∘ (closedDiagram H hd).upper) p} = H.alphaSet ∩ H.betaSet :=
    (Set.ext fun p => BP.isCrossing_iff (closedDiagram H hd)).trans (inter_circles_eq hd)
  have hset' : {p | IsCrossing (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) p} =
      H.alphaSet ∩ H.betaSet := Set.ext fun p => isCrossing_iff_mem
  have hfin := hset.symm ▸ BorderedFloer.finite_crossings (H := H)
  have hfin' := hset'.symm ▸ BorderedFloer.finite_crossings (H := H)
  have hf := indicator_eq_on_regions (y := x)
    (O := (circleSet (closedDiagram H hd).lower ∪ circleSet (closedDiagram H hd).upper)ᶜ)
  rw [region_eq hd hx hp] at hf
  have key : (cornerCount (range ∘ (closedDiagram H hd).lower)
      (range ∘ (closedDiagram H hd).upper) (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) : ℚ) =
      cornerCount (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)
        (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) := by
    rw [cornerCount_eq_sum hfin, cornerCount_eq_sum hfin',
      ← finsum_mem_eq_finite_toFinset_sum _ hfin, ← finsum_mem_eq_finite_toFinset_sum _ hfin',
      finsum_mem_congr hset fun p _ => rfl, finsum_mem_congr hset' fun p _ => rfl]
    refine congrArg _ (finsum_mem_congr rfl fun p hp => ?_)
    exact pointMeasureAt_closed hd hf (fun a ha => indicator_of_notMem (fun h =>
      (connectedComponentIn_subset _ _ h : a ∈ (H.alphaSet ∪ H.betaSet)ᶜ) ha) _) hp
  exact_mod_cast key

variable {f : H.Surface → ℤ}
  (hf : ∀ p ∉ circleSet (closedDiagram H hd).lower ∪ circleSet (closedDiagram H hd).upper,
    ∀ q ∈ connectedComponentIn
      (circleSet (closedDiagram H hd).lower ∪ circleSet (closedDiagram H hd).upper)ᶜ p, f q = f p)
  (h0 : ∀ a ∈ H.alphaSet ∪ H.betaSet, f a = 0)
include hf h0

/-- **The Euler measures agree.** -/
theorem eulerMeasure_closed :
    FloerAnalysis.eulerMeasure (range ∘ (closedDiagram H hd).lower)
      (range ∘ (closedDiagram H hd).upper) f = H.eulerMeasure f := by
  set O := (circleSet (closedDiagram H hd).lower ∪ circleSet (closedDiagram H hd).upper)ᶜ
  set O' := (H.alphaSet ∪ H.betaSet)ᶜ
  have hf' := eq_on_regions_of_closed hd hf
  have hsub : O' ⊆ O := fun x hx h => by
    have hxp : x ≠ H.puncture := fun e => hx (e ▸ .inl (.inl (.inl rfl)))
    exact hx (h.imp_left (mem_lower_iff hd hxp).1)
  have hval : ∀ {R : Set H.Surface} {x : H.Surface}, x ∈ R → (∀ y ∈ R, f y = f x) →
      regionValue f R = f x := fun hx hR => by
    rw [regionValue, dif_pos ⟨_, hx⟩]
    exact hR _ (Exists.choose_spec _)
  have hzero : ∀ x ∈ O, H.puncture ∈ connectedComponentIn O x → f x = 0 := fun x hx hp =>
    (hf x hx _ hp).symm.trans (h0 _ (.inl (.inl (.inl rfl))))
  rw [AnalyticBorderedDiagram.eulerMeasure,
    show ∀ g : Fin (4 * 0) → ℚ, ∑ q, g q = 0 from fun g => Finset.sum_eq_zero fun q => q.elim0,
    zero_div, sub_zero]
  unfold FloerAnalysis.eulerMeasure
  set S := {R | ∃ x ∈ O', H.puncture ∉ connectedComponentIn O x ∧ R = connectedComponentIn O' x}
  trans ∑ᶠ R ∈ S, (regionValue f R : ℚ) * ((AlgebraicTopology.eulerCharacteristic ↥R : ℚ) -
      (cornerCount (range ∘ (closedDiagram H hd).lower)
        (range ∘ (closedDiagram H hd).upper) R : ℚ) / 4)
  · refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun R => ⟨?_, ?_⟩)
    · rintro ⟨⟨x, hx, rfl⟩, hne⟩
      have hp : H.puncture ∉ connectedComponentIn O x := fun hp => hne (mul_eq_zero_of_left
        (Int.cast_eq_zero.2 ((hval (mem_connectedComponentIn hx) (hf x hx)).trans
          (hzero x hx hp))) _)
      have hxp : x ≠ H.puncture := fun e => hp (e ▸ mem_connectedComponentIn hx)
      exact ⟨⟨x, fun h => hx (h.imp_left (mem_lower_iff hd hxp).2), hp, region_eq hd hx hp⟩, hne⟩
    · rintro ⟨⟨x, hx, hp, rfl⟩, hne⟩
      exact ⟨⟨x, hsub hx, region_eq hd (hsub hx) hp⟩, hne⟩
  trans ∑ᶠ R ∈ S, (regionValue f R : ℚ) * ((AlgebraicTopology.eulerCharacteristic ↥R : ℚ) -
      (cornerCount (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) R : ℚ) / 4)
  · refine finsum_mem_congr rfl fun R hR => ?_
    obtain ⟨x, hx, hp, rfl⟩ := hR
    rw [cornerCount_closed hd (hsub hx) hp]
  · refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun R => ⟨?_, ?_⟩)
    · rintro ⟨⟨x, hx, -, rfl⟩, hne⟩
      exact ⟨⟨x, by rwa [BorderedFloer.offCurves_eq], by rw [BorderedFloer.offCurves_eq]⟩, hne⟩
    · rintro ⟨hR, hne⟩
      obtain ⟨x, hx, rfl⟩ := FloerTheory.BorderedNice.exists_eq_component hR
      exact ⟨⟨x, hx, fun hp => hne (mul_eq_zero_of_left (Int.cast_eq_zero.2
        ((hval (mem_connectedComponentIn hx) (hf' x hx)).trans (hzero x (hsub hx) hp))) _), rfl⟩,
        hne⟩

/-- **The point measures of a generator agree.** -/
theorem pointMeasure_closed {z : (closedDiagram H hd).Generator} {x : H.Generator}
    (hz : ∀ t, SymmetricProductSpace.mk t = z.1 → range t = x.1) :
    pointMeasure (range ∘ (closedDiagram H hd).lower) (range ∘ (closedDiagram H hd).upper) f z.1 =
      ∑ᶠ p ∈ x.1,
        pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) f p := by
  obtain ⟨t, ht, -, hinj⟩ := Cells.CurvePair.exists_lift_of_mem_torus
    (P := Cells.cellPair (closedDiagram H hd)) false z.2.1
  unfold pointMeasure
  rw [← ht, SymmetricProductSpace.points_mk, ← Fin.univ_val_map, Multiset.map_map]
  change ∑ i, pointMeasureAt (range ∘ (closedDiagram H hd).lower)
    (range ∘ (closedDiagram H hd).upper) f (t i) = _
  rw [← finsum_eq_sum_of_fintype, ← finsum_mem_range (f := pointMeasureAt
    (range ∘ (closedDiagram H hd).lower) (range ∘ (closedDiagram H hd).upper) f) hinj, hz t ht]
  exact finsum_mem_congr rfl fun p hp => pointMeasureAt_closed hd hf h0 (mem_curves_of_mem hp)

/-- **The indices agree.** -/
theorem index_closed {z w : (closedDiagram H hd).Generator} {x y : H.Generator}
    (hz : ∀ t, SymmetricProductSpace.mk t = z.1 → range t = x.1)
    (hw : ∀ t, SymmetricProductSpace.mk t = w.1 → range t = y.1) :
    FloerAnalysis.eulerMeasure (range ∘ (closedDiagram H hd).lower)
        (range ∘ (closedDiagram H hd).upper) f +
      pointMeasure (range ∘ (closedDiagram H hd).lower) (range ∘ (closedDiagram H hd).upper) f z.1 +
      pointMeasure (range ∘ (closedDiagram H hd).lower) (range ∘ (closedDiagram H hd).upper) f w.1 =
        H.embeddedIndex x y f [] := by
  rw [eulerMeasure_closed hd hf h0, pointMeasure_closed hd hf h0 hz,
    pointMeasure_closed hd hf h0 hw, embeddedIndex_nil]

end FurtherProofs.BorderedSphere

end
