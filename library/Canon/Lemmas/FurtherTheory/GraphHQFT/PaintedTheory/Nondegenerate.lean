/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.BoundingRestrict
import Canon.Lemmas.FurtherTheory.ComponentwiseFilling
import Canon.Lemmas.FurtherTheory.GraphHQFT.PaintedTheory
import Canon.Lemmas.FurtherTheory.GraphHQFT.Weight.Isos
import Canon.Lemmas.FurtherTheory.GraphHQFT.ZeroCoupons
import Canon.Lemmas.FurtherNotions.SurgeryHQFT.SolidTorus
import Canon.Lemmas.FurtherProofs.Exterior.PointExtension

/-!
# A non-degenerate graph HQFT of two colours

Over a point there is a non-degenerate graph HQFT whose spaces of connected surfaces without marked
points have dimension two.  It sums over the ways to paint the components in two colours, one of
which ignores the coupons, while the other gives zero for a coupon of colour zero.

## Main definitions

* `FurtherTheory.GraphHQFT.twoWeights`: the weights of coupons for the two colours.

## Main results

* `FurtherTheory.GraphHQFT.exists_isNondegenerate_finrank_eq_two`: the graph HQFT.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT BordismB
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

variable (S φ) in
/-- For the colour `true` all coupons have the weight `1`, and for the colour `false` a coupon
without arcs has it only if it is coloured by an isomorphism. -/
def twoWeights : Bool → Weight S φ :=
  Bool.rec (.isos S φ) (.legs S φ (fun _ _ => 1) rfl)

open Classical in
/-- Coupons of colour zero only count the paintings that give the colour `true` to them all. -/
theorem painted_zeroCoupons (h : 𝟙 (𝟙_ C) ≠ 0) (W : XCobordism.{0} X x 2) {n : ℕ} {z : Fin n → W.W}
    (hz : Pairwise (Disjoint on fun i => connectedComponent (z i))) (hW)
    (b : (zeroCoupons S φ W hz hW).Painting Bool) :
    Weight.painted (twoWeights S φ) (zeroCoupons S φ W hz hW) b =
      if ∀ i, b.1 (z i) = true then 1 else 0 := by
  have key : ∀ i : Fin n, (twoWeights S φ (b.1 ((zeroCoupons S φ W hz hW).graph.coupon i 0))).toFun
      (zeroCoupons S φ W hz hW) i = if b.1 (z i) = true then 1 else 0 := fun i => by
    have hi : b.1 ((zeroCoupons S φ W hz hW).graph.coupon i 0) = b.1 (z i) :=
      isPreconnected_connectedComponent.constant b.1.continuous.continuousOn
        ((exists_isThick W.toCobordism (z i)).choose_spec.2 0) mem_connectedComponent
    rw [hi]
    cases b.1 (z i) with
    | true => rfl
    | false =>
      refine if_neg fun H => h ?_
      obtain ⟨p, ⟨γ⟩⟩ := (zeroCoupons S φ W hz hW).exists_track (.inr i)
      have := H (fun _ => rfl) p γ
      change IsIso (0 : 𝟙_ C ⟶ 𝟙_ C) at this
      exact (IsIso.hom_inv_id (0 : 𝟙_ C ⟶ 𝟙_ C)).symm.trans Limits.zero_comp
  refine (Finset.prod_congr rfl fun i _ => key i).trans ?_
  split_ifs with h'
  · exact Finset.prod_eq_one fun i _ => if_pos (h' i)
  · obtain ⟨i, hi⟩ := not_forall.1 h'
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The paintings of a manifold are those of a surface with one component in each of its
components. -/
theorem bijective_comp_of_isComponentwise {E P W : Type} [TopologicalSpace E] [DiscreteTopology E]
    [TopologicalSpace P] [TopologicalSpace W] [LocallyConnectedSpace W] (i : C(P, W))
    (h : IsComponentwise i) : Bijective fun b : C(W, E) => b.comp i := by
  refine ⟨fun b b' hb => ContinuousMap.ext fun w => ?_, fun a => ?_⟩
  · obtain ⟨m, hm⟩ := h.1 w
    have key : ∀ b : C(W, E), b w = b (i m) := fun b =>
      isPreconnected_connectedComponent.constant b.continuous.continuousOn mem_connectedComponent hm
    exact (key b).trans ((congrArg (fun a : C(P, E) => a m) hb).trans (key b').symm)
  · obtain ⟨b, hb, e⟩ := BordismB.IsComponentwise.exists_isLocallyConstant h
      (IsLocallyConstant.iff_continuous _ |>.2 a.continuous)
    exact ⟨⟨b, hb.continuous⟩, ContinuousMap.ext e⟩

open Classical in
/-- A surface over a point bounds a coloured graph that gives the sum of the paintings that have the
colour `true` where a given one has it: its coupons have colour zero and lie behind the components
with this colour. -/
theorem exists_paintedMap_eq [Subsingleton X] (h : 𝟙 (𝟙_ C) ≠ 0) (M : ColouredSurface S φ)
    [Fintype (M.Painting Bool)] (a : M.Painting Bool)
    (e : (ColouredSurface.empty S φ).Painting Bool) : ∃ W : ColouredCobordism (.empty S φ) M,
      W.paintedMap (twoWeights S φ) (Finsupp.single e 1) =
        ∑ b with a ≤ b, Finsupp.single b 1 := by
  let N : BordismB.ClosedOrientedManifold 2 :=
    { carrier := M.M, orientation := M.orientation.toOrientation }
  obtain ⟨E, hE, V, hV⟩ := SurfaceBounds.exists_isComponentwise N
  let U : XCobordism.{0} X x 2 := FurtherNotions.SurgeryHQFT.cobordismOf V M.orientation rfl
    M.basepoints M.existsUnique_basepoint (.const _ x) fun _ _ => rfl
  have hU : ∀ w : U.W, ¬ Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary U.W) :=
    fun w hd => by
      obtain ⟨m, hm⟩ := hV.1 w
      exact disjoint_left.1 hd hm (U.range_union ▸ .inr ⟨m, rfl⟩)
  have hB : {p ∈ M.basepoints | a.1 p = true}.Finite :=
    (HQFTExterior.finite_basepoints M.toPointedClosedManifold).subset (sep_subset _ _)
  have := hB.fintype
  let q := (Fintype.equivFin {p ∈ M.basepoints | a.1 p = true}).symm
  let z i : U.W := V.outEnd (q i).1
  have hz : Pairwise (Disjoint on fun i => connectedComponent (z i)) := fun i j hij => by
    refine disjoint_left.2 fun w hi hj => hij (q.injective (Subtype.ext ?_))
    have hm : (q j).1 ∈ connectedComponent (q i).1 := hV.2 _ _ (by
      change z j ∈ connectedComponent (z i)
      rw [connectedComponent_eq hi, ← connectedComponent_eq hj]
      exact mem_connectedComponent)
    exact (M.existsUnique_basepoint (q i).1).unique ⟨(q i).2.1, mem_connectedComponent⟩
      ⟨(q j).2.1, hm⟩
  let P := zeroCoupons S φ U hz hU
  have : IsEmpty (endSurface P.space false).M :=
    inferInstanceAs (IsEmpty DefectTQFT.SphereCobordism.emptySurface.M)
  let W : ColouredCobordism (.empty S φ) M := ⟨P, .ofIsEmpty _ P false, zeroCouponsEnd hz hU M a.2
    (.refl _ _ _) (ManifoldOrientation.isPreserving_id _) (image_id _)⟩
  refine ⟨W, ?_⟩
  have := Fintype.ofFinite (P.Painting Bool)
  refine (transfer_apply _ _ _ _).trans ?_
  obtain ⟨u⟩ := (ColouredSurface.empty S φ).nonempty_unique_painting (E := Bool)
  have hb : Bijective (W.target.paint (E := Bool)) :=
    have key := bijective_comp_of_isComponentwise (E := Bool) V.outEnd hV
    ⟨fun b b' h => Subtype.ext (key.1 (congrArg Subtype.val h)), fun c =>
      (key.2 c.1).elim fun b hb => ⟨⟨b, rfl⟩, Subtype.ext hb⟩⟩
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) ((hb.sum_comp fun b =>
    if a ≤ b then Finsupp.single b (1 : k) else 0).trans
    (Finset.sum_filter _ _).symm)
  rw [Subsingleton.elim (W.source.paint b) e, Finsupp.single_eq_same, mul_one]
  refine (congrArg _ (painted_zeroCoupons h U hz hU b)).trans ?_
  rw [apply_ite (Finsupp.single _), Finsupp.single_zero]
  refine if_congr ⟨fun H m => Bool.le_iff_imp.2 fun hm => ?_, fun H i =>
    Bool.le_iff_imp.1 (H _) (q i).2.2⟩ rfl rfl
  obtain ⟨p, ⟨hp, hpm⟩, -⟩ := M.existsUnique_basepoint m
  have hc : ∀ c : C(M.M, Bool), c p = c m := fun c =>
    isPreconnected_connectedComponent.constant c.continuous.continuousOn hpm mem_connectedComponent
  have hi := H (q.symm ⟨p, hp, (hc a.1).trans hm⟩)
  simp only [z, q.apply_symm_apply] at hi
  exact (hc (W.target.paint b).1).symm.trans hi

variable {T : PointedEilenbergMacLaneOne G X x}

/-- The graph HQFT of two colours over a point is non-degenerate. -/
theorem isNondegenerate_twoWeights [Subsingleton X] (h : 𝟙 (𝟙_ C) ≠ 0) :
    (ofWeights (T := T) (twoWeights S _)).IsNondegenerate := fun M => by
  classical
  have := Fintype.ofFinite (M.Painting Bool)
  obtain ⟨u⟩ := (ColouredSurface.empty S T.fundamentalGroupEquiv).nonempty_unique_painting
    (E := Bool)
  let R : Submodule k (M.Painting Bool →₀ k) :=
    ⨆ W : ColouredCobordism (.empty S _) M, LinearMap.range (W.paintedMap (twoWeights S _))
  have hR : ∀ a, Finsupp.single a 1 ∈ R := fun a => by
    induction a using WellFoundedGT.induction with
    | ind a ih =>
      obtain ⟨W, hW⟩ := exists_paintedMap_eq h M a u.default
      rw [eq_sub_of_add_eq (Finset.add_sum_erase {b | a ≤ b} (fun b => Finsupp.single b (1 : k))
        (by simp)), ← hW]
      exact R.sub_mem (Submodule.mem_iSup_of_mem W ⟨_, rfl⟩) (R.sum_mem fun b hb =>
        ih b ((Finset.mem_filter.1 (Finset.mem_of_mem_erase hb)).2.lt_of_ne'
          (Finset.ne_of_mem_erase hb)))
  refine eq_top_iff.2 fun (f : M.Painting Bool →₀ k) _ => ?_
  rw [← Finsupp.univ_sum_single f]
  exact R.sum_mem fun a _ => Finsupp.smul_single_one a (f a) ▸ R.smul_mem _ (hR a)

/-- The space of a connected surface without marked points has one dimension for each colour. -/
theorem finrank_space_ofWeights {E : Type} [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    (w : E → Weight S T.fundamentalGroupEquiv) (M : ColouredSurface S T.fundamentalGroupEquiv)
    [ConnectedSpace M.M] (hM : M.marks = ∅) :
    Module.finrank k ((ofWeights w).space M) = Nat.card E :=
  (Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne).trans
    ((Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => hM)).trans
      (ContinuousMap.natCard_of_connectedSpace M.M E))

/-- **A non-degenerate graph HQFT whose spaces are not spanned by single cobordisms.**  Over a point
there is a non-degenerate graph HQFT such that the space of every connected surface without marked
points has dimension two, so that the map of no cobordism from the empty surface spans it. -/
theorem exists_isNondegenerate_finrank_eq_two [Subsingleton X] (h : 𝟙 (𝟙_ C) ≠ 0) :
    ∃ Z : FurtherTheory.GraphHQFT S T, Z.IsNondegenerate ∧
      ∀ M : ColouredSurface S T.fundamentalGroupEquiv, ConnectedSpace M.M → M.marks = ∅ →
        Module.finrank k (Z.space M) = 2 ∧
          ∀ W : ColouredCobordism (.empty S _) M, LinearMap.range (Z.map W) ≠ ⊤ := by
  refine ⟨_, isNondegenerate_twoWeights h, fun M _ hM => ?_⟩
  let Z : FurtherTheory.GraphHQFT S T := ofWeights (twoWeights S _)
  have h₂ : Module.finrank k (Z.space M) = 2 :=
    (finrank_space_ofWeights _ M hM).trans (by simp)
  refine ⟨h₂, fun W hW => ?_⟩
  let u := Z.unitIso (.empty S _) inferInstance
  have := Module.Finite.equiv u.symm
  have hr := LinearMap.finrank_range_le (Z.map W)
  rw [hW, finrank_top, u.finrank_eq, Module.finrank_self, h₂] at hr
  omega

end FurtherTheory.GraphHQFT

end
