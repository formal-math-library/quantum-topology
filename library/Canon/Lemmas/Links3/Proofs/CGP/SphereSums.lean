/-
Sums of triples along a sphere that misses the graph.
-/
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Links3.Proofs.CGP.ColouredTriple
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SphereBall
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Basic
import Canon.Published3.CGP.ConnectedSum

/-!
# Connected sums of triples without a graph

In the sums of triples of the proofs, `Canon.ColouredTriple.IsSphereSum` and
`Canon.ColouredTriple.IsSelfSum`, the graphs run through the centres of the two balls.  In a
connected sum `Published3.ColouredTriple.IsSphereSum` or a self-sum
`Published3.ColouredTriple.IsSelfSum` the balls may miss the graphs.  So these notions differ: the
3-sphere without a graph is a connected sum of two such spheres and a self-sum of their disjoint
union, and neither is a sum of the proofs.

## Main results

* `Published3.Links.SphereSums.exists_isSphereSum_not_isSphereSum`: connected sums.
* `Published3.Links.SphereSums.exists_isSelfSum_not_isSelfSum`: self-sums.
-/

open AlgebraicTopology Metric Set BordismB
open RibbonGraphB (InManifold)
open QuantumGroup.UnrolledSl2 (WeightModuleB)
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.SphereSums

variable {r : ℕ} [NeZero r] {M N : ClosedOrientedManifold 3}

/-- The empty graph misses every ball. -/
theorem meetsBall_void (i : EuclideanSpace ℝ (Fin 3) → M.carrier) :
    RibbonGraph.MeetsBall (InManifold.void M.orientation : InManifold (WeightModuleB r) _) i
      none := by
  refine disjoint_left.2 fun x hx _ => ?_
  rwa [InManifold.void_support] at hx

/-- A continuous map of manifolds carries triples without a graph to such triples. -/
theorem carriesPart_ofClosed {K : Set M.carrier} {j : M.carrier → N.carrier}
    (hj : ContinuousOn j K) :
    (ColouredTriple.ofClosed r M 0).CarriesPart (ColouredTriple.ofClosed r N 0) K j := by
  have h : ∀ y, y ∉ (ColouredTriple.ofClosed r N 0).graph.support := fun y hy =>
    (InManifold.void_support N.orientation).subset hy
  refine ⟨Set.ext fun z => ⟨fun h => h.1.elim, ?_⟩, Set.ext fun z => ⟨fun h => h.1.elim, ?_⟩,
    ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩, ⟨fun x => ⟨j x.1, h _⟩,
      (hj.comp_continuous continuous_subtype_val fun x => x.2.1).subtype_mk _⟩,
    fun _ => rfl, fun _ => rfl, ?_⟩
  · rintro ⟨_, ⟨h, -⟩, -⟩
    exact h.elim
  · rintro ⟨_, h, -⟩
    exact h.elim
  · have e : ∀ L, (ColouredTriple.ofClosed r L 0).cohomologyClass = 0 := fun _ => map_zero _
    rw [e, e, map_zero, map_zero]

/-- The 3-sphere is covered by two ball charts, which are matched by the inversion. -/
theorem exists_sphere_charts :
    ∃ i i' : EuclideanSpace ℝ (Fin 3) → (ClosedOrientedManifold.sphere 3).carrier,
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i ∧ Function.Injective i ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i' ∧ Function.Injective i' ∧
      (∃ o : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin (Module.finrank ℝ _)),
        (Manifold.Orientation.ofModel (𝓡 3) o).Preserves
            (ClosedOrientedManifold.sphere 3).orientation i ∧
          (Manifold.Orientation.ofModel (𝓡 3) o).Reverses
            (ClosedOrientedManifold.sphere 3).orientation i') ∧
      {i 0}ᶜ ∪ {i' 0}ᶜ = (univ : Set (ClosedOrientedManifold.sphere 3).carrier) ∧
      {i 0}ᶜ ∩ {i' 0}ᶜ = i '' {0}ᶜ ∧
      ∀ v, v ≠ 0 → i v = i' (EuclideanGeometry.inversion 0 1 v) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨x⟩ := ClosedOrientedManifold.nonempty_sphere_carrier 3
  let v : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 := x
  obtain ⟨o, ho⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp)
    (Manifold.isLocalDiffeomorph_sphereBall (n := 3) v) (Manifold.sphereOrientation 3)
  exact ⟨Manifold.sphereBall v, Manifold.sphereBall' v,
    Manifold.isLocalDiffeomorph_sphereBall v, Manifold.injective_sphereBall v,
    Manifold.isLocalDiffeomorph_sphereBall' v, Manifold.injective_sphereBall' v,
    ⟨o, ho, Manifold.Orientation.reverses_of_eq_comp_inversion (n := ∞) (by simp)
      (Manifold.isLocalDiffeomorph_sphereBall v) (Manifold.isLocalDiffeomorph_sphereBall' v)
      (fun _ => Manifold.sphereBall_eq_sphereBall'_inversion v) ho⟩,
    Manifold.compl_sphereBall_zero_union v, Manifold.compl_sphereBall_zero_inter v,
    fun _ => Manifold.sphereBall_eq_sphereBall'_inversion v⟩

/-- The 3-sphere without a graph is a connected sum of two such spheres. -/
theorem isSphereSum_sphere : ColouredTriple.IsSphereSum none
    (ColouredTriple.ofClosed r (ClosedOrientedManifold.sphere 3) 0)
    (ColouredTriple.ofClosed r (ClosedOrientedManifold.sphere 3) 0)
    (ColouredTriple.ofClosed r (ClosedOrientedManifold.sphere 3) 0) := by
  obtain ⟨i, i', h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_sphere_charts
  have hid : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (id : (ClosedOrientedManifold.sphere 3).carrier → _) :=
    (Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph
  refine ⟨i, i', id, id, h1, h2, h3, h4, h5, hid.isLocalDiffeomorphOn _, injOn_id _,
    hid.isLocalDiffeomorphOn _, injOn_id _, fun _ _ => Manifold.Orientation.preservesAt_id _ _,
    fun _ _ => Manifold.Orientation.preservesAt_id _ _, ?_, ?_, h8, meetsBall_void _,
    meetsBall_void _, carriesPart_ofClosed continuousOn_id, carriesPart_ofClosed continuousOn_id⟩
  · exact (congrArg₂ _ (image_id _) (image_id _)).trans h6
  · exact (congrArg₂ _ (image_id _) (image_id _)).trans (h7.trans (image_id _).symm)

/-- The 3-sphere without a graph is a self-sum of two disjoint such spheres. -/
theorem isSelfSum_sphere : ColouredTriple.IsSelfSum none
    (ColouredTriple.ofClosed r
      ((ClosedOrientedManifold.sphere 3).sum (ClosedOrientedManifold.sphere 3)) 0)
    (ColouredTriple.ofClosed r (ClosedOrientedManifold.sphere 3) 0) := by
  obtain ⟨i, i', h1, h2, h3, h4, ⟨o, h5, h5'⟩, h6, h7, h8⟩ := exists_sphere_charts
  let S := (ClosedOrientedManifold.sphere 3).carrier
  have hid : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (id : S → S) :=
    (Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph
  have hj : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Sum.elim id id : S ⊕ S → S) :=
    isLocalDiffeomorph_sum_iff.2 ⟨hid, hid⟩
  have key : ∀ x : S, x ≠ i 0 → x ≠ i' 0 → ∃ v ≠ 0, i v = x := fun x hx hx' =>
    h7.subset ⟨hx, hx'⟩
  refine ⟨Sum.inl ∘ i, Sum.inr ∘ i', Sum.elim id id,
    fun x => isLocalDiffeomorphAt_inl_comp_iff.2 (h1 x), Sum.inl_injective.comp h2,
    fun x => isLocalDiffeomorphAt_inr_comp_iff.2 (h3 x), Sum.inr_injective.comp h4, ?_,
    ⟨o, (Manifold.Orientation.preserves_inl_comp_iff _ _ _ i).2 h5, ?_⟩,
    hj.isLocalDiffeomorphOn _, fun x _ => ?_, ?_, h8, ?_, meetsBall_void _,
    meetsBall_void _, carriesPart_ofClosed hj.contMDiff.continuous.continuousOn⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Sum.inr_ne_inl hy
  · have h := (Manifold.Orientation.preserves_inr_comp_iff
      (-(ClosedOrientedManifold.sphere 3).orientation)
      (-(ClosedOrientedManifold.sphere 3).orientation) (Manifold.Orientation.ofModel (𝓡 3) o)
      i').2 h5'
    rwa [← Manifold.Orientation.neg_sum] at h
  · exact (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
      ⟨fun _ => Manifold.Orientation.preservesAt_id _ _,
        fun _ => Manifold.Orientation.preservesAt_id _ _⟩ x
  · refine eq_univ_of_forall fun y => ?_
    rcases h6.symm ▸ mem_univ y with h | h
    · exact ⟨Sum.inl y, fun h' => h'.elim (fun e => h (Sum.inl_injective e)) Sum.inl_ne_inr, rfl⟩
    · exact ⟨Sum.inr y, fun h' => h'.elim Sum.inr_ne_inl fun e => h (Sum.inr_injective e), rfl⟩
  · rintro (x | x) hx (y | y) hy (rfl : x = y)
    · exact Or.inl rfl
    · obtain ⟨v, hv, rfl⟩ := key x (fun e => hx (Or.inl (congrArg Sum.inl e)))
        fun e => hy (Or.inr (congrArg Sum.inr e))
      exact Or.inr ⟨v, hv, congrArg₂ _ rfl (congrArg _ (congrArg Sum.inr (h8 v hv)))⟩
    · obtain ⟨v, hv, rfl⟩ := key x (fun e => hy (Or.inl (congrArg Sum.inl e)))
        fun e => hx (Or.inr (congrArg Sum.inr e))
      exact Or.inr ⟨v, hv, (pair_comm _ _).trans
        (congrArg₂ _ rfl (congrArg _ (congrArg Sum.inr (h8 v hv))))⟩
    · exact Or.inl rfl

variable [r.AtLeastTwo]

/-- A triple of the proofs that describes a triple without a graph has no graph. -/
theorem image_eq_empty_of_isSameTriple {X : Canon.ColouredTriple r}
    {w : singularCohomologyB ℤ M.carrier (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsSameTriple X (ColouredTriple.ofClosed r M w)) : X.graph.image = ∅ := by
  obtain ⟨T, w', hT, hX⟩ := h
  refine eq_empty_of_forall_notMem fun p hp => ?_
  have h1 : p ∈ T.support := (hX ⟨p⟩).image_eq.subset hp
  have h2 : (ColouredTriple.ofClosed r M w).graph.support = ∅ := InManifold.void_support _
  rw [hT] at h2
  exact h2.subset h1

/-- **The connected sums of triples differ**: the 3-sphere without a graph is a connected sum of two
such spheres, but these are not the summands of a sum of the proofs. -/
theorem exists_isSphereSum_not_isSphereSum :
    ∃ X : Published3.ColouredTriple r, Published3.ColouredTriple.IsSphereSum none X X X ∧
      ∀ Y Y₁ Y₂ : Canon.ColouredTriple r, IsSameTriple Y₁ X → ∀ φ₁ φ₂ e₁ e₂ t x,
        ¬ Canon.ColouredTriple.IsSphereSum Y Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x :=
  ⟨_, isSphereSum_sphere, fun _ _ _ h _ _ _ _ _ _ h' =>
    (image_eq_empty_of_isSameTriple h).subset h'.chart₁.center_mem⟩

/-- **The self-sums of triples differ**: the 3-sphere without a graph is a self-sum of two disjoint
such spheres, but of no triple of the proofs that describes these. -/
theorem exists_isSelfSum_not_isSelfSum :
    ∃ X Z : Published3.ColouredTriple r, Published3.ColouredTriple.IsSelfSum none X Z ∧
      ∀ Y Y₁ : Canon.ColouredTriple r, IsSameTriple Y₁ X → ∀ φ₁ φ₂ e t x,
        ¬ Canon.ColouredTriple.IsSelfSum Y Y₁ φ₁ φ₂ e t x :=
  ⟨_, _, isSelfSum_sphere, fun _ _ h _ _ _ _ _ h' =>
    (image_eq_empty_of_isSameTriple h).subset h'.chart₁.center_mem⟩

end Published3.Links.SphereSums

end
