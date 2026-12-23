/-
The second cohomology of a cylinder relative to its ends.
-/
import Canon.Bordism.Cylinder
import Canon.Bordism.Ends
import Canon.Bordism.SingularBordismGroup
import Canon.Lemmas.Bordism.ThickenedCircle
import Canon.Lemmas.RelativeCohomology.Forget
import Canon.Lemmas.RelativeCohomology.Homotopy
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.Relative
import Canon.Lemmas.SingularCohomology.SphereClass

/-!
# Cohomology of a cylinder relative to its ends

The cylinder over a closed oriented three-manifold `M` contracts onto each of its ends, so every
class relative to the boundary vanishes on the cylinder.  A class of `H¹(M; ℚ)` placed on one end
has a coboundary in `H²` relative to the boundary, which is not zero.

## Main results

* `FurtherTheory.Cylinder.map_id_eq_zero`: relative classes of the cylinder vanish on it.
* `FurtherTheory.Cylinder.exists_relative_ne_zero`, `exists_absolute_ne_zero`: over `S² × S¹` the
  cylinder has relative and absolute classes that are not zero.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology Manifold

noncomputable section

namespace FurtherTheory.Cylinder

variable (M : BordismB.ClosedOrientedManifold 3)

/-- The cylinder contracts onto its incoming end. -/
theorem exists_homotopy_inEnd :
    ∃ H : C(unitInterval × (BordismB.cylinder M).carrier, (BordismB.cylinder M).carrier),
      (∀ x, H (0, x) = (BordismB.cylinder M).inEnd (BordismB.cylinderSnd M x)) ∧
        ∀ x, H (1, x) = x := by
  let D := BordismB.cylinderDiffeomorph M
  refine ⟨⟨fun q => D.symm (⟨q.1.1 * (D q.2).1.1,
      mul_nonneg q.1.2.1 (D q.2).1.2.1, mul_le_one₀ q.1.2.2 (D q.2).1.2.1 (D q.2).1.2.2⟩,
      (D q.2).2), ?_⟩, fun x => ?_, fun x => ?_⟩
  · have hD : Continuous fun q : unitInterval × (BordismB.cylinder M).carrier => D q.2 :=
      D.continuous.comp continuous_snd
    exact D.symm.continuous.comp ((((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp hD.fst)).subtype_mk _).prodMk hD.snd)
  · refine congrArg D.symm (Prod.ext (Subtype.ext ?_) rfl)
    change (0 : ℝ) * _ = _
    simp [BordismB.collarProfile_zero, halfLineMk, halfLineCoord]
  · refine (congrArg D.symm (?_ : _ = D x)).trans (D.symm_apply_apply x)
    exact Prod.ext (Subtype.ext (one_mul _)) rfl

/-- The boundary of the cylinder is its two ends. -/
theorem boundary_eq_ends :
    (𝓡∂ 4).boundary (BordismB.cylinder M).carrier =
      range (BordismB.cylinder M).inEnd ∪ range (BordismB.cylinder M).outEnd := by
  rw [(BordismB.cylinder M).boundary_eq]
  have h : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 = 0 → p = (halfLineMk 0, p.2) :=
    fun p hp => Prod.ext (Subtype.ext (PiLp.ext fun i => by
      rw [Subsingleton.elim i 0]
      simp [halfLineMk, hp])) rfl
  congr 1 <;>
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [h p hp]
      exact ⟨p.2, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(halfLineMk 0, y), by simp [halfLineMk], rfl⟩

/-- The ends of the cylinder are disjoint. -/
theorem inEnd_ne_outEnd (x y : M.carrier) :
    (BordismB.cylinder M).inEnd x ≠ (BordismB.cylinder M).outEnd y := fun h =>
  Set.disjoint_left.1 (BordismB.cylinder M).disjoint_range ⟨_, rfl⟩ ⟨_, h.symm⟩

/-- Every class of the cylinder relative to its boundary vanishes on the cylinder. -/
theorem map_id_eq_zero (n : ℕ)
    (a : relativeCohomology ℚ (BordismB.cylinder M).carrier ℚ
      ((𝓡∂ 4).boundary (BordismB.cylinder M).carrier) n) :
    relativeCohomology.map ℚ ℚ n (ContinuousMap.id (BordismB.cylinder M).carrier)
      (mapsTo_empty _ _) a = 0 := by
  let W := BordismB.cylinder M
  obtain ⟨H, hH0, hH1⟩ := exists_homotopy_inEnd M
  have hm : MapsTo (W.inEnd.comp (BordismB.cylinderSnd M)) (∅ : Set W.carrier)
      ((𝓡∂ 4).boundary W.carrier) := mapsTo_empty _ _
  have h := LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy ℚ ℚ n hm
    (mapsTo_empty (ContinuousMap.id W.carrier) _) H hH0 hH1 fun _ _ h => h.elim) a
  rw [← h]
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff]
  convert Submodule.zero_mem _ using 1
  funext σ
  exact mem_relativeCochains_iff_forall.1 φ.2.1 _ fun t => by
    rw [boundary_eq_ends]
    exact Or.inl ⟨_, rfl⟩

/-- A simplex of the boundary of the cylinder lies in one end. -/
theorem mem_range_inEnd_or_outEnd {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of (BordismB.cylinder M).carrier)).obj (Opposite.op ⟨k⟩))
    (hσ : ∀ t, SingularSimplex.toMap σ t ∈ (𝓡∂ 4).boundary (BordismB.cylinder M).carrier) :
    (∀ t, SingularSimplex.toMap σ t ∈ range (BordismB.cylinder M).inEnd) ∨
      ∀ t, SingularSimplex.toMap σ t ∈ range (BordismB.cylinder M).outEnd := by
  have hsub : range (SingularSimplex.toMap σ) ⊆
      range (BordismB.cylinder M).inEnd ∪ range (BordismB.cylinder M).outEnd := by
    rintro _ ⟨t, rfl⟩
    exact boundary_eq_ends M ▸ hσ t
  have hclosed : ∀ e : C(M.carrier, (BordismB.cylinder M).carrier), IsClosed (range e) :=
    fun e => (isCompact_range e.continuous).isClosed
  have hd : range (SingularSimplex.toMap σ) ∩ (range (BordismB.cylinder M).inEnd ∩
      range (BordismB.cylinder M).outEnd) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and, not_exists]
    rintro - ⟨a, rfl⟩ b h
    exact inEnd_ne_outEnd M a b h.symm
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_range (SingularSimplex.toMap σ).continuous) _ _ (hclosed _) (hclosed _) hsub hd
    with h | h
  · exact Or.inl fun t => h (mem_range_self t)
  · exact Or.inr fun t => h (mem_range_self t)

/-- A class of degree one of `M` that is not zero gives a relative class of degree two of the
cylinder that is not zero. -/
theorem exists_ne_zero_of_ne_zero (α : relativeCocycles ℚ M.carrier ℚ (∅ : Set M.carrier) 1)
    (hα : (Submodule.Quotient.mk α : relativeCohomology ℚ M.carrier ℚ (∅ : Set M.carrier) 1) ≠ 0) :
    ∃ a : relativeCohomology ℚ (BordismB.cylinder M).carrier ℚ
      ((𝓡∂ 4).boundary (BordismB.cylinder M).carrier) 2, a ≠ 0 := by
  classical
  let W := BordismB.cylinder M
  let p : C(W.carrier, M.carrier) := BordismB.cylinderSnd M
  obtain ⟨H, hH0, hH1⟩ := exists_homotopy_inEnd M
  have hin : ∀ x, W.inEnd x ∈ (𝓡∂ 4).boundary W.carrier := fun x => by
    rw [boundary_eq_ends]
    exact Or.inl ⟨x, rfl⟩
  let χ : singularCochain W.carrier ℚ 1 := fun σ =>
    if ∀ t, SingularSimplex.toMap σ t ∈ range W.inEnd then singularCochainMap ℚ ℚ 1 p α.1 σ else 0
  have hrel : singularCoboundary ℚ W.carrier ℚ 1 χ ∈
      relativeCocycles ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2 := by
    refine ⟨mem_relativeCochains_iff_forall.2 fun τ hτ => ?_,
      mem_singularCocycles_iff.2 (singularCoboundary_singularCoboundary _ χ)⟩
    rw [singularCoboundary_apply_eq_sum]
    rcases mem_range_inEnd_or_outEnd M τ hτ with h | h
    · have h0 := congrFun (mem_singularCocycles_iff.1 α.2.2) (singularSimplexMap 2 p τ)
      have h1 : singularCoboundary ℚ W.carrier ℚ 1 (singularCochainMap ℚ ℚ 1 p α.1) τ = 0 := by
        rw [← singularCochainMap_singularCoboundary]
        exact h0
      rw [singularCoboundary_apply_eq_sum] at h1
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h1
      rw [show χ _ = _ from if_pos (forall_toMap_δ_mem τ i h)]
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [show χ _ = 0 from if_neg fun h' => ?_, smul_zero]
      obtain ⟨a, ha⟩ := forall_toMap_δ_mem τ i h (stdSimplex.vertex 0)
      obtain ⟨b, hb⟩ := h' (stdSimplex.vertex 0)
      exact inEnd_ne_outEnd M b a (hb.trans ha.symm)
  refine ⟨Submodule.Quotient.mk ⟨_, hrel⟩, fun h => hα ?_⟩
  obtain ⟨η, hη, hηχ⟩ := mem_relativeCoboundaries_succ_iff.1
    ((relativeCohomology.mk_eq_zero_iff _).1 h)
  have hψ : χ - η ∈ relativeCocycles ℚ W.carrier ℚ (∅ : Set W.carrier) 1 :=
    ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim,
      mem_singularCocycles_iff.2 (by rw [map_sub, hηχ, sub_self])⟩
  -- the two ends pull it back to the same class
  have hi : MapsTo W.inEnd (∅ : Set M.carrier) (∅ : Set W.carrier) := mapsTo_empty _ _
  have ho : MapsTo W.outEnd (∅ : Set M.carrier) (∅ : Set W.carrier) := mapsTo_empty _ _
  have he := LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy ℚ ℚ 1 hi ho
    (H.comp ((ContinuousMap.id unitInterval).prodMap W.outEnd))
    (fun x => hH0 (W.outEnd x)) (fun x => hH1 (W.outEnd x))
    fun _ _ h => h.elim) (Submodule.Quotient.mk ⟨χ - η, hψ⟩)
  rw [relativeCohomology.map_mk, relativeCohomology.map_mk] at he
  have hv : ∀ (e : C(M.carrier, W.carrier)) (σ),
      (∀ x, e x ∈ (𝓡∂ 4).boundary W.carrier) →
      singularCochainMap ℚ ℚ 1 e (χ - η) σ = singularCochainMap ℚ ℚ 1 e χ σ := fun e σ h => by
    rw [map_sub, Pi.sub_apply, sub_eq_self]
    exact mem_relativeCochains_iff_forall.1 hη _ fun t => h _
  calc (Submodule.Quotient.mk α :
        relativeCohomology ℚ M.carrier ℚ (∅ : Set M.carrier) 1)
      = _ := congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
    _ = _ := he
    _ = 0 := by
      refine (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))).trans
        (Submodule.Quotient.mk_zero _)
      refine (hv W.outEnd σ fun x => boundary_eq_ends M ▸ Or.inr ⟨x, rfl⟩).trans ?_
      refine if_neg fun h' => ?_
      obtain ⟨b, hb⟩ := h' (stdSimplex.vertex 0)
      exact inEnd_ne_outEnd M b _ hb
  refine ((hv W.inEnd σ hin).trans ((if_pos fun t => ⟨_, rfl⟩).trans ?_)).symm
  rw [singularCochainMap_apply]
  exact congrArg α.1 (SingularSimplex.ext_toMap fun t => rfl)

/-- A class that is not zero has a pull-back that is not zero along a map with a section. -/
theorem map_ne_zero_of_section {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : C(X, Y)) (i : C(Y, X)) (h : ∀ y, f (i y) = y)
    {u : relativeCohomology ℚ Y ℚ (∅ : Set Y) n} (hu : u ≠ 0) :
    relativeCohomology.map ℚ ℚ n f (mapsTo_empty _ (∅ : Set Y)) u ≠ 0 := by
  intro h0
  have hfi : f.comp i = ContinuousMap.id Y := ContinuousMap.ext h
  have hi : MapsTo i (∅ : Set Y) (∅ : Set X) := mapsTo_empty _ _
  have hm : MapsTo (f.comp i) (∅ : Set Y) (∅ : Set Y) := mapsTo_empty _ _
  have h1 := congrArg (relativeCohomology.map ℚ ℚ n i hi) h0
  rw [map_zero, ← LinearMap.comp_apply, ← relativeCohomology.map_comp ℚ ℚ n f i
    (mapsTo_empty _ _) hi hm] at h1
  simp only [hfi, relativeCohomology.map_id, LinearMap.id_apply] at h1
  exact hu h1

/-- The cylinder over `S² × S¹` has a class of degree two relative to its boundary that is not
zero. -/
theorem exists_relative_ne_zero :
    ∃ a : relativeCohomology ℚ (BordismB.cylinder BordismB.SphereCircle.manifold).carrier ℚ
      ((𝓡∂ 4).boundary (BordismB.cylinder BordismB.SphereCircle.manifold).carrier) 2, a ≠ 0 := by
  let e := BordismB.SphereCircle.prod
  let s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨u, hu⟩ := (relativeCohomology.forget_empty_bijective ℚ ℚ
    (rfl : (∅ : Set Circle) = ∅) 1).2 ((singularCohomologyOneCircle ℚ ℚ).symm 1)
  have hu0 : u ≠ 0 := fun h => by
    rw [h, map_zero] at hu
    exact one_ne_zero (α := ℚ) ((singularCohomologyOneCircle ℚ ℚ).symm.map_eq_zero_iff.1 hu.symm)
  obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ (relativeCohomology.map ℚ ℚ 1
    (⟨fun y => (e y).2, e.continuous.snd⟩ : C(BordismB.SphereCircle.manifold.carrier, Circle))
    (mapsTo_empty _ (∅ : Set Circle)) u)
  exact exists_ne_zero_of_ne_zero _ α (hα ▸ map_ne_zero_of_section _
    ⟨fun z => e.symm (s₀, z), e.symm.continuous.comp (Continuous.prodMk_right s₀)⟩
    (fun z => congrArg Prod.snd (e.apply_symm_apply (s₀, z))) hu0)

/-- The cylinder over `S² × S¹` has a class of degree two that is not zero. -/
theorem exists_absolute_ne_zero :
    ∃ c : relativeCohomology ℚ (BordismB.cylinder BordismB.SphereCircle.manifold).carrier ℚ
      (∅ : Set _) 2, c ≠ 0 := by
  let e := BordismB.SphereCircle.prod
  let W := BordismB.cylinder BordismB.SphereCircle.manifold
  obtain ⟨x, y, hx⟩ := exists_isSphereClass_sphere ℚ 2
  have : PathConnectedSpace PUnit.{1} := ⟨⟨PUnit.unit⟩, fun _ _ => Joined.refl _⟩
  obtain ⟨u, rfl⟩ := (relativeCohomology.forget_empty_bijective ℚ ℚ
    (rfl : (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) = ∅) 2).2 x
  have hu : u ≠ 0 := fun h => by
    let β := (singularCohomologyZeroEquivOfPathConnected ℚ PUnit.{1} ℚ).symm 1
    have hβ : β = 0 := hx.unique PUnit.{1} 0 0 β (by simp [h])
    exact one_ne_zero ((LinearEquiv.map_eq_zero_iff _).1 hβ)
  exact ⟨_, map_ne_zero_of_section
    (⟨fun w => (e (BordismB.cylinderSnd BordismB.SphereCircle.manifold w)).1,
      (e.continuous.comp (ContinuousMap.continuous _)).fst⟩ : C(W.carrier, _))
    ⟨fun s => W.inEnd (e.symm (s, 1)), (W.inEnd.continuous.comp
      (e.symm.continuous.comp (Continuous.prodMk_left 1)))⟩
    (fun s => congrArg Prod.fst (e.apply_symm_apply (s, 1))) hu⟩

end FurtherTheory.Cylinder

end
