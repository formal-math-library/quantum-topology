/-
A region of a stabilised triple that reaches over the neck.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.ThinCircle

/-!
# Regions over the neck

The torus is connected without a circle that is a graph over the lower circle and the upper circle.
So on the model of a stabilised diagram every point of the torus off these two circles is in the
region of the old points about the neck.

## Main results

* `FurtherProofs.NeckTriangles.isPreconnected_compl_thinTriple`: two circles of the torus.
* `FurtherProofs.NeckTriangles.oldMap_mem_connectedComponentIn`: the region of the model.
-/

open Set Metric HeegaardFloer

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.OneHandle

/-- The torus without a thin circle and the upper circle is connected. -/
theorem isPreconnected_compl_thinLower_union (h : ℝ) :
    IsPreconnected (range (thinLower h) ∪ range torusUpper)ᶜ := by
  let F : Circle × Circle → AngleTorus := fun q =>
    AngleTorus.mk q.1 (q.2 * Circle.exp (h * profile (q.1 : ℂ).re))
  have hc : Continuous F :=
    AngleTorus.continuous_mk continuous_fst (continuous_snd.mul
      (Circle.exp.continuous.comp (continuous_const.mul (contDiff_profile.continuous.comp
        (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst))))))
  have e : (range (thinLower h) ∪ range torusUpper)ᶜ = F '' ({1}ᶜ ×ˢ {1}ᶜ) := by
    ext q
    constructor
    · intro hq
      refine ⟨(q.1, q.2 / Circle.exp (h * profile (q.1 : ℂ).re)),
        ⟨fun h1 => hq (Or.inr ⟨q.2, ?_⟩), fun h1 => hq (Or.inl ⟨q.1, ?_⟩)⟩, ?_⟩
      · exact Prod.ext (mem_singleton_iff.1 h1).symm rfl
      · exact Prod.ext rfl (div_eq_one.1 (mem_singleton_iff.1 h1)).symm
      · exact Prod.ext rfl (div_mul_cancel _ _)
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ (⟨t, ht⟩ | ⟨t, ht⟩)
      · obtain rfl : t = a := congrArg Prod.fst ht
        exact hb (mul_eq_right.1 (congrArg Prod.snd ht).symm)
      · exact ha (congrArg Prod.fst ht).symm
  rw [e]
  exact (isPreconnected_compl_one.prod isPreconnected_compl_one).image _ hc.continuousOn

/-- **The torus without the upper circle of a thin triple and one of the other two** is
connected. -/
theorem isPreconnected_compl_thinTriple (h : ℝ) {i : Fin 3} (hi : i ≠ 2) :
    IsPreconnected (range (thinTriple h i) ∪ range (thinTriple h 2))ᶜ := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have e : thinLower 0 = torusLower := funext fun t => by
      rw [thinLower, zero_mul, Circle.exp_zero]
      rfl
    have h0 := isPreconnected_compl_thinLower_union 0
    rwa [e] at h0
  · exact isPreconnected_compl_thinLower_union h

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {c : BoundaryCoordinates X 1}

/-- **The region over the neck.**  Let closed sets `A` of `X` and `T` of the torus avoid the
coordinate discs, with the torus connected without `T`.  Then the old points of the region of the
centre of the disc are in one region of the model with all points of the torus off `T`. -/
theorem oldMap_mem_connectedComponentIn (hc : (c.coord 0).target = ball 0 4) {A : Set X}
    {T : Set AngleTorus} (hA : IsClosed A) (hAs : Disjoint (c.coord 0).source A) (hT : IsClosed T)
    (hTs : Disjoint (torusCoordinates.coord 0).source T) (hTc : IsPreconnected Tᶜ) {w : X}
    (hw : w ∈ connectedComponentIn Aᶜ (c.point 0)) (hws : w ∉ (c.coord 0).source) {e : AngleTorus}
    (he : e ∈ (newMap c).source) (heT : e ∉ T) :
    oldMap c w ∈ connectedComponentIn (oldMap c '' A ∪ newMap c '' T)ᶜ (newMap c e) := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  set R := connectedComponentIn Aᶜ (c.point 0)
  have hsA : c.point 0 ∈ Aᶜ := fun h => disjoint_left.1 hAs (c.point_mem 0) h
  have hcR : (c.coord 0).source ⊆ R := by
    refine IsPreconnected.subset_connectedComponentIn ?_ (c.point_mem 0)
      fun x hx h => disjoint_left.1 hAs hx h
    rw [← (c.coord 0).symm_image_target_eq_source, hc]
    exact (convex_ball _ _).isPreconnected.image _ (hc ▸ (c.coord 0).continuousOn_symm)
  have hR : ∀ p ∈ R, connectedComponentIn Rᶜᶜ p = R := fun p hp => by
    rw [compl_compl]
    exact isPreconnected_connectedComponentIn.connectedComponentIn hp
  have hp : newMap c e ∉ oldMap c '' Rᶜ ∪ newMap c '' T := by
    rintro (⟨x, hx, hxe⟩ | ⟨y, hy, hye⟩)
    · have hxs : x ∉ (c.coord 0).source := fun h => hx (hcR h)
      exact hxs (coord_of_oldMap_eq_newMap c (by
        rw [oldMap_source]
        exact notMem_small_disc c hxs) he hxe).1
    · refine heT ((newMap c).injOn ?_ he hye ▸ hy)
      rw [newMap_source c hc]
      exact notMem_small_disc torusCoordinates fun h => disjoint_left.1 hTs h hy
  obtain ⟨-, h, -⟩ := existsUnique_mem_component c (w := fun _ : Unit => w) hc
    (hA.isOpen_compl.connectedComponentIn.isClosed_compl)
    (disjoint_compl_right_iff_subset.2 hcR) (fun _ => hws) hT hTs hTc
    (fun p hp => ⟨(), by rw [hR p (not_not.1 hp)]; exact hw, fun _ _ => rfl⟩) hp
  refine connectedComponentIn_mono _ (compl_subset_compl.2 (union_subset_union_left _
    (image_mono ?_))) h
  exact subset_compl_comm.1 (connectedComponentIn_subset _ _)

end FurtherProofs.NeckTriangles

end
