/-
Isomorphisms over the standard cobordism which are twisted by the duals of the hypersurfaces.
-/
import Canon.Lemmas.FurtherProofs.Excision.CobordismLifts
import Canon.Lemmas.FurtherProofs.Excision.EndLifts

/-!
# Twisted isomorphisms over the standard cobordism and its ends

An isomorphism of marked connections over the standard cobordism of an excision is twisted by the
duals of the hypersurfaces if one of its slices far out on one end lifts to determinant one off the
tori there.

## Main results

* `FarTopology.Excision.isTwistedIso_slices_iff_left`
* `FarTopology.Excision.isTwistedIso_slices_iff_right`
-/

open scoped Manifold
open Set InstantonWeb FurtherProofs.Orbifold.Official

namespace FarTopology.Excision

variable {X X' : TwistedLink} {D : TorusExcision X X'}

/-- The complements of tori, link and curve are identified. -/
theorem TorusExcision.image_uncut (D : TorusExcision X X') :
    D.uncut '' ((univ \ (X'.link ∪ X'.curve)) \ D.symm.tori) =
      (univ \ (X.link ∪ X.curve)) \ D.tori := by
  have key {Z Z' : TwistedLink} (D : TorusExcision Z Z') {y : Z.Y} (hy : y ∉ D.tori) :
      D.cut y ∈ Z'.link ∪ Z'.curve ↔ y ∈ Z.link ∪ Z.curve := by
    refine or_congr ?_ (D.cut_mem_curve_iff y hy)
    rw [← D.image_link]
    refine ⟨?_, mem_image_of_mem _⟩
    rintro ⟨x, hx, h⟩
    rwa [← D.uncut_cut y hy, ← h, D.uncut_cut x (D.isCollarPair.notMem_coreTori_of_mem_link hx)]
  refine Subset.antisymm ?_ fun y hy => ⟨D.cut y, ⟨⟨trivial, fun h => hy.1.2 ((key D hy.2).1 h)⟩,
    D.mapsTo_cut hy.2⟩, D.uncut_cut y hy.2⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨⟨trivial, fun h => hy.1.2 ((key D.symm hy.2).1 h)⟩, D.mapsTo_uncut hy.2⟩

variable (S : D.StandardCobordism) {A : BifoldAtlas 4 (𝓡 4) S.W S.surface} {g : BifoldMetric A}
  {c c' : MarkedConnection A univ S.curve} {τ : FrameZeroForm A} {T₁ T₂ : Set ℝ} {t : ℝ}

/-- **Isomorphisms twisted by the duals of the hypersurfaces** are those for which one slice far out
on the left lifts off the tori. -/
theorem isTwistedIso_slices_iff_left {A₃ : BifoldAtlas 3 (𝓡 3) X.Y X.link} {g₃ : BifoldMetric A₃}
    (e : CylindricalEnd g g₃ S.left (Iio (-1))) {α α' : MarkedConnection A₃ univ X.curve}
    (hc : e.IsAsymptotic c α T₁) (hc' : e.IsAsymptotic c' α' T₂) (ht : t < -1) :
    IsTwistedIso (dualClasses S.slices) c c' τ ↔
      c.bundle.IsBundleIso c'.bundle τ ∧ Carries τ c.form c'.form ∧
        α.spin.IsCompatible α'.spin ((univ \ (X.link ∪ X.curve)) \ D.tori) (e.zeroSlice τ t) := by
  refine (isTwistedIso_slices_iff S).trans (and_congr_right fun hτ => and_congr_right fun _ => ?_)
  rw [isCompatible_slices_iff S c.spin c'.spin hτ (r := t - 1) (r' := -1) (by linarith),
    e.isCompatible_zeroSlice_iff hc hc' hτ (r := t - 1) (r' := -1) (fun _ h => h.2)
      ⟨by linarith, ht⟩
      ((isOpen_of_spinLift α.spin).sdiff (isClosed_tori D)) sdiff_subset,
    image_congr (f := S.left) fun p hp => left_of_off S p.1 hp.2.2]

/-- **Isomorphisms twisted by the duals of the hypersurfaces** are those for which one slice far out
on the right lifts off the new tori. -/
theorem isTwistedIso_slices_iff_right {A₃ : BifoldAtlas 3 (𝓡 3) X'.Y X'.link}
    {g₃ : BifoldMetric A₃} (e : CylindricalEnd g g₃ S.right (Ioi 1))
    {α α' : MarkedConnection A₃ univ X'.curve} (hc : e.IsAsymptotic c α T₁)
    (hc' : e.IsAsymptotic c' α' T₂) (ht : 1 < t) :
    IsTwistedIso (dualClasses S.slices) c c' τ ↔
      c.bundle.IsBundleIso c'.bundle τ ∧ Carries τ c.form c'.form ∧
        α.spin.IsCompatible α'.spin ((univ \ (X'.link ∪ X'.curve)) \ D.symm.tori)
          (e.zeroSlice τ t) := by
  have h : S.right '' (Ioo 1 (t + 1) ×ˢ ((univ \ (X'.link ∪ X'.curve)) \ D.symm.tori)) =
      S.body '' (Ioo 1 (t + 1) ×ˢ ((univ \ (X.link ∪ X.curve)) \ D.tori)) := by
    rw [← D.image_uncut, ← image_id (Ioo 1 (t + 1)), prod_image_image_eq, image_image, image_id]
    exact image_congr fun p hp => right_of_off S p.1 hp.2.2
  refine (isTwistedIso_slices_iff S).trans (and_congr_right fun hτ => and_congr_right fun _ => ?_)
  rw [isCompatible_slices_iff S c.spin c'.spin hτ (r := 1) (r' := t + 1) (by linarith), ← h,
    e.isCompatible_zeroSlice_iff hc hc' hτ (r := 1) (r' := t + 1) (fun _ h => h.1) ⟨ht, by linarith⟩
      ((isOpen_of_spinLift α.spin).sdiff (isClosed_tori D.symm)) sdiff_subset]

end FarTopology.Excision
