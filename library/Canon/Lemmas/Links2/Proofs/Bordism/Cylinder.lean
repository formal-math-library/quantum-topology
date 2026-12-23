/-
Mapping cylinders: those of the proofs and the official ones.
-/
import Canon.Bordism.Cylinder
import Canon.Bridge.Proofs.BHMV.IntervalReparam
import Canon.Lemmas.Links2.Proofs.Bordism.Structure

/-!
# Mapping cylinders

An orientation-preserving diffeomorphism `f : X ≃ Y` of closed oriented manifolds gives a bordism
from `X` to `Y`: in the proofs `X × [0, 1]`, officially `[0, 1] × X`, both left through `f⁻¹`.  The
two bordisms are equivalent.  The collars have different profiles, so the exchange of the factors is
followed by a diffeomorphism of the segment that makes them agree near the ends.

## Main results

* `Published2.Links.Bordism.ofDiffeo_equiv_official_cylinder`: the two mapping cylinders are
  equivalent, in every dimension.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Published2.Links.Bordism

open BordismB.ClosedOrientedManifold (ofOther)

variable {m : ℕ} {X Y : Canon.ClosedOrientedManifold m}

/-- Moving the segment of a cylinder from the first to the second place changes the product
orientation by the sign `(-1) ^ m`. -/
theorem preserves_swap_icc (M : BordismB.ClosedOrientedManifold m) :
    ((Manifold.Orientation.icc 0 1).prod M.orientation).Preserves
      (signed m (M.orientation.prod (Manifold.Orientation.icc 0 1))) Prod.swap := by
  rcases Nat.even_or_odd m with h | h
  · rw [signed_of_even h]
    exact Manifold.Orientation.preserves_prod_swap_of_even _ _ (by simpa using h)
  · rw [signed_of_odd h]
    exact Manifold.Orientation.reverses_prod_swap_of_odd _ _ (by simpa using h)

/-- The cylinder orientation of the proofs is the product with the segment second. -/
theorem ofOther_cylinderOrientation (X : Canon.ClosedOrientedManifold m) :
    Manifold.Orientation.ofOther X.cylinderOrientation =
      (ofOther X).orientation.prod (Manifold.Orientation.icc 0 1) := by
  refine Manifold.Orientation.otherEquiv.injective ?_
  simp only [Manifold.Orientation.otherEquiv_apply, Manifold.Orientation.toOther_ofOther,
    Manifold.Orientation.toOther_prod, Manifold.Orientation.toOther_icc]
  rfl

/-- The change of time keeps the orientation of the segment. -/
theorem preserves_intervalReparam :
    (Manifold.Orientation.icc 0 1).Preserves (Manifold.Orientation.icc 0 1)
      BordismB.intervalReparam := by
  refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_
  rw [Manifold.Orientation.toOther_icc]
  exact BordismB.isOrientationPreserving_intervalReparam

variable (f : X.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ Y.carrier)
  (hf : Canon.IsOrientationPreserving X.orientation Y.orientation f)

/-- The exchange of the factors `[0, 1] × X → X × [0, 1]`, followed by the change of time. -/
def cylinderSwap (X : Canon.ClosedOrientedManifold m) :
    (Icc (0 : ℝ) 1 × X.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), Canon.collarModel m⟯
      (X.carrier × Icc (0 : ℝ) 1) :=
  (Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (Icc (0 : ℝ) 1) X.carrier ∞).trans
    ((Diffeomorph.refl (𝓡 m) X.carrier ∞).prodCongr BordismB.intervalReparam)

/-- The exchange of the factors of a cylinder changes the orientation by the sign `(-1) ^ m`. -/
theorem preserves_cylinderSwap (X : Canon.ClosedOrientedManifold m) :
    ((Manifold.Orientation.icc 0 1).prod (ofOther X).orientation).Preserves
      (signed m (Manifold.Orientation.ofOther X.cylinderOrientation)) (cylinderSwap X) := by
  intro p
  rw [ofOther_cylinderOrientation]
  refine ((preserves_signed_iff m).2 (Manifold.Orientation.Preserves.prodMap
    (ofOther X).orientation.preserves_diffeomorph_refl preserves_intervalReparam
    ((Diffeomorph.refl (𝓡 m) X.carrier ∞).mdifferentiable (by simp))
    (BordismB.intervalReparam.mdifferentiable (by simp))) _).comp
    (preserves_swap_icc (ofOther X) p) ?_ ?_
  · exact ((Diffeomorph.refl (𝓡 m) X.carrier ∞).prodCongr
      BordismB.intervalReparam).mdifferentiable (by simp) _
  · exact (Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (Icc (0 : ℝ) 1) X.carrier ∞).mdifferentiable
      (by simp) _

/-- The official cylinder over `X` onto the manifold of the mapping cylinder of the proofs. -/
def cylinderDiffeomorph :
    (BordismB.cylinder (ofOther X)).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯
      (official (Canon.Bordism.cylinder f hf)).carrier :=
  ((BordismB.cylinderDiffeomorph (ofOther X)).trans (cylinderSwap X)).trans
    (officialDiffeomorph (Canon.Bordism.cylinder f hf))

/-- The identity of the official cylinder onto `[0, 1] × X` preserves the orientations. -/
theorem preserves_cylinderDiffeomorph_official (M : BordismB.ClosedOrientedManifold m) :
    (BordismB.cylinder M).orientation.Preserves
      ((Manifold.Orientation.icc 0 1).prod M.orientation) (BordismB.cylinderDiffeomorph M) :=
  Manifold.ModelChange.preserves_equiv_symm
    (ψ := (Manifold.halfSpaceProdHomeomorph m).toOpenPartialHomeomorph)
    (h := Manifold.chartAt_mem_source_halfSpaceProdHomeomorph m _)
    (Manifold.contMDiffOn_halfSpaceProdHomeomorph m 1 _)
    (Manifold.contMDiffOn_halfSpaceProdHomeomorph_symm m 1 _)
    ((Manifold.Orientation.icc 0 1).prod M.orientation)

/-- The identity from a bordism of the proofs to the official one multiplies the orientation by the
sign `(-1) ^ m`. -/
theorem preserves_officialDiffeomorph (W : Canon.Bordism X Y) :
    (signed m (Manifold.Orientation.ofOther W.orientation)).Preserves (official W).orientation
      (officialDiffeomorph W) :=
  Manifold.ModelChange.preserves_equiv
    (h := Manifold.chartAt_mem_source_euclideanProdHalfSpace (Unoriented.BordismB.collarCoords m)
      (Unoriented.BordismB.collarCoords_inr_zero m) _)
    (Manifold.contMDiffOn_euclideanProdHalfSpace (Unoriented.BordismB.collarCoords m)
      (Unoriented.BordismB.collarCoords_inr_zero m) 1 _)
    (Manifold.contMDiffOn_euclideanProdHalfSpace_symm (Unoriented.BordismB.collarCoords m)
      (Unoriented.BordismB.collarCoords_inr_zero m) 1 _)
    (signed m (Manifold.Orientation.ofOther W.orientation))

/-- The identity from an official bordism back to the bordism of the proofs multiplies the
orientation by the sign `(-1) ^ m`. -/
theorem preserves_officialDiffeomorph_symm (W : Canon.Bordism X Y) :
    (official W).orientation.Preserves (signed m (Manifold.Orientation.ofOther W.orientation))
      (officialDiffeomorph W).symm :=
  Manifold.ModelChange.preserves_equiv_symm
    (h := Manifold.chartAt_mem_source_euclideanProdHalfSpace (Unoriented.BordismB.collarCoords m)
      (Unoriented.BordismB.collarCoords_inr_zero m) _)
    (Manifold.contMDiffOn_euclideanProdHalfSpace (Unoriented.BordismB.collarCoords m)
      (Unoriented.BordismB.collarCoords_inr_zero m) 1 _)
    (Manifold.contMDiffOn_euclideanProdHalfSpace_symm (Unoriented.BordismB.collarCoords m)
      (Unoriented.BordismB.collarCoords_inr_zero m) 1 _)
    (signed m (Manifold.Orientation.ofOther W.orientation))

/-- The map from the official cylinder preserves the orientations. -/
theorem preserves_cylinderDiffeomorph :
    (BordismB.cylinder (ofOther X)).orientation.Preserves
      (official (Canon.Bordism.cylinder f hf)).orientation (cylinderDiffeomorph f hf) := fun p =>
  (preserves_officialDiffeomorph (Canon.Bordism.cylinder f hf) _).comp
    ((preserves_cylinderSwap X _).comp (preserves_cylinderDiffeomorph_official (ofOther X) p)
      ((cylinderSwap X).mdifferentiable (by simp) _)
      ((BordismB.cylinderDiffeomorph (ofOther X)).mdifferentiable (by simp) _))
    ((officialDiffeomorph (Canon.Bordism.cylinder f hf)).mdifferentiable (by simp) _)
    (((BordismB.cylinderDiffeomorph (ofOther X)).trans (cylinderSwap X)).mdifferentiable
      (by simp) _)

/-- **Mapping cylinders.**  The official mapping cylinder of an orientation-preserving
diffeomorphism `f` is equivalent to the mapping cylinder of the proofs, in every dimension. -/
theorem ofDiffeo_equiv_official_cylinder :
    (BordismB.ofDiffeo (M := ofOther X) (N := ofOther Y) f
        ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2 hf)).Equiv
      (official (Canon.Bordism.cylinder f hf)) :=
  ⟨cylinderDiffeomorph f hf, preserves_cylinderDiffeomorph f hf,
    ⟨1 / 16, by norm_num, fun p hp => congrArg (officialPoint (Canon.Bordism.cylinder f hf))
      (Prod.ext rfl (BordismB.exists_intervalReparam.choose_spec.2.1 p.1 hp.le))⟩,
    ⟨1 / 16, by norm_num, fun p hp => congrArg (officialPoint (Canon.Bordism.cylinder f hf))
      (Prod.ext rfl (BordismB.exists_intervalReparam.choose_spec.2.2 p.1 hp.le))⟩⟩

end Published2.Links.Bordism

end
