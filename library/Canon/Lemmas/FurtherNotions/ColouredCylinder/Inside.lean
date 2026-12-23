/-
Manifolds identified with the inside of a filling, and their exteriors in closed manifolds.
-/
import Canon.Bordism.Extended
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Exterior

/-!
# The inside of a 3-manifold with boundary

An open 3-manifold `P` is often the inside of a compact one, `H`.  An embedding of `P` into a
closed 3-manifold then makes `H` a piece of it, after a change off a given compact set.

## Main definitions

* `FurtherNotions.ColouredCylinder.IsInside o H ι`: the map `ι` identifies the manifold `P` with the
  inside of `H`.

## Main results

* `FurtherNotions.ColouredCylinder.IsInside.exists_exterior`: the closed manifold is glued from `H` and
  another manifold.
-/

open scoped Manifold ContDiff
open BordismB Function Set

noncomputable section

namespace FurtherNotions.ColouredCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Type*} [TopologicalSpace K]
  {I : ModelWithCorners ℝ E K} {P : Type*} [TopologicalSpace P] [ChartedSpace K P]
  [IsManifold I ∞ P] {o : Manifold.Orientation I P}

/-- The map `ι` identifies the oriented manifold `P` with the inside of the bordism `H`. -/
structure IsInside {M N : ClosedOrientedManifold 2} (o : Manifold.Orientation I P)
    (H : BordismB M N) (ι : P → H.carrier) : Prop where
  /-- The map is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph I (𝓡∂ (2 + 1)) ∞ ι
  /-- The map is injective. -/
  injective : Injective ι
  /-- The map preserves the orientation. -/
  preserves : o.Preserves H.orientation ι
  /-- The image of the map consists of the interior points. -/
  range_eq : range ι = {w | (𝓡∂ (2 + 1)).IsInteriorPoint w}

namespace IsInside

section Inverse

variable {M N : ClosedOrientedManifold 2} {H : BordismB M N} {ι : P → H.carrier}
  (h : IsInside o H ι)
include h

/-- The points of the inside are interior points. -/
theorem isInteriorPoint (y : P) : (𝓡∂ (2 + 1)).IsInteriorPoint (ι y) :=
  h.range_eq.le (mem_range_self y)

/-- In a gluing the points of the inside of the first piece are not points of the second. -/
theorem apply_ne {L : ClosedOrientedManifold 2} [IsEmpty M.carrier] {W : BordismB N L}
    {X : BordismB M L} {i : H.carrier → X.carrier} {j : W.carrier → X.carrier}
    (hij : BordismB.IsGluing H W X i j) (y : P) (w : W.carrier) : i (ι y) ≠ j w := fun hw => by
  obtain ⟨t, ht, -⟩ := (hij.eq_iff (ι y) w).1 hw
  exact (isInteriorPoint_iff_notMem_outCollar H _).1 (h.isInteriorPoint y)
    ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, ht.symm⟩

variable [Nonempty P] {w : H.carrier} (hw : (𝓡∂ (2 + 1)).IsInteriorPoint w)
include hw

/-- The inverse of the identification is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_invFun : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) I ∞ (invFun ι) w := by
  obtain ⟨y, rfl⟩ := h.range_eq.ge hw
  exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (h.isLocalDiffeomorph y)
    ((Diffeomorph.refl I P ∞).isLocalDiffeomorph y)
    (Filter.Eventually.of_forall fun u => leftInverse_invFun h.injective u)

/-- The inverse of the identification preserves the orientation. -/
theorem preservesAt_invFun : H.orientation.PreservesAt o (invFun ι) w := by
  have hd := (h.isLocalDiffeomorphAt_invFun hw).mdifferentiableAt (by simp)
  obtain ⟨y, rfl⟩ := h.range_eq.ge hw
  refine (h.preserves y).of_comp_right ?_ hd ((h.isLocalDiffeomorph y).mdifferentiableAt (by simp))
  rw [(leftInverse_invFun h.injective).comp_eq_id]
  exact Manifold.Orientation.Preserves.id o y

end Inverse

/-- **The exterior of a filling.**  Let the inside of the 3-manifold `H` be embedded in the closed
3-manifold `X`, and let `C` be a compact subset of it.  Then `X` is glued from `H` and another
3-manifold, where the inside of `H` enters by the embedding after a change off `C`. -/
theorem exists_exterior [FiniteDimensional ℝ E] [Nonempty P] {E₀ T E' : ExtendedSurface}
    [IsEmpty E₀.surface.carrier] [IsEmpty E'.surface.carrier] {H : ExtendedBordismB E₀ T}
    {ι : P → H.toBordismB.carrier} (h : IsInside o H.toBordismB ι) (X : ExtendedBordismB E₀ E')
    {c : P → X.toBordismB.carrier} (hc : ContMDiff I (𝓡∂ (2 + 1)) ∞ c) (hci : Injective c)
    (hco : o.Preserves X.toBordismB.orientation c) {C : Set P} (hC : IsCompact C) :
    ∃ (N : ExtendedBordismB T E') (i : H.toBordismB.carrier → X.toBordismB.carrier)
      (j : N.toBordismB.carrier → X.toBordismB.carrier) (κ : P → P),
      H.IsGluing N X i j ∧ (∀ y, i (ι y) = c (κ y)) ∧ range i ⊆ range c ∧ (∀ y ∈ C, κ y = y) ∧
      ContMDiff I I ∞ κ ∧ Injective κ ∧ o.Preserves o κ := by
  have hcl : IsLocalDiffeomorph I (𝓡∂ (2 + 1)) ∞ c := fun y =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (((h.isLocalDiffeomorph y).isInteriorPoint_iff (by simp)).2 (h.isInteriorPoint y))
      (Filter.Eventually.of_forall hc) (hco y).bijective_mfderiv
  have hr : ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w → ι (invFun ι w) = w := fun w hw =>
    invFun_eq (h.range_eq.ge hw)
  obtain ⟨π, N, j, hg, hπC, hπ, hπi, hπint, hπl⟩ := exists_isGluing_exterior H.toBordismB
    X.toBordismB (J := c ∘ invFun ι)
    (fun w hw => ⟨(h.isLocalDiffeomorphAt_invFun hw).comp _ _ (hcl _),
      (hco _).comp (h.preservesAt_invFun hw) (hc.mdifferentiable (by simp) _)
        ((h.isLocalDiffeomorphAt_invFun hw).mdifferentiableAt (by simp))⟩)
    (fun w hw w' hw' e => by rw [← hr w hw, ← hr w' hw', hci e])
    (hC.image h.isLocalDiffeomorph.contMDiff.continuous).isClosed
    (by rintro _ ⟨y, -, rfl⟩; exact h.isInteriorPoint y)
  obtain ⟨β, hβ, -⟩ := T.isLagrangian
  have hπι : ∀ y, ι (invFun ι (π (ι y))) = π (ι y) := fun y => hr _ (hπint _)
  refine ⟨⟨N, X.weight - H.weight + β.maslovIndexB (H.toBordismB.pushLagrangian E₀.lagrangian)
      T.lagrangian (N.pullLagrangian E'.lagrangian)⟩, _, j, fun y => invFun ι (π (ι y)),
    ⟨hg, β, hβ, by ring⟩, fun y => rfl, ?_, fun y hy => ?_, fun y => ?_, fun y y' e => ?_,
    fun y => ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact mem_range_self _
  · exact (congrArg _ (hπC _ (mem_image_of_mem _ hy))).trans (leftInverse_invFun h.injective y)
  · exact (h.isLocalDiffeomorphAt_invFun (hπint (ι y))).contMDiffAt.comp y
      ((hπ _).comp y (h.isLocalDiffeomorph y).contMDiffAt)
  · exact h.injective (hπi ((hπι y).symm.trans ((congrArg ι e).trans (hπι y'))))
  · obtain ⟨h1, h2⟩ := hπl _ (h.isInteriorPoint y)
    have hιd := (h.isLocalDiffeomorph y).mdifferentiableAt (by simp)
    have hπd := h1.mdifferentiableAt (by simp)
    exact Manifold.Orientation.PreservesAt.comp (f := fun y => π (ι y))
      (h.preservesAt_invFun (hπint (ι y))) (h2.comp (h.preserves y) hπd hιd)
      ((h.isLocalDiffeomorphAt_invFun (hπint (ι y))).mdifferentiableAt (by simp))
      (hπd.comp y hιd)

end IsInside

end FurtherNotions.ColouredCylinder
