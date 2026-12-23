/-
Products with the circle: the versions of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Circles
import Canon.Other.Proofs.TQFT.TimesCircle
import Canon.Published2.CircleProduct.ClosedManifold
import Canon.Published3.Bordism.CircleProduct

/-!
# Products with the circle

The closed oriented manifold `S¹ × X` of the proofs is the official one, in every dimension.  The
bordism `S¹ × W` of the proofs is officially the product `W × S¹` of the bordism `W` with the
circle, by the exchange of the factors.

## Main results

* `Published2.Links.Bordism.preserves_timesCircleDiffeo`: the closed manifolds.
* `Published2.Links.Bordism.isCircleProduct_timesCircle`: the bordisms.
-/

open BordismB.ClosedOrientedManifold (ofOther)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Bordism

open CircleProduct (toProd closedManifold)

variable {m : ℕ} {X Y : Canon.ClosedOrientedManifold m}

section Orientation

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The product orientation with the circle first is the same in the proofs and officially. -/
theorem ofOther_circleOrientation_prod (o : Canon.ManifoldOrientation I M) :
    Manifold.Orientation.ofOther (Canon.TQFT.circleOrientation.prod o) =
      Surface.circleOrientation.prod (Manifold.Orientation.ofOther o) := by
  rw [← ofOther_circleOrientation, ← Manifold.Orientation.ofOther_toOther
    ((Manifold.Orientation.ofOther Canon.TQFT.circleOrientation).prod _),
    Manifold.Orientation.toOther_prod]
  rfl

/-- A sign of the second factor is a sign of the product orientation. -/
theorem circleOrientation_prod_signed (k : ℕ) (o : Manifold.Orientation I M) :
    Surface.circleOrientation.prod (signed k o) = signed k (Surface.circleOrientation.prod o) := by
  unfold signed
  split_ifs
  exacts [rfl, Manifold.Orientation.prod_neg _ _]

/-- The identity of the circle for even `k`, and the reflection for odd `k`. -/
def turn (k : ℕ) : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
  if Even k then Diffeomorph.refl (𝓡 1) Circle ∞
  else ⟨Equiv.inv Circle, contMDiff_inv (𝓡 1) ∞, contMDiff_inv (𝓡 1) ∞⟩

/-- The map `(z, x) ↦ (x, z)` from `S¹ × M` to `M × S¹` for even `k`, and `(z, x) ↦ (x, z⁻¹)` for
odd `k`. -/
def exchange (k : ℕ) (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] : (Circle × M) ≃ₘ^∞⟮(𝓡 1).prod I, I.prod (𝓡 1)⟯ M × Circle :=
  (Diffeomorph.prodComm (𝓡 1) I Circle M ∞).trans
    (Manifold.prodCongrDiffeomorph (Diffeomorph.refl I M ∞) (turn k))

/-- The map `exchange k` changes the product orientation by the sign `(-1) ^ (dim M + k)`. -/
theorem preserves_exchange (k : ℕ) (o : Manifold.Orientation I M) :
    (signed k (signed (Module.finrank ℝ E) (Surface.circleOrientation.prod o))).Preserves
      (o.prod Surface.circleOrientation) (exchange k I M) := by
  have h1 : (signed (Module.finrank ℝ E) (Surface.circleOrientation.prod o)).Preserves
      (o.prod Surface.circleOrientation) (Diffeomorph.prodComm (𝓡 1) I Circle M ∞) := by
    rcases Nat.even_or_odd (Module.finrank ℝ E) with h | h
    · rw [signed_of_even h]
      exact Manifold.Orientation.preserves_prod_swap_of_even _ _ (by simpa using h)
    · rw [signed_of_odd h]
      exact fun q => (Manifold.Orientation.reverses_prod_swap_of_odd _ _ (by simpa using h)
        q).of_neg_right
  have h2 : (signed k Surface.circleOrientation).Preserves Surface.circleOrientation (turn k) := by
    unfold signed turn
    split_ifs
    exacts [Surface.circleOrientation.preservesAt_id,
      fun z => (Surface.reverses_circleOrientation_inv z).of_neg_right]
  have h3 : signed k (o.prod Surface.circleOrientation) =
      o.prod (signed k Surface.circleOrientation) := by
    unfold signed
    split_ifs
    exacts [rfl, (Manifold.Orientation.prod_neg _ _).symm]
  refine ((preserves_signed_iff k).2 h1).diffeomorph_trans ?_
  rw [h3]
  exact Manifold.Orientation.Preserves.prodMap o.preservesAt_id h2 mdifferentiable_id
    ((turn k).mdifferentiable (by simp))

end Orientation

/-! ### Closed manifolds -/

/-- The identity from the official manifold `S¹ × M` to the product preserves orientation. -/
theorem preserves_toProd (M : BordismB.ClosedOrientedManifold m) :
    (closedManifold M).orientation.Preserves (Surface.circleOrientation.prod M.orientation)
      (toProd M) :=
  Manifold.ModelChange.preserves_equiv_symm (M := Circle × M.carrier) _ _ _

/-- The identity map of `S¹ × X`, from the official manifold to that of the proofs. -/
def timesCircleDiffeo (X : Canon.ClosedOrientedManifold m) :
    (closedManifold (ofOther X)).carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡 (m + 1)⟯
      (ofOther X.timesCircle).carrier :=
  (toProd (ofOther X)).trans X.timesCircleDiffeomorph

/-- The identity from the product to the manifold `S¹ × X` of the proofs preserves orientation. -/
theorem preserves_timesCircleDiffeomorph (X : Canon.ClosedOrientedManifold m) :
    (Surface.circleOrientation.prod (ofOther X).orientation).Preserves
      (ofOther X.timesCircle).orientation X.timesCircleDiffeomorph := by
  rw [← ofOther_circleOrientation_prod]
  exact (Manifold.Orientation.preserves_toOther_iff _ _ _).1
    X.isOrientationPreserving_timesCircleDiffeomorph

/-- **The closed oriented manifolds `S¹ × X` agree**, in every dimension: the identity map is a
diffeomorphism that preserves orientation. -/
theorem preserves_timesCircleDiffeo (X : Canon.ClosedOrientedManifold m) :
    (closedManifold (ofOther X)).orientation.Preserves (ofOther X.timesCircle).orientation
      (timesCircleDiffeo X) :=
  (preserves_toProd (ofOther X)).diffeomorph_trans (preserves_timesCircleDiffeomorph X)

/-! ### Bordisms -/

/-- The circle times the identity from the official bordism of `W` to `W`. -/
def prodOfficialDiffeo (W : Canon.Bordism X Y) : (Circle × (official W).carrier)
    ≃ₘ^∞⟮(𝓡 1).prod (𝓡∂ (m + 1)), (𝓡 1).prod (Canon.collarModel m)⟯ (Circle × W.carrier) where
  toEquiv := (Equiv.refl Circle).prodCongr (officialPoint W).symm
  contMDiff_toFun :=
    contMDiff_fst.prodMk ((officialDiffeomorph W).symm.contMDiff.comp contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk ((officialDiffeomorph W).contMDiff.comp contMDiff_snd)

/-- The identity map of `S¹ × W`, from the product to the bordism of the proofs. -/
def timesCircleBordismDiffeo (W : Canon.Bordism X Y) : (Circle × (official W).carrier)
    ≃ₘ^∞⟮(𝓡 1).prod (𝓡∂ (m + 1)), 𝓡∂ (m + 1 + 1)⟯ (official W.timesCircle).carrier :=
  (prodOfficialDiffeo W).trans
    (W.timesCircleDiffeomorph.trans (officialDiffeomorph W.timesCircle))

/-- The bordism of the proofs has the opposite of the product orientation. -/
theorem preserves_timesCircleBordismDiffeo (W : Canon.Bordism X Y) :
    (-(Surface.circleOrientation.prod (official W).orientation)).Preserves
      (official W.timesCircle).orientation (timesCircleBordismDiffeo W) := by
  have h₁ : (-(Surface.circleOrientation.prod (official W).orientation)).Preserves
      (-(Surface.circleOrientation.prod (signed m (Manifold.Orientation.ofOther W.orientation))))
      (prodOfficialDiffeo W) :=
    Manifold.Orientation.preserves_neg_neg_iff.2 (Manifold.Orientation.Preserves.prodMap
      Surface.circleOrientation.preservesAt_id (preserves_officialDiffeomorph W).diffeomorph_symm
      mdifferentiable_id ((officialDiffeomorph W).symm.mdifferentiable (by simp)))
  have h₂ : -(Surface.circleOrientation.prod
      (signed m (Manifold.Orientation.ofOther W.orientation))) =
        signed (m + 1) (Manifold.Orientation.ofOther
          (Canon.TQFT.circleOrientation.prod W.orientation)) := by
    rw [ofOther_circleOrientation_prod, circleOrientation_prod_signed]
    rcases Nat.even_or_odd m with h | h
    · rw [signed_of_even h, signed_of_odd h.add_one]
    · rw [signed_of_odd h, signed_of_even h.add_one, Manifold.Orientation.neg_neg]
  have h₃ : (signed (m + 1) (Manifold.Orientation.ofOther
      (Canon.TQFT.circleOrientation.prod W.orientation))).Preserves
        (signed (m + 1) (Manifold.Orientation.ofOther W.timesCircle.orientation))
        W.timesCircleDiffeomorph :=
    (preserves_signed_iff (m + 1)).2 ((Manifold.Orientation.preserves_toOther_iff _ _ _).1
      W.isOrientationPreserving_timesCircleDiffeomorph)
  rw [← h₂] at h₃
  exact h₁.diffeomorph_trans (h₃.diffeomorph_trans (preserves_officialDiffeomorph W.timesCircle))

/-- The map `exchange m` from the closed manifold `S¹ × X` of the proofs to `X × S¹`. -/
def timesCircleEnd (X : Canon.ClosedOrientedManifold m) :
    (ofOther X.timesCircle).carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯
      (ofOther X).carrier × Circle :=
  X.timesCircleDiffeomorph.symm.trans (exchange m (𝓡 m) (ofOther X).carrier)

/-- It preserves orientation. -/
theorem preserves_timesCircleEnd (X : Canon.ClosedOrientedManifold m) :
    (ofOther X.timesCircle).orientation.Preserves
      ((ofOther X).orientation.prod Surface.circleOrientation) (timesCircleEnd X) := by
  have h := preserves_exchange m (ofOther X).orientation
  rw [finrank_euclideanSpace_fin, signed_signed] at h
  exact (preserves_timesCircleDiffeomorph X).diffeomorph_symm.diffeomorph_trans h

/-- **The bordisms `W × S¹` agree**, for every bordism `W` in every dimension: the bordism `S¹ × W`
of the proofs is officially the product of `W` with the circle. -/
theorem isCircleProduct_timesCircle (W : Canon.Bordism X Y) :
    Published3.IsCircleProduct (official W.timesCircle) (official W) (timesCircleEnd X)
      (timesCircleEnd Y) := by
  have h := preserves_exchange m (official W).orientation
  have hs : signed m (signed (m + 1) (Surface.circleOrientation.prod (official W).orientation)) =
      -(Surface.circleOrientation.prod (official W).orientation) := by
    rcases Nat.even_or_odd m with h | h
    · rw [signed_of_even h, signed_of_odd h.add_one]
    · rw [signed_of_odd h, signed_of_even h.add_one]
  rw [finrank_euclideanSpace_fin, hs] at h
  exact ⟨(timesCircleBordismDiffeo W).symm.trans (exchange m (𝓡∂ (m + 1)) (official W).carrier),
    (preserves_timesCircleBordismDiffeo W).diffeomorph_symm.diffeomorph_trans h,
    ⟨1, one_pos, fun _ _ _ => rfl⟩, ⟨1, one_pos, fun _ _ _ => rfl⟩⟩

end Published2.Links.Bordism
