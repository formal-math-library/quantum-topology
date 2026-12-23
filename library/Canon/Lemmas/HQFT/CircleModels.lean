/-
Circles and annuli as X-manifolds and X-cobordisms.
-/
import Canon.Lemmas.HQFT.CobordismEnds
import Canon.Lemmas.HQFT.OrientationPreserving

/-!
# Circles and annuli as X-manifolds and X-cobordisms

The circle `ℝ/ℤ` and the annulus `ℝ/ℤ × [0, 1]` of `Canon.Models.Annulus`, with a map to a
pointed space `(X, x)`, as an X-manifold and an X-cobordism of homotopy quantum field theory in
dimension `1 + 1`, together with the union of two circles, the union of two annuli and the empty
X-manifold, and the maps between them that the tests of disjoint unions and cylinders use.

## Main definitions

* `HQFT.ManifoldOrientation.sum`: the orientation of a disjoint union.
* `HQFT.sumProdDiffeo`: the product of a disjoint union with a manifold as the disjoint union of
  the products.
* `HQFT.Model.circleX`, `HQFT.Model.circleBarX`, `HQFT.Model.twoCirclesX`, `HQFT.Model.emptyX`:
  X-manifolds.
* `HQFT.Model.annulusX`, `HQFT.Model.twoAnnuliX`: X-cobordisms.
* `HQFT.Model.idX`, `HQFT.Model.swapX`: the identity of an X-manifold and the exchange of two
  circles, as X-homeomorphisms.
* `HQFT.Model.circleToBase₀`, `HQFT.Model.twoCirclesToBase₀`, `HQFT.Model.twoCirclesSwapToBase₁`:
  circles as the bases of annuli.
* `HQFT.Model.straightDiffeo`, `HQFT.Model.crossedDiffeo`: two product structures of two annuli.
* `HQFT.Model.normMap`, `HQFT.Model.rampMap`, `HQFT.Model.bumpMap`, `HQFT.Model.windMap`: maps of
  the circle and of the annulus to the line and to the unit circle.

## Main statements

* `HQFT.contMDiff_sum_prod`: a map on `(A ⊕ B) × N` is smooth when it is smooth on both pieces.
* `HQFT.isLeft_eq_of_continuous`: a continuous map from a preconnected space to a disjoint union
  stays in one piece.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace HQFT

section Sum

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {A B : Type} [TopologicalSpace A] [ChartedSpace H A]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I 1 A] [IsManifold I 1 B]

/-- The orientation of a disjoint union given by orientations of the two pieces. -/
def ManifoldOrientation.sum (o : ManifoldOrientation I A) (o' : ManifoldOrientation I B) :
    ManifoldOrientation I (A ⊕ B) where
  sign := Sum.elim o.sign o'.sign
  eventually_coherent := by
    rintro (a | b)
    · rw [nhds_inl, Filter.eventually_map]
      filter_upwards [o.eventually_coherent a] with y hy
      rw [Canon.Models.Annulus.tangentCoordChange_sum_inl]
      exact hy
    · rw [nhds_inr, Filter.eventually_map]
      filter_upwards [o'.eventually_coherent b] with y hy
      rw [Canon.Models.Annulus.tangentCoordChange_sum_inr]
      exact hy

/-- The inclusion of the left piece of a disjoint union preserves the orientations. -/
theorem ManifoldOrientation.isPreserving_inl (o : ManifoldOrientation I A)
    (o' : ManifoldOrientation I B) : o.IsPreserving (o.sum o') Sum.inl := fun m => by
  rw [hasMFDerivAt_inl.mfderiv]
  show 0 < (((o.sign m * o.sign m : ℤˣ) : ℤ) : ℝ) * LinearMap.det
    (ContinuousLinearMap.id ℝ E).toLinearMap
  rw [ContinuousLinearMap.coe_id, LinearMap.det_id, Int.units_mul_self]
  norm_num

/-- The inclusion of the right piece of a disjoint union preserves the orientations. -/
theorem ManifoldOrientation.isPreserving_inr (o : ManifoldOrientation I A)
    (o' : ManifoldOrientation I B) : o'.IsPreserving (o.sum o') Sum.inr := fun m => by
  rw [hasMFDerivAt_inr.mfderiv]
  show 0 < (((o'.sign m * o'.sign m : ℤˣ) : ℤ) : ℝ) * LinearMap.det
    (ContinuousLinearMap.id ℝ E).toLinearMap
  rw [ContinuousLinearMap.coe_id, LinearMap.det_id, Int.units_mul_self]
  norm_num

/-- The exchange of the two pieces of a disjoint union preserves the orientations. -/
theorem ManifoldOrientation.isPreserving_swap (o : ManifoldOrientation I A)
    (o' : ManifoldOrientation I B) : (o.sum o').IsPreserving (o'.sum o) Sum.swap := by
  have hid : ∀ p : B ⊕ A, MDifferentiableAt I I (id : B ⊕ A → B ⊕ A) p := fun p =>
    mdifferentiableAt_id
  rintro (a | b)
  · have h := mfderiv_comp_swap_inl (I := I) (J := I) (f := (id : B ⊕ A → B ⊕ A)) (hid (.inr a))
    rw [mfderiv_id] at h
    show 0 < (((o.sign a * o.sign a : ℤˣ) : ℤ) : ℝ) * LinearMap.det (show E →L[ℝ] E from
      mfderiv I I (id ∘ Sum.swap) (Sum.inl a)).toLinearMap
    rw [h, Int.units_mul_self]
    show 0 < (((1 : ℤˣ) : ℤ) : ℝ) * LinearMap.det (ContinuousLinearMap.id ℝ E).toLinearMap
    rw [ContinuousLinearMap.coe_id, LinearMap.det_id]
    norm_num
  · have h := mfderiv_comp_swap_inr (I := I) (J := I) (f := (id : B ⊕ A → B ⊕ A)) (hid (.inl b))
    rw [mfderiv_id] at h
    show 0 < (((o'.sign b * o'.sign b : ℤˣ) : ℤ) : ℝ) * LinearMap.det (show E →L[ℝ] E from
      mfderiv I I (id ∘ Sum.swap) (Sum.inr b)).toLinearMap
    rw [h, Int.units_mul_self]
    show 0 < (((1 : ℤˣ) : ℤ) : ℝ) * LinearMap.det (ContinuousLinearMap.id ℝ E).toLinearMap
    rw [ContinuousLinearMap.coe_id, LinearMap.det_id]
    norm_num

/-- A map that preserves an orientation of a manifold with a point does not preserve the reversed
orientation. -/
theorem ManifoldOrientation.not_isPreserving_reverse (o : ManifoldOrientation I A)
    (o' : ManifoldOrientation I B) {f : A → B} (h : o.IsPreserving o' f) (a : A) :
    ¬ o.reverse.IsPreserving o' f := fun h' => by
  have h₁ := h a
  have h₂ := h' a
  have e : (((o.reverse.sign a * o'.sign (f a) : ℤˣ) : ℤ) : ℝ) =
      -(((o.sign a * o'.sign (f a) : ℤˣ) : ℤ) : ℝ) := by
    show ((((-o.sign a) * o'.sign (f a) : ℤˣ) : ℤ) : ℝ) = _
    rw [neg_mul, Units.val_neg, Int.cast_neg]
  rw [e, neg_mul] at h₂
  linarith

/-- The map folding the two pieces of `B ⊕ B` onto the right piece of `A ⊕ B` preserves the
orientations. -/
theorem ManifoldOrientation.isPreserving_fold (o : ManifoldOrientation I A)
    (o' : ManifoldOrientation I B) :
    (o'.sum o').IsPreserving (o.sum o') (Sum.elim Sum.inr Sum.inr : B ⊕ B → A ⊕ B) := by
  have hd : ∀ p : B ⊕ B, MDifferentiableAt I I (Sum.elim Sum.inr Sum.inr : B ⊕ B → A ⊕ B) p :=
    fun p => (ContMDiff.sumElim (n := 1) ContMDiff.inr ContMDiff.inr).mdifferentiableAt
      one_ne_zero
  rintro (b | b)
  · show 0 < (((o'.sign b * o'.sign b : ℤˣ) : ℤ) : ℝ) * LinearMap.det (show E →L[ℝ] E from
      mfderiv I I (Sum.elim Sum.inr Sum.inr : B ⊕ B → A ⊕ B) (Sum.inl b)).toLinearMap
    rw [mfderiv_sumElim_inl (hd _), hasMFDerivAt_inr.mfderiv, Int.units_mul_self]
    show 0 < (((1 : ℤˣ) : ℤ) : ℝ) * LinearMap.det (ContinuousLinearMap.id ℝ E).toLinearMap
    rw [ContinuousLinearMap.coe_id, LinearMap.det_id]
    norm_num
  · show 0 < (((o'.sign b * o'.sign b : ℤˣ) : ℤ) : ℝ) * LinearMap.det (show E →L[ℝ] E from
      mfderiv I I (Sum.elim Sum.inr Sum.inr : B ⊕ B → A ⊕ B) (Sum.inr b)).toLinearMap
    rw [mfderiv_sumElim_inr (hd _), hasMFDerivAt_inr.mfderiv, Int.units_mul_self]
    show 0 < (((1 : ℤˣ) : ℤ) : ℝ) * LinearMap.det (ContinuousLinearMap.id ℝ E).toLinearMap
    rw [ContinuousLinearMap.coe_id, LinearMap.det_id]
    norm_num

end Sum

section SumProd

variable {E H E' H' E'' H'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H''] {I' : ModelWithCorners ℝ E'' H''} {A B N A' B' : Type}
  [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H B]
  [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace A'] [ChartedSpace H'' A']
  [TopologicalSpace B'] [ChartedSpace H'' B']

/-- The inclusion of the left piece of a disjoint union is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inl : IsLocalDiffeomorph I I ∞ (Sum.inl : A → A ⊕ B) :=
  fun a => ⟨Canon.Models.Annulus.sumInlPD a, mem_univ _, fun _ _ => rfl⟩

/-- The inclusion of the right piece of a disjoint union is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inr : IsLocalDiffeomorph I I ∞ (Sum.inr : B → A ⊕ B) :=
  fun b => ⟨Canon.Models.Annulus.sumInrPD b, mem_univ _, fun _ _ => rfl⟩

/-- The map folding the two pieces of `B ⊕ B` onto the right piece of `A ⊕ B` is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_fold :
    IsLocalDiffeomorph I I ∞ (Sum.elim Sum.inr Sum.inr : B ⊕ B → A ⊕ B) := by
  rintro (b | b)
  · refine ⟨(Canon.Models.Annulus.sumInlPD (B := B) b).symm.trans
      (Canon.Models.Annulus.sumInrPD (A := A) b), ⟨⟨b, rfl⟩, trivial⟩, ?_⟩
    rintro _ ⟨⟨b', rfl⟩, -⟩
    rfl
  · refine ⟨(Canon.Models.Annulus.sumInrPD (A := B) b).symm.trans
      (Canon.Models.Annulus.sumInrPD (A := A) b), ⟨⟨b, rfl⟩, trivial⟩, ?_⟩
    rintro _ ⟨⟨b', rfl⟩, -⟩
    rfl

omit [TopologicalSpace A] [TopologicalSpace B] in
/-- The left piece of `A ⊕ B` and the image of `B ⊕ B` folded onto the right piece are
complementary. -/
theorem isCompl_range_inl_range_fold : IsCompl (range (Sum.inl : A → A ⊕ B))
    (range (Sum.elim Sum.inr Sum.inr : B ⊕ B → A ⊕ B)) := by
  rw [Sum.elim_range, union_self]
  exact isCompl_range_inl_range_inr

/-- A continuous map from a preconnected space to a disjoint union stays in one piece. -/
theorem isLeft_eq_of_continuous {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    {f : T → A ⊕ B} (hf : Continuous f) (s t : T) : (f s).isLeft = (f t).isLeft :=
  PreconnectedSpace.constant ‹_› ((continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩ :
    Continuous (Sum.isLeft : A ⊕ B → Bool)).comp hf)

/-- A map on `(A ⊕ B) × N` is smooth as soon as it is smooth on `A × N` and on `B × N`. -/
theorem contMDiff_sum_prod {f : (A ⊕ B) × N → A'}
    (h₁ : ContMDiff (I.prod J) I' ∞ fun p : A × N => f (Sum.inl p.1, p.2))
    (h₂ : ContMDiff (I.prod J) I' ∞ fun p : B × N => f (Sum.inr p.1, p.2)) :
    ContMDiff (I.prod J) I' ∞ f := by
  rintro ⟨a | b, t⟩
  · have hr : ContMDiffAt (I.prod J) (I.prod J) ∞
        (Prod.map (Sum.elim id fun _ => a) id : (A ⊕ B) × N → A × N) (Sum.inl a, t) :=
      ((ContMDiff.sumElim contMDiff_id contMDiff_const).prodMap contMDiff_id) _
    refine ((h₁ (a, t)).comp (Sum.inl a, t) hr).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_range_inl.preimage continuous_fst).mem_nhds
      (show (Sum.inl a, t).1 ∈ range (Sum.inl : A → A ⊕ B) from ⟨a, rfl⟩)] with p hp
    rcases p with ⟨a' | b', t'⟩
    · rfl
    · exact absurd hp (by rintro ⟨c, hc⟩; exact Sum.inl_ne_inr hc)
  · have hr : ContMDiffAt (I.prod J) (I.prod J) ∞
        (Prod.map (Sum.elim (fun _ => b) id) id : (A ⊕ B) × N → B × N) (Sum.inr b, t) :=
      ((ContMDiff.sumElim contMDiff_const contMDiff_id).prodMap contMDiff_id) _
    refine ((h₂ (b, t)).comp (Sum.inr b, t) hr).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_range_inr.preimage continuous_fst).mem_nhds
      (show (Sum.inr b, t).1 ∈ range (Sum.inr : B → A ⊕ B) from ⟨b, rfl⟩)] with p hp
    rcases p with ⟨a' | b', t'⟩
    · exact absurd hp (by rintro ⟨c, hc⟩; exact Sum.inr_ne_inl hc)
    · rfl

/-- The product of a disjoint union with `N` is the disjoint union of the products: the
diffeomorphism built from diffeomorphisms of the two products. -/
def sumProdDiffeo (e₁ : (A × N) ≃ₘ⟮I.prod J, I'⟯ A') (e₂ : (B × N) ≃ₘ⟮I.prod J, I'⟯ B') :
    ((A ⊕ B) × N) ≃ₘ⟮I.prod J, I'⟯ (A' ⊕ B') where
  toEquiv := (Equiv.sumProdDistrib A B N).trans (Equiv.sumCongr e₁.toEquiv e₂.toEquiv)
  contMDiff_toFun := contMDiff_sum_prod (ContMDiff.inl.comp e₁.contMDiff)
    (ContMDiff.inr.comp e₂.contMDiff)
  contMDiff_invFun := (ContMDiff.sumElim (ContMDiff.inl.prodMap contMDiff_id)
    (ContMDiff.inr.prodMap contMDiff_id)).comp (ContMDiff.sumMap e₁.symm.contMDiff
      e₂.symm.contMDiff)

/-- The diffeomorphism `HQFT.sumProdDiffeo e₁ e₂` sends a point `(a, t)` of the first piece to the
point `e₁ (a, t)` of the first piece. -/
theorem sumProdDiffeo_inl (e₁ : (A × N) ≃ₘ⟮I.prod J, I'⟯ A') (e₂ : (B × N) ≃ₘ⟮I.prod J, I'⟯ B')
    (a : A) (t : N) : sumProdDiffeo e₁ e₂ (Sum.inl a, t) = Sum.inl (e₁ (a, t)) := rfl

/-- The diffeomorphism `HQFT.sumProdDiffeo e₁ e₂` sends a point `(b, t)` of the second piece to the
point `e₂ (b, t)` of the second piece. -/
theorem sumProdDiffeo_inr (e₁ : (A × N) ≃ₘ⟮I.prod J, I'⟯ A') (e₂ : (B × N) ≃ₘ⟮I.prod J, I'⟯ B')
    (b : B) (t : N) : sumProdDiffeo e₁ e₂ (Sum.inr b, t) = Sum.inr (e₂ (b, t)) := rfl

end SumProd

namespace Model

open Canon.Models.Annulus Bordism.HQFTBridge

universe v

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- The circle `ℝ/ℤ` with base point `0` and characteristic map `g`. -/
def circleX (g : C(Circ, X)) (hg : g 0 = x) : XManifold.{0} X x 1 :=
  { oddRowCircle with
    charMap := g
    charMap_basepoint := fun p hp => by
      rw [show p = (0 : Circ) from hp]
      exact hg }

/-- The circle `ℝ/ℤ` with the reversed orientation, base point `0` and characteristic map `g`. -/
def circleBarX (g : C(Circ, X)) (hg : g 0 = x) : XManifold.{0} X x 1 where
  M := Circ
  orientation := oddRowCircOrientation.reverse
  basepoints := {0}
  existsUnique_basepoint := oddRowCircle.existsUnique_basepoint
  charMap := g
  charMap_basepoint := fun p hp => by
    rw [show p = (0 : Circ) from hp]
    exact hg

/-- Two circles with base points `0`, as a pointed closed oriented `1`-manifold. -/
def twoCircles : PointedClosedManifold.{0} 1 where
  M := Circ ⊕ Circ
  orientation := oddRowCircOrientation.sum oddRowCircOrientation
  basepoints := {Sum.inl 0, Sum.inr 0}
  existsUnique_basepoint := existsUnique_basepoint_circ2

/-- Two circles with base points `0` and characteristic maps `g₁` and `g₂`. -/
def twoCirclesX (g₁ g₂ : C(Circ, X)) (h₁ : g₁ 0 = x) (h₂ : g₂ 0 = x) : XManifold.{0} X x 1 :=
  { twoCircles with
    charMap := ⟨Sum.elim g₁ g₂, g₁.continuous.sumElim g₂.continuous⟩
    charMap_basepoint := fun p hp => by
      rcases hp with rfl | rfl
      · exact h₁
      · exact h₂ }

/-- The annulus `ℝ/ℤ × [0, 1]` from the circle at height `0` to the circle at height `1`, with
characteristic map `F`. -/
def annulusX (F : C(Ann, X)) (h₀ : F (0, 0) = x) (h₁ : F (0, 1) = x) : XCobordism.{0} X x 1 :=
  { oddRowAnnulus with
    charMap := F
    charMap_basepoint₀ := fun p hp => by
      rw [show p = (0 : Circ) from hp]
      exact h₀
    charMap_basepoint₁ := fun p hp => by
      rw [show p = (0 : Circ) from hp]
      exact h₁ }

/-- Two annuli, each from its circle at height `0` to its circle at height `1`. -/
def twoAnnuli : Cobordism.{0} 1 where
  W := Ann ⊕ Ann
  chartedSpace := (ChartedSpace.sum : ChartedSpace (EuclideanHalfSpace 2) (Ann ⊕ Ann))
  isManifold := (IsManifold.disjointUnion : IsManifold (𝓡∂ 2) ∞ (Ann ⊕ Ann))
  orientation := oddRowAnnOrientation.sum oddRowAnnOrientation
  base₀ := twoCircles
  base₁ := twoCircles
  incl₀ := incl2 false
  incl₁ := incl2 true
  isClosedEmbedding₀ := isClosedEmbedding_incl2 false
  isClosedEmbedding₁ := isClosedEmbedding_incl2 true
  contMDiff₀ := contMDiff_incl2 false
  contMDiff₁ := contMDiff_incl2 true
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨θ | θ, rfl⟩ ⟨θ' | θ', h⟩
    · exact endpt_ne θ θ' (Sum.inl_injective h).symm
    · exact Sum.inr_ne_inl h
    · exact Sum.inl_ne_inr h
    · exact endpt_ne θ θ' (Sum.inr_injective h).symm
  range_union := boundary_twoAnn.symm
  orientation₀ m := by
    have key : ∀ m : Circ2, (((1 * 1 : ℤˣ) : ℤ) : ℝ) * HQFT.boundaryOrientationDet
        (mfderiv (𝓡 1) (𝓡∂ 2) (incl2 false) m) < 0 := fun m => by
      rw [mfderiv_incl2]
      simpa using oddRow_incl_orientation₀ _
    rcases m with θ | θ
    · exact key (.inl θ)
    · exact key (.inr θ)
  orientation₁ m := by
    have key : ∀ m : Circ2, 0 < (((1 * 1 : ℤˣ) : ℤ) : ℝ) * HQFT.boundaryOrientationDet
        (mfderiv (𝓡 1) (𝓡∂ 2) (incl2 true) m) := fun m => by
      rw [mfderiv_incl2]
      simpa using oddRow_incl_orientation₁ _
    rcases m with θ | θ
    · exact key (.inl θ)
    · exact key (.inr θ)

/-- Two annuli with characteristic maps `F₁` and `F₂`. -/
def twoAnnuliX (F₁ F₂ : C(Ann, X)) (h₁ : F₁ (0, 0) = x) (h₁' : F₁ (0, 1) = x)
    (h₂ : F₂ (0, 0) = x) (h₂' : F₂ (0, 1) = x) : XCobordism.{0} X x 1 :=
  { twoAnnuli with
    charMap := ⟨Sum.elim F₁ F₂, F₁.continuous.sumElim F₂.continuous⟩
    charMap_basepoint₀ := fun p hp => by
      rcases hp with rfl | rfl
      · exact h₁
      · exact h₂
    charMap_basepoint₁ := fun p hp => by
      rcases hp with rfl | rfl
      · exact h₁'
      · exact h₂' }

/-- The empty X-manifold. -/
def emptyX (X : Type v) [TopologicalSpace X] (x : X) (n : ℕ) : XManifold.{0} X x n :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) PEmpty := ChartedSpace.empty _ _
  { M := PEmpty
    orientation := ⟨fun p => p.elim, fun p => p.elim⟩
    basepoints := ∅
    existsUnique_basepoint := fun m => m.elim
    charMap := ⟨fun p => p.elim, continuous_of_const fun a => a.elim⟩
    charMap_basepoint := fun p => p.elim }

/-- The manifold `(emptyX X x n).M` has no points. -/
instance (n : ℕ) : IsEmpty (emptyX X x n).M := inferInstanceAs (IsEmpty PEmpty.{1})

/-- The identity of an X-manifold, as an X-homeomorphism. -/
def idX {n : ℕ} (M : XManifold.{0} X x n) : M.XHomeomorph M where
  toDiffeomorph := Diffeomorph.refl _ _ _
  isPreserving := M.orientation.isPreserving_id
  image_basepoints := image_id _
  charMap_comp := fun _ => rfl

/-- The exchange of two circles, as an X-homeomorphism. -/
def swapX (g₁ g₂ : C(Circ, X)) (h₁ : g₁ 0 = x) (h₂ : g₂ 0 = x) :
    (twoCirclesX g₁ g₂ h₁ h₂).XHomeomorph (twoCirclesX g₂ g₁ h₂ h₁) where
  toDiffeomorph := Diffeomorph.sumComm (𝓡 1) Circ ∞ Circ
  isPreserving := oddRowCircOrientation.isPreserving_swap oddRowCircOrientation
  image_basepoints := by
    show Sum.swap '' {Sum.inl 0, Sum.inr 0} = {Sum.inl 0, Sum.inr 0}
    rw [image_pair]
    exact pair_comm _ _
  charMap_comp := by rintro (θ | θ) <;> rfl

section Bases

variable {g g₁ g₂ : C(Circ, X)} {hg : g 0 = x} {hg₁ : g₁ 0 = x} {hg₂ : g₂ 0 = x}
  {F F₁ F₂ : C(Ann, X)} {h₀ : F (0, 0) = x} {h₁ : F (0, 1) = x} {h₁₀ : F₁ (0, 0) = x}
  {h₁₁ : F₁ (0, 1) = x} {h₂₀ : F₂ (0, 0) = x} {h₂₁ : F₂ (0, 1) = x}

/-- The circle is the incoming base of an annulus whose characteristic map restricts to that of
the circle at height `0`. -/
def circleToBase₀ (h : ∀ θ, F (θ, 0) = g θ) :
    (circleX g hg).XHomeomorph (annulusX F h₀ h₁).xBase₀ where
  toDiffeomorph := Diffeomorph.refl (𝓡 1) Circ ∞
  isPreserving := oddRowCircOrientation.isPreserving_id
  image_basepoints := image_id _
  charMap_comp := h

/-- The circle is the outgoing base of an annulus whose characteristic map restricts to that of
the circle at height `1`. -/
def circleToBase₁ (h : ∀ θ, F (θ, 1) = g θ) :
    (circleX g hg).XHomeomorph (annulusX F h₀ h₁).xBase₁ where
  toDiffeomorph := Diffeomorph.refl (𝓡 1) Circ ∞
  isPreserving := oddRowCircOrientation.isPreserving_id
  image_basepoints := image_id _
  charMap_comp := h

/-- Two circles are the incoming base of two annuli, each circle under its own annulus. -/
def twoCirclesToBase₀ (k₁ : ∀ θ, F₁ (θ, 0) = g₁ θ) (k₂ : ∀ θ, F₂ (θ, 0) = g₂ θ) :
    (twoCirclesX g₁ g₂ hg₁ hg₂).XHomeomorph (twoAnnuliX F₁ F₂ h₁₀ h₁₁ h₂₀ h₂₁).xBase₀ where
  toDiffeomorph := Diffeomorph.refl (𝓡 1) (Circ ⊕ Circ) ∞
  isPreserving := (oddRowCircOrientation.sum oddRowCircOrientation).isPreserving_id
  image_basepoints := image_id _
  charMap_comp := by
    rintro (θ | θ)
    · exact k₁ θ
    · exact k₂ θ

/-- Two circles are the outgoing base of two annuli, each circle over its own annulus. -/
def twoCirclesToBase₁ (k₁ : ∀ θ, F₁ (θ, 1) = g₁ θ) (k₂ : ∀ θ, F₂ (θ, 1) = g₂ θ) :
    (twoCirclesX g₁ g₂ hg₁ hg₂).XHomeomorph (twoAnnuliX F₁ F₂ h₁₀ h₁₁ h₂₀ h₂₁).xBase₁ where
  toDiffeomorph := Diffeomorph.refl (𝓡 1) (Circ ⊕ Circ) ∞
  isPreserving := (oddRowCircOrientation.sum oddRowCircOrientation).isPreserving_id
  image_basepoints := image_id _
  charMap_comp := by
    rintro (θ | θ)
    · exact k₁ θ
    · exact k₂ θ

/-- Two circles are the outgoing base of two annuli, each circle over the other annulus. -/
def twoCirclesSwapToBase₁ (k₁ : ∀ θ, F₂ (θ, 1) = g₁ θ) (k₂ : ∀ θ, F₁ (θ, 1) = g₂ θ) :
    (twoCirclesX g₁ g₂ hg₁ hg₂).XHomeomorph (twoAnnuliX F₁ F₂ h₁₀ h₁₁ h₂₀ h₂₁).xBase₁ where
  toDiffeomorph := Diffeomorph.sumComm (𝓡 1) Circ ∞ Circ
  isPreserving := oddRowCircOrientation.isPreserving_swap oddRowCircOrientation
  image_basepoints := by
    show Sum.swap '' {Sum.inl 0, Sum.inr 0} = {Sum.inl 0, Sum.inr 0}
    rw [image_pair]
    exact pair_comm _ _
  charMap_comp := by
    rintro (θ | θ)
    · exact k₁ θ
    · exact k₂ θ

end Bases

/-- The product of two circles with `[0, 1]` as two annuli, each circle under its own annulus. -/
def straightDiffeo : ((Circ ⊕ Circ) × Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 1).prod (𝓡∂ 1), 𝓡∂ 2⟯ (Ann ⊕ Ann) :=
  sumProdDiffeo prdDiffeo prdDiffeo

/-- The product of two circles with `[0, 1]` as two annuli, each circle under the other
annulus. -/
def crossedDiffeo : ((Circ ⊕ Circ) × Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 1).prod (𝓡∂ 1), 𝓡∂ 2⟯ (Ann ⊕ Ann) :=
  straightDiffeo.trans (Diffeomorph.sumComm (𝓡∂ 2) Ann ∞ Ann)

/-- The base points of two circles are those of the first and those of the second. -/
theorem twoCircles_basepoints :
    ({Sum.inl 0, Sum.inr 0} : Set (Circ ⊕ Circ)) = Sum.inl '' {0} ∪ Sum.inr '' {0} := by
  rw [image_singleton, image_singleton]
  rfl

/-- The base points of two circles are the base point of a first circle and the images of the
base points of two circles folded onto the second. -/
theorem twoCircles_basepoints_fold : ({Sum.inl 0, Sum.inr 0} : Set (Circ ⊕ Circ)) =
    Sum.inl '' {0} ∪ (Sum.elim Sum.inr Sum.inr : Circ ⊕ Circ → Circ ⊕ Circ) ''
      {Sum.inl 0, Sum.inr 0} := by
  rw [image_singleton, image_pair]
  show _ = {Sum.inl 0} ∪ {Sum.inr 0, Sum.inr 0}
  rw [pair_eq_singleton]
  rfl

/-- The point of the circle opposite to the base point is not the base point. -/
theorem half_ne_zero : (((1 / 2 : ℝ) : ℝ) : Circ) ≠ 0 := fun h => by
  have h' := congrArg (fun θ : Circ => ‖θ‖) h
  simp only [norm_zero] at h'
  rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by norm_num [abs_of_pos])] at h'
  norm_num at h'

/-- The constant map from the circle to the origin of the line. -/
def zeroMap : C(Circ, ℝ) := .const _ 0

/-- The constant map from the annulus to the origin of the line. -/
def zeroMapAnn : C(Ann, ℝ) := .const _ 0

/-- The constant map from the circle to the point `1` of the unit circle. -/
def oneMap : C(Circ, Circle) := .const _ 1

/-- The map `zeroMap` takes the value `0` at every point of the circle. -/
theorem zeroMap_apply (θ : Circ) : zeroMap θ = 0 := rfl

/-- The map `zeroMapAnn` takes the value `0` at every point of the annulus. -/
theorem zeroMapAnn_apply (p : Ann) : zeroMapAnn p = 0 := rfl

/-- The map `oneMap` takes the value `1` at every point of the circle. -/
theorem oneMap_apply (θ : Circ) : oneMap θ = 1 := rfl

/-- The distance to the base point, as a map from the circle to the line. -/
def normMap : C(Circ, ℝ) := ⟨fun θ => ‖θ‖, continuous_norm⟩

/-- The map `normMap` vanishes at the point `0` of the circle. -/
theorem normMap_zero : normMap 0 = 0 :=
  show ‖(0 : Circ)‖ = 0 from norm_zero

/-- The map `normMap` takes the value `1 / 2` at the class of `1 / 2` in the circle. -/
theorem normMap_half : normMap (((1 / 2 : ℝ) : ℝ) : Circ) = 1 / 2 := by
  show ‖(((1 / 2 : ℝ) : ℝ) : Circ)‖ = 1 / 2
  rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by norm_num [abs_of_pos])]
  norm_num [abs_of_pos]

/-- The map `(θ, t) ↦ t ‖θ‖` from the annulus to the line: zero at height `0`, the distance to
the base point at height `1`. -/
def rampMap : C(Ann, ℝ) := ⟨fun p => (p.2 : ℝ) * ‖p.1‖, by fun_prop⟩

/-- The map `(θ, t) ↦ (1 - t) ‖θ‖` from the annulus to the line: the distance to the base point
at height `0`, zero at height `1`. -/
def rampMap' : C(Ann, ℝ) := ⟨fun p => (1 - (p.2 : ℝ)) * ‖p.1‖, by fun_prop⟩

/-- The map `(θ, t) ↦ t (1 - t)` from the annulus to the line: zero on both boundary circles and
nowhere else. -/
def bumpMap : C(Ann, ℝ) := ⟨fun p => (p.2 : ℝ) * (1 - (p.2 : ℝ)), by fun_prop⟩

/-- The map `rampMap` vanishes at the points `(0, t)` of the annulus. -/
theorem rampMap_left (t : unitInterval) : rampMap (0, t) = 0 := by
  show (t : ℝ) * ‖(0 : Circ)‖ = 0
  rw [norm_zero, mul_zero]

/-- The map `rampMap` vanishes on the boundary circle at height `0`. -/
theorem rampMap_bot (θ : Circ) : rampMap (θ, 0) = 0 := by
  show ((0 : unitInterval) : ℝ) * ‖θ‖ = 0
  rw [Set.Icc.coe_zero, zero_mul]

/-- On the boundary circle at height `1` the map `rampMap` takes the values of `normMap`. -/
theorem rampMap_top (θ : Circ) : rampMap (θ, 1) = normMap θ := by
  show ((1 : unitInterval) : ℝ) * ‖θ‖ = ‖θ‖
  rw [Set.Icc.coe_one, one_mul]

/-- The map `rampMap'` vanishes at the points `(0, t)` of the annulus. -/
theorem rampMap'_left (t : unitInterval) : rampMap' (0, t) = 0 := by
  show (1 - (t : ℝ)) * ‖(0 : Circ)‖ = 0
  rw [norm_zero, mul_zero]

/-- On the boundary circle at height `0` the map `rampMap'` takes the values of `normMap`. -/
theorem rampMap'_bot (θ : Circ) : rampMap' (θ, 0) = normMap θ := by
  show (1 - ((0 : unitInterval) : ℝ)) * ‖θ‖ = ‖θ‖
  rw [Set.Icc.coe_zero, sub_zero, one_mul]

/-- The map `rampMap'` vanishes on the boundary circle at height `1`. -/
theorem rampMap'_top (θ : Circ) : rampMap' (θ, 1) = 0 := by
  show (1 - ((1 : unitInterval) : ℝ)) * ‖θ‖ = 0
  rw [Set.Icc.coe_one, sub_self, zero_mul]

/-- The map `bumpMap` vanishes on the boundary circle at height `0`. -/
theorem bumpMap_bot (θ : Circ) : bumpMap (θ, 0) = 0 := by
  show ((0 : unitInterval) : ℝ) * (1 - ((0 : unitInterval) : ℝ)) = 0
  rw [Set.Icc.coe_zero, zero_mul]

/-- The map `bumpMap` vanishes on the boundary circle at height `1`. -/
theorem bumpMap_top (θ : Circ) : bumpMap (θ, 1) = 0 := by
  show ((1 : unitInterval) : ℝ) * (1 - ((1 : unitInterval) : ℝ)) = 0
  rw [Set.Icc.coe_one, sub_self, mul_zero]

/-- The map `bumpMap` takes the value `1 / 4` on the circle at height `1 / 2`. -/
theorem bumpMap_mid (θ : Circ) : bumpMap (θ, ⟨1 / 2, by norm_num, by norm_num⟩) = 1 / 4 := by
  show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4
  norm_num

/-- The map `annMap 0 1` takes the value `1` on the boundary circle at height `0`. -/
theorem annMap_zero_one_bot (θ : Circ) : annMap 0 1 (θ, 0) = 1 := by
  rw [annMap_zero, zero_smul, AddCircle.toCircle_zero]

/-- The map `annMap 0 1` takes the value `1` on the boundary circle at height `1`. -/
theorem annMap_zero_one_top (θ : Circ) : annMap 0 1 (θ, 1) = 1 := by
  rw [annMap_one, zero_smul, AddCircle.toCircle_zero]

/-- The map `(θ, t) ↦ exp (2πit)` from the annulus to the unit circle takes the value `1` on the
two boundary circles only. -/
theorem annMap_zero_one_eq_one_iff (p : Ann) :
    annMap 0 1 p = 1 ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := by
  rw [annMap_apply, zero_smul, zero_add, ← AddCircle.toCircle_zero (T := 1),
    (AddCircle.injective_toCircle one_ne_zero).eq_iff, AddCircle.coe_eq_zero_iff]
  have h0 := p.2.2.1
  have h1 := p.2.2.2
  constructor
  · rintro ⟨k, hk⟩
    have hk' : (k : ℝ) = (p.2 : ℝ) := by simpa using hk
    rw [← hk'] at h0 h1 ⊢
    have h0' : 0 ≤ k := by exact_mod_cast h0
    have h1' : k ≤ 1 := by exact_mod_cast h1
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact Or.inl (by norm_num)
    · exact Or.inr (by norm_num)
  · rintro (h | h)
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩

/-- The map `(θ, t) ↦ g θ` from the annulus, for a map `g` from the circle. -/
def prodMap (g : C(Circ, X)) : C(Ann, X) := g.comp ⟨Prod.fst, continuous_fst⟩

/-- The standard identification of the circle `ℝ/ℤ` with the unit circle of the plane, as a
map. -/
def windMap : C(Circ, Circle) := ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩

/-- The map `windMap` sends the point `0` of the circle `ℝ/ℤ` to the point `1` of the unit circle.
-/
theorem windMap_zero : windMap 0 = 1 := AddCircle.toCircle_zero

/-- The map `windMap` from the circle `ℝ/ℤ` to the unit circle is injective. -/
theorem windMap_injective : Function.Injective windMap := AddCircle.injective_toCircle one_ne_zero

end Model

end HQFT

end
