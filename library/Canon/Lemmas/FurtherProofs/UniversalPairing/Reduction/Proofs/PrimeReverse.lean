/-
The irreducible summands of a manifold with the opposite orientation.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.PrimeSum

/-!
# Reversal and irreducible summands

The irreducible summands of a closed oriented three-manifold with the opposite orientation are
those of the manifold, each with the opposite orientation.

## Main results

* `UniversalPairing.summandCount_reverse`, `UniversalPairing.handleNumber_reverse`.
-/

open Set Metric Filter Function Topology TopManifold BordismB KneserMilnor
open FiniteTypeFoundations (spaceClass isFamilyOn_spaceClass)
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Opposite

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {o o₁ : TopManifold.Orientation 3 M}
  {o' o₁' : TopManifold.Orientation 3 N}

/-- A map which preserves two orientations preserves the opposite ones. -/
theorem preservesOn_opposite (hM : IsTopologicalManifold 3 M) (hN : IsTopologicalManifold 3 N)
    (ho : localClass o₁ = -localClass o) (ho' : localClass o₁' = -localClass o') {U : Set M}
    (hU : IsOpen U) {f : M → N} (hf : IsOpenEmbedding (U.domRestrict f))
    (h : o.PreservesOn o' f U) : o₁.PreservesOn o₁' f U := by
  refine (preservesOn_iff hM hN hU hf).2 fun x hxU hx => ?_
  rw [ho, ho']
  exact ((preservesOn_iff hM hN hU hf).1 h x hxU hx).neg

/-- Every orientation has an opposite one. -/
theorem exists_opposite (hM : IsTopologicalManifold 3 M) (o : TopManifold.Orientation 3 M) :
    ∃ o₁ : TopManifold.Orientation 3 M, localClass o₁ = -localClass o := by
  obtain ⟨o₁, h⟩ := exists_orientation hM (isFamilyOn_localClass o hM).neg
  refine ⟨o₁, funext fun x => ?_⟩
  by_cases hx : x ∈ manifoldInterior 3 M
  · exact h x hx
  · rw [Pi.neg_apply, localClass, localClass, dif_neg hx, dif_neg hx, neg_zero]

end Opposite

/-- The topological orientation of the opposite smooth orientation is the opposite one. -/
theorem IsTopologicalOrientation.localClass_neg {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E3 H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {o : Manifold.Orientation I M} {o' o₁ : TopManifold.Orientation 3 M}
    (h : IsTopologicalOrientation o o') (h₁ : IsTopologicalOrientation (-o) o₁)
    (hM : IsTopologicalManifold 3 M) : localClass o₁ = -localClass o' := by
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  funext x
  by_cases hx : x ∈ manifoldInterior 3 M
  swap
  · rw [Pi.neg_apply, localClass, localClass, dif_neg hx, dif_neg hx, neg_zero]
  obtain ⟨φ, hφ, hs⟩ := exists_positive_coordinates hM (-o) hx
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ φ.source, φ w = x := ⟨φ.symm x, φ.map_target hφ, φ.right_inv hφ⟩
  have h1 := h₁ φ.open_source hw φ.continuousOn φ.injOn hx (hs w hw)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 φ.open_source w hw
  rcases carries_or_carries_neg (isFamilyOn_spaceClass.mono isOpen_ball (subset_univ _))
    (isFamilyOn_localClass o' hM) (convex_ball w r).isPreconnected
    (φ.isOpenEmbedding_restrict.comp (.inclusion hsub
      (isOpen_ball.preimage continuous_subtype_val)))
    (fun a ha => fun {_} => notMem_boundary_of_mem_source φ.symm (φ.map_source (hsub ha)))
    with h2 | h2
  · have h3 := h.hasLocalSign_one hM φ.open_source hw φ.continuousOn φ.injOn hx
      (h2 w (mem_ball_self hr))
    have h4 := (hs w hw).neg
    rw [Manifold.Orientation.neg_neg] at h4
    exact absurd (h3.unique φ.open_source φ.continuousOn φ.injOn hw h4) (by norm_num)
  · exact h1.unique (h2 w (mem_ball_self hr))

/-- The oriented manifold `M` with the opposite orientation. -/
def opposite (M : OrientedManifold.{0} 3) : OrientedManifold.{0} 3 where
  carrier := M.carrier
  isTopologicalManifold := M.isTopologicalManifold
  orientation := (exists_opposite M.isTopologicalManifold M.orientation).choose

variable {M Y : OrientedManifold.{0} 3}

theorem localClass_opposite :
    localClass (opposite M).orientation = -localClass M.orientation :=
  (exists_opposite M.isTopologicalManifold M.orientation).choose_spec

/-- A piece is capped by a manifold exactly when the opposite piece is capped by the opposite
manifold. -/
theorem capsTo_opposite {U : Set M.carrier} (hU : IsOpen U) :
    CapsTo (M := opposite M) U (opposite Y) ↔ CapsTo U Y := by
  constructor
  · rintro ⟨hY, e, he, ho⟩
    exact ⟨hY, e, he, preservesOn_opposite M.isTopologicalManifold Y.isTopologicalManifold
      (neg_eq_iff_eq_neg.1 localClass_opposite.symm)
      (neg_eq_iff_eq_neg.1 localClass_opposite.symm) hU he.1 ho⟩
  · rintro ⟨hY, e, he, ho⟩
    exact ⟨hY, e, he, preservesOn_opposite M.isTopologicalManifold Y.isTopologicalManifold
      localClass_opposite localClass_opposite hU he.1 ho⟩

/-- A decomposition of a manifold is one of the opposite manifold. -/
theorem isDecomposition_opposite {F : Set (Set M.carrier)} (hF : IsDecomposition F) :
    IsDecomposition (M := opposite M) F := by
  have := M.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.locallyPathConnectedSpace
  exact ⟨hF.isSphereFamily, fun P hP => (hF.isGoodPiece P hP).imp id fun ⟨Y, hY, h⟩ =>
    ⟨opposite Y, (capsTo_opposite (hF.isSphereFamily.isOpen_of_mem hP)).2 hY, h⟩⟩

/-- The counts of the opposite manifold are those of the manifold. -/
theorem capCount_opposite {F : Set (Set M.carrier)} (hF : IsSphereFamily F) :
    capCount (M := opposite M) F (opposite Y) = capCount F Y := by
  have := M.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.locallyPathConnectedSpace
  exact congrArg ncard (Set.ext fun _ => and_congr_right fun hP =>
    capsTo_opposite (hF.isOpen_of_mem hP))

/-- The manifold with the opposite smooth orientation is the opposite manifold. -/
theorem homeomorphic_opposite (X : ClosedOrientedManifold 3) :
    (opposite (toTopological X)).Homeomorphic (toTopological X.reverse) := by
  have hM := isTopologicalManifold_closed X
  have h := (isTopologicalOrientation_toTopological X).localClass_neg
    (isTopologicalOrientation_toTopological X.reverse) hM
  have e : localClass (opposite (toTopological X)).orientation =
    localClass (toTopological X.reverse).orientation := localClass_opposite.trans h.symm
  refine ⟨Homeomorph.refl X.carrier, (preservesOn_iff hM hM isOpen_univ
    isOpen_univ.isOpenEmbedding_subtypeVal).2 fun x _ _ => ?_⟩
  exact e ▸ Carries.self _ x

/-- Reversal is an involution. -/
theorem involutive_reverse {n : ℕ} : Involutive (DiffeoClass.reverse (n := n)) := fun P => by
  induction P using Quotient.inductionOn with | _ X
  exact congrArg (fun o => DiffeoClass.mk { X with orientation := o })
    (Manifold.Orientation.neg_neg X.orientation)

/-- **The irreducible summands of the opposite manifold** are the opposite summands. -/
theorem summandCount_reverse (P : DiffeoClass 3) :
    summandCount P.reverse = (summandCount P).mapDomain DiffeoClass.reverse := by
  classical
  induction P using Quotient.inductionOn with | _ X
  have hF := isDecomposition_decomposition X
  ext Q
  obtain ⟨Q, rfl⟩ := involutive_reverse.surjective Q
  rw [Finsupp.mapDomain_apply involutive_reverse.injective]
  induction Q using Quotient.inductionOn with | _ Y
  refine (summandCount_mk_apply X.reverse Y.reverse
    (isDecomposition_decomposition X.reverse)).trans (Eq.trans
      (if_ctx_congr Iff.rfl (fun _ => rfl) fun hY => ?_) (summandCount_mk_apply X Y hF).symm)
  exact ((counts_eq_of_homeomorphic (homeomorphic_opposite X) (hasCounts_toTopological X.reverse)
    (isDecomposition_opposite hF) (isDecomposition_decomposition X.reverse)).2 _ hY).symm.trans
      ((capCount_congr (homeomorphic_opposite Y) _).symm.trans
        (capCount_opposite hF.isSphereFamily))

/-- The opposite manifold has as many products of a circle and a sphere. -/
theorem handleNumber_reverse (P : DiffeoClass 3) : handleNumber P.reverse = handleNumber P := by
  induction P using Quotient.inductionOn with | _ X
  have hF := isDecomposition_decomposition X
  refine (handleNumber_mk X.reverse (isDecomposition_decomposition X.reverse)).trans
    (Eq.trans ?_ (handleNumber_mk X hF).symm)
  rw [← (counts_eq_of_homeomorphic (homeomorphic_opposite X) (hasCounts_toTopological X.reverse)
    (isDecomposition_opposite hF) (isDecomposition_decomposition X.reverse)).1]
  rfl

end UniversalPairing
