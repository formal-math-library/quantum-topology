/-
Dual pairs of points times a closed manifold.
-/
import Canon.Bordism.BordismBicat
import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualizableObject
import Canon.Lemmas.Bicategory.MapDualPair
import Canon.Lemmas.HandleCalculus.Dualizable.ClosedFactor.Squares

/-!
# Dual pairs times a closed manifold

A dual pair of points, multiplied by a closed oriented manifold `S` of dimension `k` and read
through identifications of the two products, is a dual pair of the bordisms of dimensions `k`,
`k + 1` and `k + 2`; its evaluation and coevaluation have all adjoints when the given ones do.

## Main results

* `HandleCalculus.ClosedFactor.exists_dualPair`.
-/

open scoped Manifold ContDiff Topology CategoryTheory.Prod
open CategoryTheory Bicategory Set Function

noncomputable section

namespace HandleCalculus.ClosedFactor

open BordismB BordismB.TwoBordism
open Oriented Oriented.CobBicat

variable {k : ℕ} {S : ClosedOrientedManifold k}

/-- A compatibility of diffeomorphisms gives the one of their inverses. -/
theorem objTight_symm_trans {X Y : CobBicat 0} {A B : CobBicat k} {χ : Tight X Y}
    {χ' : Tight A B} {p : Tight (timesObj S X) A} {q : Tight (timesObj S Y) B}
    (h : (objTight S χ).trans q = p.trans χ') :
    (objTight S χ.symm).trans p = q.trans χ'.symm := by
  refine ClosedOrientedManifold.OrientedDiffeo.ext fun x => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ := (objDiffeo Y.as S).symm.surjective x
  refine χ'.1.injective (((congrArg (fun r : Tight (timesObj S X) B => r.1
    ((objTight S χ.symm).1 ((objDiffeo Y.as S).symm (a, s)))) h).symm.trans ?_).trans
      (χ'.1.apply_symm_apply _).symm)
  refine congrArg q.1 ?_
  exact (congrArg (objTight S χ).1 (objTight_apply S χ.symm a s)).trans
    ((objTight_apply S χ _ s).trans
      (congrArg (fun b => (objDiffeo Y.as S).symm (b, s)) (χ.1.apply_symm_apply a)))

/-- Composites out of a product with `S` are compared on the points of the product. -/
theorem tight_trans_ext {X : CobBicat 0} {A B C : CobBicat k} {p : Tight (timesObj S X) A}
    {p' : Tight A C} {q : Tight (timesObj S X) B} {q' : Tight B C}
    (h : ∀ (a : X.as.carrier) (s : S.carrier), p'.1 (p.1 ((objDiffeo X.as S).symm (a, s))) =
      q'.1 (q.1 ((objDiffeo X.as S).symm (a, s)))) :
    p.trans p' = q.trans q' := by
  refine ClosedOrientedManifold.OrientedDiffeo.ext fun x => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ := (objDiffeo X.as S).symm.surjective x
  exact h a s

/-- The associativity of disjoint unions through paired identifications. -/
theorem objTight_sumAssoc {X Y Z : CobBicat 0} {A B C : CobBicat k}
    (φ : Tight (timesObj S X) A) (ψ : Tight (timesObj S Y) B) (χ : Tight (timesObj S Z) C) :
    (objTight S (Tight.sumAssoc X Y Z)).trans (pairTight S φ (pairTight S ψ χ)) =
      (pairTight S (pairTight S φ ψ) χ).trans (Tight.sumAssoc A B C) := by
  refine tight_trans_ext fun a s => ?_
  rw [objTight_apply]
  rcases a with (a | a) | a
  · rw [pairTight_inl S (pairTight S φ ψ) χ (Sum.inl a) s, pairTight_inl S φ ψ a s]
    exact pairTight_inl S φ (pairTight S ψ χ) a s
  · rw [pairTight_inl S (pairTight S φ ψ) χ (Sum.inr a) s, pairTight_inr S φ ψ a s]
    exact (pairTight_inr S φ (pairTight S ψ χ) (Sum.inl a) s).trans
      (congrArg Sum.inr (pairTight_inl S ψ χ a s))
  · rw [pairTight_inr S (pairTight S φ ψ) χ a s]
    exact (pairTight_inr S φ (pairTight S ψ χ) (Sum.inr a) s).trans
      (congrArg Sum.inr (pairTight_inr S ψ χ a s))

/-- The removal of an empty first summand through paired identifications. -/
theorem objTight_emptySum {X : CobBicat 0} {A : CobBicat k} (φ : Tight (timesObj S X) A) :
    (objTight S (Tight.emptySum X)).trans φ =
      (pairTight S (emptyTight S) φ).trans (Tight.emptySum A) := by
  refine tight_trans_ext fun a s => ?_
  rw [objTight_apply]
  rcases a with a | a
  · exact isEmptyElim (α := (ClosedOrientedManifold.empty 0).carrier) a
  · rw [pairTight_inr S (emptyTight S) φ a s]
    rfl

/-- The removal of an empty second summand through paired identifications. -/
theorem objTight_sumEmpty {X : CobBicat 0} {A : CobBicat k} (φ : Tight (timesObj S X) A) :
    (objTight S (Tight.sumEmpty X)).trans φ =
      (pairTight S φ (emptyTight S)).trans (Tight.sumEmpty A) := by
  refine tight_trans_ext fun a s => ?_
  rw [objTight_apply]
  rcases a with a | a
  · rw [pairTight_inl S φ (emptyTight S) a s]
    rfl
  · exact isEmptyElim (α := (ClosedOrientedManifold.empty 0).carrier) a

/-- The conjugate of a product with `S` forms a square. -/
theorem isSquare_conj {X Y : CobBicat 0} {A B : CobBicat k} (φ : Tight (timesObj S X) A)
    (ψ : Tight (timesObj S Y) B) (f : X ⟶ Y) :
    IsSquare S φ ψ f (companion φ.symm ≫ (pseudofunctor S).map f ≫ companion ψ) :=
  ⟨(λ_ _).symm ≪≫ whiskerRightIso (cancelMarks (Tight.trans_symm φ)).symm _ ≪≫ α_ _ _ _⟩

/-- The bordism of a diffeomorphism has all adjoints. -/
theorem hasAllAdjoints_companion {m : ℕ} {X Y : CobBicat m} (φ : Tight X Y) :
    HasAllAdjoints (companion φ) :=
  HasAllAdjoints.hom (Bicategory.Equivalence.mkOfAdjointifyCounit
    (cancelMarks (Tight.trans_symm φ)).symm (cancelMarks (Tight.symm_trans φ)))

set_option maxHeartbeats 1000000 in
-- comparing the cusp composites of the two bicategories unfolds the constraints
/-- **A dual pair of points times a closed manifold is a dual pair**, with all adjoints when the
given one has them. -/
theorem exists_dualPair (P : (BordismBicat 0).monoidal.DualPair) (he : HasAllAdjoints P.ev)
    (hc : HasAllAdjoints P.coev) {A B : CobBicat k} (φ : Tight (timesObj S P.left) A)
    (ψ : Tight (timesObj S P.right) B) :
    ∃ Q : (BordismBicat k).monoidal.DualPair, Q.left = A ∧ Q.right = B ∧
      HasAllAdjoints Q.ev ∧ HasAllAdjoints Q.coev := by
  let L : CobBicat 0 := P.left
  let R : CobBicat 0 := P.right
  let e : L.sum R ⟶ emptyObj 0 := P.ev
  let c : emptyObj 0 ⟶ R.sum L := P.coev
  have hev := isSquare_conj (pairTight S φ ψ) (emptyTight S) e
  have hcoev := isSquare_conj (emptyTight S) (pairTight S ψ φ) c
  let e' : A.sum B ⟶ emptyObj k :=
    companion (pairTight S φ ψ).symm ≫ (pseudofunctor S).map e ≫ companion (emptyTight S)
  let c' : emptyObj k ⟶ B.sum A :=
    companion (emptyTight S).symm ≫ (pseudofunctor S).map c ≫ companion (pairTight S ψ φ)
  have hr : IsSquare S ψ ψ
      (companion (Tight.emptySum R).symm ≫ homSum c (𝟙 R) ≫ companion (Tight.sumAssoc R L R) ≫
        homSum (𝟙 R) e ≫ companion (Tight.sumEmpty R))
      (companion (Tight.emptySum B).symm ≫ homSum c' (𝟙 B) ≫ companion (Tight.sumAssoc B A B) ≫
        homSum (𝟙 B) e' ≫ companion (Tight.sumEmpty B)) :=
    (IsSquare.of_tight (objTight_symm_trans (objTight_emptySum ψ))).comp
      ((hcoev.sum (IsSquare.id ψ)).comp ((IsSquare.of_tight (objTight_sumAssoc ψ φ ψ)).comp
        (((IsSquare.id ψ).sum hev).comp (IsSquare.of_tight (objTight_sumEmpty ψ)))))
  have hl : IsSquare S φ φ
      (companion (Tight.sumEmpty L).symm ≫ homSum (𝟙 L) c ≫
        companion (Tight.sumAssoc L R L).symm ≫ homSum e (𝟙 L) ≫ companion (Tight.emptySum L))
      (companion (Tight.sumEmpty A).symm ≫ homSum (𝟙 A) c' ≫
        companion (Tight.sumAssoc A B A).symm ≫ homSum e' (𝟙 A) ≫
          companion (Tight.emptySum A)) :=
    (IsSquare.of_tight (objTight_symm_trans (objTight_sumEmpty φ))).comp
      (((IsSquare.id φ).sum hcoev).comp
        ((IsSquare.of_tight (objTight_symm_trans (objTight_sumAssoc φ ψ φ))).comp
          ((hev.sum (IsSquare.id φ)).comp (IsSquare.of_tight (objTight_emptySum φ)))))
  obtain ⟨α⟩ := hl.nonempty_iso_id P.cuspLeft
  obtain ⟨β⟩ := hr.nonempty_iso_id P.cuspRight
  refine ⟨⟨A, B, e', c', α, β⟩, rfl, rfl, ?_, ?_⟩
  · exact (hasAllAdjoints_companion _).comp ((he.map (pseudofunctor S)).comp
      (hasAllAdjoints_companion _))
  · exact (hasAllAdjoints_companion _).comp ((hc.map (pseudofunctor S)).comp
      (hasAllAdjoints_companion _))

end HandleCalculus.ClosedFactor
