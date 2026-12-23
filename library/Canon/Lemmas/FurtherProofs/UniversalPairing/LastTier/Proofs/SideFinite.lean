/-
Finitely many marks of a part of the unions of two manifolds.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.FinitePieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SideUnion

/-!
# Finitely many marks of a part

The marks of a part of a union are finitely many up to conjugation in the group of the part, if the
points of the group of the union are finitely many up to conjugation.  To see this, let both parts
be the same manifold.  The orbit of a mark is a function of the marks of both parts, and it agrees
on the seam, so it is a function of the points of the group of the union.  Points that are conjugate
have the same value.

## Main results

* `UniversalPairing.IsMarkedUnion.finite_orbits`: the marks of the two halves of a space.
* `UniversalPairing.finite_sideMarks`: the marks of a manifold with boundary.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB Manifold Topology MulAction FundamentalGroup FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

section Space

variable {Y S X : Type} [TopologicalSpace Y] [TopologicalSpace S] [TopologicalSpace X]
  {f g : C(Y, X)} {σ : C(S, Y)} {hσ : ∀ s, f (σ s) = g (σ s)} {C : Type} {K : Type*}
  {P : GroupPoints C} {y : Y} {r : K → S} {p : ∀ k, Path y (σ (r k))} {W : Type}
  [MulAction (FundamentalGroup Y y) W] {M : K → Type} {n : ∀ k, M k → W}
  {μ : W → P.Pt (FundamentalGroup X (f y))} {ν : W → P.Pt (FundamentalGroup X (g y))}

/-- **Finitely many marks of a half.**  A space is the union of two copies of one part with the same
marks.  If the points of its group are finitely many up to conjugation, so are the marks. -/
theorem IsMarkedUnion.finite_orbits [PathConnectedSpace X] [PathConnectedSpace Y] [Nonempty K]
    (H : IsMarkedUnion hσ P p p n n μ ν) (hcol : ∀ w, P.col (ν w) = P.col (μ w))
    (hT : (seamGraph (range f) (range g) (f y)).IsTree) (hf : IsEmbedding f) (hg : IsEmbedding g)
    (hfg : range f ∩ range g ⊆ range (f ∘ σ)) (hr : ∀ s, ∃ k, Joined (r k) s)
    (hfin : P.IsFiniteAt (FundamentalGroup X (f y))) :
    Finite (orbitRel.Quotient (FundamentalGroup Y y) W) := by
  obtain ⟨F, hF, hF'⟩ := hfin
  let _ : MulAction PUnit (orbitRel.Quotient (FundamentalGroup Y y) W) :=
    { smul := fun _ o => o
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  let c : orbitRel.Quotient (FundamentalGroup Y y) W → C := Quotient.lift (P.col ∘ μ) (by
    rintro _ w ⟨x, rfl⟩
    exact (congrArg P.col (H.left_smul x w)).trans (P.col_map _ _))
  let ρ : PathTransport X PUnit := ⟨fun _ => 1, fun _ _ => rfl, fun _ => rfl⟩
  have hsmul : ∀ (x : FundamentalGroup Y y) (w : W), (⟦x • w⟧ : orbitRel.Quotient _ W) = ⟦w⟧ :=
    fun x w => Quotient.sound ⟨x, rfl⟩
  obtain ⟨F₀, h1, -⟩ := H.exists_spaceMap hσ hT hf hg hfg hr (ρ := ρ) (c := c) (fun _ _ => rfl)
    (φ := Quotient.mk _) (ψ := Quotient.mk _) hsmul hsmul (fun _ => rfl) (fun w => (hcol w).symm)
    fun _ _ => rfl
  have := (hF.image (F₀.toFun (f y))).to_subtype
  refine .of_surjective (fun o : F₀.toFun (f y) '' F => o.1) fun o => ?_
  induction o using Quotient.inductionOn with
  | _ w =>
    obtain ⟨x, hx⟩ := hF' (μ w)
    exact ⟨⟨_, _, hx, rfl⟩, (F₀.map_conj x _).trans (h1 w)⟩

end Space

/-- **Finitely many marks of a part** of the unions of two manifolds. -/
theorem finite_sideMarks {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S}
    [Nonempty S.carrier] [∀ x, ConnectedSpace (A x).carrier] {a : ∀ x, (A x).carrier}
    (hA : MarksAgree A)
    (hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s))
    (hT : ∀ {x y a' b' X i j} (h : (A x).IsUnionAlong (A y) a' b' X i j),
      IsTiedTree (FundamentalGroup X.carrier (unionLeft h (a x)))
        (seamGraph (range (unionLeft h)) (range (unionRight h)) (unionLeft h (a x))))
    (htf : ∀ {x y a' b' X i j} (h : (A x).IsUnionAlong (A y) a' b' X i j)
      (γ : FundamentalGroup X.carrier (unionLeft h (a x))), IsOfFinOrder γ → γ = 1)
    (hfin : ∀ {x y a' b' X i j} (h : (A x).IsUnionAlong (A y) a' b' X i j),
      marks.IsFiniteAt (FundamentalGroup X.carrier (unionLeft h (a x)))) (x : Bool) :
    Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x)) := by
  obtain ⟨X, a', b', i, j, h⟩ := SigmaManifold.exists_isUnion (A x) (A x)
  have := fun x => ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) (A x).carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) S.carrier
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : ∀ x, PathConnectedSpace (A x).carrier := fun x =>
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : ConnectedSpace X.carrier := connectedSpace_union ⟨a', b', i, j, h⟩
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : Nonempty (ConnectedComponents S.carrier) := ‹Nonempty S.carrier›.map (↑)
  have hcol : ∀ {X : ClosedOrientedManifold 3} {i : C((A x).carrier, X.carrier)}
      (hi : IsPart A x i) (t : sideMarks a x), marks.col (sideMark hA hi t) = t.1.colour :=
    fun hi t =>
    (Mark.colour_toFootprint _).symm.trans (congrArg Footprint.colour (footprint_sideMark hA hi t))
  refine (isMarkedUnion_sideMarks h (fun x k => PathConnectedSpace.somePath _ _) (hinj := hinj)
    (hT h) (htf h)).finite_orbits (fun t => (hcol _ t).trans (hcol _ t).symm) (hT h).isTree
    (h.2.2.1.continuous.isClosedEmbedding h.2.2.2.2.1).isEmbedding
    (h.2.2.2.1.continuous.isClosedEmbedding h.2.2.2.2.2.1).isEmbedding ?_ (fun s => ?_) (hfin h)
  · rintro _ ⟨⟨x, rfl⟩, y, hy⟩
    obtain ⟨s, rfl, -⟩ := (h.2.2.2.2.2.2.2.1 _ _).1 hy.symm
    exact ⟨s, rfl⟩
  · exact ⟨s, (connectedComponent_eq_iff_joined _ _).1
      (ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq (s : ConnectedComponents S.carrier)))⟩

end UniversalPairing
