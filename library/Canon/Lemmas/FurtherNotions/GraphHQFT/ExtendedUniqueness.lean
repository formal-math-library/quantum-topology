/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.HQFT.Extended.VectorSystem
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmptyGraph
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmptySurface
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingCobordism
import Canon.Lemmas.FurtherTheory.GraphHQFT.Part
import Canon.Lemmas.FurtherTheory.HQFT.MappingCylinder
import Canon.Lemmas.FurtherNotions.GraphHQFT.SphereValue
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.CupPairing

/-!
# The surgery theory with gluing anomaly is determined by its definition

## Main results

* `DefectTQFT.isVectorSystem_of_presentations`: vectors of coloured graphs in two theories
  correspond if they follow gluings and closed graphs have the numbers of the surgery formula.
* `DefectTQFT.isIsomorphic_of_presentations`: two surgery HQFTs with gluing anomaly of a crossed
  category are isomorphic, if all coloured graphs in closed connected manifolds have surgery
  presentations.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT AlgebraicTopology
open FurtherTheory FurtherTheory.GraphHQFT FieldTheoryResults.HQFTUnique
open ShortProofs.SurgeryHQFT (isoRefl act_eq_refl unionSurface unionData IsVectorSystem)
open scoped TensorProduct Manifold

universe w w' v' v u

noncomputable section

namespace DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Every upright extended graph that fills a surface has a composite with every weighted
cobordism. -/
theorem exists_isComposite_of_weight (W : WeightedXCobordism X x) (P : W.base₀.Filling S φ)
    (hP : P.graph.IsUpright) : ∃ Q : W.base₁.Filling S φ, Q.graph.IsUpright ∧
      P.IsComposite (.ofXCobordism S φ W) Q := by
  obtain ⟨Q, hQ, h⟩ := ColouredCobordism.exists_composite (W := W.toXCobordism)
    (ExtendedXSurface.isEmpty_empty (X := X) (x := x)) P.toCobordism hP
  obtain ⟨β, hβ⟩ :=
    FieldTheoryResults.RTDefect.exists_isCupPairing (closedSurface (W.base₀.coloured S φ).toColouredSurface)
  exact ⟨⟨Q, _⟩, hQ, h, β, hβ, rfl⟩

variable {E E' : ExtendedHQFT X x k}
  {v : ∀ {M : ExtendedXSurface X x} (P : M.Filling S φ), P.graph.IsUpright → E.space M}
  {v' : ∀ {M : ExtendedXSurface X x} (P : M.Filling S φ), P.graph.IsUpright → E'.space M}

/-- Vectors that follow weighted cobordisms follow isomorphisms of extended surfaces: a mapping
cylinder is glued on. -/
theorem exists_vector_eq_act
    (hpush : ∀ (W : WeightedXCobordism X x) (P : W.base₀.Filling S φ) (hP : P.graph.IsUpright)
      (Q : W.base₁.Filling S φ) (hQ : Q.graph.IsUpright),
      P.IsComposite (.ofXCobordism S φ W) Q → v Q hQ = E.τ W (v P hP))
    (hpush' : ∀ (W : WeightedXCobordism X x) (P : W.base₀.Filling S φ) (hP : P.graph.IsUpright)
      (Q : W.base₁.Filling S φ) (hQ : Q.graph.IsUpright),
      P.IsComposite (.ofXCobordism S φ W) Q → v' Q hQ = E'.τ W (v' P hP))
    {M N : ExtendedXSurface X x} (f : M.Iso N) (P : M.Filling S φ) (hP : P.graph.IsUpright) :
    ∃ (Q : N.Filling S φ) (hQ : Q.graph.IsUpright),
      v Q hQ = E.act f (v P hP) ∧ v' Q hQ = E'.act f (v' P hP) := by
  let W : WeightedXCobordism X x :=
    ⟨mappingCylinder f.toXHomeomorph, M.lagrangian, M.isLagrangian, N.lagrangian, N.isLagrangian, 0⟩
  have hid : N.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id N.toXManifold.M)) =
      N.lagrangian := by
    rw [singularCohomologyB.map_id, Submodule.map_id]
  let e : W.base₁.Iso N := ⟨mappingCylinderEnd f.toXHomeomorph, hid⟩
  have hW : ∀ (E : ExtendedHQFT X x k) (a : E.space M), E.act e (E.τ W a) = E.act f a := by
    intro E a
    let e₁ : M.Iso W.base₁ := ⟨(mappingCylinderData f.toXHomeomorph).base₁, f.map_lagrangian⟩
    have h := LinearMap.congr_fun (E.τ_cylinder (W := W) (mappingCylinderData f.toXHomeomorph)
      (isoRefl M) e₁ rfl rfl rfl) a
    refine Eq.trans ?_ (LinearEquiv.congr_fun (E.act_comp e₁ e f fun m => rfl) a).symm
    exact congrArg (E.act e)
      ((congrArg (E.τ W) (act_eq_refl E (isoRefl M) (fun _ => rfl) a)).symm.trans h)
  -- the end of the mapping cylinder is `N`, its map given in another way
  have key : ∀ (c : C(N.toXManifold.M, X)) (hb : ∀ p ∈ N.toXManifold.basepoints, c p = x)
      (_ : c = N.toXManifold.charMap) (hL),
      let N' : ExtendedXSurface X x :=
        ⟨⟨N.toXManifold.toPointedClosedManifold, c, hb⟩, N.lagrangian, hL⟩
      ∀ (e : N'.Iso N) (_ : ∀ m, e.toXHomeomorph.toDiffeomorph m = m) (Q : N'.Filling S φ)
        (hQ : Q.graph.IsUpright),
      ∃ (Q' : N.Filling S φ) (hQ' : Q'.graph.IsUpright),
        v Q' hQ' = E.act e (v Q hQ) ∧ v' Q' hQ' = E'.act e (v' Q hQ) := by
    rintro _ hb rfl hL _ e he Q hQ
    exact ⟨Q, hQ, (act_eq_refl E e he _).symm, (act_eq_refl E' e he _).symm⟩
  obtain ⟨Q, hQ, h⟩ := exists_isComposite_of_weight W P hP
  obtain ⟨Q', hQ', h₁, h₂⟩ := key W.toXCobordism.xBase₁.charMap
    W.toXCobordism.xBase₁.charMap_basepoint
    (ContinuousMap.ext fun m => (e.toXHomeomorph.charMap_comp m).symm) N.isLagrangian e
    (fun _ => rfl) Q hQ
  exact ⟨Q', hQ', h₁.trans ((congrArg (E.act e) (hpush W P hP Q hQ h)).trans (hW E _)),
    h₂.trans ((congrArg (E'.act e) (hpush' W P hP Q hQ h)).trans (hW E' _))⟩

open ExtendedXSurface

/-- The scalar that vectors of extended graphs give for a coloured graph with a weight in a closed
manifold. -/
def graphScalar
    (v : ∀ {M : ExtendedXSurface X x} (P : M.Filling S φ), P.graph.IsUpright → E.space M)
    (P : ColouredFilling S φ (empty X x).toXManifold) (n : ℤ) : k :=
  E.unitIso (empty X x) isEmpty_empty
    (v (M := empty X x) ⟨P.cobordism isEmpty_empty, n⟩ P.isFilling.2)

/-- The scalar of an extended graph from the empty surface to itself. -/
theorem graphScalar_filling (P : (empty X x).Filling S φ) (hP : P.graph.IsUpright) :
    graphScalar v (P.filling isEmpty_empty hP) P.weight =
      E.unitIso (empty X x) isEmpty_empty (v P hP) := by
  have key : ∀ {P P' : (empty X x).Filling S φ}, P = P' → ∀ hP hP', v P hP = v P' hP' := by
    rintro P _ rfl _ _
    rfl
  exact congrArg _ (key (congrArg (ExtendedColouredXGraph.mk · P.weight)
    (P.toCobordism.cobordism_filling _ hP)) _ _)

/-- It is multiplicative under disjoint unions, if the vectors are. -/
theorem graphScalar_joined
    (hunion : ∀ {M N L : ExtendedXSurface X x} (U : M.DisjointUnion N L) (P : M.Filling S φ)
      (hP : P.graph.IsUpright) (P' : N.Filling S φ) (hP' : P'.graph.IsUpright)
      (Q : L.Filling S φ) (hQ : Q.graph.IsUpright), ExtendedColouredXGraph.IsUnion U P P' Q →
        E.tensorIso U (v Q hQ) = v P hP ⊗ₜ v P' hP')
    {P P' Q : ColouredFilling S φ (empty X x).toXManifold} {U}
    (D : ColouredFilling.Joined U P P' Q) (n n' : ℤ) :
    graphScalar v Q (n + n') = graphScalar v P n * graphScalar v P' n' := by
  let U' : (empty X x).DisjointUnion (empty X x) (empty X x) := ⟨U,
    have : Subsingleton (singularCohomologyB ℝ (empty X x).toXManifold.M ℝ 1) :=
      have := isEmpty_empty (X := X) (x := x)
      singularCohomologyB.subsingleton_of_isEmpty ℝ ℝ 1
    Subsingleton.elim _ _⟩
  refine Eq.trans ?_ (ShortProofs.SurgeryHQFT.unitIso_tensorIso_symm E U' isEmpty_empty
    isEmpty_empty isEmpty_empty _ _)
  refine congrArg (E.unitIso (empty X x) isEmpty_empty) ((E.tensorIso U').eq_symm_apply.2 ?_)
  exact hunion U' ⟨P.cobordism isEmpty_empty, n⟩ P.isFilling.2 ⟨P'.cobordism isEmpty_empty, n'⟩
    P'.isFilling.2 ⟨Q.cobordism isEmpty_empty, n + n'⟩ Q.isFilling.2
    ⟨⟨.ofXManifold U, .ofXManifold U, fun _ => rfl, fun _ => rfl, ⟨D.disjointUnion _ _ _ _⟩⟩, rfl⟩

/-- Vectors that respect disjoint unions have the same values on all closed graphs if they have the
same values on the connected ones, not all zero. -/
theorem graphScalar_eq
    (hunion : ∀ {M N L : ExtendedXSurface X x} (U : M.DisjointUnion N L) (P : M.Filling S φ)
      (hP : P.graph.IsUpright) (P' : N.Filling S φ) (hP' : P'.graph.IsUpright)
      (Q : L.Filling S φ) (hQ : Q.graph.IsUpright), ExtendedColouredXGraph.IsUnion U P P' Q →
        E.tensorIso U (v Q hQ) = v P hP ⊗ₜ v P' hP')
    (hunion' : ∀ {M N L : ExtendedXSurface X x} (U : M.DisjointUnion N L) (P : M.Filling S φ)
      (hP : P.graph.IsUpright) (P' : N.Filling S φ) (hP' : P'.graph.IsUpright)
      (Q : L.Filling S φ) (hQ : Q.graph.IsUpright), ExtendedColouredXGraph.IsUnion U P P' Q →
        E'.tensorIso U (v' Q hQ) = v' P hP ⊗ₜ v' P' hP')
    (hc : ∀ (P : ColouredFilling S φ (empty X x).toXManifold) (n : ℤ), ConnectedSpace P.space.W →
      graphScalar v P n = graphScalar v' P n)
    {R : ColouredFilling S φ (empty X x).toXManifold} (hR : ConnectedSpace R.space.W)
    (h0 : graphScalar v R 0 ≠ 0) (P : ColouredFilling S φ (empty X x).toXManifold) (n : ℤ) :
    graphScalar v P n = graphScalar v' P n := by
  have h : IsEmpty (empty X x).toXManifold.M := isEmpty_empty
  induction hn : Nat.card (ConnectedComponents P.space.W) using Nat.strong_induction_on
    generalizing P n with | _ c ih
  subst hn
  rcases isEmpty_or_nonempty P.space.W with hW | hW
  · obtain ⟨D⟩ := R.nonempty_joined_of_isEmpty P h hW
    refine mul_left_cancel₀ h0 ((graphScalar_joined hunion D 0 n).symm.trans ((hc R _ hR).trans ?_))
    rw [graphScalar_joined hunion' D, hc R 0 hR]
  by_cases hconn : ConnectedSpace P.space.W
  · exact hc P n hconn
  obtain ⟨P₁, P₂, hc₁, hc₂, ⟨D⟩⟩ := P.exists_split h hW hconn
  have h₁ := graphScalar_joined hunion D n 0
  have h₂ := graphScalar_joined hunion' D n 0
  rw [add_zero] at h₁ h₂
  rw [h₁, h₂, ih _ hc₁ P₁ n rfl, ih _ hc₂ P₂ 0 rfl]

variable [PivotalCategoryB C] {D : k}

/-- **Vectors of coloured graphs in two theories correspond** if they follow cobordisms and disjoint
unions and have the numbers of the surgery formula, provided that all coloured graphs in closed
connected manifolds have surgery presentations. -/
theorem isVectorSystem_of_presentations [IsAlgClosed k]
    (hQ : ∀ P : (empty X x).Filling S φ, P.graph.IsUpright → ConnectedSpace P.space.W →
      ∃ Q : SurgeryPresentation P.toXGraph, Nonempty (Q.Drawing φ))
    (hC : S.IsGModular) (hD : IsNeutralRank S D)
    (hpush : ∀ (W : WeightedXCobordism X x) (P : W.base₀.Filling S φ) (hP : P.graph.IsUpright)
      (Q : W.base₁.Filling S φ) (hQ : Q.graph.IsUpright),
      P.IsComposite (.ofXCobordism S φ W) Q → v Q hQ = E.τ W (v P hP))
    (hpush' : ∀ (W : WeightedXCobordism X x) (P : W.base₀.Filling S φ) (hP : P.graph.IsUpright)
      (Q : W.base₁.Filling S φ) (hQ : Q.graph.IsUpright),
      P.IsComposite (.ofXCobordism S φ W) Q → v' Q hQ = E'.τ W (v' P hP))
    (hunion : ∀ {M N L : ExtendedXSurface X x} (U : M.DisjointUnion N L) (P : M.Filling S φ)
      (hP : P.graph.IsUpright) (P' : N.Filling S φ) (hP' : P'.graph.IsUpright)
      (Q : L.Filling S φ) (hQ : Q.graph.IsUpright), ExtendedColouredXGraph.IsUnion U P P' Q →
        E.tensorIso U (v Q hQ) = v P hP ⊗ₜ v P' hP')
    (hunion' : ∀ {M N L : ExtendedXSurface X x} (U : M.DisjointUnion N L) (P : M.Filling S φ)
      (hP : P.graph.IsUpright) (P' : N.Filling S φ) (hP' : P'.graph.IsUpright)
      (Q : L.Filling S φ) (hQ : Q.graph.IsUpright), ExtendedColouredXGraph.IsUnion U P P' Q →
        E'.tensorIso U (v' Q hQ) = v' P hP ⊗ₜ v' P' hP')
    (hclosed : ∀ (P : (empty X x).Filling S φ) (hP : P.graph.IsUpright)
      (Q : SurgeryPresentation P.toXGraph) (T : Q.Drawing φ) (N : G → ℕ) (J : ∀ a, Fin (N a) → C)
      (hJ : S.grading.IsRepresentativeSet k N J),
      E.unitIso (empty X x) isEmpty_empty (v P hP) = P.surgeryValue Q T hC ⟨D, hD⟩ hJ)
    (hclosed' : ∀ (P : (empty X x).Filling S φ) (hP : P.graph.IsUpright)
      (Q : SurgeryPresentation P.toXGraph) (T : Q.Drawing φ) (N : G → ℕ) (J : ∀ a, Fin (N a) → C)
      (hJ : S.grading.IsRepresentativeSet k N J),
      E'.unitIso (empty X x) isEmpty_empty (v' P hP) = P.surgeryValue Q T hC ⟨D, hD⟩ hJ) :
    IsVectorSystem (I := Σ M : ExtendedXSurface X x, {P : M.Filling S φ // P.graph.IsUpright})
      (fun i => i.1) (fun i => v i.2.1 i.2.2) fun i => v' i.2.1 i.2.2 := by
  obtain ⟨N, J, hJ⟩ := hC.isModularGraded.isFusionGraded.exists_representativeSet
  have hc : ∀ (P : ColouredFilling S φ (empty X x).toXManifold) (n : ℤ), ConnectedSpace P.space.W →
      graphScalar v P n = graphScalar v' P n := by
    intro P n hP
    obtain ⟨Q, ⟨T⟩⟩ := hQ ⟨P.cobordism isEmpty_empty, n⟩ P.isFilling.2 hP
    exact (hclosed _ P.isFilling.2 Q T N J hJ).trans (hclosed' _ P.isFilling.2 Q T N J hJ).symm
  -- the sphere
  let f : (empty X x).toXManifold.XHomeomorph (SphereCobordism.xCobordism x).xBase₀ :=
    FieldTheoryResults.SurgeryHQFT.emptyHomeo _ _ isEmpty_empty
      (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))
  let R : GraphHQFT.Filling S φ (empty X x).toXManifold :=
    .ofXCobordism S φ (SphereCobordism.xCobordism x) f f
  have hR : R.graph.IsUpright := isUpright_ofXCobordism _
  have h0 : graphScalar v (R.filling isEmpty_empty hR) 0 ≠ 0 := by
    refine ne_of_eq_of_ne ((graphScalar_filling ⟨R, 0⟩ hR).trans ((hclosed ⟨R, 0⟩ hR _
      (PlainPresentation.sphere φ).drawing N J hJ).trans (surgeryValue_sphere hC hD hJ f 0))) ?_
    rw [zpow_zero, one_mul]
    exact inv_ne_zero (hD.ne_zero hC hJ)
  have hclosed₀ := graphScalar_eq hunion hunion' hc (R := R.filling isEmpty_empty hR)
    (FieldTheoryResults.SurgeryHQFT.connectedSpace_sphereCobordism x) h0
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨M, P, hP⟩ W f
    obtain ⟨P', hP', h, h'⟩ := exists_vector_eq_act hpush hpush' f P hP
    obtain ⟨Q, hQ, hW⟩ := exists_isComposite_of_weight W P' hP'
    refine ⟨⟨W.base₁, Q, hQ⟩, isoRefl _, ?_, ?_⟩
    · rw [act_eq_refl E _ fun _ => rfl, ← h]
      exact hpush W P' hP' Q hQ hW
    · rw [act_eq_refl E' _ fun _ => rfl, ← h']
      exact hpush' W P' hP' Q hQ hW
  · rintro ⟨M, P, hP⟩ ⟨M', P', hP'⟩
    let U := (sumCobordismUnion M.toXManifold.cylinderCobordism
      M'.toXManifold.cylinderCobordism).base₀
    let U₀ := emptyUnion (isEmpty_empty (X := X) (x := x)) (isEmpty_empty (X := X) (x := x))
      (isEmpty_empty (X := X) (x := x))
    obtain ⟨Q, hQ, h⟩ := ColouredCobordism.exists_disjointUnion isEmpty_empty isEmpty_empty
      isEmpty_empty (.ofXManifold U₀) U P.toCobordism hP P'.toCobordism hP'
    have h' : ExtendedColouredXGraph.IsUnion (unionData M M' U) P P'
        ⟨Q, P.weight + P'.weight⟩ :=
      ⟨⟨_, _, fun _ => rfl, fun _ => rfl, h⟩, rfl⟩
    exact ⟨⟨unionSurface M M' U, _, hQ⟩, unionData M M' U, hunion _ P hP P' hP' _ hQ h',
      hunion' _ P hP P' hP' _ hQ h'⟩
  · rintro ⟨M, P, hP⟩ h
    let e := ExtendedXSurface.emptyIso M (empty X x) h isEmpty_empty
    obtain ⟨Q, hQ, h₁, h₂⟩ := exists_vector_eq_act hpush hpush' e P hP
    rw [← ShortProofs.SurgeryHQFT.unitIso_act E e h isEmpty_empty,
      ← ShortProofs.SurgeryHQFT.unitIso_act E' e h isEmpty_empty, ← h₁, ← h₂,
      ← graphScalar_filling Q hQ, ← graphScalar_filling Q hQ]
    exact hclosed₀ _ _

/-- **Two surgery HQFTs with gluing anomaly of a crossed category are isomorphic**, if all coloured
graphs in closed connected manifolds have surgery presentations. -/
theorem isIsomorphic_of_presentations [IsAlgClosed k]
    (hQ : ∀ P : (empty X x).Filling S φ, P.graph.IsUpright → ConnectedSpace P.space.W →
      ∃ Q : SurgeryPresentation P.toXGraph, Nonempty (Q.Drawing φ))
    (hE : IsSurgeryExtendedHQFT S D φ E) (hE' : IsSurgeryExtendedHQFT S D φ E') :
    E.IsIsomorphic E' := by
  obtain ⟨-, hC, hD, v, hspan, hpush, hunion, hclosed⟩ := hE
  obtain ⟨-, _, _, v', hspan', hpush', hunion', hclosed'⟩ := hE'
  have hI := isVectorSystem_of_presentations hQ hC hD hpush hpush' hunion hunion' hclosed hclosed'
  refine hI.isIsomorphic (fun M => ?_) fun M => ?_
  · refine le_antisymm le_top ((hspan M).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨⟨M, P, hP⟩, isoRefl M, (act_eq_refl E _ (fun _ => rfl) _).symm⟩
  · refine le_antisymm le_top ((hspan' M).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨⟨M, P, hP⟩, isoRefl M, (act_eq_refl E' _ (fun _ => rfl) _).symm⟩

end DefectTQFT

end
