/-
Surgery theories that forget the extension data.
-/
import Canon.DefectTQFT.HQFT.Surgery.Theory
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Surfaces
import Canon.Lemmas.FurtherTheory.GraphHQFT.CanonicalRank
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingCobordism
import Canon.Lemmas.Links2.ExtendedSurface.Lagrangian
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.CupPairing

/-!
# Surgery theories that forget the extension data

A surgery theory with gluing anomaly of an anomaly free category, whose maps do not depend on
Lagrangian subspaces and weights, is the surgery HQFT of this category.

## Main results

* `DefectTQFT.isLagrangianB_map`: Lagrangian subspaces along X-homeomorphisms.
* `DefectTQFT.surgeryValue_eq_sum_colours`: in an anomaly free category the surgery formula is the
  one of Turaev and Virelizier.
* `DefectTQFT.isSurgeryHQFT_of_isSurgeryExtendedHQFT`: a surgery theory of an anomaly free category
  that forgets the extension data is a surgery HQFT.
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HQFT
open AlgebraicTopology FurtherTheory FurtherTheory.GraphHQFT
open scoped TensorProduct Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- Lagrangian subspaces pull back along X-homeomorphisms. -/
theorem isLagrangianB_map {M N : XManifold.{0} X x 2} (e : M.XHomeomorph N)
    {L : Submodule ℝ (singularCohomologyB ℝ N.M ℝ 1)}
    (hL : (toClosedSurface N).IsLagrangianB L) :
    (toClosedSurface M).IsLagrangianB (L.map (singularCohomologyB.map ℝ ℝ 1
      ⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩)) :=
  (congrArg (toClosedSurface M).IsLagrangianB
    (ShortProofs.SurgeryHQFT.map_diffeomorph_eq_comap e.toDiffeomorph L)).mpr
      (ShortProofs.SurgeryHQFT.isLagrangianB_comap_xHomeomorph e.symm hL)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A composite of coloured graphs is one of extended graphs, whatever the extension data of the two
graphs are: the cobordism can be given the weight that is needed. -/
theorem exists_isComposite {W : XCobordism.{0} X x 2} {P : GraphHQFT.Filling S φ W.xBase₀}
    {Q : GraphHQFT.Filling S φ W.xBase₁}
    (h : Nonempty (P.Composite (.ofXCobordism S φ W (.refl _) (.refl _)) Q)) {L₀ L₁}
    (hL₀ : (toClosedSurface W.xBase₀).IsLagrangianB L₀)
    (hL₁ : (toClosedSurface W.xBase₁).IsLagrangianB L₁) (n m : ℤ) :
    ∃ l : ℤ, ExtendedColouredXGraph.IsComposite
      (L := (ExtendedXSurface.empty X x).coloured S φ)
      (M := (ExtendedXSurface.mk W.xBase₀ L₀ hL₀).coloured S φ)
      (N := (ExtendedXSurface.mk W.xBase₁ L₁ hL₁).coloured S φ) ⟨P, n⟩
      (.ofXCobordism S φ ⟨W, L₀, hL₀, L₁, hL₁, l⟩) ⟨Q, m⟩ := by
  let L : ExtendedColouredSurface S φ := (ExtendedXSurface.empty X x).coloured S φ
  let M : ExtendedColouredSurface S φ := (ExtendedXSurface.mk W.xBase₀ L₀ hL₀).coloured S φ
  let N : ExtendedColouredSurface S φ := (ExtendedXSurface.mk W.xBase₁ L₁ hL₁).coloured S φ
  have key : ∀ z : ℤ, ∃ l, m = n + l - z := fun z => ⟨m - n + z, by ring⟩
  let P' : ExtendedColouredXGraph L M := ⟨P, n⟩
  let R' : ExtendedColouredXGraph M N := .ofXCobordism S φ ⟨W, L₀, hL₀, L₁, hL₁, 0⟩
  obtain ⟨β, hβ⟩ := FieldTheoryResults.RTDefect.exists_isCupPairing (closedSurface M.toColouredSurface)
  obtain ⟨l, hl⟩ := key (β.maslovIndexB
    ((L.lagrangian.comap (ExtendedColouredXGraph.restrict P'.source)).map
      (ExtendedColouredXGraph.restrict P'.target)) M.lagrangian
    ((N.lagrangian.comap (ExtendedColouredXGraph.restrict R'.target)).map
      (ExtendedColouredXGraph.restrict R'.source)))
  exact ⟨l, h, β, hβ, hl⟩

variable {H : HQFT.{0} X x 2 k}

section Independence

variable {v : ∀ {M : ExtendedXSurface X x} (P : M.Filling S φ), P.graph.IsUpright →
    H.space M.toXManifold}
  (hpush : ∀ (W : WeightedXCobordism X x) (P : W.base₀.Filling S φ) (hP : P.graph.IsUpright)
    (Q : W.base₁.Filling S φ) (hQ : Q.graph.IsUpright),
    P.IsComposite (.ofXCobordism S φ W) Q → v Q hQ = H.τ W.toXCobordism (v P hP))

include hpush

/-- Vectors that follow weighted cobordisms in a theory that forgets the weights follow all
cobordisms. -/
theorem vector_eq_of_composite {W : XCobordism.{0} X x 2} {P : GraphHQFT.Filling S φ W.xBase₀}
    (hP : P.graph.IsUpright) {Q : GraphHQFT.Filling S φ W.xBase₁} (hQ : Q.graph.IsUpright)
    (h : Nonempty (P.Composite (.ofXCobordism S φ W (.refl _) (.refl _)) Q)) {L₀ L₁}
    (hL₀ : (toClosedSurface W.xBase₀).IsLagrangianB L₀)
    (hL₁ : (toClosedSurface W.xBase₁).IsLagrangianB L₁) (n m : ℤ) :
    v (M := ⟨W.xBase₁, L₁, hL₁⟩) ⟨Q, m⟩ hQ =
      H.τ W (v (M := ⟨W.xBase₀, L₀, hL₀⟩) ⟨P, n⟩ hP) := by
  obtain ⟨l, h⟩ := exists_isComposite h hL₀ hL₁ n m
  exact hpush ⟨W, L₀, hL₀, L₁, hL₁, l⟩ ⟨P, n⟩ hP ⟨Q, m⟩ hQ h

/-- These vectors do not depend on the extension data of the graphs. -/
theorem vector_eq {N : XManifold.{0} X x 2} (P : GraphHQFT.Filling S φ N) (hP : P.graph.IsUpright)
    {L L'} (hL : (toClosedSurface N).IsLagrangianB L) (hL' : (toClosedSurface N).IsLagrangianB L')
    (n n' : ℤ) : v (M := ⟨N, L, hL⟩) ⟨P, n⟩ hP = v (M := ⟨N, L', hL'⟩) ⟨P, n'⟩ hP := by
  obtain ⟨Q, hQ, h⟩ := ColouredCobordism.exists_composite (W := N.cylinderCobordism)
    (ExtendedXSurface.isEmpty_empty (X := X) (x := x)) P hP
  have hτ := FieldTheoryResults.HQFTUnique.τ_cylinderCobordism H N
  obtain ⟨K, hK⟩ := Published2.ExtendedSurface.exists_isLagrangianB (toClosedSurface N)
  exact (hτ _).symm.trans (((vector_eq_of_composite hpush hP hQ h hL hK n 0).symm.trans
    (vector_eq_of_composite hpush hP hQ h hL' hK n' 0)).trans (hτ _))

end Independence

variable [PivotalCategoryB C] {D : k}

/-- In an anomaly free category the surgery formula with anomaly for the canonical rank is the one
without. -/
theorem surgeryValue_eq {P : ((ExtendedXSurface.empty X x).Filling S φ)}
    (Q : SurgeryPresentation P.toXGraph) (T : Q.Drawing φ) (hC : S.IsGModular)
    (hS : IsAnomalyFree S) (h0 : hS.canonicalRank ≠ 0) (hD : IsNeutralRank S hS.canonicalRank)
    {N : G → ℕ} {J : ∀ a, Fin (N a) → C} (hJ : S.grading.IsRepresentativeSet k N J) :
    P.surgeryValue Q T hC ⟨_, hD⟩ hJ = Q.value T hS hJ := by
  unfold ExtendedColouredXGraph.surgeryValue
  rw [hS.neutralGaussSum_eq_canonicalRank (hJ.isRepresentativeSimples 1) false, div_self h0,
    one_zpow, one_mul]
  rfl

/-- **The surgery formula of Turaev and Virelizier.** In an anomaly free category the surgery
formula with anomaly for the canonical rank `Δ` is `Δ ^ (-n - 1) ∑_λ (∏ dim λ(i)) F(Ω̄^λ)`, where
`n` is the number of components of the link and `λ` runs over their colours. -/
theorem surgeryValue_eq_sum_colours {P : ((ExtendedXSurface.empty X x).Filling S φ)}
    (Q : SurgeryPresentation P.toXGraph) (T : Q.Drawing φ) (hC : S.IsGModular)
    (hS : IsAnomalyFree S) (h0 : hS.canonicalRank ≠ 0) (hD : IsNeutralRank S hS.canonicalRank)
    {N : G → ℕ} {J : ∀ a, Fin (N a) → C} (hJ : S.grading.IsRepresentativeSet k N J) :
    P.surgeryValue Q T hC ⟨_, hD⟩ hJ = hS.canonicalRank ^ (-(Q.components : ℤ) - 1) *
      ∑ l : ∀ i, Fin (N (Q.linkDegree φ T.linkTrack i)),
        (∏ i, PivotalCategoryB.scalarDim k (J _ (l i))) * endScalar k
          (Q.graphValue T (fun i => J _ (l i)) hC.2.2.1 fun i => hJ.mem _ (l i)) :=
  surgeryValue_eq Q T hC hS h0 hD hJ

/-- A surgery theory with anomaly of an anomaly free category that forgets the extension data is a
surgery theory. -/
theorem isSurgeryHQFT_of_isSurgeryExtendedHQFT (hS : IsAnomalyFree S) (h0 : hS.canonicalRank ≠ 0)
    (hE : IsSurgeryExtendedHQFT S hS.canonicalRank φ (ExtendedHQFT.ofHQFT H)) :
    IsSurgeryHQFT S hS.canonicalRank φ H := by
  obtain ⟨hX, hC, hD, v, hspan, hpush, hunion, hclosed⟩ := hE
  choose L hL using fun M : XManifold.{0} X x 2 =>
    Published2.ExtendedSurface.exists_isLagrangianB (toClosedSurface M)
  refine ⟨hX, hS, rfl, fun {M} P hP => v (M := ⟨M, L M, hL M⟩) ⟨P, 0⟩ hP, fun M => ?_, ?_, ?_, ?_⟩
  · refine le_antisymm le_top ((hspan ⟨M, L M, hL M⟩).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨P.toCobordism, hP, vector_eq hpush P.toCobordism hP _ _ _ _⟩
  · exact fun W P hP Q hQ h => vector_eq_of_composite hpush hP hQ h _ _ _ _
  · rintro M N K U P hP P' hP' Q hQ ⟨U₀, h⟩
    have h₁ := hunion (M := ⟨M, L M, hL M⟩) (N := ⟨N, L N, hL N⟩)
      (L := ⟨K, _, ShortProofs.SurgeryHQFT.isLagrangianB_union ⟨M, L M, hL M⟩ ⟨N, L N, hL N⟩ K U⟩)
      ⟨U, rfl⟩ ⟨P, 0⟩ hP ⟨P', 0⟩ hP' ⟨Q, 0⟩ hQ
      ⟨⟨U₀, _, fun _ => rfl, fun _ => rfl, h⟩, (add_zero 0).symm⟩
    exact (congrArg (H.tensorIso U) (vector_eq hpush Q hQ _ _ _ _)).trans h₁
  · intro P hP Q T N J hJ
    exact (congrArg (H.unitIso (Model.emptyX X x 2) inferInstance) (vector_eq hpush P hP
      (hL _) (ExtendedXSurface.empty X x).isLagrangian 0 0)).trans
        ((hclosed ⟨P, 0⟩ hP Q T N J hJ).trans (surgeryValue_eq (P := ⟨P, 0⟩) Q T hC hS h0 hD hJ))

end DefectTQFT

end
