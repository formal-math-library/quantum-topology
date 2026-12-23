import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.InitialFibreObject
import Canon.Lemmas.LanglandsStatement.ZeroSatakeFixtures

/-!
# A map that preserves colimits takes zero to zero

A map from representations to the half-twisted crystals over the operators that preserves colimits
over each tuple takes the zero sections, which are initial, to initial objects, so to sections
that are equivalent to zero.

## Main results

* `LanglandsSpectral.exists_zero_homotopy_satake`
-/

universe u

open CategoryTheory Limits Opposite Simplicial AlgebraicGeometry DerivedGeometry InfinityCat
  ClassicalLanglands MonoidalCategory CartesianMonoidalCategory LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {BG : Prestack k}

/-- The zero modules on the local Hecke spaces are half-twisted. -/
theorem zeroFamily_mem_automorphicFamily (σ₀ : ComposableArrows FactorisationOperad.{u + 1} 0) :
    (zeroFamily (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (pullback.snd _ _)).app (op ⦋0⦌) σ₀ ∈
        (automorphicFamily k H X).obj (op ⦋0⦌) :=
  (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 (ZeroSatakeFixtures.isHalfTwisted_zero σ₀)

/-- **A map that preserves colimits takes zero to a section equivalent to zero.** -/
theorem exists_zero_homotopy_satake
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    (σ₀ : ComposableArrows FactorisationOperad.{u + 1} 0)
    {s : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (constantChain σ₀ 0) ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection (pullback.fst (automorphicPoints.toAlgebras k H X)
        (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (pullback.snd _ _) (moduleFamilyProj k)
        (constantChain σ₀ 0) s)
    (h : (S ≫ (automorphicFamily k H X).ι).app (op ⦋0⦌)
      ((zeroFamily (pullback.fst (representationPoints.toAlgebras X BG) (toAnimated k) ≫
        representationPoints.toOperation X BG) (pullback.snd _ _)).app (op ⦋0⦌) σ₀) =
      ⟨constantChain σ₀ 0, s, hs⟩) :
    ∃ g : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (constantChain σ₀ 0) ⊗ Δ[1] ⟶ moduleFamily k,
      g ≫ moduleFamilyProj k = fst _ _ ≫ partPoints.base _ (pullback.snd _ _) (constantChain σ₀ 0) ∧
      SSet.ι₀ ≫ g = partPoints.base _ (pullback.snd _ _) (constantChain σ₀ 0) ≫ zeroTuples k ∧
      SSet.ι₁ ≫ g = s ∧
      ∀ c, IsCoCartesianEdge (moduleFamilyProj k)
        (g.app _ ((partPoints _ (constantChain σ₀ 0)).σ 0 c,
          SSet.stdSimplex.objEquiv.symm (𝟙 _))) := by
  let ωR := pullback.fst (representationPoints.toAlgebras X BG) (toAnimated k) ≫
    representationPoints.toOperation X BG
  let βR := pullback.snd (representationPoints.toAlgebras X BG) (toAnimated k)
  let pR := representationFamily.proj X BG
  let σ : (nerve FactorisationOperad.{u + 1}) _⦋0⦌ := σ₀
  have := (isCoCartesianFibration_representationFamily X BG).1
  have : SSet.Quasicategory (fibre pR σ : SSet.{u + 1}) := quasicategory_fibre pR σ
  obtain ⟨hp, -, hcol⟩ := hS
  -- zero is initial in the fibre of representations
  let zR : (fibre pR σ : SSet.{u + 1}) _⦋0⦌ := ⟨(zeroFamily ωR βR).app _ σ₀,
    (vertex_mem_fibre_iff pR σ _).2 rfl⟩
  let jR : (fibre pR σ : SSet.{u + 1}) ⟶ correspondenceFamily ωR βR (moduleFamilyProj k) :=
    (fibre pR σ).ι
  have : Mono jR := SSet.Subcomplex.instMonoι _
  have hz : SSet.IsHomInitial (fibre pR σ : SSet.{u + 1}) zR :=
    isHomInitial_of_proj_eq (ω := ωR) (β := βR) (σ₀ := σ₀) jR (fibre_ι_comp pR σ)
      (fun d x hx _ => ⟨⟨x, mem_fibre_of_app_eq (d.unop.const ⦋0⦌ 0) hx⟩, rfl⟩) zR rfl
  -- so is its value
  have hv := isHomInitial_app_of_preservesSmallColimits (hcol σ) hz
  let pA := automorphicFamily.proj k H X
  let jA : (fibre pA σ : SSet.{u + 1}) ⟶ correspondenceFamily
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (pullback.snd _ _) (moduleFamilyProj k) :=
    (fibre pA σ).ι ≫ (automorphicFamily k H X).ι
  have : Mono jA := mono_comp (fibre pA σ).ι (automorphicFamily k H X).ι
  refine exists_zero_homotopy_of_isHomInitial (σ₀ := σ₀) jA
    ((Category.assoc _ _ _).trans (fibre_ι_comp pA σ)) (fun d x hx hvx => ?_)
    ⟨⟨_, zeroFamily_mem_automorphicFamily σ₀⟩,
      (vertex_mem_fibre_iff pA σ _).2 rfl⟩ rfl hv hs h
  · have hxA : x ∈ (automorphicFamily k H X).obj d := fun v => by
      obtain ⟨y, hy⟩ := hvx v
      exact Set.mem_of_eq_of_mem hy.symm
        ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 y.1.2)
    exact ⟨⟨⟨x, hxA⟩, mem_fibre_of_app_eq (d.unop.const ⦋0⦌ 0) hx⟩, rfl⟩

end LanglandsSpectral

end
