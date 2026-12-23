import Canon.Lemmas.LanglandsSpectral.HK.Family.KeptColourPoints
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.HalfTwistLift

/-!
# Edges of sheaves on the local spaces lift to the global ones

An edge of the half-twisted crystals on the local Hecke spaces whose source is equivalent to zero
is the colours of an edge of the automorphic family over every operation with those colours: the
value at the module is zero.

## Main results

* `LanglandsSpectral.exists_keepColours_eq`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- The operations of the dg points of the local spaces. -/
abbrev localOperations (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] :=
  pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X

/-- The algebras of the dg points of the local spaces. -/
abbrev localAlgebras (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] :=
  pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)

/-- The map of the point to the start of an edge. -/
theorem const_zero_eq_δ : (⦋0⦌.const ⦋1⦌ (0 : Fin 2)) = SimplexCategory.δ 1 :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => by fin_cases t; rfl))

/-- **An edge whose source is equivalent to zero lifts** with zero at the module. -/
theorem exists_keepColours_eq (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
    (z : (automorphicFamily k H X : SSet.{u + 1}) _⦋1⦌)
    (hz : (automorphicFamily.proj k H X).app _ z = σ ⋙ algebraPart)
    (hzero : ∀ (s) (hs : IsCorrespondenceSection (localOperations k H X) (localAlgebras k H X)
      (moduleFamilyProj k) (ComposableArrows.whiskerLeft (σ ⋙ algebraPart)
        (OrderHom.const (Fin 1) (0 : Fin 2)).monotone.functor) s),
      ((automorphicFamily k H X : SSet.{u + 1}).δ 1 z).1 = ⟨_, s, hs⟩ →
      ∃ h : partPoints (localOperations k H X) (ComposableArrows.whiskerLeft (σ ⋙ algebraPart)
        (OrderHom.const (Fin 1) (0 : Fin 2)).monotone.functor) ⊗ Δ[1] ⟶
          moduleFamily k,
        h ≫ moduleFamilyProj k = fst _ _ ≫
            partPoints.base (localOperations k H X) (localAlgebras k H X) _ ∧
        SSet.ι₀ ≫ h = partPoints.base (localOperations k H X) (localAlgebras k H X) _ ≫
            zeroTuples k ∧
        SSet.ι₁ ≫ h = s ∧
        ∀ c, IsCoCartesianEdge (moduleFamilyProj k) (h.app _
          ((partPoints (localOperations k H X) (ComposableArrows.whiskerLeft (σ ⋙ algebraPart)
        (OrderHom.const (Fin 1) (0 : Fin 2)).monotone.functor)).σ 0 c,
            SSet.stdSimplex.objEquiv.symm (𝟙 _)))) :
    ∃ y : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋1⦌,
      (globalAutomorphicFamily.proj χ hχ).app _ y = σ ∧
        (globalAutomorphicFamily.keepColours χ hχ).app _ y = z := by
  obtain ⟨⟨τ, r, hr⟩, hmem⟩ := z
  obtain rfl : τ = σ ⋙ algebraPart := hz
  have hr₀ := hr.restrict (τ := OrderHom.const (Fin 1) (0 : Fin 2))
  let z₀ : (localHeckeSheaves k H X).obj (op ⦋1⦌) := ⟨σ ⋙ algebraPart, r, hr⟩
  obtain ⟨h, hh, h₀, h₁, hE⟩ := hzero _ hr₀
    (congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => (localHeckeSheaves k H X).map φ.op z₀) const_zero_eq_δ.symm)
  have : Mono (keptColourDgPoints χ hχ) := mono_keptColourDgPoints χ hχ
  obtain ⟨s, hs, hkeep, hzero'⟩ := exists_section_keep_eq (ι := algebraEmbedding.{u + 1})
    (α := keptColourDgPoints χ hχ) (hω := keptColourDgPoints_operations χ hχ)
    (hβ := pullback.lift_snd _ _ _) (σ := σ)
    (fun d x hx => mem_range_keep_of_root_mem χ hχ σ x hx) hr h hh h₀ h₁ hE
  let y : (globalHeckeSheaves χ hχ).obj (op ⦋1⦌) := ⟨σ, s, hs⟩
  have hy : (globalHeckeSheaves.keepColours χ hχ).app _ y = ⟨σ ⋙ algebraPart, r, hr⟩ :=
    congrArg (Sigma.mk _) (Subtype.ext hkeep)
  exact ⟨⟨y, mem_globalAutomorphicFamily_of_eq_zero χ hχ y hzero' (hy.symm ▸ hmem)⟩, rfl,
    Subtype.ext hy⟩

end LanglandsSpectral

end
