import Canon.LanglandsStatement.TwistedCohomology
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.TransformCoefficient

/-!
# The coefficient of a transform with kernel trivial at the trivial bundle

Untwisted crystals on the stack of bundles of a torus are sheaves on a stack `D`, and the vacuum
coefficient is pullback to a point `q` of `D`.  If a transform from a perfect stack `W` to `D` has
a kernel that is trivial along `q`, the coefficient after the inverse of the untwisting and the
transform is global sections on `W`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main results

* `LanglandsTheory.exists_coefficient_of_untwist`: the coefficient, from any transform that is
  global sections at `q`.
* `LanglandsTheory.exists_coefficient_of_kernelTransform`: the coefficient, from a kernel that is
  trivial along `q`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry InfinityCat LanglandsStatement
open InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry.Prestack (sheafClass pullbackClass)

noncomputable section

namespace LanglandsTheory

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {A W : SSet.{u + 1}} {N D : Prestack k}

/-- **A coefficient from a transform.**  If `A` is untwisted to sheaves on `D`, the map `Q` to
sheaves on `N` is the untwisting read at a point `q` of `D`, and `F` to sheaves on `D` read at `q`
is `Γ`, then some map pullback to the point for `Q` is `Γ` through an equivalence lifting `F`. -/
theorem exists_coefficient_of_untwist (q : Prestack.point k ⟶ D)
    {u : A ⟶ Prestack.QCoh D} (hu : InfinityCat.IsEquivalence u)
    {Q : A ⟶ Prestack.QCoh N}
    (hQ : AreNaturallyEquivalent Q
      (u ≫ Prestack.underlyingPullback (Prestack.toPoint N ≫ q)))
    {F : W ⟶ Prestack.QCoh D} (hF : InfinityCat.IsEquivalence F)
    {Γ : W ⟶ Prestack.QCoh (Prestack.point k)}
    (hΓ : AreNaturallyEquivalent (F ≫ Prestack.underlyingPullback q) Γ) :
    ∃ (coeff : A ⟶ Prestack.QCoh (Prestack.point k)) (d : W ⟶ A),
      IsPullbackToPoint Q coeff ∧ InfinityCat.IsEquivalence d ∧
        AreNaturallyEquivalent (d ≫ u) F ∧ AreNaturallyEquivalent (d ≫ coeff) Γ := by
  obtain ⟨hA, hD, g, h₁, h₂⟩ := id hu
  have := hA
  have := hD
  have := Prestack.quasicategory_qcoh N
  have := Prestack.quasicategory_qcoh (Prestack.point k)
  have hd : AreNaturallyEquivalent ((F ≫ g) ≫ u) F := by
    simpa only [Category.assoc, Category.comp_id] using h₂.comp_left F
  refine ⟨u ≫ Prestack.underlyingPullback q, F ≫ g, ?_,
    IsEquivalence.comp hF ⟨hD, hA, u, h₂.symm, h₁.symm⟩, hd, ?_⟩
  · change AreNaturallyEquivalent _ _
    simpa only [Category.assoc, ← Prestack.underlyingPullback_comp] using hQ.symm
  · exact (by simpa only [Category.assoc] using
      hd.comp_right (Prestack.underlyingPullback q) : AreNaturallyEquivalent
        ((F ≫ g) ≫ u ≫ Prestack.underlyingPullback q) _).trans hΓ

variable [Quasicategory (DGAlgebra k)]

/-- **The coefficient of a kernel transform**: for a transform with kernel trivial along `q`, that
is an equivalence, the coefficient through the lifted transform is global sections. -/
theorem exists_coefficient_of_kernelTransform (hq : IsCoCartesianFamily (moduleFamilyProj k))
    {Y : Prestack k} (hY : Prestack.IsPerfectArtinStack Y) (q : Prestack.point k ⟶ D)
    {u : A ⟶ Prestack.QCoh D} (hu : InfinityCat.IsEquivalence u)
    {Q : A ⟶ Prestack.QCoh N}
    (hQ : AreNaturallyEquivalent Q
      (u ≫ Prestack.underlyingPullback (Prestack.toPoint N ≫ q)))
    {G : underlyingQCat (Prestack.qcohMonoidal hq (Prestack.prod Y D)) ⟶
      underlyingQCat (Prestack.qcohMonoidal hq D)}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := Prestack.qcohMonoidal hq D)
      (D := Prestack.qcohMonoidal hq (Prestack.prod Y D))
      (Prestack.isSymMonFunctor_pullback hq (Prestack.prod.snd Y D))) G)
    {T : (Prestack.QCoh (Prestack.prod Y D) : SSet.{u + 1}) ⊗
        (Prestack.QCoh (Prestack.prod Y D) : SSet.{u + 1}) ⟶
      (Prestack.QCoh (Prestack.prod Y D) : SSet.{u + 1})}
    (hT : (Prestack.qcohMonoidal hq (Prestack.prod Y D)).IsTensorProduct T)
    {K : (Prestack.QCoh (Prestack.prod Y D) : SSet.{u + 1}) _⦋0⦌}
    (hK : pullbackClass (Prestack.prod.lift (𝟙 Y) (Prestack.toPoint Y ≫ q)) (sheafClass K) = 1)
    (hF : InfinityCat.IsEquivalence (Prestack.underlyingPullback (Prestack.prod.fst Y D) ≫
      (lift (𝟙 _) (SSet.const K) ≫ T) ≫ G.hom))
    {S : underlyingQCat (Prestack.qcohMonoidal hq Y) ⟶
      underlyingQCat (Prestack.qcohMonoidal hq (Prestack.point k))}
    (adjS : InfinityCat.Adjunction (underlyingFunctor
      (C := Prestack.qcohMonoidal hq (Prestack.point k)) (D := Prestack.qcohMonoidal hq Y)
      (Prestack.isSymMonFunctor_pullback hq (Prestack.toPoint Y))) S) :
    ∃ (coeff : A ⟶ Prestack.QCoh (Prestack.point k))
      (d : (Prestack.QCoh Y : SSet.{u + 1}) ⟶ A),
      IsPullbackToPoint Q coeff ∧ InfinityCat.IsEquivalence d ∧
        AreNaturallyEquivalent (d ≫ u) (Prestack.underlyingPullback (Prestack.prod.fst Y D) ≫
          (lift (𝟙 _) (SSet.const K) ≫ T) ≫ G.hom) ∧
        AreNaturallyEquivalent (d ≫ coeff) S.hom :=
  exists_coefficient_of_untwist q hu hQ hF (by
    simpa only [Category.assoc] using
      areNaturallyEquivalent_kernel_pullback_point hq hY q adj hT hK adjS)

end LanglandsTheory

end
