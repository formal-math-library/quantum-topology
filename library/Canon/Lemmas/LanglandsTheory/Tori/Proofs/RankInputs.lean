import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.GroundLocalSystem
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive
import Canon.Lemmas.LanglandsSpectral.TORI.Proofs.TorusPerfect

/-!
# Local systems of a split torus as a factor of the transform

For a split torus the local systems on a curve form a perfect Artin stack, the local systems of
the multiplicative group being one, and have a rational point, the trivial local system.  These
are what the transform of a torus needs of each factor in the induction on the rank; products
keep both properties.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `LanglandsTheory.exists_trivialLocalSystem`: the trivial local system.
* `LanglandsTheory.isPerfectArtinStack_localSystems_splitTorus`: perfectness.
* `LanglandsTheory.exists_point_localSystems_prod`: both for a pair of split tori.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
open LanglandsStatement LanglandsSpectral

noncomputable section

namespace LanglandsTheory

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (X : Over (Spec (CommRingCat.of k))) {BG : Prestack k}

/-- **The trivial local system**: the point of the trivial torsor, as a map from the point to the
local systems. -/
theorem exists_trivialLocalSystem (η : classifyingPoints k H ⟶ BG.obj) :
    ∃ (π : Prestack.point k ⟶ BG) (w : Prestack.point k ⟶ localSystems X BG),
      IsTrivialTorsorPoint k H η π ∧ w = (localSystemsPointIso X).inv ≫ localSystemsMap X π :=
  let ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k H (isEquivalence_toAnimated k) η
  ⟨π, _, hπ, rfl⟩

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- **Local systems of a split torus on a curve form a perfect Artin stack.** -/
theorem isPerfectArtinStack_localSystems_splitTorus {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) {r : ℕ}
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) :
    Prestack.IsPerfectArtinStack (localSystems X BG) := by
  obtain ⟨Z, ζ, -, hζ, -⟩ := exists_classifyingStack_point k (AddMonoidAlgebra k ℤ)
    (isEquivalence_toAnimated k)
  have hGm := isReductive_multiplicative k
  have : Algebra.Smooth k (AddMonoidAlgebra k ℤ) := hGm.1
  exact isPerfectArtinStack_localSystems_torus X
    ⟨Z, ζ, hζ, LanglandsSpectral.isPerfectArtinStack_localSystems hGm hζ⟩ hη e

/-- **Pairs of local systems of split tori** form a perfect Artin stack with a rational point,
given by the trivial local systems. -/
theorem exists_point_localSystems_prod {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) {r : ℕ} (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {BG' : Prestack k}
    {η' : classifyingPoints k H' ⟶ BG'.obj} (hη' : IsClassifyingStack k H' η') {s : ℕ}
    (e' : H' ≃ₐc[k] AddMonoidAlgebra k (Fin s → ℤ)) :
    Prestack.IsPerfectArtinStack (Prestack.prod (localSystems X BG) (localSystems X BG')) ∧
      ∃ w : Prestack.point k ⟶ Prestack.prod (localSystems X BG) (localSystems X BG'),
        ∃ π π', IsTrivialTorsorPoint k H η π ∧ IsTrivialTorsorPoint k H' η' π' ∧
          w = Prestack.prod.lift ((localSystemsPointIso X).inv ≫ localSystemsMap X π)
            ((localSystemsPointIso X).inv ≫ localSystemsMap X π') := by
  refine ⟨Prestack.isPerfectArtinStack_prod (isPerfectArtinStack_localSystems_splitTorus X hη e)
    (isPerfectArtinStack_localSystems_splitTorus X hη' e'), ?_⟩
  obtain ⟨π, -, hπ, -⟩ := exists_trivialLocalSystem X η
  obtain ⟨π', -, hπ', -⟩ := exists_trivialLocalSystem X η'
  exact ⟨_, π, π', hπ, hπ', rfl⟩

end LanglandsTheory

end
