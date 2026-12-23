import Canon.Lemmas.ClassicalLanglands.BunUnipotent.TriangularAtlas
import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasPoint

/-!
# The atlas of bundles with fixed torus bundle given by a family of transitions
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus BunUnipotent BunUnipotent.Cospan
open PositiveGradedBialgebra

namespace LanglandsStatement.BunUnipotentPoint

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} [CharZero k]
  [Algebra.FiniteType k H] [DecidableEq X] {deg : X →+ ℤ}
  (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
  {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel} (hinj : Function.Injective P.productHom)
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}
  {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}
  (c : TwoCharts X C F R₀ R₁ R a₀ a₁)

include hA hinj hr in
/-- **The bundle with the transitions of an atlas of the radical is an atlas.** -/
theorem exists_coproduct_of_isAtlas {n N : ℕ}
    {s : ∀ A : CommAlgCat.{u} k, (Fin n → A) → (P.radicalCospan a₀ a₁ c.point).M.obj A}
    (hs : (P.radicalCospan a₀ a₁ c.point).IsAtlas s N)
    {E : SchemeTorsor P.borelGroup (C ⊗ affineBase (.of k (MvPolynomial (Fin n) k)))}
    {u : E.tot ⟶ F.tot} (hu : InducesTorusTorsor (fst C _) E F u)
    {G : SchemeTorsor P.ambientGroup (C ⊗ affineBase (.of k (MvPolynomial (Fin n) k)))}
    {w : E.tot ⟶ G.tot} (hw : InducesGroupTorsor (𝟙 _) E G w)
    {x₀ : (c.frame (.of k (MvPolynomial (Fin n) k))).piece₀ ⟶ E.tot}
    {x₁ : (c.frame (.of k (MvPolynomial (Fin n) k))).piece₁ ⟶ E.tot}
    (hE : (c.frame (.of k (MvPolynomial (Fin n) k))).IsTransition (borelProjection r)
      P.torusInclusion P.radicalInclusion E u x₀ x₁ (radicalPoint _ (s _ MvPolynomial.X)))
    (a : BunUnipotentPoint P C F) :
    let a₀ : BunUnipotentPoint P C F := ⟨⟨.of k (MvPolynomial (Fin n) k), E⟩, u, hu, G, w, hw⟩
    ∃ (b : BunUnipotentPoint P C F) (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b) (x : Fin N → b.borel.algebra),
      IsFreeExtension m₁.borel.map x ∧ ∀ {y : BunUnipotentPoint P C F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
        ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀ := by
  obtain ⟨π, hπ⟩ := exists_presentation hA hinj hr c
  obtain ⟨φ, hφ⟩ := hπ hu hE
  have hb := π.obj_base (.of k (MvPolynomial (Fin n) k)) (s _ MvPolynomial.X)
  have : IsIso (BunFixedTorus.toBase.map φ) := by
    rw [hφ]
    exact inferInstanceAs (IsIso (eqToHom hb.symm))
  have : (BunFixedTorus.toBase (P := P) (C := C) (F := F)).IsStronglyCartesian
      (BunFixedTorus.toBase.map φ) φ := Functor.IsFiberedInGroupoids.isStronglyCartesian φ
  have : IsIso φ := Functor.IsStronglyCartesian.isIso_of_base_isIso BunFixedTorus.toBase
    (BunFixedTorus.toBase.map φ) φ
  refine exists_coproduct hA hinj hr c π hs.map_apply hs.exists_fibre hu hw (asIso φ).symm
    ((cancel_epi (BunFixedTorus.toBase.map φ)).1 ?_) a
  refine ((asIso φ).map_hom_inv_id BunFixedTorus.toBase).trans ?_
  rw [hφ]
  exact (eqToHom_trans hb.symm hb).symm

end LanglandsStatement.BunUnipotentPoint
