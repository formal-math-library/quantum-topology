import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.GerbeMaps
import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.SquareRoots

/-!
# Twists of the root of a point of the gerbe

The product of a square root of the determinant line and a line with trivial square is another
square root.  So over any algebra the points of the gerbe over one point of the Grassmannian are the
twists of one of them by these lines.

## Main definitions and results

* `LanglandsStatement.RootedGrassmannianPoint.twist`: the point with the product as root.
* `LanglandsStatement.RootedGrassmannianPoint.exists_hom_twist`: points over one point of the
  Grassmannian are twists of each other.
* `LanglandsStatement.RootedGrassmannianPoint.exists_hom_twist_iff`: the twist is isomorphic to the
  point exactly if the line has an element of square one.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands
open scoped TensorProduct

namespace LanglandsStatement.RootedGrassmannianPoint

open SquareRoots

section Twist

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}

/-- The point whose root is multiplied by a line with trivial square. -/
def twist (A : RootedGrassmannianPoint k H X n) (L : Type u) [AddCommGroup L]
    [Module A.point.chain.algebra L]
    (σ : L ⊗[A.point.chain.algebra] L ≃ₗ[A.point.chain.algebra] A.point.chain.algebra) :
    RootedGrassmannianPoint k H X n where
  point :=
    { chain := A.point.chain
      root D := ModuleCat.of A.point.chain.algebra (L ⊗[A.point.chain.algebra] A.point.root D)
      invertible D :=
        have := A.point.invertible D
        have : Module.Invertible A.point.chain.algebra L := .left σ
        inferInstanceAs (Module.Invertible A.point.chain.algebra
          (L ⊗[A.point.chain.algebra] A.point.root D))
      square D := twistSquare σ (A.point.square D)
      square_bijective D := (A.point.square_bijective D).comp (LinearEquiv.bijective _)
      mul h := absurd h (TrivialGroupChain.not_isSplit A)
      mul_bijective h := absurd h (TrivialGroupChain.not_isSplit A)
      square_mul h := absurd h (TrivialGroupChain.not_isSplit A)
      mul_mul h := absurd h (TrivialGroupChain.not_isSplit A)
      mul_swap h := absurd h (TrivialGroupChain.not_isSplit A) }
  operation_eq := A.operation_eq
  frame := A.frame
  frame_proj := A.frame_proj

/-- A map of chains that keeps the trivialisations and a map of the roots of one run over it give a
morphism. -/
theorem exists_hom_of_root {A B : RootedGrassmannianPoint k H X n}
    {c : ChainPoint.Hom A.point.chain B.point.chain}
    (ho : c.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm))
    (hf : B.frame ≫ (ChainPoint.pushTorsor c (L := Set.univ) (L' := Set.univ)
        (n := ChainPoint.startNode A.isHecke) (n' := ChainPoint.startNode B.isHecke)
        (start_le_lift A.isHecke B.isHecke A.not_precedes c.operation)).hom =
      functionsTestHom X (ChainPoint.pushDiscHom c (L := Set.univ) (L' := Set.univ)
        (Set.subset_univ _)) ≫ A.frame)
    {D : RootSet A.point.chain.operation} {E : RootSet B.point.chain.operation}
    (h : RootSet.IsComap c.operation D E)
    {r : A.point.root D →ₛₗ[c.map.hom.toRingHom] B.point.root E}
    (hr : Submodule.span B.point.chain.algebra (Set.range r) = ⊤)
    (hsq : ChainPoint.IsRootSquare c h (A.point.isRoot D) (B.point.isRoot E) r) :
    ∃ φ : A ⟶ B, φ.hom.chain = c := by
  have := TrivialGroupChain.subsingleton_rootSet A
  have := TrivialGroupChain.subsingleton_rootSet B
  have key {D' : RootSet A.point.chain.operation} {E' : RootSet B.point.chain.operation}
      (h' : RootSet.IsComap c.operation D' E') :
      ∃ r : A.point.root D' →ₛₗ[c.map.hom.toRingHom] B.point.root E',
        Submodule.span B.point.chain.algebra (Set.range r) = ⊤ ∧
          ChainPoint.IsRootSquare c h' (A.point.isRoot D') (B.point.isRoot E') r := by
    obtain rfl := Subsingleton.elim D D'
    obtain rfl := Subsingleton.elim E E'
    exact ⟨r, hr, hsq⟩
  choose r hr hsq using @key
  exact ⟨⟨{
    chain := c
    root := fun h => r h
    span_root := fun h => hr h
    root_square := fun h => hsq h
    root_mul := fun _ _ _ hs _ _ _ => absurd hs (TrivialGroupChain.not_isSplit A) }, ho, hf⟩, rfl⟩

end Twist

section Reductive

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {n : ℕ}
  {A B : RootedGrassmannianPoint k H X n}

include hH

/-- **Points of the gerbe over one point of the Grassmannian are twists of each other**, by lines
with trivial square. -/
theorem exists_hom_twist {f : A.point.chain.algebra ⟶ B.point.chain.algebra}
    (h : B.toGrassmannianPoint = A.toGrassmannianPoint.map f) :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module B.point.chain.algebra L)
      (σ : L ⊗[B.point.chain.algebra] L ≃ₗ[B.point.chain.algebra] B.point.chain.algebra)
      (φ : A ⟶ B.twist L σ), φ.hom.chain.map = f := by
  obtain ⟨c, rfl, ho, hf⟩ := exists_chainHom_of_eq_map h
  obtain ⟨E₀⟩ := LanglandsTheory.Grassmannian.nonempty_rootSet B
  obtain ⟨p, hp, hpush⟩ := LanglandsTheory.exists_runPushMap hH c
    (RootSet.isComap_comap c.operation E₀)
  have := A.point.invertible (RootSet.comap c.operation E₀)
  have := B.point.invertible E₀
  obtain ⟨L, _, _, σ, r, hr, hsq⟩ := exists_semilinear_twistSquare_eq
    (A.point.square_bijective (RootSet.comap c.operation E₀)) (B.point.square_bijective E₀) hp
  obtain ⟨φ, hφ⟩ := exists_hom_of_root (A := A) (B := B.twist L σ) (c := c) ho hf
    (RootSet.isComap_comap c.operation E₀) (r := r) hr fun x y => (hpush _ _).2 (hsq x y)
  exact ⟨L, _, _, σ, φ, congrArg ChainPoint.Hom.map hφ⟩

/-- A point has a morphism to its twist over the identity of the chain exactly if the line has an
element of square one. -/
theorem exists_hom_twist_iff (A : RootedGrassmannianPoint k H X n) {L : Type u} [AddCommGroup L]
    [Module A.point.chain.algebra L]
    (σ : L ⊗[A.point.chain.algebra] L ≃ₗ[A.point.chain.algebra] A.point.chain.algebra) :
    (∃ φ : A ⟶ A.twist L σ, φ.hom.chain = ChainPoint.Hom.id A.point.chain) ↔
      ∃ a, σ (a ⊗ₜ a) = 1 := by
  obtain ⟨D⟩ := LanglandsTheory.Grassmannian.nonempty_rootSet A
  have hD : RootSet.IsComap (ChainPoint.Hom.id A.point.chain).operation D D :=
    RootSet.isComap_id_iff.2 rfl
  have := A.point.invertible D
  constructor
  · rintro ⟨⟨⟨c, r, _, hsq, _⟩, _, _⟩, h⟩
    obtain rfl : c = ChainPoint.Hom.id A.point.chain := h
    obtain ⟨a, ha, -⟩ := exists_eq_tmul (σ := σ) (A.point.square_bijective D) (r := r hD)
      fun x y => (LanglandsTheory.RootedMorphisms.isRigid_of_isReductive hH _ D hD _ _
        (hsq hD x y)).symm
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    refine exists_hom_of_root (A := A) (B := A.twist L σ) (c := ChainPoint.Hom.id A.point.chain) rfl
      A.frame_eq_id hD (r := TensorProduct.mk A.point.chain.algebra L (A.point.root D) a) ?_ ?_
    · exact span_range_mk_eq_top (R := A.point.chain.algebra) (M := A.point.root D) ha
    · intro x y
      have e := (twistSquare_tmul σ (A.point.square D) a a x y).trans (by rw [ha, one_smul])
      exact Eq.mpr (congrArg (ChainPoint.IsRunPushed _ hD _) e) (ChainPoint.isRunPushed_self hD _)

end Reductive

end LanglandsStatement.RootedGrassmannianPoint

end
