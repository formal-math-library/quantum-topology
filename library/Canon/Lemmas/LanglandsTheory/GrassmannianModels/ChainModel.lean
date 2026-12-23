import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe
import Canon.Lemmas.LanglandsTheory.GrassmannianModels.TrivialisedFamily
import Canon.Lemmas.LanglandsTheory.PointsDescend.FamilyChain

/-!
# Chains of points of the Grassmannian over finitely generated algebras

The chain of a point of the Beilinson–Drinfeld Grassmannian comes, with its trivialisation, from
a chain over a finitely generated subalgebra of the parameters.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Theorem 3.1.3.

## Main results

* `LanglandsTheory.GrassmannianModels.exists_chain_model`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation LanglandsTheory.PointsDescend
open AlgebraicGeometry.SchemeTorsor

namespace LanglandsTheory.GrassmannianModels

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {n : ℕ}

omit [IsAlgClosed k] [Algebra.FiniteType k H] [Algebra.Smooth k H] in
/-- A section of a torsor on a disc is that of a section of its affine restriction. -/
theorem exists_algHom_of_section {D : PuncturedDiscData X}
    {Q : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
    (r : AffineRestriction Q (discPoint D))
    (s : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ Q.tot) (hs : s ≫ Q.proj = 𝟙 _) :
    ∃ σ : r.torsor.A →ₐ[k] discFunctions D,
      (∀ c, σ (algebraMap (discFunctions D) r.torsor.A c) = c) ∧
        algHomEquivSpec σ ≫ r.point = s := by
  have := r.isIso_point
  obtain ⟨σ, hσ⟩ := algHomEquivSpec.surjective
    (show (Spec (.of (discFunctions D))).asOver (Spec (.of k)) ⟶
      (Spec (.of r.torsor.A)).asOver (Spec (.of k)) from s ≫ inv r.point)
  have h : algHomEquivSpec σ ≫ r.point = s := by
    rw [hσ]
    exact (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (IsIso.inv_hom_id _)).trans
      (Category.comp_id _))
  refine ⟨σ, fun c => DFunLike.congr_fun (algHomEquivSpec.injective (a₁ :=
    σ.comp (IsScalarTower.toAlgHom k (discFunctions D) r.torsor.A))
      (a₂ := AlgHom.id k (discFunctions D)) ?_) c, h⟩
  refine (algHomEquivSpec_comp σ _).trans (Eq.trans ?_ algHomEquivSpec_id.symm)
  refine (Category.comp_id _).symm.trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (algHomEquivSpec σ ≫ ·) r.point_proj.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Q.proj) h).trans hs))

/-- **The chain of a point of the Grassmannian comes with its trivialisation from a finitely
generated subalgebra.** -/
theorem exists_chain_model {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (A : RootedGrassmannianPoint k H X n) :
    ∃ (S : Subalgebra k A.point.chain.algebra) (C : ChainPoint.{u, u + 1} X (hopfGroup k H))
      (F : ChainPoint.Hom C A.point.chain) (hop : C.operation = A.point.chain.operation)
      (hal : C.algebra = subAlg S),
      S.FG ∧ F.operation = eqToHom hop ∧ F.map = eqToHom hal ≫ subVal S ∧
        FrameDescends F ((ChainPoint.startNode A.isHecke).around Set.univ) A.frame := by
  classical
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  have hH : (colour A.point.chain.operation).isHecke = true := A.isHecke
  let I : Type u := {q : testScheme A.point.chain.algebra ⟶ X //
    q ∈ ChainNode.pointsAt A.point.chain.points (Set.univ : Set (Label A.point.chain.operation))}
  have := Fintype.ofFinite I
  obtain ⟨S₀, x₀, hS₀, hy₀, hoff⟩ := exists_fg_points (fun q : I => q.1)
  let RA := fun (U : InputSet A.point.chain.operation) (P : Set (Label A.point.chain.operation)) =>
    (exists_affineRestriction (A.point.chain.torsor (fullNode hH U P))
      (discPoint ((fullNode hH U P).disc A.point.chain.points))).some
  choose f' hf' using fun (U : InputSet A.point.chain.operation)
      (P : Set (Label A.point.chain.operation)) =>
    exists_describes (RA U P) (RA (noInputs A.point.chain.operation) Set.univ)
      (A.point.chain.restrict (fullNode_le_univ hH U P))
  obtain ⟨σ', hσ', hσpt⟩ :=
    exists_algHom_of_section (RA (noInputs A.point.chain.operation) ∅) A.frame A.frame_proj
  let D' := (fullNode hH (noInputs A.point.chain.operation) ∅).disc A.point.chain.points
  obtain ⟨S, h, hS, hfam⟩ := exists_trivialised_family_descend hμ (D' := D')
    (pointsAt_empty A.point.chain.points) Subtype.val_injective (fun q : I => q.2)
    (fun q hq => ⟨⟨q, hq⟩, rfl⟩) hS₀ hy₀ (W := InputSet A.point.chain.operation)
    (noInputs A.point.chain.operation) (T' := fun U => (RA U ∅).torsor)
    (TK' := (RA (noInputs A.point.chain.operation) Set.univ).torsor) (fun U => f' U ∅) σ' hσ'
  let xI : I → (testScheme (subAlg S) ⟶ X) := fun q => testHom (subIncl h) ≫ x₀ q
  have hxy : ∀ q : I, q.1 = testHom (subVal S) ≫ xI q := fun q =>
    (hy₀ q).trans (testHom_subVal h (x₀ q)).symm
  let lab : Label A.point.chain.operation → I := fun j =>
    ⟨A.point.chain.points j, (ChainNode.mem_pointsAt _).2 ⟨j, trivial, rfl⟩⟩
  let x : Label A.point.chain.operation → (testScheme (subAlg S) ⟶ X) := fun j => xI (lab j)
  have hy : ∀ j, A.point.chain.points j = testHom (subVal S) ≫ x j := fun j => hxy (lab j)
  have hxI : Function.Injective xI := fun p q e =>
    Subtype.ext ((hxy p).trans ((congrArg (_ ≫ ·) e).trans (hxy q).symm))
  have hlab : ∀ q : I, ∃ j, lab j = q := fun q =>
    ((ChainNode.mem_pointsAt _).1 q.2).elim fun j hj => ⟨j, Subtype.ext hj.2⟩
  have hx : IsClusterDisjoint X (colour A.point.chain.operation) x := fun i j hij => by
    have h' := (hoff (lab i) (lab j) (A.point.chain.disjoint i j hij)).restrict
      (testHom (subIncl h)).left
    simpa [x, xI] using h'
  have hmem : ∀ q : I, xI q ∈ ChainNode.pointsAt x Set.univ := fun q => by
    obtain ⟨j, rfl⟩ := hlab q
    exact (ChainNode.mem_pointsAt _).2 ⟨j, trivial, rfl⟩
  have hall : ∀ p ∈ ChainNode.pointsAt x Set.univ, ∃ q, xI q = p := fun p hp =>
    ((ChainNode.mem_pointsAt _).1 hp).elim fun j hj => ⟨lab j, hj.2⟩
  have hpull := fun (U : InputSet A.point.chain.operation)
      (P : Set (Label A.point.chain.operation)) κ =>
    mem_range_toAll hH hx A.point.chain.disjoint (subVal S) Subtype.val_injective hy hxI hmem hall
      (yI := fun q : I => q.1) Subtype.val_injective (fun q => q.2) (fun p hp => ⟨⟨p, hp⟩, rfl⟩)
      hxy U P κ
  obtain ⟨T, TK, f, g, gK, hg, σ, hσ, hσσ⟩ := hfam (ChainNode.pointsAt x Set.univ)
    (ChainNode.pointsAt x ∅)
    ((fullNode hH (noInputs A.point.chain.operation) ∅).disc x).punctured_subset
    (pointsAt_empty x) hmem hall
    (changeDisc (subVal S) hy (fullNode hH (noInputs A.point.chain.operation) ∅)) rfl
    (changeDisc (subVal S) hy (fullNode hH (noInputs A.point.chain.operation) Set.univ)) rfl
  obtain ⟨C, F, hop, hal, h₁, h₂, hF⟩ := exists_chainPoint_frames_of_family A.point.chain hH
    (subVal S) x hx hy hpull RA f' hf' (T := T) (TK := TK) f g gK hg
  refine ⟨S, C, F, hop, hal, hS, h₁, h₂, ?_⟩
  have := hF (noInputs A.point.chain.operation) σ' σ hσ' hσ hσσ
  exact Eq.mp
    (congrArg (FrameDescends F (fullNode hH (noInputs A.point.chain.operation) ∅)) hσpt) this

end LanglandsTheory.GrassmannianModels
