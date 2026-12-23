import Canon.Lemmas.LanglandsTheory.PointsDescend.DiscFamily
import Canon.Lemmas.LanglandsTheory.PointsDescend.FamilyChain
import Canon.Lemmas.LanglandsStatement.Hecke.AffineRestriction

/-!
# Chains of modifications descend to algebras of finite type

Every chain of modifications over an algebra is the image of one over a finitely generated
subalgebra: the points descend with the disjointness of their graphs, and the bundles at the nodes
around all labels as a family on the disc that agrees on the punctured one.

## Main result

* `LanglandsTheory.exists_chainPoint_descend`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor
open FactorisationOperation (Label colour)
open RightComodule (IsNormalizedIntegral)

namespace LanglandsTheory

open PointsDescend

/-- A map that is one out of an algebra of finite type, up to an equality of algebras. -/
theorem PointsDescend.finiteType_and_injective_of_eq {k : Type u} [CommRing k]
    {R R' B : CommAlgCat.{u} k} (e : R' = R) {φ : R ⟶ B} {g : R' ⟶ B} (hg : g = eqToHom e ≫ φ)
    (hR : Algebra.FiniteType k R) (hφ : Function.Injective φ.hom) :
    Algebra.FiniteType k R' ∧ Function.Injective g.hom := by
  subst e hg
  exact ⟨hR, by simpa using hφ⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]

omit [IsAlgClosed k] [Algebra.Smooth k H] in
/-- A point of an output without nodes comes from wherever its tuple does. -/
theorem exists_chainPoint_of_not_isHecke (A : ChainPoint.{u, w} X (hopfGroup k H))
    (hH : ¬ (colour A.operation).isHecke = true) {R : CommAlgCat.{u} k} (φ : R ⟶ A.algebra)
    (x : Label A.operation → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (colour A.operation) x) (hy : ∀ l, A.points l = testHom φ ≫ x l) :
    ∃ (C : ChainPoint.{u, w} X (hopfGroup k H)) (F : ChainPoint.Hom C A)
      (hop : C.operation = A.operation) (hal : C.algebra = R),
      F.operation = eqToHom hop ∧ F.map = eqToHom hal ≫ φ := by
  obtain ⟨t⟩ : Nonempty (∀ n : ChainNode A.operation, SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x)))) :=
    ⟨fun n => absurd n.isHecke hH⟩
  obtain ⟨r⟩ : Nonempty (∀ (n n' : ChainNode A.operation) (h : n ≤ n'),
      SchemeTorsor.MapOver (functionsTestHom X (ChainNode.discHom hx h)) (t n') (t n)) :=
    ⟨fun n => absurd n.isHecke hH⟩
  obtain ⟨e⟩ : Nonempty (∀ n : ChainNode A.operation, SchemeTorsor.MapOver
      (functionsTestHom X (changeDisc φ hy n)) (A.torsor n) (t n)) :=
    ⟨fun n => absurd n.isHecke hH⟩
  obtain ⟨C, F, hop, hal, hF, hm, -⟩ := exists_chainPoint_of_bundles A φ x hx hy t r
    (fun n => absurd n.isHecke hH) (fun n => absurd n.isHecke hH) e
    (fun n => absurd n.isHecke hH)
  exact ⟨C, F, hop, hal, hF, hm⟩

/-- **A chain descends to an algebra of finite type**: it is the image, over the same operation
and along an injection, of one over an algebra of finite type. -/
theorem exists_chainPoint_descend {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (A : ChainPoint.{u, w} X (hopfGroup k H)) :
    ∃ (C : ChainPoint.{u, w} X (hopfGroup k H)) (f : ChainPoint.Hom C A)
      (hop : C.operation = A.operation), f.operation = eqToHom hop ∧
        Algebra.FiniteType k C.algebra ∧ Function.Injective f.map.hom := by
  classical
  let I : Type u := {q : testScheme A.algebra ⟶ X // q ∈ ChainNode.pointsAt A.points Set.univ}
  let idx : Label A.operation → I := fun l =>
    ⟨A.points l, (ChainNode.mem_pointsAt _).2 ⟨l, Set.mem_univ l, rfl⟩⟩
  obtain ⟨S₀, x₀, hS₀, hy₀, hd⟩ := exists_fg_points (fun i : I => i.1)
  -- the points over a larger subalgebra
  have hpts : ∀ {S : Subalgebra k A.algebra} (h : S₀ ≤ S) l,
      A.points l = testHom (subVal S) ≫ testHom (subIncl h) ≫ x₀ (idx l) := fun h l =>
    (hy₀ (idx l)).trans (testHom_subVal h _).symm
  have hdisj : ∀ {S : Subalgebra k A.algebra} (h : S₀ ≤ S),
      IsClusterDisjoint X (colour A.operation) fun l => testHom (subIncl h) ≫ x₀ (idx l) :=
    fun h i j hij => by
      simpa using (hd (idx i) (idx j) (A.disjoint i j hij)).restrict (testHom (subIncl h)).left
  have hinj : ∀ (S : Subalgebra k A.algebra), Function.Injective (subVal S).hom :=
    fun _ => Subtype.val_injective
  by_cases hH : (colour A.operation).isHecke = true
  swap
  · obtain ⟨C, F, hop, hal, hF, hm⟩ := exists_chainPoint_of_not_isHecke A hH
      (subVal S₀) (fun l => testHom (subIncl le_rfl) ≫ x₀ (idx l)) (hdisj le_rfl) (hpts le_rfl)
    exact ⟨C, F, hop, hF, finiteType_and_injective_of_eq hal hm
      ((Subalgebra.fg_iff_finiteType S₀).1 hS₀) (hinj S₀)⟩
  -- the family on the disc
  have RA : ∀ (U : InputSet A.operation) (P : Set (Label A.operation)),
      AffineRestriction (A.torsor (fullNode hH U P))
        (discPoint ((fullNode hH U P).disc A.points)) := fun U P =>
    Classical.choice (exists_affineRestriction _ _)
  choose f' hf' using fun U P => exists_describes (RA U P) (RA (noInputs _) Set.univ)
    (A.restrict (fullNode_le_univ hH U P))
  obtain ⟨S, h, hS, hfam⟩ := exists_disc_family_descend hμ
    (D' := (fullNode hH (noInputs A.operation) ∅).disc A.points) (pointsAt_empty A.points)
    (y := fun i : I => i.1) Subtype.val_injective (fun i => i.2) (fun q hq => ⟨⟨q, hq⟩, rfl⟩)
    hS₀ hy₀ (noInputs A.operation) (T' := fun U => (RA U ∅).torsor)
    (TK' := (RA (noInputs _) Set.univ).torsor) (fun U => f' U ∅)
  let x : Label A.operation → (testScheme (subAlg S) ⟶ X) := fun l =>
    testHom (subIncl h) ≫ x₀ (idx l)
  have hy : ∀ l, A.points l = testHom (subVal S) ≫ x l := hpts h
  have hx : IsClusterDisjoint X (colour A.operation) x := hdisj h
  have hyI : ∀ i : I, i.1 = testHom (subVal S) ≫ testHom (subIncl h) ≫ x₀ i := fun i =>
    (hy₀ i).trans (testHom_subVal h _).symm
  have hmem : ∀ i : I, testHom (subIncl h) ≫ x₀ i ∈ ChainNode.pointsAt x Set.univ := fun i => by
    obtain ⟨l, -, hl⟩ := (ChainNode.mem_pointsAt _).1 i.2
    exact (ChainNode.mem_pointsAt _).2 ⟨l, Set.mem_univ l,
      congrArg (fun i => testHom (subIncl h) ≫ x₀ i) (Subtype.ext hl : idx l = i)⟩
  have hall : ∀ q ∈ ChainNode.pointsAt x Set.univ, ∃ i : I, testHom (subIncl h) ≫ x₀ i = q :=
    fun q hq => by
      obtain ⟨l, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
      exact ⟨idx l, rfl⟩
  obtain ⟨T, TK, f, g, gK, hg⟩ := hfam (ChainNode.pointsAt x Set.univ) (ChainNode.pointsAt x ∅)
    ((fullNode hH (noInputs A.operation) ∅).disc x).punctured_subset (pointsAt_empty x) hmem hall
    (changeDisc (subVal S) hy (fullNode hH (noInputs _) ∅)) rfl
    (changeDisc (subVal S) hy (fullNode hH (noInputs _) Set.univ)) rfl
  have hpull : ∀ (U : InputSet A.operation) (P : Set (Label A.operation)) κ,
      discFunctionsMap (changeDisc (subVal S) hy (fullNode hH (noInputs _) Set.univ)) κ ∈
          (discFunctionsMap (toAll hH A.disjoint U P)).range →
        κ ∈ (discFunctionsMap (toAll hH hx U P)).range :=
    mem_range_toAll hH hx A.disjoint (subVal S) (hinj S) hy
      (xI := fun i : I => testHom (subIncl h) ≫ x₀ i)
      (fun i j e => Subtype.ext ((hyI i).trans ((congrArg (_ ≫ ·) e).trans (hyI j).symm)))
      hmem hall (yI := fun i : I => i.1) Subtype.val_injective (fun i => i.2)
      (fun q hq => ⟨⟨q, hq⟩, rfl⟩) hyI
  obtain ⟨C, F, hop, hal, hF, hm⟩ :=
    exists_chainPoint_of_family A hH (subVal S) x hx hy hpull RA f' hf' f g gK hg
  exact ⟨C, F, hop, hF, finiteType_and_injective_of_eq hal hm
    ((Subalgebra.fg_iff_finiteType S).1 hS) (hinj S)⟩

end LanglandsTheory
