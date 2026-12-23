import Canon.LanglandsStatement.RootedCrossChain
import Canon.Lemmas.LanglandsStatement.HeckePointCrossing
import Canon.Lemmas.LanglandsStatement.UnitRootsTrivialGroup

/-!
# Morphisms of chains with unit roots on the curve

A morphism of chains with unit roots is a map of chains with a square root of one at every cut of
its target, the image of one.  Before a map to discs it multiplies the value of a ratio by the
scalars at the cuts before and after the run, and every such family of scalars over the identity
of a chain is a morphism.  So negating the root at one of the two cuts negates the roots of the
run, as at the one step over the rational point, whose two cuts differ.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands
open scoped TensorProduct

namespace LanglandsTheory.RootedCross

open LanglandsStatement LanglandsStatement.DetRatioTrivialGroup

section Curve

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A A' : GlobalChain.{u, w} X G}

/-- The image of one under the map of unit roots at a cut. -/
def rootScalar (g : unitGlobal A' ⟶ unitGlobal A) {D : GlobalCut A'.operation}
    {c : GlobalCut A.operation} (e : D = c.lift g.chain.operation) : A.algebra :=
  g.rootMap e (1 : A'.algebra)

/-- A map of unit roots is the map of algebras times the image of one. -/
theorem rootMap_eq_mul_rootScalar (g : unitGlobal A' ⟶ unitGlobal A) {D : GlobalCut A'.operation}
    {c : GlobalCut A.operation} (e : D = c.lift g.chain.operation) (x : A'.algebra) :
    g.rootMap e x = (g.chain.map.hom x * rootScalar g e : A.algebra) :=
  (congrArg (g.rootMap e) (mul_one x).symm).trans ((g.rootMap e).map_smulₛₗ x (1 : A'.algebra))

/-- The image of one squares to one. -/
theorem rootScalar_mul_self (g : unitGlobal A' ⟶ unitGlobal A) {D : GlobalCut A'.operation}
    {c : GlobalCut A.operation} (e : D = c.lift g.chain.operation) :
    rootScalar g e * rootScalar g e = 1 := by
  have h := g.square_rootMap e (congrArg Subtype.val e).le (1 : A'.algebra) (1 : A'.algebra)
  refine h.symm.trans ?_
  change g.chain.map.hom (1 * 1) = 1
  rw [mul_one, map_one]

/-- The point of the gerbe at a cut, moved by a square root of one. -/
def scalarPoint (c : GlobalCut A.operation) {t : A.algebra} (ht : t * t = 1) :
    (unitGlobal A).rootPoint c ⟶ (unitGlobal A).rootPoint c where
  point := 𝟙 _
  root := AddMonoidHom.mulLeft t
  root_smul (r x : A.algebra) := mul_left_comm t r x
  span_range_root := top_unique fun (z : A.algebra) _ => Submodule.subset_span
    ⟨t * z, show t * (t * z) = z by rw [← mul_assoc, ht, one_mul]⟩
  map_square (x y : A.algebra) := show x * y = (t * x) * (t * y) by
    rw [mul_mul_mul_comm, ht, one_mul]

/-- Square roots of one at the cuts, as a morphism over the identity of the chain. -/
def scalarEnd (s : GlobalCut A.operation → A.algebra) (hs : ∀ c, s c * s c = 1) :
    unitGlobal A ⟶ unitGlobal A where
  chain := GlobalChain.Hom.id A
  root {_ c} h := RootedGlobalChain.castPoint (RootedGlobalChain.eq_of_eq_lift_id h) ≫
    scalarPoint c (hs c)
  root_point {_ c} h := by
    refine (SquareRootPoint.comp_point _ _).trans ?_
    rw [RootedGlobalChain.castPoint_point _ (congrArg Subtype.val h).le]
    exact Category.comp_id _

/-- The images of one under the morphism given by scalars are those scalars. -/
theorem rootScalar_scalarEnd (s : GlobalCut A.operation → A.algebra) (hs : ∀ c, s c * s c = 1)
    {D c : GlobalCut A.operation} (h : D = c.lift (scalarEnd s hs).chain.operation) :
    rootScalar (scalarEnd s hs) h = s c := by
  obtain rfl := RootedGlobalChain.eq_of_eq_lift_id (A := unitGlobal A) h
  exact mul_one (s D)

end Curve

section Ratio

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A A' : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}

/-- Transfer multiplies the value at one by the scalars at the cuts before and after the run. -/
theorem transferRatio_one (f : CrossChain A B) (g : unitGlobal A' ⟶ unitGlobal A)
    (D : RootSet B.chain.operation)
    (u : CrossChain.RootRatio (A := unitGlobal A') (f.precomp g.chain) D) :
    CrossChain.transferRatio (A := unitGlobal A) f g D u (1 : A.algebra) =
      (g.chain.map.hom (u (1 : A'.algebra)) *
        (rootScalar g (CrossChain.cutBefore_precomp (A := unitGlobal A) f g D) *
          rootScalar g (CrossChain.cutAfter_precomp (A := unitGlobal A) f g D)) : A.algebra) := by
  let a : A.algebra := rootScalar g (CrossChain.cutBefore_precomp (A := unitGlobal A) f g D)
  let b : A.algebra := rootScalar g (CrossChain.cutAfter_precomp (A := unitGlobal A) f g D)
  let v := CrossChain.transferRatio (A := unitGlobal A) f g D u
  change v (1 : A.algebra) = (g.chain.map.hom (u (1 : A'.algebra)) * (a * b) : A.algebra)
  have h : v a = (g.chain.map.hom (u (1 : A'.algebra)) * b : A.algebra) :=
    (CrossChain.transferRatio_apply (A := unitGlobal A) f g D u (1 : A'.algebra)).trans
      (rootMap_eq_mul_rootScalar g _ _)
  have ha : (1 : A.algebra) = a * a := (rootScalar_mul_self g _).symm
  refine (congrArg v ha).trans ((v.map_smul a a).trans ((congrArg (a * ·) h).trans ?_))
  exact mul_left_comm a _ b

variable {χ : RatioFamily.{u, w} (StackLine.trivial (bunStack X (hopfGroup k H)))}
  {C : RootedColourChain.{u, w} k H X}

/-- The roots of a map after a morphism of chains with unit roots: the root of the identity ratio,
times the value and the scalars at the two cuts. -/
theorem precompRoot_unitGlobal (g : unitGlobal A' ⟶ unitGlobal A)
    (f : RootedCrossChain χ (unitGlobal A) C) (D : RootSet C.colourChain.chain.operation)
    (u : CrossChain.RootRatio (A := unitGlobal A') (f.chain.precomp g.chain) D) :
    f.precompRoot g D u = f.chain.map.hom (g.chain.map.hom (u (1 : A'.algebra)) *
        (rootScalar g (CrossChain.cutBefore_precomp (A := unitGlobal A) f.chain g D) *
          rootScalar g (CrossChain.cutAfter_precomp (A := unitGlobal A) f.chain g D))) •
      f.root D (LinearMap.id : A.algebra →ₗ[A.algebra] A.algebra) := by
  let v : A.algebra →ₗ[A.algebra] A.algebra := f.chain.transferRatio g D u
  refine (congrArg (f.root D) (?_ : v = v (1 : A.algebra) • LinearMap.id)).trans
    (((f.root D).map_smulₛₗ _ _).trans ?_)
  · exact LinearMap.ext_ring (mul_one (v 1)).symm
  · exact congrArg (fun z => f.chain.map.hom z • f.root D _) (transferRatio_one f.chain g D u)

/-- Scalars at the cuts over the identity of the chain act on the root by the product of those
before and after the run. -/
theorem precompRoot_scalarEnd (s : GlobalCut A.operation → A.algebra) (hs : ∀ c, s c * s c = 1)
    (f : RootedCrossChain χ (unitGlobal A) C) (D : RootSet C.colourChain.chain.operation) :
    f.precompRoot (scalarEnd s hs) D (LinearMap.id : A.algebra →ₗ[A.algebra] A.algebra) =
      f.chain.map.hom (s (CrossChain.cutBefore (A := unitGlobal A) f.chain D) *
          s (CrossChain.cutAfter (A := unitGlobal A) f.chain D)) •
        f.root D (LinearMap.id : A.algebra →ₗ[A.algebra] A.algebra) := by
  refine (precompRoot_unitGlobal (scalarEnd s hs) f D _).trans ?_
  rw [rootScalar_scalarEnd, rootScalar_scalarEnd]
  exact congrArg (fun z : A.algebra => f.chain.map.hom z •
    f.root D (LinearMap.id : A.algebra →ₗ[A.algebra] A.algebra)) (one_mul _)

/-- Negating the root at the cut before a run, and no other, negates its roots. -/
theorem exists_precompRoot_eq_neg (f : RootedCrossChain χ (unitGlobal A) C)
    (D : RootSet C.colourChain.chain.operation)
    (hD : CrossChain.cutBefore (A := unitGlobal A) f.chain D ≠
      CrossChain.cutAfter (A := unitGlobal A) f.chain D) :
    ∃ g : unitGlobal A ⟶ unitGlobal A,
      f.precompRoot g D (LinearMap.id : A.algebra →ₗ[A.algebra] A.algebra) =
        -f.root D (LinearMap.id : A.algebra →ₗ[A.algebra] A.algebra) := by
  classical
  let b := CrossChain.cutBefore (A := unitGlobal A) f.chain D
  refine ⟨scalarEnd (fun c => if c = b then -1 else 1)
    (fun c => by split_ifs <;> simp), (precompRoot_scalarEnd _ _ f D).trans ?_⟩
  rw [if_pos rfl, if_neg hD.symm, mul_one, map_neg, map_one]
  exact neg_one_smul _ _

end Ratio

section Point

open HeckePointCrossing

/-- The step is done at the cut after its run and not at the one before it. -/
theorem part_lift_before_ne_after : part.{w}.lift run.before ≠ part.lift run.after := fun h => by
  have hb : (0 : Fin 1) ∈ part.{w}.inputsBelow := ⟨rfl, (0 : Fin 1), rfl, rfl⟩
  have hm : (0 : Fin 1) ∈ (part.{w}.lift run.after).inputs :=
    Or.inl ⟨rfl, (0 : Fin 1), Or.inr trivial, rfl, rfl⟩
  rw [← h] at hm
  rcases hm with ⟨-, a', ha', -⟩ | ⟨hn, -⟩
  · exact ha'.1 trivial
  · exact hn hb

variable (H : Type) [CommRing H] [HopfAlgebra ℚ H]
  [Flat (hopfGroup ℚ H).hom] [LocallyOfFinitePresentation (hopfGroup ℚ H).hom]

/-- So the cuts before and after the run of the crossing differ. -/
theorem cutBefore_crossing_ne_cutAfter :
    CrossChain.cutBefore (A := unitGlobal (global.{w} (hopfGroup ℚ H)))
        (crossing (hopfGroup ℚ H)) run ≠
      CrossChain.cutAfter (A := unitGlobal (global.{w} (hopfGroup ℚ H)))
        (crossing (hopfGroup ℚ H)) run :=
  fun h => part_lift_before_ne_after (congrArg Subtype.val h)

end Point

end LanglandsTheory.RootedCross

end
