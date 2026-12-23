import Canon.LanglandsStatement.RootedCrossChain

/-!
# Signs of the roots at the cuts of a chain on the curve

Square roots of one at the cuts of a chain with roots on the curve are a morphism over the identity
of the chain.  Before a map to discs it multiplies the roots of a run by the scalars at the cuts
before and after it.  These cuts differ, so the roots of a run can be negated from the curve.

## Main definitions and results

* `LanglandsTheory.RootedCross.cutSigns`: the morphism of signs at the cuts.
* `LanglandsTheory.RootedCross.precompRoot_cutSigns`: its effect on the roots of a run.
* `LanglandsTheory.RootedCross.exists_precompRoot_eq_neg_root`: the roots of a run can be negated.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open scoped TensorProduct

namespace LanglandsTheory.RootedCross

section Curve

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  (A : RootedGlobalChain.{u, w} L)

/-- The point of the gerbe at a cut, with its root multiplied by a square root of one. -/
def signPoint (c : GlobalCut A.chain.operation) {t : A.chain.algebra} (ht : t * t = 1) :
    A.rootPoint c ⟶ A.rootPoint c where
  point := 𝟙 _
  root := (t • (LinearMap.id : A.rootModule c →ₗ[A.chain.algebra] A.rootModule c)).toAddMonoidHom
  root_smul r x := smul_comm t (show A.chain.algebra from r) (show A.rootModule c from x)
  span_range_root := top_unique fun z _ => Submodule.subset_span
    ⟨t • (show A.rootModule c from z), (smul_smul t t (show A.rootModule c from z)).trans
      ((congrArg (· • (show A.rootModule c from z)) ht).trans (one_smul _ _))⟩
  map_square x y := (L.map_id _ _).trans (by
    let s : A.rootModule c →ₗ[A.chain.algebra] A.rootModule c →ₗ[A.chain.algebra] A.lineModule c :=
      A.square c
    change s x y = s (t • (show A.rootModule c from x)) (t • (show A.rootModule c from y))
    rw [LinearMap.map_smul₂, map_smul, smul_smul, ht, one_smul])

/-- Square roots of one at the cuts, as a morphism over the identity of the chain. -/
def cutSigns (s : GlobalCut A.chain.operation → A.chain.algebra) (hs : ∀ c, s c * s c = 1) :
    A ⟶ A where
  chain := GlobalChain.Hom.id A.chain
  root {_ c} h := RootedGlobalChain.castPoint (RootedGlobalChain.eq_of_eq_lift_id h) ≫
    signPoint A c (hs c)
  root_point {_ c} h := by
    refine (SquareRootPoint.comp_point _ _).trans ?_
    rw [RootedGlobalChain.castPoint_point _ (congrArg Subtype.val h).le]
    exact Category.comp_id _

/-- It multiplies the roots at a cut by the scalar there. -/
theorem rootMap_cutSigns (s : GlobalCut A.chain.operation → A.chain.algebra)
    (hs : ∀ c, s c * s c = 1) {D c : GlobalCut A.chain.operation}
    (h : D = c.lift (cutSigns A s hs).chain.operation) (e : D = c) (x : A.rootModule D) :
    RootedGlobalChain.Hom.rootMap (cutSigns A s hs) h x = s c • A.rootCast e x := by
  subst e
  rfl

end Curve

section Run

/-- The steps of a run are done at the node after it and not at the one before it. -/
theorem lift_before_ne_lift_after {ρ : ModuleOperation.{w}} {τ : ColourOperation.{w}}
    (f : CrossMap ρ τ) (D : RootSet (ColourOperation.toFactorisation.obj τ)) :
    f.lift D.before ≠ f.lift D.after := fun h => by
  obtain ⟨a', ha'⟩ := D.nonempty
  obtain ⟨hk, hr⟩ := D.subset_heckeInputs ha'
  obtain ⟨a, ha, -, hka, -⟩ := f.pre.points.exists_eq_label a' hk 0
  have hm : a ∈ (f.lift D.before).inputs := h ▸ Or.inl ⟨hka, a', Or.inr ha', ha, hr⟩
  rcases hm with ⟨-, b, hb, hab, -⟩ | ⟨hn, -⟩
  · obtain rfl : a' = b := Option.some_injective _ (ha.symm.trans hab)
    exact hb.1 ha'
  · exact hn ⟨hka, a', ha, hr⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {A : RootedGlobalChain.{u, w} L}

/-- So the cuts before and after a run differ. -/
theorem cutBefore_ne_cutAfter {B : ColourChain.{u, w} X (hopfGroup k H)}
    (f : CrossChain A.chain B) (D : RootSet B.chain.operation) :
    f.cutBefore D ≠ f.cutAfter D := fun h => by
  obtain ⟨τ, c, e⟩ := B
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := c
  dsimp only at e
  subst e
  exact lift_before_ne_lift_after f.operation D (congrArg Subtype.val h)

variable [Algebra.FiniteType k H] {χ : RatioFamily.{u, w} L} {B : RootedColourChain.{u, w} k H X}

/-- Before a map to discs signs at the cuts multiply the roots of a run by those at the cuts before
and after it. -/
theorem precompRoot_cutSigns (f : RootedCrossChain χ A B)
    (s : GlobalCut A.chain.operation → A.chain.algebra) (hs : ∀ c, s c * s c = 1)
    (D : RootSet B.colourChain.chain.operation)
    (u : (f.chain.precomp (cutSigns A s hs).chain).RootRatio D) (u' : f.chain.RootRatio D)
    (hu : ∀ (eb : (f.chain.precomp (cutSigns A s hs).chain).cutBefore D = f.chain.cutBefore D)
      (ea : (f.chain.precomp (cutSigns A s hs).chain).cutAfter D = f.chain.cutAfter D) x,
        u' (A.rootCast eb x) = A.rootCast ea (u x)) :
    f.precompRoot (cutSigns A s hs) D u =
      f.chain.map.hom (s (f.chain.cutBefore D) * s (f.chain.cutAfter D)) • f.root D u' := by
  have eb := RootedGlobalChain.eq_of_eq_lift_id (A := A)
    (f.chain.cutBefore_precomp (cutSigns A s hs) D)
  have ea := RootedGlobalChain.eq_of_eq_lift_id (A := A)
    (f.chain.cutAfter_precomp (cutSigns A s hs) D)
  refine (congrArg (f.root D) (transfer_eq _ _ (v := (s (f.chain.cutBefore D) *
    s (f.chain.cutAfter D)) • u') fun x => ?_)).trans ((f.root D).map_smulₛₗ _ _)
  rw [rootMap_cutSigns A s hs _ eb, rootMap_cutSigns A s hs _ ea, LinearMap.smul_apply, map_smul,
    smul_smul, mul_right_comm, hs, one_mul, hu eb ea]

/-- **The roots of a run can be negated from the curve**: by negating the root at the cut before
it, and no other. -/
theorem exists_precompRoot_eq_neg_root (f : RootedCrossChain χ A B)
    (D : RootSet B.colourChain.chain.operation) :
    ∃ g : A ⟶ A, g.chain = GlobalChain.Hom.id A.chain ∧
      ∀ (u : (f.chain.precomp g.chain).RootRatio D) (u' : f.chain.RootRatio D),
        (∀ (eb : (f.chain.precomp g.chain).cutBefore D = f.chain.cutBefore D)
          (ea : (f.chain.precomp g.chain).cutAfter D = f.chain.cutAfter D) x,
            u' (A.rootCast eb x) = A.rootCast ea (u x)) →
          f.precompRoot g D u = -f.root D u' := by
  classical
  refine ⟨cutSigns A (fun c => if c = f.chain.cutBefore D then -1 else 1) fun c => by
    split_ifs <;> simp, rfl, fun u u' hu => (precompRoot_cutSigns f _ _ D u u' hu).trans ?_⟩
  rw [if_pos rfl, if_neg (cutBefore_ne_cutAfter f.chain D).symm, mul_one, map_neg, map_one]
  exact neg_one_smul _ _

end Run

end LanglandsTheory.RootedCross

end
