import Canon.LanglandsStatement.DetRatio
import Canon.Lemmas.LanglandsStatement.RunDetTrivialGroup
import Canon.Lemmas.LanglandsStatement.SurfaceBundles.LineRatios
import Canon.Lemmas.LanglandsStatement.ZeroSections

/-!
# Ratios of any line where bundles extend over graphs

For a finite group with no Lie algebra relative determinants are free, and where bundles extend over
graphs the values of a line at the bundles of a chain are identified with each other.  So every line
on the stack of bundles has a family of ratios, not only the determinant line.

## Main definitions

* `LanglandsStatement.SurfaceBundles.extendedFamily L`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace LanglandsStatement.SurfaceBundles

open DetRatioTrivialGroup GlobalChain

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Subsingleton (HopfAlgebra.PointDerivation k H)] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [ExtendsOverGraphs X] [IsIntegralHom (hopfGroup k H).hom]
  [Smooth (hopfGroup k H).hom] (L : StackLine (bunStack X (hopfGroup k H)))

section Values

variable {A A' : GlobalChain.{u, w} X (hopfGroup k H)} {B B' : ColourChain.{u, w} X (hopfGroup k H)}

/-- The ratio of a map to the identification of the bundles at two cuts. -/
def ratioValue (f : CrossChain A B) {n n' : ChainNode B.chain.operation} {hn : n.punctured = ∅}
    {hn' : n'.punctured = ∅} (a : f.LineRatio L n n' hn hn') : A.algebra :=
  cutValue L (c := f.cut n hn) (c' := f.cut n' hn') a

/-- The ratios, in the relative determinant. -/
def ratioMap (f : CrossChain A B) (D : RootSet B.chain.operation) : f.RatioMap L D where
  toFun a := runMultiple B.chain D (f.map.hom (ratioValue L f a))
  map_add' a b := (congrArg (fun t => runMultiple B.chain D (f.map.hom t))
    (cutValue_add L (c := f.cut D.before rfl) (c' := f.cut D.after rfl) a b)).trans
      ((congrArg (runMultiple B.chain D) (map_add f.map.hom _ _)).trans (map_add _ _ _))
  map_smul' r a := (congrArg (fun t => runMultiple B.chain D (f.map.hom t))
    (cutValue_smul' L (c := f.cut D.before rfl) (c' := f.cut D.after rfl) r a)).trans
      ((congrArg (runMultiple B.chain D) (map_mul f.map.hom _ _)).trans
        ((runMultiple B.chain D).map_smul _ _))

omit [Algebra.FiniteType k H] [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- Corresponding maps have corresponding ratios. -/
theorem ratioValue_of_carries (f : CrossChain A B) (f' : CrossChain A' B') (g : Hom A A')
    {n₀ n₁ : ChainNode B.chain.operation} {m₀ m₁ : ChainNode B'.chain.operation}
    {hn₀ : n₀.punctured = ∅} {hn₁ : n₁.punctured = ∅} {hm₀ : m₀.punctured = ∅}
    {hm₁ : m₁.punctured = ∅} (h₀ : (f.cut n₀ hn₀).1 ≤ (f'.cut m₀ hm₀).1.lift g.operation)
    (h₁ : (f.cut n₁ hn₁).1 ≤ (f'.cut m₁ hm₁).1.lift g.operation)
    {a : f.LineRatio L n₀ n₁ hn₀ hn₁} {b : f'.LineRatio L m₀ m₁ hm₀ hm₁}
    (h : L.Carries (cutMap g h₀) (cutMap g h₁) a b) :
    g.map.hom (ratioValue L f a) = ratioValue L f' b :=
  map_cutValue L g h₀ h₁ h

end Values

/-- **The family of ratios** of any line. -/
def extendedFamily : RatioFamily.{u, w} L where
  ratio f D := ratioMap L f D
  span_range {A B} f D :=
    span_eq_top (v := 1) (u := 1) (one_mul 1)
      ⟨compareLine L (f.cut D.before rfl) (f.cut D.after rfl),
        congrArg (runMultiple B.chain D) ((congrArg f.map.hom (cutValue_compareLine L _ _)).trans
          (map_one f.map.hom))⟩
  precomp {A A' B} f g D a b h :=
    congrArg (fun t => runMultiple B.chain D (f.map.hom t))
      (ratioValue_of_carries L (f.precomp g) f g _ _ h)
  postcomp {A B B'} f h {D D'} hD a a' haa z := by
    have e : ratioValue L f a = ratioValue L (f.postcomp h) a' :=
      ratioValue_of_carries L f (f.postcomp h) (𝟙 A) _ _ haa
    obtain ⟨y, rfl⟩ := (runMultiple B'.chain D').surjective z
    refine (isRunPushed_runMultiple_iff (ColourChain.Hom.chain h) hD).trans ?_
    refine Iff.trans ?_ (runMultiple B'.chain D').injective.eq_iff.symm
    exact Eq.congr_right (congrArg (f.postcomp h).map.hom e)
  split {A B} f {D₁ D₂ D₃} h a₀ b₀ a b ha hb := by
    have e₁ : ratioValue L f a₀ = ratioValue L f a := ratioValue_of_carries L f f (𝟙 A) _ _ ha
    have e₂ : ratioValue L f b₀ = ratioValue L f b := ratioValue_of_carries L f f (𝟙 A) _ _ hb
    refine (isRunComposite_runMultiple_iff h).2 ?_
    refine (congrArg f.map.hom ((cutValue_comp L (c := f.cut D₃.before rfl)
      (c' := f.cut h.middle rfl) (c'' := f.cut D₃.after rfl) a₀ b₀).trans
        (congrArg₂ (· * ·) e₁ e₂))).trans (map_mul f.map.hom _ _)

end LanglandsStatement.SurfaceBundles

end
