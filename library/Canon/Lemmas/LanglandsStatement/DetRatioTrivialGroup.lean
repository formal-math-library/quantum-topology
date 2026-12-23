import Canon.LanglandsStatement.DetRatio
import Canon.Lemmas.LanglandsStatement.DetLine.ZeroLieAlgebra
import Canon.Lemmas.LanglandsStatement.RunDetTrivialGroup
import Canon.Lemmas.LanglandsStatement.ZeroSections

/-!
# The ratios of the trivial line for groups with no Lie algebra

For a group with no Lie algebra the trivial line is the determinant line, and evaluating at one
identifies its ratios along runs of modifications with the relative determinants, which are free on
the identity of the determinant of zero.

## Main results

* `LanglandsStatement.DetRatioTrivialGroup.isDetRatio_family`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace LanglandsStatement.DetRatioTrivialGroup

section Group

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Subsingleton (HopfAlgebra.PointDerivation k H)] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom]

/-- The trivial line. -/
abbrev line : StackLine (bunStack X (hopfGroup k H)) :=
  StackLine.trivial _

/-- The value at one. -/
def value {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
    (f : CrossChain A B) {n n' : ChainNode B.chain.operation} {hn : n.punctured = ∅}
    {hn' : n'.punctured = ∅} : f.LineRatio line n n' hn hn' →ₗ[A.algebra] A.algebra where
  toFun a := a (1 : A.algebra)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value at one times a scalar, over the algebra of the discs. -/
def coefficient {A : GlobalChain.{u, w} X (hopfGroup k H)}
    {B : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A B)
    {n n' : ChainNode B.chain.operation} {hn : n.punctured = ∅} {hn' : n'.punctured = ∅} (c : k) :
    f.LineRatio line n n' hn hn' →ₛₗ[f.map.hom.toRingHom] B.chain.algebra where
  toFun a := algebraMap k B.chain.algebra c * f.map.hom (value f a)
  map_add' a b := by rw [map_add, map_add, mul_add]
  map_smul' r a := by
    rw [map_smul, smul_eq_mul, map_mul, mul_left_comm]
    rfl

/-- The values at one times the scalars, as a map to a relative determinant. -/
def scaledMap {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
    (f : CrossChain A B) (D : RootSet B.chain.operation) (c : k) : f.RatioMap line D where
  toFun a := runMultiple B.chain D (coefficient f c a)
  map_add' a b := (congrArg (runMultiple B.chain D) ((coefficient f c).map_add a b)).trans
    (map_add _ _ _)
  map_smul' r a := (congrArg (runMultiple B.chain D) ((coefficient f c).map_smulₛₗ r a)).trans
    ((runMultiple B.chain D).map_smul _ _)

section Laws

variable {A A' : GlobalChain.{u, w} X (hopfGroup k H)}
  {B B' : ColourChain.{u, w} X (hopfGroup k H)}

omit [Algebra.FiniteType k H] [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- Of a composite the value at one is the product. -/
theorem value_comp (f : CrossChain A B) {n n' n'' : ChainNode B.chain.operation}
    {hn : n.punctured = ∅} {hn' : n'.punctured = ∅} {hn'' : n''.punctured = ∅}
    (a : f.LineRatio line n n' hn hn') (b : f.LineRatio line n' n'' hn' hn'') :
    value f (b ∘ₗ a) = value f a * value f b :=
  (congrArg (fun t => b t) (mul_one (value f a)).symm).trans (b.map_smul (value f a) _)

omit [Algebra.FiniteType k H] [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- Along identities of bundles corresponding maps have equal values. -/
theorem value_eq_of_carries {f : CrossChain A B} {f' : CrossChain A B'}
    {n₀ n₁ : ChainNode B.chain.operation} {m₀ m₁ : ChainNode B'.chain.operation}
    {hn₀ : n₀.punctured = ∅} {hn₁ : n₁.punctured = ∅} {hm₀ : m₀.punctured = ∅}
    {hm₁ : m₁.punctured = ∅} {φ : f.cutPoint n₀ hn₀ ⟶ f'.cutPoint m₀ hm₀}
    {ψ : f.cutPoint n₁ hn₁ ⟶ f'.cutPoint m₁ hm₁} {a : f.LineRatio line n₀ n₁ hn₀ hn₁}
    {b : f'.LineRatio line m₀ m₁ hm₀ hm₁} (hφ : BunPoint.Hom.map φ = 𝟙 A.algebra)
    (hψ : BunPoint.Hom.map ψ = 𝟙 A.algebra) (h : line.Carries φ ψ a b) :
    value f a = value f' b := by
  have h₁ : b ((BunPoint.Hom.map φ).hom (1 : A.algebra)) =
      (BunPoint.Hom.map ψ).hom (a (1 : A.algebra)) :=
    h (show A.algebra from 1)
  rw [hφ, hψ] at h₁
  exact h₁.symm

/-- A scalar that is not zero gives a spanning map. -/
theorem spans_scaledMap (f : CrossChain A B) (D : RootSet B.chain.operation) {c : k} (h : c ≠ 0) :
    Submodule.span B.chain.algebra (Set.range (scaledMap f D c)) = ⊤ :=
  span_eq_top (v := algebraMap k B.chain.algebra c⁻¹)
    (u := algebraMap k B.chain.algebra c)
    (by rw [← map_mul, inv_mul_cancel₀ h, map_one])
    ⟨(LinearMap.id : A.algebra →ₗ[A.algebra] A.algebra), congrArg (runMultiple B.chain D)
      ((congrArg _ (map_one f.map.hom)).trans (mul_one _))⟩

/-- A scalar commutes with maps of chains on the curve. -/
theorem isPrecompRatio_scaledMap (f : CrossChain A B) (g : A' ⟶ A)
    (D : RootSet B.chain.operation) (c : k) :
    ∀ (a : (f.precomp g).LineRatio line D.before D.after rfl rfl)
      (b : f.LineRatio line D.before D.after rfl rfl),
      line.Carries (f.precompCutMap g D.before rfl) (f.precompCutMap g D.after rfl) a b →
        scaledMap (f.precomp g) D c a = scaledMap f D c b := by
  intro a b hab
  have e : b ((GlobalChain.Hom.map g).hom (1 : A'.algebra)) =
      (GlobalChain.Hom.map g).hom (a (1 : A'.algebra)) :=
    hab (show A'.algebra from 1)
  rw [map_one] at e
  change runMultiple B.chain D (algebraMap k _ c *
      f.map.hom ((GlobalChain.Hom.map g).hom (a (1 : A'.algebra)))) =
    runMultiple B.chain D (algebraMap k _ c * f.map.hom (b (1 : A.algebra)))
  rw [e]

/-- A scalar commutes with maps of chains on discs. -/
theorem isPostcompRatio_scaledMap (f : CrossChain A B) (h : B ⟶ B')
    {D : RootSet B.chain.operation} {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D') (c : k) :
    ∀ (a : f.LineRatio line D.before D.after rfl rfl)
      (a' : (f.postcomp h).LineRatio line D'.before D'.after rfl rfl),
      line.Carries (f.postcompCutMap h hD.before_le_lift D'.labels_nonempty rfl rfl)
          (f.postcompCutMap h hD.after_le_lift D'.labels_nonempty rfl rfl) a a' →
        ∀ z : B'.chain.RunDet D', ChainPoint.IsRunPushed (ColourChain.Hom.chain h) hD
          (scaledMap f D c a) z ↔ z = scaledMap (f.postcomp h) D' c a' := by
  intro a a' haa
  have e : (f.postcomp h).map.hom (value (f.postcomp h) a') =
      (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom (f.map.hom (value f a)) :=
    (congrArg (f.postcomp h).map.hom (value_eq_of_carries rfl rfl haa).symm).trans rfl
  have hc : algebraMap k B'.chain.algebra c * (f.postcomp h).map.hom (value (f.postcomp h) a') =
      (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom
        (algebraMap k B.chain.algebra c * f.map.hom (value f a)) :=
    (congrArg (algebraMap k B'.chain.algebra c * ·) e).trans
      ((congrArg (· * _) ((ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom.commutes c).symm).trans
        (map_mul _ _ _).symm)
  intro z
  obtain ⟨y, rfl⟩ := (runMultiple B'.chain D').surjective z
  exact (isRunPushed_runMultiple_iff (ColourChain.Hom.chain h) hD).trans
    ((Eq.congr_right hc.symm).trans (runMultiple B'.chain D').injective.eq_iff.symm)

/-- A multiplicative scalar commutes with composing runs. -/
theorem isSplitRatio_scaledMap (f : CrossChain A B) {D₁ D₂ D₃ : RootSet B.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) (c₁ c₂ : k) :
    f.IsSplitRatio h (scaledMap f D₁ c₁) (scaledMap f D₂ c₂) (scaledMap f D₃ (c₁ * c₂)) := by
  intro a₀ b₀ a b ha hb
  have e₀ : f.map.hom (value f (b₀ ∘ₗ a₀)) = f.map.hom (value f a) * f.map.hom (value f b) :=
    (congrArg f.map.hom ((value_comp f a₀ b₀).trans (congrArg₂ (· * ·)
      (value_eq_of_carries rfl rfl ha) (value_eq_of_carries rfl rfl hb)))).trans (map_mul _ _ _)
  exact (isRunComposite_runMultiple_iff h).2
    ((congrArg₂ (· * ·) (map_mul (algebraMap k B.chain.algebra) c₁ c₂) e₀).trans
      (mul_mul_mul_comm _ _ _ _))

end Laws

/-- The values of a family at each map and run are those at one times given scalars. -/
def HasScalars (χ : RatioFamily.{u, w} (line (X := X) (H := H)))
    (c : ∀ {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)},
      CrossChain A B → RootSet B.chain.operation → k) : Prop :=
  ∀ {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
    (f : CrossChain A B) (D : RootSet B.chain.operation), χ f D = scaledMap f D (c f D)

/-- The family of values at one. -/
def family : RatioFamily.{u, w} (line (X := X) (H := H)) where
  ratio f D := scaledMap f D 1
  span_range f D := spans_scaledMap f D one_ne_zero
  precomp f g D := isPrecompRatio_scaledMap f g D 1
  postcomp f h _ _ hD := isPostcompRatio_scaledMap f h hD 1
  split {A B} f {D₁ D₂ D₃} h := by
    have e := isSplitRatio_scaledMap f h 1 1
    rw [mul_one] at e
    exact e

/-- The family of values at one is one of the determinant line. -/
theorem isDetRatio_family : IsDetRatio (family.{u, w} (X := X) (H := H)) :=
  ⟨isDetLine_trivial_of_subsingleton⟩

end Group

end LanglandsStatement.DetRatioTrivialGroup

end
