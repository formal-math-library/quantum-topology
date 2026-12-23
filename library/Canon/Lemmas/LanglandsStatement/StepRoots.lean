import Canon.LanglandsStatement.RootedCrossChain
import Canon.Lemmas.LanglandsStatement.HeckePointCrossing
import Canon.Lemmas.LanglandsStatement.UnitRootsTrivialGroup

/-!
# Roots of one step from lines with a trivial square

For a group with no Lie algebra the relative determinant of a step is free.  So over one step every
line with its square identified with the algebra is a root, and the maps of such lines that respect
the squares are morphisms.

## Main definitions

* `LanglandsStatement.StepRoots.roots`: a line with trivial square as root of one step.
* `LanglandsStatement.StepRoots.rootsMap`: maps of lines as morphisms.
* `LanglandsStatement.StepRoots.discs`: trivial bundles on the discs of a step at a rational point.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands
open scoped TensorProduct

namespace LanglandsStatement.StepRoots

open DetRatioTrivialGroup HeckePointCrossing ChainPoint.Sanity

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The chain has no run in two parts: it is at most one step. -/
abbrev IsStep (B : ColourChain.{u, w} X (hopfGroup k H)) : Prop :=
  ∀ D₁ D₂ D₃ : RootSet B.chain.operation, ¬ RootSet.IsSplit D₁ D₂ D₃

section Roots

variable [Algebra.FiniteType k H] [Subsingleton (HopfAlgebra.PointDerivation k H)]
  {B C : ColourChain.{u, w} X (hopfGroup k H)}

/-- The square of a line, read in the relative determinant of a run. -/
def lineSquare (B : ColourChain.{u, w} X (hopfGroup k H)) (D : RootSet B.chain.operation)
    {M : ModuleCat.{u} B.chain.algebra}
    (e : M ⊗[B.chain.algebra] M ≃ₗ[B.chain.algebra] B.chain.algebra) : B.chain.SquareMap D M :=
  (e.trans (runMultiple B.chain D)).toLinearMap

/-- A map of lines that respects the squares respects those in the relative determinants. -/
theorem isRunPushed_lineSquare (g : B ⟶ C) {D : RootSet B.chain.operation}
    {D' : RootSet C.chain.operation}
    (h : RootSet.IsComap (ColourChain.Hom.chain g).operation D D')
    {M : ModuleCat.{u} B.chain.algebra}
    {e : M ⊗[B.chain.algebra] M ≃ₗ[B.chain.algebra] B.chain.algebra}
    {N : ModuleCat.{u} C.chain.algebra}
    {e' : N ⊗[C.chain.algebra] N ≃ₗ[C.chain.algebra] C.chain.algebra}
    {m : M →ₛₗ[(ColourChain.Hom.chain g).map.hom.toRingHom] N}
    (he : ∀ a b, e' (m a ⊗ₜ m b) = (ColourChain.Hom.chain g).map.hom (e (a ⊗ₜ b))) (a b : M) :
    ChainPoint.IsRunPushed (ColourChain.Hom.chain g) h (lineSquare B D e (a ⊗ₜ b))
      (lineSquare C D' e' (m a ⊗ₜ m b)) :=
  (isRunPushed_runMultiple_iff (ColourChain.Hom.chain g) h).2 (he a b)

/-- A line with trivial square, as root of a step. -/
@[reducible] def roots (hB : IsStep B) (M : ModuleCat.{u} B.chain.algebra)
    (hM : Module.Invertible B.chain.algebra M)
    (e : M ⊗[B.chain.algebra] M ≃ₗ[B.chain.algebra] B.chain.algebra) :
    RootedColourChain.{u, w} k H X where
  operation := B.operation
  point :=
    { chain := B.chain
      root _ := M
      invertible _ := hM
      square D := lineSquare B D e
      square_bijective D := (e.trans (runMultiple B.chain D)).bijective
      mul h := (hB _ _ _ h).elim
      mul_bijective h := (hB _ _ _ h).elim
      square_mul h := (hB _ _ _ h).elim
      mul_mul h := (hB _ _ _ h).elim
      mul_swap h := (hB _ _ _ h).elim }
  operation_eq := B.operation_eq

/-- Maps of lines along maps of chains that span and respect the squares are morphisms. -/
def rootsMap (g : B ⟶ C) {hB : IsStep B} {hC : IsStep C} {M : ModuleCat.{u} B.chain.algebra}
    {hM : Module.Invertible B.chain.algebra M}
    {e : M ⊗[B.chain.algebra] M ≃ₗ[B.chain.algebra] B.chain.algebra}
    {N : ModuleCat.{u} C.chain.algebra} {hN : Module.Invertible C.chain.algebra N}
    {e' : N ⊗[C.chain.algebra] N ≃ₗ[C.chain.algebra] C.chain.algebra}
    (m : M →ₛₗ[(ColourChain.Hom.chain g).map.hom.toRingHom] N)
    (hm : Submodule.span C.chain.algebra (Set.range m) = ⊤)
    (he : ∀ a b, e' (m a ⊗ₜ m b) = (ColourChain.Hom.chain g).map.hom (e (a ⊗ₜ b))) :
    roots hB M hM e ⟶ roots hC N hN e' where
  operation := ColourChain.Hom.operation g
  point :=
    { chain := ColourChain.Hom.chain g
      root _ := m
      span_root _ := hm
      root_square {D D'} h a b := by
        have key := isRunPushed_lineSquare g h he a b
        dsimp only [roots]
        exact key
      root_mul _ _ _ h := (hB _ _ _ h).elim }
  operation_eq := ColourChain.Hom.operation_eq g

end Roots

section Discs

omit [IsProper X.hom] in
/-- Along a map of algebras a rational point stays the same. -/
theorem constantPoint_eq (x : testScheme (CommAlgCat.of k k) ⟶ X) {R S : CommAlgCat.{u} k}
    (φ : R ⟶ S) : testHom (CommAlgCat.ofHom (Algebra.ofId k S)) ≫ x =
      testHom φ ≫ testHom (CommAlgCat.ofHom (Algebra.ofId k R)) ≫ x := by
  rw [← Category.assoc, ← PuncturedDiscData.testHom_comp]
  exact congrArg (fun ψ => testHom ψ ≫ x) (CommAlgCat.hom_ext (Subsingleton.elim _ _))

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

variable (H) in
/-- Trivial bundles on the discs of one step at a rational point, over an algebra. -/
abbrev discs (x : testScheme (CommAlgCat.of k k) ⟶ X) (R : CommAlgCat.{u} k) :
    ColourChain.{u, w} X (hopfGroup k H) :=
  ⟨colourStep, trivialPoint (R := R) _
    (fun _ => testHom (CommAlgCat.ofHom (Algebra.ofId k R)) ≫ x) fun _ _ h => absurd trivial h, rfl⟩

/-- They are one step. -/
theorem isStep_discs (x : testScheme (CommAlgCat.of k k) ⟶ X) (R : CommAlgCat.{u} k) :
    IsStep (discs.{u, w} H x R) := fun D₁ D₂ _ h => by
  obtain ⟨a, ha⟩ := D₁.nonempty
  obtain ⟨b, hb⟩ := D₂.nonempty
  obtain rfl : a = b := Subsingleton.elim (α := Fin 1) a b
  exact Set.disjoint_left.1 h.disjoint ha hb

omit [IsProper X.hom] in
/-- The square of maps of trivial bundles, for bundles and maps equal to such. -/
theorem square_of_eq {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {Y₀ Y₁ Y₁' Y₂ : Over (Spec (CommRingCat.of k))}
    {P₀ : SchemeTorsor G Y₀} {P₁ : SchemeTorsor G Y₁} {P₁' : SchemeTorsor G Y₁'}
    {P₂ : SchemeTorsor G Y₂} {p : Y₂ ⟶ Y₁} {q : Y₁ ⟶ Y₀} {p' : Y₂ ⟶ Y₁'} {q' : Y₁' ⟶ Y₀}
    {r : SchemeTorsor.MapOver p P₂ P₁} {s : SchemeTorsor.MapOver q P₁ P₀}
    {s' : SchemeTorsor.MapOver p' P₂ P₁'} {r' : SchemeTorsor.MapOver q' P₁' P₀}
    (h₀ : P₀ = .trivial G Y₀) (h₁ : P₁ = .trivial G Y₁) (h₁' : P₁' = .trivial G Y₁')
    (h₂ : P₂ = .trivial G Y₂) (hr : HEq r (trivialMap (G := G) p))
    (hs : HEq s (trivialMap (G := G) q)) (hs' : HEq s' (trivialMap (G := G) p'))
    (hr' : HEq r' (trivialMap (G := G) q')) (e : p ≫ q = p' ≫ q') :
    r.hom ≫ s.hom = s'.hom ≫ r'.hom := by
  subst h₀ h₁ h₁' h₂ hr hs hs' hr'
  exact trivialMap_square e

variable (H) in
/-- The map of these discs along a map of algebras. -/
def discsMap (x : testScheme (CommAlgCat.of k k) ⟶ X) {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    discs.{u, w} H x R ⟶ discs H x S where
  operation := 𝟙 _
  chain :=
    { operation := 𝟙 _
      map := φ
      points_eq _ := constantPoint_eq x φ
      torsor _ := trivialMap _
      naturality _ := square_of_eq rfl rfl rfl rfl .rfl .rfl .rfl .rfl
        (functionsTestHom_square _ _ _ _
          ((Category.comp_id φ).trans (Category.id_comp φ).symm)) }
  operation_eq := (𝟙 (discs H x R) : discs H x R ⟶ discs H x R).operation_eq

omit [IsProper X.hom] in
/-- The composite of four maps of trivial bundles, for bundles and maps equal to such. -/
theorem comp_of_eq {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {Y₀ Y₁ Y₂ Y₃ Y₄ : Over (Spec (CommRingCat.of k))}
    {P₀ : SchemeTorsor G Y₀} {P₁ : SchemeTorsor G Y₁} {P₂ : SchemeTorsor G Y₂}
    {P₃ : SchemeTorsor G Y₃} {P₄ : SchemeTorsor G Y₄} {p : Y₄ ⟶ Y₃} {q : Y₃ ⟶ Y₂} {r : Y₂ ⟶ Y₁}
    {t : Y₁ ⟶ Y₀} {c : Y₄ ⟶ Y₀} {u : SchemeTorsor.MapOver p P₄ P₃}
    {v : SchemeTorsor.MapOver q P₃ P₂} {m : SchemeTorsor.MapOver r P₂ P₁}
    {n : SchemeTorsor.MapOver t P₁ P₀} {z : SchemeTorsor.MapOver c P₄ P₀}
    (h₀ : P₀ = .trivial G Y₀) (h₁ : P₁ = .trivial G Y₁) (h₂ : P₂ = .trivial G Y₂)
    (h₃ : P₃ = .trivial G Y₃) (h₄ : P₄ = .trivial G Y₄) (hu : HEq u (trivialMap (G := G) p))
    (hv : HEq v (trivialMap (G := G) q)) (hm : HEq m (trivialMap (G := G) r))
    (hn : HEq n (trivialMap (G := G) t)) (hz : HEq z (trivialMap (G := G) c))
    (e : p ≫ q ≫ r ≫ t = c) : ((u.hom ≫ v.hom) ≫ m.hom) ≫ n.hom = z.hom := by
  subst h₀ h₁ h₂ h₃ h₄ hu hv hm hn hz
  rw [trivialMap_comp rfl, trivialMap_comp rfl]
  exact trivialMap_comp (by simpa using e)

/-- The maps of discs compose as those of algebras. -/
theorem discsMap_comp (x : testScheme (CommAlgCat.of k k) ⟶ X) {R S T : CommAlgCat.{u} k}
    (φ : R ⟶ S) (ψ : S ⟶ T) :
    discsMap.{u, w} H x φ ≫ discsMap H x ψ = discsMap H x (φ ≫ ψ) := by
  have hc : ChainPoint.Hom.comp (ColourChain.Hom.chain (discsMap.{u, w} H x φ))
      (ColourChain.Hom.chain (discsMap H x ψ)) =
      ColourChain.Hom.chain (discsMap H x (φ ≫ ψ)) := by
    refine ChainPoint.Hom.ext' (Category.id_comp _) rfl fun n => ?_
    refine comp_of_eq rfl rfl rfl rfl rfl .rfl .rfl .rfl .rfl .rfl ?_
    refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·)
      (ChainPoint.functionsTestHom_comp _ _ (_ ≫ _) rfl)).trans
        (ChainPoint.functionsTestHom_comp _ _ (_ ≫ _) rfl))).trans
          (ChainPoint.functionsTestHom_comp _ _ _ ?_)
    change ((𝟙 R ≫ 𝟙 R) ≫ φ) ≫ ψ = φ ≫ ψ
    simp
  exact ColourChain.Hom.ext' (Category.id_comp _) hc

end Discs

end LanglandsStatement.StepRoots

end
