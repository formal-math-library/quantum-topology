import Canon.Lemmas.LanglandsSpectral.HK.Segal.Density
import Canon.LanglandsStatement.GlobalChain

/-!
# The parts of the curve of nodes under a change of test scheme

A change of test scheme that takes the punctured points of a node onto those of another pulls
back the part of the curve of the first to that of the second.  So this holds for the lift of a
node of a part, and there the bundles of a chain are identified along an isomorphism of algebras.

## Main results

* `LanglandsSpectral.isPullback_domainHom`
* `LanglandsSpectral.isIso_liftDomain`, `LanglandsSpectral.isIso_torsor_hom`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement
open BeilinsonDrinfeldGrassmannian (isPullback_of_preimage)

namespace LanglandsSpectral

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {ρ ρ' : ModuleOperation.{w}} {R R' : CommAlgCat.{u} k}
  {x : Fin ρ.tgt.size → (testScheme R ⟶ X)} {x' : Fin ρ'.tgt.size → (testScheme R' ⟶ X)}
  {n : GlobalNode ρ} {n' : GlobalNode ρ'} {φ : R ⟶ R'}
  (h : ∀ p ∈ n.puncturedPoints x, testHom φ ≫ p ∈ n'.puncturedPoints x')

/-- The part of the curve of a node is the inverse image of that of another whose punctured points
go onto its own. -/
theorem isPullback_domainHom
    (hs : ∀ q ∈ n'.puncturedPoints x', ∃ p ∈ n.puncturedPoints x, testHom φ ≫ p = q) :
    IsPullback (domainι x' n') (GlobalNode.domainHom x n n' φ h) (X ◁ testHom φ) (domainι x n) := by
  refine isPullback_of_preimage (GlobalNode.domainHom_ι x n n' φ h).symm fun z y hy => ?_
  have hz : z ∈ (X ◁ testHom φ).left ⁻¹ᵁ
      graphsComplementOpens (fun p : {p // p ∈ n.puncturedPoints x} => p.1) := by
    show (X ◁ testHom φ).left z ∈
      graphsComplementOpens (fun p : {p // p ∈ n.puncturedPoints x} => p.1)
    rw [← hy]
    exact y.2
  rw [preimage_graphsComplementOpens, mem_graphsComplementOpens] at hz
  have hz' : z ∈ graphsComplementOpens (fun p : {p // p ∈ n'.puncturedPoints x'} => p.1) := by
    rw [mem_graphsComplementOpens]
    rintro ⟨q, hq⟩
    obtain ⟨p, hp, rfl⟩ := hs q hq
    exact hz ⟨p, hp⟩
  exact ⟨⟨z, hz'⟩, rfl⟩

/-- Along an isomorphism of algebras the two parts of the curve are isomorphic. -/
theorem isIso_domainHom
    (hs : ∀ q ∈ n'.puncturedPoints x', ∃ p ∈ n.puncturedPoints x, testHom φ ≫ p = q)
    [IsIso φ] : IsIso (GlobalNode.domainHom x n n' φ h) := by
  have : IsIso (testHom φ) := inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map φ.op))
  exact (isPullback_domainHom h hs).isIso_snd_of_isIso

omit h in
/-- Nodes with the same punctured points have the same part of the curve. -/
theorem isIso_restrictDomain {m m' : GlobalNode ρ} (hle : m ≤ m')
    (hs : m'.puncturedPoints x ⊆ m.puncturedPoints x) :
    IsIso (GlobalNode.restrictDomain x hle) :=
  isIso_domainHom (φ := 𝟙 R) _ fun q hq => ⟨q, hs hq, by simp [testHom]⟩

section Chain

variable [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {A B : GlobalChain.{u, w} X G}

omit h [IsSeparated X.hom] in
/-- Along an isomorphism of algebras a node of a part and its lift have one part of the curve. -/
theorem isIso_liftDomain (f : A.operation ⟶ B.operation) (ψ : A.algebra ⟶ B.algebra) [IsIso ψ]
    (hp : ∀ i, B.points i = testHom ψ ≫ A.points (ModuleOperation.labelMap f i))
    (m : GlobalNode B.operation) : IsIso (GlobalChain.liftDomain f ψ hp m) := by
  refine isIso_domainHom _ fun q hq => ?_
  obtain ⟨i, hi, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hq
  exact ⟨_, (GlobalNode.mem_puncturedPoints _).2 ⟨_, ⟨i, hi, rfl⟩, rfl⟩, (hp i).symm⟩

omit h [IsSeparated X.hom] in
/-- A morphism of chains over an isomorphism of algebras identifies the bundles at a node of the
part and at its lift. -/
theorem isIso_torsor_hom (f : A ⟶ B) [IsIso (GlobalChain.Hom.map f)]
    (m : GlobalNode B.operation) : IsIso (GlobalChain.Hom.torsor f m).hom :=
  have := isIso_liftDomain (GlobalChain.Hom.operation f) (GlobalChain.Hom.map f)
    (GlobalChain.Hom.points_eq f) m
  (GlobalChain.Hom.torsor f m).isPullback.isIso_fst_of_isIso

omit h [IsSeparated X.hom] in
/-- The restriction between nodes with the same punctured points is an isomorphism of bundles. -/
theorem isIso_restrict_hom {m m' : GlobalNode A.operation} (hle : m ≤ m')
    (hs : m'.puncturedPoints A.points ⊆ m.puncturedPoints A.points) :
    IsIso (A.restrict hle).hom :=
  have := isIso_restrictDomain (x := A.points) hle hs
  (A.restrict hle).isPullback.isIso_fst_of_isIso

end Chain

end LanglandsSpectral

end
