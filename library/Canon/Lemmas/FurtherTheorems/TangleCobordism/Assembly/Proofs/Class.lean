import Canon.Bridge.Proofs.KhovanovRozansky.HomologyTotal
import Canon.Bridge.Proofs.KhovanovRozansky.StepClass
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Composition
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.Composition

/-!
# The class of a map of marked link diagrams

A morphism of the complexes of two marked link diagrams induces a map of link homology.  Its class,
up to nonzero factors, is compared with that of a link cobordism.

## Main definitions

* `FurtherTheorems.TangleCobordism.HasClass`: the class that a morphism induces on link homology.
* `FurtherTheorems.TangleCobordism.linkClass`: the class of a link cobordism between two frames.
-/

open CategoryTheory KhovanovRozansky
open scoped DirectSum

noncomputable section

namespace FurtherTheorems.TangleCobordism

open Canon.Bridge.KhovanovRozansky (homologyIso)

variable {X Y Z : Σ P : Diagram.PD, P.Orientation} {n : ℕ} {m : LinkMarking X} {m' : LinkMarking Y}
  {m'' : LinkMarking Z}

/-- The map `f` of the chains of two marked link diagrams is a morphism of their complexes, which
induces the class `φ` on link homology. -/
def HasClass (f : m.Chain n →ₗ[ℚ] m'.Chain n) (φ : homologyObject n X ⟶ homologyObject n Y) :
    Prop :=
  ∃ (p : ZMod 2) (q : ℤ)
    (g : {g : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2) //
        ∃ d, GradedModule.IsHomogeneous g d}),
    DiscMatching.Induces (X := X) (Y := Y) ⟨m, m', ⊥, ⊥⟩ n p 0 q f g.1 ∧ φ = Quot.mk _ g

/-- A composite of morphisms has the composite of their classes. -/
theorem HasClass.comp {f : m.Chain n →ₗ[ℚ] m'.Chain n} {g : m'.Chain n →ₗ[ℚ] m''.Chain n}
    {φ : homologyObject n X ⟶ homologyObject n Y} {ψ : homologyObject n Y ⟶ homologyObject n Z}
    (hf : HasClass f φ) (hg : HasClass g ψ) : HasClass (g ∘ₗ f) (φ ≫ ψ) := by
  obtain ⟨p, q, φ, hφ, rfl⟩ := hf
  obtain ⟨p', q', ψ, hψ, rfl⟩ := hg
  refine ⟨p + p', q + q', ⟨ψ.1 ∘ₗ φ.1, ?_⟩, induces_comp_shift hφ hψ, rfl⟩
  obtain ⟨d, hd⟩ := φ.2
  obtain ⟨e, he⟩ := ψ.2
  refine ⟨d + e, fun i x => ?_⟩
  obtain ⟨y, hy⟩ := hd i x
  obtain ⟨z, hz⟩ := he (i + d) y
  rw [← add_assoc]
  exact ⟨z, by rw [LinearMap.comp_apply, hy, hz]⟩

/-- The identity has the class of the identity. -/
theorem hasClass_id :
    HasClass (LinearMap.id : m.Chain n →ₗ[ℚ] m.Chain n) (𝟙 (homologyObject n X)) :=
  ⟨0, 0, ⟨LinearMap.id, 0, fun i x => by rw [add_zero]; exact ⟨x, rfl⟩⟩, induces_id, rfl⟩

/-- The class on link homology of a link cobordism between two frames. -/
def linkClass (hn : 0 < n) {K : Knot.Frame X} {K' : Knot.Frame Y}
    (E : Knot.LinkCobordism K.link K'.link) : homologyObject n X ⟶ homologyObject n Y :=
  (homologyIso n X).inv ≫ frameClass hn K K' E ≫ (homologyIso n Y).hom

variable {K : Knot.Frame X} {K' : Knot.Frame Y} {K'' : Knot.Frame Z} (hn : 0 < n)

/-- Isotopic cobordisms have one class. -/
theorem linkClass_congr {E E' : Knot.LinkCobordism K.link K'.link} (h : E.IsotopicB E') :
    linkClass hn E = linkClass hn E' := by
  rw [linkClass, linkClass, frameClass_congr hn h]

/-- A stack has the composite of the classes. -/
theorem linkClass_stack (E : Knot.LinkCobordism K.link K'.link)
    (E' : Knot.LinkCobordism K'.link K''.link) :
    linkClass hn (K := K) (K' := K'') (E.stack E') = linkClass hn E ≫ linkClass hn E' := by
  simp only [linkClass, frameClass_stack hn (G := K'), Category.assoc, Iso.hom_inv_id_assoc]

end FurtherTheorems.TangleCobordism
