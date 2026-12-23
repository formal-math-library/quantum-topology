import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Forgetful
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.SplitSection
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Adjoints

/-!
# Separable monads on coherent sections split

* `TwoDiagram.separableMonadsSplit`: separable monads on coherent sections split if those on their
  values do.
-/

universe w u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram BordismPresentation.Planar

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] (D : TwoDiagram.{w, u} k P)

/-- Separable monads on coherent sections split if those on their values do. -/
theorem TwoDiagram.separableMonadsSplit
    (h : ∀ p (x y : D.cat p), IsIdempotentComplete (x ⟶ y))
    (h' : ∀ p, SeparableMonadsSplit (D.cat p)) : SeparableMonadsSplit D.Section := by
  intro L T _ ⟨sec, h₁, h₂, h₃⟩
  have hS (p : P) : ∃ (b : D.cat p) (l : L.obj p ⟶ b),
      Nonempty (Codescent (mulApp (monadMul T) p) (oneApp (monadUnit T) p) l) := by
    let : MonObj (T.app p) :=
      { one := oneApp (monadUnit T) p
        mul := mulApp (monadMul T) p
        one_mul := congrArg (fun η => Section.Hom₂.app η p) (MonObj.one_mul T)
        mul_one := congrArg (fun η => Section.Hom₂.app η p) (MonObj.mul_one T)
        mul_assoc := congrArg (fun η => Section.Hom₂.app η p) (MonObj.mul_assoc T) }
    obtain ⟨b, l, r, S, hS⟩ := h' p (L.obj p) (T.app p) ⟨sec.app p,
      congrArg (fun η => Section.Hom₂.app η p) h₁, congrArg (fun η => Section.Hom₂.app η p) h₂,
      congrArg (fun η => Section.Hom₂.app η p) h₃⟩
    exact ⟨b, l, ⟨Codescent.ofMonadSplitting S⟩⟩
  choose b l S' using hS
  obtain ⟨x, f, S, α, hα⟩ := exists_splitSection (fun p => (S' p).some) h
  have hm (p : P) : T.app p ◁ oneApp (monadUnit T) p ≫ mulApp (monadMul T) p =
      (ρ_ (T.app p)).hom :=
    congrArg (fun η => Section.Hom₂.app η p) (MonObj.mul_one T)
  obtain ⟨g, ⟨A⟩⟩ := Section.exists_rightAdjoint f fun p =>
    ⟨(S p).r, ⟨(S p).adjunction (hm p)⟩⟩
  let A' (p : P) : Bicategory.Adjunction (f.app p) (g.app p) :=
    { unit := A.unit.app p
      counit := A.counit.app p
      left_triangle := congrArg (fun η => Section.Hom₂.app η p) A.left_triangle
      right_triangle := congrArg (fun η => Section.Hom₂.app η p) A.right_triangle }
  let e (p : P) : (S p).r ≅ g.app p :=
    conjugateIsoEquiv ((S p).adjunction (hm p)) (A' p) (Iso.refl _)
  let R (p : P) := (S p).congrRight (e p)
  have hR (p : P) : (A' p).counit = (R p).ε := by
    have h := conjugateEquiv_counit ((S p).adjunction (hm p)) (A' p) (𝟙 (f.app p))
    rw [whiskerLeft_id, Category.id_comp] at h
    change _ = (e p).inv ▷ f.app p ≫ ((S p).adjunction (hm p)).counit
    rw [← h]
    exact ((inv_hom_whiskerRight_assoc (e p) (f.app p) _).symm)
  let θ : T ⟶ f ≫ g := (ρ_ T).inv ≫ T ◁ A.unit ≫ (α_ T f g).inv ≫ α ▷ g
  have hθ (p : P) : θ.app p = (R p).ψ.inv := by
    refine Eq.trans ?_ ((R p).inv_ψ (A' p) (hR p))
    rw [Codescent.congrRight_act, ← hα]
    rfl
  let ψ : T ≅ f ≫ g := Section.isoOfCells (fun p => (R p).ψ.symm) fun {p q} u => by
    have := θ.cell_naturality u
    rw [hθ, hθ] at this
    exact this
  choose t ht htε using fun p => (R p).exists_section
    (congrArg (fun η => Section.Hom₂.app η p) (MonObj.one_mul T)) (hm p) (sec.app p)
    (congrArg (fun η => Section.Hom₂.app η p) h₃) (congrArg (fun η => Section.Hom₂.app η p) h₁)
    (congrArg (fun η => Section.Hom₂.app η p) h₂)
  obtain ⟨t', ht'⟩ := Section.exists_hom₂_of_left f (g := 𝟙 x) (h := g ≫ f)
    (fun {p _} u => (actCodescent u (S p)).whiskerLeft_injective) t
    ((ρ_ f).hom ≫ (λ_ f).inv ≫ monadUnit T ▷ f ≫ sec ▷ f ≫ (α_ T T f).hom ≫ T ◁ α ≫
      ψ.hom ▷ f ≫ (α_ f g f).hom) fun p => by
        refine Eq.trans ?_ (ht p).symm
        rw [Codescent.congrRight_act, ← hα]
        rfl
  refine ⟨x, f, g,
    { adj := A
      ψ := ψ.symm
      unit_ψ := Section.hom₂_ext fun p => (R p).unit_ψ (A' p) (hR p)
      mul_ψ := Section.hom₂_ext fun p => by
        have := (R p).mul_ψ
        rw [← hR] at this
        exact this }, IsSplitEpi.mk' ⟨t', Section.hom₂_ext fun p => ?_⟩⟩
  change t'.app p ≫ (A' p).counit = _
  rw [ht', hR]
  exact htε p

end FurtherProofs.CoherentSections
