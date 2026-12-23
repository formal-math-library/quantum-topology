import Canon.Bridge.Proofs.InfinityCat.NerveCone.JoinToCocone
import Canon.Lemmas.FurtherTheory.AugmentedCechNerve.PowerFunctorUnique

/-!
# Right Kan extensions and natural equivalences

A functor to a quasicategory that is naturally equivalent to a right Kan extension is one, and two
right Kan extensions whose restrictions are naturally equivalent are naturally equivalent: natural
equivalences extend along monomorphisms, so after a replacement the restrictions agree (Lurie,
*Higher topos theory*, Proposition 4.3.2.15).

## Main results

* `InfinityCat.AreNaturallyEquivalent.exists_comp_eq`: natural equivalences extend.
* `InfinityCat.KanExtension.IsRightKanExtension.of_areNaturallyEquivalent`: invariance.
* `InfinityCat.KanExtension.IsRightKanExtension.areNaturallyEquivalent`: uniqueness.
-/

universe v u

open CategoryTheory Simplicial SSet Opposite Limits MonoidalCategory CartesianMonoidalCategory
open InfinityCat.NerveCone CobordismGeneral.Localisation
open FurtherTheory.AugmentedCechNerve (areNaturallyEquivalent_atEnd)

namespace InfinityCat

/-- Natural equivalences extend along monomorphisms. -/
theorem AreNaturallyEquivalent.exists_comp_eq {A B E : SSet.{u}} [Quasicategory E] {i : A ⟶ B}
    [Mono i] {a : A ⟶ E} {f : B ⟶ E} (h : AreNaturallyEquivalent a (i ≫ f)) :
    ∃ f' : B ⟶ E, i ≫ f' = a ∧ AreNaturallyEquivalent f' f := by
  obtain ⟨H, rfl, h₁, hH⟩ := h
  obtain ⟨G, hG, hG₁, hGi⟩ := exists_homotopy_extension (fun _ : PUnit.{1} ↦ i)
    (fun _ ↦ (β_ Δ[1] A).hom ≫ H) f
    (fun _ _ l t x y hxy ↦ by
      obtain rfl : x = y := (mono_iff_injective (i.app l)).1 inferInstance hxy
      rfl)
    (fun _ l t x ht ↦ by
      obtain rfl : t = endSimplex l 1 := SSet.stdSimplex.ext _ _ fun m ↦ ht m
      exact congrArg (fun φ ↦ φ.app l x) h₁)
    (fun _ z ↦ (hH z).nonempty_invStruct.map fun I ↦ I.ofEq rfl)
  have hG₁' : atEnd 1 G = f := by
    ext d y
    exact hG₁ d _ y fun _ ↦ rfl
  refine ⟨atEnd 0 G, ?_, ?_⟩
  · ext d x
    exact congrArg (fun φ ↦ φ.app d (endSimplex d 0, x)) (hG ⟨⟩)
  · have := areNaturallyEquivalent_atEnd G fun z ↦ by
      obtain ⟨J⟩ := hGi z
      exact ⟨J.ofEq rfl⟩
    rwa [hG₁'] at this

namespace KanExtension

variable {Q : Type (max u v)} [Category.{v} Q] {P : Q → Prop} {D : SSet.{max u v}}
  [Quasicategory D] {F G : nerve Q ⟶ D}

/-- A functor naturally equivalent to a right Kan extension is a right Kan extension. -/
theorem IsRightKanExtension.of_areNaturallyEquivalent
    (hF : IsRightKanExtension (terminal.from D) P F) (h : AreNaturallyEquivalent F G) :
    IsRightKanExtension (terminal.from D) P G := by
  intro b hb
  have : Quasicategory D.op := SSet.JoyalHorn.quasicategory_op
  have hT := IsTerminal.isTerminalObj SSet.opFunctor (⊤_ SSet.{max u v}) terminalIsTerminal
  let c := nerveMap (cone (fun a : Qᵒᵖ ↦ P a.unop) (ComposableArrows.mk₀ b)) ≫
    nerveReverseAlong (𝟭 Qᵒᵖ)
  have hc : ι₁ ≫ cylinder _ ≫ c = SSet.const (c.app _ (rightVertex _ 0 0)) := by
    rw [← Category.assoc, ι₁_cylinder, const_comp]
  have key := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent h.op hc).2
  have hF' := (isColimitOver_iff_isColimitCocone hT _).1 (hF b hb)
  exact (isColimitOver_iff_isColimitCocone hT _).2 (key hF')

/-- **Right Kan extensions with equivalent restrictions are equivalent**, the restrictions being
along a monomorphism that contains the chains in the class. -/
theorem IsRightKanExtension.areNaturallyEquivalent
    (hF : IsRightKanExtension (terminal.from D) P F)
    (hG : IsRightKanExtension (terminal.from D) P G) {A : SSet.{max u v}} (i : A ⟶ nerve Q) [Mono i]
    (hi : ∀ {d} (x : (nerve Q).obj d),
      (∀ j, P ((x : ComposableArrows Q d.unop.len).obj j)) → ∃ a, i.app d a = x)
    (h : AreNaturallyEquivalent (i ≫ F) (i ≫ G)) : AreNaturallyEquivalent F G := by
  obtain ⟨G', hG', hGG'⟩ := h.exists_comp_eq
  obtain ⟨H, rfl, rfl, -, hH⟩ := exists_invertible_homotopy (q := terminal.from D)
    (v := terminal.from _) (terminal.hom_ext _ _) (terminal.hom_ext _ _) hF
    (hG.of_areNaturallyEquivalent hGG'.symm) fun d x hx ↦ by
      obtain ⟨a, rfl⟩ := hi x hx
      exact congrArg (fun φ ↦ φ.app d a) hG'.symm
  exact (areNaturallyEquivalent_atEnd H hH).trans hGG'

end InfinityCat.KanExtension
