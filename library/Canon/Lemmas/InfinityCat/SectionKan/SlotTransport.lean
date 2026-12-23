import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations
import Canon.Lemmas.InfinityCat.NervePrism

/-!
# Transports of diagrams along composite transformations

Over the nerve of a category, two composable homotopies of diagrams with coCartesian components
have a composite over the composite transformation, again with coCartesian components.  So if a
square of natural transformations commutes, the transport of a diagram along two of its sides
agrees up to natural equivalence with that along the other two: a diagram transported to the
fibre over `b` and then along `ρ : b ⟶ c` is the transport to the fibre over `c` of any diagram
reached from it by coCartesian arrows (Lurie, *Higher algebra*, proof of Proposition 3.1.3.3).

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_lift_nerveHomotopy`: transport of a diagram.
* `InfinityCat.exists_composite_nerveHomotopy`: the composite.
* `InfinityCat.IsCoCartesianFibration.areNaturallyEquivalent_transport_square`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

section

variable {J D : Type u} [Category.{v} J] [Category.{v} D]

/-- The map of a constant transformation is the edge of its arrow. -/
theorem nerveHomotopy_const_map {b c : D} (ρ : b ⟶ c) :
    nerveHomotopy ((Functor.const J).map ρ) =
      snd (nerve J) Δ[1] ≫ SSet.yonedaEquiv.symm (nerve.edgeMk ρ).edge := by
  refine cylinder_hom_ext ?_ ?_ fun x ↦ ?_
  · rw [ι₀_nerveHomotopy, ι₀_snd_assoc, nerveMap_const, const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl).symm
  · rw [ι₁_nerveHomotopy, ι₁_snd_assoc, nerveMap_const, const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl).symm
  · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective x
    refine (component_eq_app_σ _ _).symm.trans (Eq.trans ?_ (component_eq_app_σ _ _))
    rw [component_nerveHomotopy, ← Category.assoc, lift_snd, Category.id_comp,
      Equiv.apply_symm_apply]
    rfl

end

variable {J D : Type u} [Category.{0} J] [Category.{0} D] {X : SSet.{u}} {p : X ⟶ nerve D}

/-- **Transport of a diagram** along a natural transformation of its image in the base. -/
theorem IsCoCartesianFibration.exists_lift_nerveHomotopy (hp : IsCoCartesianFibration p)
    {F F' : J ⥤ D} (α : F ⟶ F') (d : nerve J ⟶ X) (hd : d ≫ p = nerveMap F) :
    ∃ h : nerve J ⊗ Δ[1] ⟶ X, h ≫ p = nerveHomotopy α ∧ ι₀ ≫ h = d ∧
      ∀ k : (nerve J) _⦋0⦌,
        IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) := by
  obtain ⟨l, hl, hl₀, hle⟩ := hp.exists_transport_homotopy d
    (lift (snd _ _) (fst _ _) ≫ nerveHomotopy α) (by
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst, hd]
      exact ι₀_nerveHomotopy α)
  refine ⟨lift (snd _ _) (fst _ _) ≫ l, ?_, ?_, fun k ↦ ?_⟩
  · rw [Category.assoc, hl, ← Category.assoc, comp_lift, lift_snd, lift_fst, lift_fst_snd,
      Category.id_comp]
  · exact hl₀
  · rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
    exact hle k

/-- **Composable homotopies with coCartesian components have a composite** over the composite
transformation. -/
theorem exists_composite_nerveHomotopy (hq : InnerFibration p) {F₀ F₁ F₂ : J ⥤ D}
    {α : F₀ ⟶ F₁} {β : F₁ ⟶ F₂} {a b : nerve J ⊗ Δ[1] ⟶ X} (ha : a ≫ p = nerveHomotopy α)
    (hb : b ≫ p = nerveHomotopy β) (hab : ι₁ ≫ a = ι₀ ≫ b)
    (hac : ∀ k : (nerve J) _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a)))
    (hbc : ∀ k : (nerve J) _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b))) :
    ∃ c : nerve J ⊗ Δ[1] ⟶ X, c ≫ p = nerveHomotopy (α ≫ β) ∧ ι₀ ≫ c = ι₀ ≫ a ∧
      ι₁ ≫ c = ι₁ ≫ b ∧ ∀ k : (nerve J) _⦋0⦌,
        IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c)) := by
  obtain ⟨σ, hσ₂, hσ₀, hσp⟩ := exists_prism_over a b hab (nervePrism α β)
    (by rw [δ_two_nervePrism, ha]) (by rw [δ_zero_nervePrism, hb])
  refine ⟨nerve J ◁ stdSimplex.δ 1 ≫ σ, ?_, ?_, ?_, fun k ↦ ?_⟩
  · rw [Category.assoc, hσp]
    exact δ_one_nervePrism α β
  · rw [← hσ₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d x
    apply SSet.stdSimplex.ext
    intro l
    rfl
  · rw [← hσ₀, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ σ) (ι₁_whiskerLeft_δ_zero _).symm
  · let t : X _⦋2⦌ := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)
    have face : ∀ i : Fin 3, X.δ i t =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ nerve J ◁ stdSimplex.δ i ≫ σ) :=
      fun i ↦ by rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]
    have hlong := IsCoCartesianEdge.long_of_triangle hq t
      (by rw [face, hσ₂]; exact hac k) (by rw [face, hσ₀]; exact hbc k)
    rwa [face] at hlong

/-- **Transports along the sides of a commutative square agree.**  A diagram transported by `α`
to the fibre over `b` and then along `ρ : b ⟶ c` is naturally equivalent to the transport by `β`
of the diagram reached from it by the coCartesian homotopy over `η`, if `α ≫ ρ = η ≫ β`. -/
theorem IsCoCartesianFibration.areNaturallyEquivalent_transport_square
    (hp : IsCoCartesianFibration p) {b c : D} {ρ : b ⟶ c} {F₀ F₁ : J ⥤ D} {η : F₀ ⟶ F₁}
    {α : F₀ ⟶ (Functor.const J).obj b} {β : F₁ ⟶ (Functor.const J).obj c}
    (hsq : ∀ j, α.app j ≫ ρ = η.app j ≫ β.app j) {hα hη hβ : nerve J ⊗ Δ[1] ⟶ X}
    (hαp : hα ≫ p = nerveHomotopy α) (hηp : hη ≫ p = nerveHomotopy η)
    (hβp : hβ ≫ p = nerveHomotopy β) (h₀ : ι₀ ≫ hη = ι₀ ≫ hα) (hηβ : ι₁ ≫ hη = ι₀ ≫ hβ)
    (hαc : ∀ k : (nerve J) _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ hα)))
    (hηc : ∀ k : (nerve J) _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ hη)))
    (hβc : ∀ k : (nerve J) _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ hβ)))
    {db : nerve J ⟶ (fibre p (nerveEquiv.symm b) : SSet.{u})}
    {dc : nerve J ⟶ (fibre p (nerveEquiv.symm c) : SSet.{u})}
    (hdb : ι₁ ≫ hα = db ≫ (fibre p _).ι) (hdc : ι₁ ≫ hβ = dc ≫ (fibre p _).ι)
    {G : (fibre p (nerveEquiv.symm b) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm c)}
    (hG : IsAssociatedFunctor p (nerve.edgeMk ρ) G) : AreNaturallyEquivalent (db ≫ G) dc := by
  have : SSet.Quasicategory X := haveI := hp.1; quasicategory_of_innerFibration p
  obtain ⟨g, ⟨hgp, hgc⟩, hg₀, hg₁⟩ := hG
  have hρp : (db ▷ Δ[1] ≫ g) ≫ p = nerveHomotopy ((Functor.const J).map ρ) := by
    rw [Category.assoc, hgp, whiskerRight_snd_assoc, nerveHomotopy_const_map]
  obtain ⟨h, hhp, hh₀, hh₁, hhc⟩ := exists_composite_nerveHomotopy hp.1 hαp hρp
    (by rw [ι₀_comp_assoc, hg₀, hdb]) hαc fun k ↦ by
      rw [lift_whiskerRight_assoc, const_comp]
      exact hgc _
  obtain ⟨h', hh'p, hh'₀, hh'₁, hh'c⟩ := exists_composite_nerveHomotopy hp.1 hηp hβp hηβ hηc hβc
  have he : α ≫ (Functor.const J).map ρ = η ≫ β := NatTrans.ext (funext hsq)
  obtain ⟨m, m₀, m₁, mp, hm⟩ := hp.exists_invertible_between_ends h h'
    (by rw [hhp, hh'p, he]) (by rw [hh₀, hh'₀, h₀]) hhc hh'c
  have := hp.1
  refine areNaturallyEquivalent_fibre (q := p) (s := nerveEquiv.symm c) m ?_ ?_ ?_ hm
  · rw [m₀, hh₁, ι₁_comp_assoc, hg₁, Category.assoc]
  · rw [m₁, hh'₁, hdc]
  · rw [mp, hhp, ι₁_nerveHomotopy, nerveMap_const]
    exact comp_const _ _

end InfinityCat
