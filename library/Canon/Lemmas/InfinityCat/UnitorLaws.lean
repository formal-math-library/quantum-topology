import Canon.InfinityCat.TensoredMappingObject
import Canon.Lemmas.InfinityCat.CatTransfer.DescendedSegal
import Canon.Lemmas.InfinityCat.EvaluationExtension
import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowUnique
import Canon.Lemmas.InfinityCat.UnitConstraintExistence
import Canon.Lemmas.InfinityCat.ZeroSpectrum

/-!
# The laws of the action of spectra

Let evaluation at the sphere spectrum identify the functors from spectra to `C` that preserve small
colimits with `C`.  Then the action of spectra on `C` is unique and associative, and functors that
preserve small colimits commute with the actions.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 6.2.

## Main results

* `InfinityCat.IsUnitor.areNaturallyEquivalent_of_evalAt`: uniqueness.
* `InfinityCat.IsUnitor.areNaturallyEquivalent_assoc_of_evalAt`: associativity.
* `InfinityCat.IsUnitor.areNaturallyEquivalent_linear_of_evalAt`: linearity.
* `InfinityCat.IsUnitor.areNaturallyEquivalent_right_of_evalAt`: the sphere is a unit of spectra on
  both sides.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityFoundations (spectra quasicategory_spectra)

namespace InfinityCat.IsUnitor

variable {C D : SSet.{w + 1}} {S S' : spectra.{w} _⦋0⦌} {a b : spectra.{w} ⊗ C ⟶ C}
  {η θ : C ⊗ Δ[1] ⟶ C}

/-- A sphere spectrum acts as the identity. -/
theorem areNaturallyEquivalent_sphere (ha : IsUnitor.{w} S a η) :
    AreNaturallyEquivalent (lift (SSet.const S) (𝟙 C) ≫ a) (𝟙 C) :=
  ⟨η, ha.2.1⟩

/-- **Uniqueness.**  Any two actions are naturally equivalent, also for different sphere
spectra. -/
theorem areNaturallyEquivalent_of_evalAt
    (h : IsEquivalence ((cocontinuousFunctors.{w} spectra.{w} C).ι ≫ evalAt C S))
    (ha : IsUnitor.{w} S a η) (hb : IsUnitor.{w} S' b θ) : AreNaturallyEquivalent a b := by
  obtain ⟨_, -⟩ := ha.2.2.2.1
  have := quasicategory_spectra.{w}
  have := quasicategory_infinityCategoryOfSpaces.{w}
  obtain ⟨e, he⟩ := ha.2.2.1
  obtain ⟨e', he'⟩ := hb.2.2.1
  obtain ⟨g, hg⟩ := he.exists_isInvertibleEdge he'
  exact areNaturallyEquivalent_of_evaluation h ha.1.1 hb.1.1
    (ha.areNaturallyEquivalent_sphere.trans (hb.areNaturallyEquivalent_sphere.symm.trans
      ((areNaturallyEquivalent_slice hg C).comp_right b).symm))

/-- **Associativity.**  Let `m` be the action of spectra on themselves, the smash product.  Then
acting by `m (s, t)` is acting by `t` and then by `s`. -/
theorem areNaturallyEquivalent_assoc_of_evalAt
    (h : IsEquivalence ((cocontinuousFunctors.{w} spectra.{w} C).ι ≫ evalAt C S))
    {m : spectra.{w} ⊗ spectra.{w} ⟶ spectra.{w}} {μ : spectra.{w} ⊗ Δ[1] ⟶ spectra.{w}}
    (hm : IsUnitor.{w} S m μ) (ha : IsUnitor.{w} S a η) :
    AreNaturallyEquivalent ((m ▷ C) ≫ a) ((α_ _ _ _).hom ≫ (spectra.{w} ◁ a) ≫ a) := by
  obtain ⟨_, -⟩ := ha.2.2.2.1
  have := quasicategory_spectra.{w}
  have key : AreNaturallyEquivalent ((α_ _ _ _).inv ≫ (m ▷ C) ≫ a) ((spectra.{w} ◁ a) ≫ a) := by
    refine areNaturallyEquivalent_of_evaluation h ?_ ?_ ?_
    · intro y
      have e : lift (𝟙 spectra.{w}) (SSet.const y) ≫ (α_ _ _ _).inv ≫ (m ▷ C) ≫ a =
          (lift (𝟙 _) (SSet.const y.1) ≫ m) ≫ lift (𝟙 _) (SSet.const y.2) ≫ a := by
        ext n s
        rfl
      rw [e]
      exact PresentableObj.preservesSmallColimits_comp (hm.1.1 y.1) (ha.1.1 y.2)
    · intro y
      rw [lift_whiskerLeft_assoc, SSet.const_comp]
      exact ha.1.1 _
    · have h₁ := (hm.areNaturallyEquivalent_sphere.whiskerRight C).comp_right a
      have h₂ := ha.areNaturallyEquivalent_sphere.comp_left a
      rw [id_whiskerRight, Category.id_comp] at h₁
      rw [Category.comp_id] at h₂
      exact h₁.trans h₂.symm
  simpa using key.comp_left (α_ spectra.{w} spectra.{w} C).hom

/-- **Linearity.**  Functors that preserve small colimits commute with the actions. -/
theorem areNaturallyEquivalent_linear_of_evalAt {F : C ⟶ D}
    (hF : SSet.PreservesSmallColimits.{w} F)
    (h : IsEquivalence ((cocontinuousFunctors.{w} spectra.{w} D).ι ≫ evalAt D S))
    {d : spectra.{w} ⊗ D ⟶ D} {δ : D ⊗ Δ[1] ⟶ D} (ha : IsUnitor.{w} S a η)
    (hd : IsUnitor.{w} S d δ) : AreNaturallyEquivalent (a ≫ F) ((spectra.{w} ◁ F) ≫ d) := by
  obtain ⟨_, -⟩ := hd.2.2.2.1
  refine areNaturallyEquivalent_of_evaluation h (fun c => ?_) (fun c => ?_) ?_
  · rw [← Category.assoc]
    exact PresentableObj.preservesSmallColimits_comp (ha.1.1 c) hF
  · rw [lift_whiskerLeft_assoc, SSet.const_comp]
    exact hd.1.1 _
  · have h₁ := ha.areNaturallyEquivalent_sphere.comp_right F
    have h₂ := hd.areNaturallyEquivalent_sphere.comp_left F
    rw [Category.id_comp] at h₁
    rw [Category.comp_id] at h₂
    exact h₁.trans h₂.symm

/-- **The sphere is a unit on the right as well.**  Let `m` be the action of spectra on themselves,
the smash product.  Then the functor sending `x` to `m (x, S)` is the identity. -/
theorem areNaturallyEquivalent_right_of_evalAt
    (h : IsEquivalence
      ((cocontinuousFunctors.{w} spectra.{w} spectra.{w}).ι ≫ evalAt spectra.{w} S))
    {m : spectra.{w} ⊗ spectra.{w} ⟶ spectra.{w}} {μ : spectra.{w} ⊗ Δ[1] ⟶ spectra.{w}}
    (hm : IsUnitor.{w} S m μ) :
    AreNaturallyEquivalent (lift (𝟙 spectra.{w}) (SSet.const S) ≫ m) (𝟙 spectra.{w}) := by
  have := quasicategory_spectra.{w}
  have i := vertexIso_app_of_areNaturallyEquivalent hm.areNaturallyEquivalent_sphere S
  have e : (lift (SSet.const S) (𝟙 spectra.{w}) ≫ m).app (op ⦋0⦌) S =
      (lift (𝟙 spectra.{w}) (SSet.const S) ≫ m).app (op ⦋0⦌) S :=
    (congrArg (fun z => m.app (op ⦋0⦌) (z, S)) (SSet.const_app_vertex S S)).trans
      (tensorWith_app m S S).symm
  rw [e] at i
  obtain ⟨g, hg⟩ := exists_isInvertibleEdge_of_iso i.some
  have key : AreNaturallyEquivalent (fst spectra.{w} Δ[0] ≫ lift (𝟙 _) (SSet.const S) ≫ m)
      (fst spectra.{w} Δ[0]) := by
    refine areNaturallyEquivalent_of_evaluation h (fun _ => ?_) (fun _ => ?_) ?_
    · rw [lift_fst_assoc, Category.id_comp]
      exact hm.1.1 S
    · rw [lift_fst]
      exact PresentableObj.preservesSmallColimits_id _
    · rw [lift_fst_assoc, lift_fst, SSet.const_comp]
      exact areNaturallyEquivalent_const_of_edge g hg
  simpa using key.comp_left (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)))

end InfinityCat.IsUnitor
