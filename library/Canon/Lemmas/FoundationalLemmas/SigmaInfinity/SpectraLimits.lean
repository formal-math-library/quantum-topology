import Canon.InfinityCat.PreservesLimits
import Canon.InfinityFoundations.SmallColimits
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.SectionsSmall.FunctorCategory
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectrumObjectsLimits

/-!
# Limits of spectrum objects of pointed objects

Let `C` be a quasicategory with a terminal object and small limits.  The spectrum objects of its
pointed objects have small limits, formed vertex by vertex, so the value at `(0, 0)` followed by
the forgetful functor preserves them.  Small fillers pass to the spectrum objects as well, the
staircase and the interval having small sets of simplices.  For the infinity-category of spaces
this is the case of spectra and `Ω^∞` (Lurie, *Higher algebra*, Proposition 1.4.2.16).

## Main results

* `FoundationalLemmas.SigmaInfinity.hasSmallLimits_spectra`: spectra have small limits.
* `FoundationalLemmas.SigmaInfinity.preservesSmallLimits_omegaInfinity`: `Ω^∞` preserves them.
* `FoundationalLemmas.SigmaInfinity.hasSmallFillers_spectra`: spectra have small fillers.
-/

universe w v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

open InfinityCat (IsFinalCone)

variable {C D L : SSet.{v}}

/-- A quasicategory in which every small diagram has a final cone has small limits. -/
theorem hasSmallLimits_of_isFinalCone [Quasicategory C]
    (h : ∀ (L : SSet.{v}), (∀ n, Small.{w} (L.obj n)) → ∀ p : L ⟶ C,
      ∃ (c : L ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌), ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y) :
    InfinityCat.HasSmallLimits.{w} C := fun K hK p => by
  obtain ⟨k, y, k₁, k₀, hk⟩ := h K hK p
  obtain ⟨c, hc, hcy⟩ := InfinityCat.exists_coneCylinder_eq k y k₀ k₁
  exact ⟨c, (InfinityCat.isLimitCone_iff_isFinalCone c).2 (by rw [hc, hcy]; exact hk)⟩

/-- A map that carries some final cone on every small diagram to a final cone preserves small
limits. -/
theorem preservesSmallLimits_of_isFinalCone [Quasicategory C] [Quasicategory D] {F : C ⟶ D}
    (h : ∀ (L : SSet.{v}), (∀ n, Small.{w} (L.obj n)) → ∀ p : L ⟶ C,
      ∃ (c : L ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌), ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y ∧
        IsFinalCone (c ≫ F) (F.app _ y)) :
    InfinityCat.PreservesSmallLimits.{w} F := fun K hK p c hc => by
  obtain ⟨k, y, k₁, k₀, hk, hkF⟩ := h K hK p
  refine ⟨_, coneApex_coneSpaceMap F p c, coneLegs_coneSpaceMap F p c,
    (InfinityCat.isLimitCone_iff_isFinalCone _).2 ?_⟩
  rw [InfinityCat.coneCylinder_coneSpaceMap, coneApex_coneSpaceMap]
  exact ((InfinityCat.isLimitCone_iff_isFinalCone c).1 hc).comp_of_comp F
    ((InfinityCat.ι₁_coneCylinder c).trans k₁.symm) (InfinityCat.ι₀_coneCylinder c) k₀ hk hkF

/-- A cone whose diagram and apex lie in a full subset lifts to it. -/
theorem exists_lift_cone {S X : SSet.{v}} {i : S ⟶ X} (hi : IsFullInclusion i)
    {h : L ⊗ Δ[1] ⟶ X} {q : L ⟶ S} {x : S _⦋0⦌} (h₁ : ι₁ ≫ h = q ≫ i)
    (h₀ : ι₀ ≫ h = const (i.app _ x)) :
    ∃ g : L ⊗ Δ[1] ⟶ S, g ≫ i = h ∧ ι₁ ≫ g = q ∧ ι₀ ≫ g = const x := by
  obtain ⟨g, hg⟩ := hi.exists_lift h fun y => by
    obtain ⟨l, t⟩ := y
    obtain ⟨j, rfl⟩ := (SSet.stdSimplex.obj₀Equiv (n := 1)).symm.surjective t
    fin_cases j
    · refine ⟨x, ?_⟩
      exact ((congrArg (fun φ : L ⟶ X => φ.app _ l) h₀).trans
          (InfinityCat.const_app_vertex _ l)).symm.trans
        (congrArg (h.app (op ⦋0⦌)) (Prod.ext rfl (InfinityCat.const_app_vertex (X := L)
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) l)))
    · refine ⟨q.app _ l, ?_⟩
      exact (congrArg (fun φ : L ⟶ X => φ.app _ l) h₁).symm.trans
        (congrArg (h.app (op ⦋0⦌)) (Prod.ext rfl (InfinityCat.const_app_vertex (X := L)
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) l)))
  have := hi.mono
  refine ⟨g, hg, ?_, ?_⟩
  · rw [← cancel_mono i, Category.assoc, hg, h₁]
  · rw [← cancel_mono i, Category.assoc, hg, h₀, const_comp]

/-- The staircase has small sets of simplices. -/
theorem small_staircase (n : SimplexCategoryᵒᵖ) :
    Small.{w} ((InfinityFoundations.staircase.{v} : SSet.{v}).obj n) :=
  small_of_injective
    (f := fun σ => fun i : Fin (n.unop.len + 1) => (σ.1.obj i).down) fun _ _ h =>
      Subtype.ext (CategoryTheory.Functor.ext (fun i => ULift.ext _ _ (congrFun h i))
        fun _ _ _ => Subsingleton.elim _ _)

variable [Quasicategory C]

/-- **A diagram of spectrum objects of pointed objects has a final cone that the value at `(0, 0)`
followed by the forgetful functor carries to a final cone.** -/
theorem exists_isFinalCone_spectrumObjects (hterm : ∃ t, IsHomTerminal C t)
    (hX : ∀ p : (Λ[2, 2] : SSet.{v}) ⟶ C, ∃ (c : (Λ[2, 2] : SSet.{v}) ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y)
    (hL : ∀ p : L ⟶ C, ∃ (c : L ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y)
    (q : L ⟶ (InfinityFoundations.spectra.objects (pointedObjectCategory C : SSet.{v}) :
      SSet.{v})) :
    ∃ (g : L ⊗ Δ[1] ⟶ (InfinityFoundations.spectra.objects
        (pointedObjectCategory C : SSet.{v}) : SSet.{v}))
      (x : (InfinityFoundations.spectra.objects
        (pointedObjectCategory C : SSet.{v}) : SSet.{v}) _⦋0⦌),
      ι₁ ≫ g = q ∧ ι₀ ≫ g = const x ∧ IsFinalCone g x ∧
        IsFinalCone (g ≫ InfinityFoundations.spectrumObjectsOmegaInfinity
            (pointedObjectCategory C : SSet.{v}) ≫ pointedObjectCategory.forget C)
          ((InfinityFoundations.spectrumObjectsOmegaInfinity
            (pointedObjectCategory C : SSet.{v}) ≫ pointedObjectCategory.forget C).app _ x) := by
  have : Quasicategory (pointedObjectCategory C : SSet.{v}) := fullSubcomplex_isQuasicategory _
  let S := InfinityFoundations.spectra.objects (pointedObjectCategory C : SSet.{v})
  obtain ⟨t, ht⟩ := id hterm
  have h₀ : ∃ z, IsZeroVertex (pointedObjectCategory C : SSet.{v}) z :=
    ⟨_, InfinityCat.isZeroVertex_constPointedObject ht⟩
  obtain ⟨h, x, h₁, hι₀, -, hpt⟩ := InfinityCat.exists_isFinalCone_evalAt (q ≫ S.ι)
    (InfinityCat.exists_isFinalCone_pointedObject hL hterm)
  have hx : x ∈ S.obj (op ⦋0⦌) := InfinityFoundations.spectra.objects.mem_of_isFinalCone_evalAt
    (InfinityCat.exists_isFinalCone_pointedObject hX hterm) h₀ hι₀ hpt fun l => by
      rw [h₁]
      exact (q.app _ l).2
  obtain ⟨g, hg, hg₁, hg₀⟩ := exists_lift_cone
    (SSet.isFullInclusion_infinityCat_fullSubcomplex _) (i := S.ι) (x := ⟨x, hx⟩) h₁ hι₀
  subst hg
  refine ⟨g, ⟨x, hx⟩, hg₁, hg₀,
    InfinityCat.IsFinalCone.of_isFullInclusion
      (SSet.isFullInclusion_infinityCat_fullSubcomplex _)
      (InfinityCat.isFinalCone_of_evalAt hpt), ?_⟩
  let k := InfinityFoundations.staircaseVertex.{v} 0
  have hk := (InfinityCat.isFinalCone_pointedObject_iff hL
    (h := (g ≫ S.ι) ≫ SSet.evalAt _ k) (x := (SSet.evalAt _ k).app _ x)
    (by simp only [← Category.assoc] at hι₀ ⊢; rw [hι₀, const_comp])).1 (hpt k)
  simp only [Category.assoc] at hk
  exact hk

/-- The spectrum objects of pointed objects inherit small fillers. -/
theorem hasSmallFillers_spectrumObjects (hC : InfinityCat.HasSmallFillers.{w} C) :
    InfinityCat.HasSmallFillers.{w} (InfinityFoundations.spectra.objects
      (pointedObjectCategory C : SSet.{v}) : SSet.{v}) := by
  have : Quasicategory (pointedObjectCategory C : SSet.{v}) := fullSubcomplex_isQuasicategory _
  have hP : InfinityCat.HasSmallFillers.{w} (pointedObjectCategory C : SSet.{v}) :=
    (hC.functors (K := Δ[1]) fun _ => Countable.toSmall _).fullSubcomplex
      {f | IsHomTerminal C ((homOfVertex f).app _ (SSet.stdSimplex.obj₀Equiv.symm 0))}
  exact (hP.functors small_staircase).fullSubcomplex _

section Spaces

variable
  (hlim : ∀ (L : SSet.{w + 1}), (∀ n, Small.{w} (L.obj n)) →
    ∀ p : L ⟶ infinityCategoryOfSpaces.{w},
      ∃ (c : L ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{w}) (y : infinityCategoryOfSpaces.{w} _⦋0⦌),
        ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y)

include hlim

/-- **Spectra have small limits.** -/
theorem hasSmallLimits_spectra :
    InfinityCat.HasSmallLimits.{w} InfinityFoundations.spectra.{w} := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have : Quasicategory InfinityFoundations.spectra.{w} := InfinityFoundations.quasicategory_spectra
  refine hasSmallLimits_of_isFinalCone fun L hL q => ?_
  obtain ⟨g, x, h₁, h₀, hg, -⟩ :=
    exists_isFinalCone_spectrumObjects ⟨_, isHomTerminal_pt⟩
      (hlim _ fun _ => inferInstance) (hlim L hL) q
  exact ⟨g, x, h₁, h₀, hg⟩

/-- **`Ω^∞` preserves small limits.** -/
theorem preservesSmallLimits_omegaInfinity :
    InfinityCat.PreservesSmallLimits.{w} InfinityFoundations.omegaInfinity.{w} := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have : Quasicategory InfinityFoundations.spectra.{w} := InfinityFoundations.quasicategory_spectra
  exact preservesSmallLimits_of_isFinalCone fun L hL q =>
    exists_isFinalCone_spectrumObjects ⟨_, isHomTerminal_pt⟩
      (hlim _ fun _ => inferInstance) (hlim L hL) q

end Spaces

/-- Spectra have small fillers when spaces have them. -/
theorem hasSmallFillers_spectra
    (hfill : InfinityCat.HasSmallFillers.{w} infinityCategoryOfSpaces.{w}) :
    InfinityCat.HasSmallFillers.{w} InfinityFoundations.spectra.{w} :=
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  hasSmallFillers_spectrumObjects hfill

end FoundationalLemmas.SigmaInfinity
