import Canon.Lemmas.InfinityCat.Filtered.NerveCardinal
import Canon.Lemmas.FurtherNotions.FilteredAlgebras.AnimatedColimits
import Canon.Lemmas.FurtherNotions.FilteredAlgebras.SiftedNerve
import Canon.Lemmas.FurtherNotions.FilteredAlgebras.SphereCompact
import Canon.Lemmas.FurtherNotions.FilteredAlgebras.TruncatedValues

/-!
# Filtered colimits of truncated animated algebras

A filtered colimit of `n`-truncated animated algebras in all functors to spaces is formed value by
value.  It keeps finite products, as it is sifted, and it is `n`-truncated, as spheres are compact.
So it is also the colimit among `n`-truncated animated algebras, which is therefore formed value by
value.

See more: Lurie, *Spectral algebraic geometry*, Section 25.1.1.

## Main results

* `FurtherNotions.exists_isColimitCocone_truncated`: truncated algebras have filtered colimits.
* `FurtherNotions.isColimitCocone_comp_evalAt_of_truncated`: the values of a filtered colimit.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  InfinityCat DerivedGeometry DerivedGeometry.animatedAlgebras

noncomputable section

namespace FurtherNotions

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k]

/-- Full inclusions compose. -/
theorem isFullInclusion_comp {A B C : SSet.{u}} {i : A ⟶ B} {j : B ⟶ C} (hi : IsFullInclusion i)
    (hj : IsFullInclusion j) : IsFullInclusion (i ≫ j) where
  mono := have := hi.mono; have := hj.mono; mono_comp i j
  exists_lift {T} f hf := by
    obtain ⟨g, rfl⟩ := hj.exists_lift f fun t => (hf t).imp' (i.app _) fun _ h => h
    obtain ⟨h, rfl⟩ := hi.exists_lift g fun t => (hf t).imp fun _ h => hj.app_injective h
    exact ⟨h, (Category.assoc _ _ _).symm⟩

variable {J : Type u} [SmallCategory J] [IsFiltered J] {n : ℕ}

/-- The colimit of a filtered diagram of truncated animated algebras in all functors to spaces is a
truncated animated algebra. -/
theorem exists_isColimitCocone_functors
    (p : nerve (AsSmall.{u + 1} J) ⟶ (truncated (k := k) n : SSet.{u + 1})) :
    ∃ (c : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ _) (y : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌),
      ι₀ ≫ c = p ≫ (truncated n).ι ≫ animatedAlgebras.ι k ∧
        InfinityCat.IsColimitCocone c (((truncated n).ι ≫ animatedAlgebras.ι k).app _ y) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (truncated (k := k) n : SSet.{u + 1}) := quasicategory_fullSubcomplex _
  let i := (truncated (k := k) n).ι ≫ animatedAlgebras.ι k
  have hK := isSifted_nerve_of_isFiltered (AsSmall.{u + 1} J)
  have hKs := small_nerve_asSmall J
  obtain ⟨c, y, hc₀, hc, hev⟩ := exists_isColimitCocone_evalAt (p ≫ i) fun v =>
    SatakeTheory.IndCompletion.hasColimitsOfShape_spaces hKs _
  have hj : ∀ j : (nerve (AsSmall.{u + 1} J)) _⦋0⦌,
      (ι₀ ≫ c).app (op ⦋0⦌) j = i.app (op ⦋0⦌) (p.app _ j) := fun j => by rw [hc₀]; rfl
  have hgt := fun j => (vertex_mem_fullSubcomplex_iff (P := {A | IsTruncated n A}) _).1
    (p.app (op ⦋0⦌) j).2
  have hgp := fun j => (vertex_mem_fullSubcomplex_iff
    (P := {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)}) _).1
      (p.app (op ⦋0⦌) j).1.2
  have hp : IsProductPreservingAlgebra k (SSet.homOfVertex y) := by
    refine ⟨(takesToPoint_iff_isHomotopyProduct _ _).2 ?_, fun R S =>
      (takesToProduct_iff_isHomotopyProduct _ _ _).2 (isHomotopyProduct_map_of_isColimitCocone hK
        hKs hc.1 hev (Equiv.ulift.trans finTwoEquiv.symm) _ fun j => ?_)⟩
    · let e : ∀ s : PEmpty.{u + 2}, SSet.Edge (opVertex (⟨0⟩ : PolynomialAlgebraCat k))
        (PEmpty.elim s) := fun s => s.elim
      refine (isHomotopyProduct_map_of_isColimitCocone hK hKs hc.1 hev
        (Equiv.equivOfIsEmpty _ (Fin 0)) e fun j => ?_).congr rfl (fun s => s.elim) fun s => s.elim
      rw [hj]
      exact ((takesToPoint_iff_isHomotopyProduct _ _).1 (hgp j).1).congr rfl (fun s => s.elim)
        fun s => s.elim
    · rw [hj]
      exact (takesToProduct_iff_isHomotopyProduct _ _ _).1 ((hgp j).2 R S)
  have ht : IsTruncated n
      (⟨y, (vertex_mem_fullSubcomplex_iff y).2 hp⟩ : (animatedAlgebras k) _⦋0⦌) := by
    refine (isTruncated_iff_injective_evaluateClass _).2 fun m hm => ?_
    obtain ⟨K, a, ha, hKc⟩ := exists_isCardinalCompact_boundary.{u} (m + 1)
    refine (injective_evaluateClass_iff _).2 (exists_classOf_eq_const_of_isColimitCocone
      isCardinalFiltered_aleph0_nerve (h := c ≫ evalAt _ (opVertex ⟨1⟩)) ?_ ha hKc fun j Y hY => ?_)
    · exact (congrArg (InfinityCat.IsColimitCocone _) (vertexOf_value _)).mpr (hev _)
    · have hY' : CoherentNerve.vertexOf Y = (evalAt infinityCategoryOfSpaces.{u}
          (opVertex ⟨1⟩)).app (op ⦋0⦌) (p.app (op ⦋0⦌) j).1.1 := by
        rw [hY, ← Category.assoc, hc₀]
        rfl
      exact (injective_evaluateClass_iff (basePoint.{u} m)).1
        (injective_evaluateClass_of_isTruncated (hgt j) hY' hm)
  exact ⟨c, ⟨_, (vertex_mem_fullSubcomplex_iff _).2 ht⟩, hc₀, hc⟩

/-- The truncated animated algebras are a full subcategory of all functors to spaces. -/
theorem isFullInclusion_truncated :
    IsFullInclusion ((truncated (k := k) n).ι ≫ animatedAlgebras.ι k) :=
  isFullInclusion_comp (isFullInclusion_infinityCat_fullSubcomplex _)
    (isFullInclusion_infinityCat_fullSubcomplex _)

/-- **Truncated animated algebras have filtered colimits.** -/
theorem exists_isColimitCocone_truncated
    (p : nerve (AsSmall.{u + 1} J) ⟶ (truncated (k := k) n : SSet.{u + 1})) :
    ∃ h x, ι₀ ≫ h = p ∧ InfinityCat.IsColimitCocone h x := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (truncated (k := k) n : SSet.{u + 1}) := quasicategory_fullSubcomplex _
  obtain ⟨c, y, h₀, hc⟩ := exists_isColimitCocone_functors p
  obtain ⟨h, hh, -, hh'⟩ :=
    exists_isColimitCocone_of_isFullInclusion isFullInclusion_truncated hc h₀
  exact ⟨h, y, hh, hh'⟩

/-- **Filtered colimits of truncated animated algebras are formed value by value.** -/
theorem isColimitCocone_comp_evalAt_of_truncated
    {g : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ (truncated (k := k) n : SSet.{u + 1})}
    {x : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌} (hg : InfinityCat.IsColimitCocone g x)
    (v : (opIndex (PolynomialAlgebraCat k)) _⦋0⦌) :
    InfinityCat.IsColimitCocone
      ((g ≫ (truncated n).ι ≫ animatedAlgebras.ι k) ≫ evalAt infinityCategoryOfSpaces.{u} v)
      ((evalAt _ v).app _ (((truncated n).ι ≫ animatedAlgebras.ι k).app _ x)) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (truncated (k := k) n : SSet.{u + 1}) := quasicategory_fullSubcomplex _
  obtain ⟨c, y, h₀, hc⟩ := exists_isColimitCocone_functors (ι₀ ≫ g)
  exact (isColimitCocone_comp_of_isFullInclusion isFullInclusion_truncated hg hc
    (h₀.trans (Category.assoc _ _ _))).evalAt (fun v =>
      SatakeTheory.IndCompletion.hasColimitsOfShape_spaces (small_nerve_asSmall J) _) v

end FurtherNotions

end
