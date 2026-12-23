import Canon.Lemmas.InfinityCat.ModuleUnit.PromotedLiftsSection

/-!
# The action of the algebra on a module as a map of two variables

A section of the lifts of pairs gives, coherently, an object of the module over a set with a
promoted point for each pair of an object of `q` over itself and of the module.  Merging the
promoted point into the marked one, by coCartesian edges over the same edges of `q` as forgetting
it, gives the action as a map out of the domain of bilinear functors.

## Main definitions and results

* `InfinityCat.IsSelfAction`: the maps so obtained.
* `InfinityCat.IsSelfAction.exists_action`: there is one.
* `InfinityCat.IsSelfAction.isCoCartesianEdge_map`: it preserves coCartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- A map out of the domain of bilinear functors is an action if it is the end of coCartesian
edges merging the promoted point, over the algebra edges of a section of the lifts of pairs. -/
def IsSelfAction (h : IsCommutativeModule q s r) (act : selfDomain q s r ⟶ M) : Prop :=
  ∃ σ : selfDomain q s r ⟶ promotedLifts s, σ ≫ promotedLifts.toDomain h = 𝟙 _ ∧
    ∃ ζ : selfDomain q s r ⊗ Δ[1] ⟶ M,
      ζ ≫ s = selfDomain.toBase q s r ▷ Δ[1] ≫ nerveHomotopy MarkedFin.mergePromoted ∧
      ζ ≫ r = σ ▷ Δ[1] ≫ promotedLifts.homotopy s ≫ r ∧
      ι₀ ≫ ζ = σ ≫ ι₀ ≫ promotedLifts.homotopy s ∧
      (∀ k : (selfDomain q s r) _⦋0⦌,
        IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ ζ))) ∧
      ι₁ ≫ ζ = act

namespace IsSelfAction

variable {h : IsCommutativeModule q s r}

/-- A section lies over the sets with two marked points. -/
theorem section_toBase {σ : selfDomain q s r ⟶ promotedLifts s}
    (hσ : σ ≫ promotedLifts.toDomain h = 𝟙 _) :
    σ ≫ promotedLifts.toBase s = selfDomain.toBase q s r := by
  rw [← promotedLifts.toDomain_toBase h, reassoc_of% hσ]

/-- The second variable is the end of a section. -/
theorem section_sndVar {σ : selfDomain q s r ⟶ promotedLifts s}
    (hσ : σ ≫ promotedLifts.toDomain h = 𝟙 _) :
    σ ≫ ι₁ ≫ promotedLifts.homotopy s = selfDomain.sndVar q s r := by
  rw [← promotedLifts.toDomain_sndVar h, reassoc_of% hσ]

variable (h) in
/-- There is an action. -/
theorem exists_action : ∃ act : selfDomain q s r ⟶ M, IsSelfAction h act := by
  obtain ⟨σ, hσ⟩ := promotedLifts.exists_section h
  obtain ⟨ζ, hζs, hζr, hζ₀, hζc⟩ := h.exists_homotopy_lift (σ ≫ ι₀ ≫ promotedLifts.homotopy s)
    (selfDomain.toBase q s r ▷ Δ[1] ≫ nerveHomotopy MarkedFin.mergePromoted)
    (σ ▷ Δ[1] ≫ promotedLifts.homotopy s ≫ r)
    (by
      simp only [Category.assoc, h.comp_eq]
      rw [← Category.assoc (promotedLifts.homotopy s), promotedLifts.homotopy_comp]
      refine (congrArg (σ ▷ Δ[1] ≫ ·) (Category.assoc _ _ _)).trans ?_
      refine ((comp_whiskerRight_assoc _ _ _ _).symm.trans ?_).trans
        ((congrArg (selfDomain.toBase q s r ▷ Δ[1] ≫ ·) NMarked.mergePromoted_collapse.symm).trans
          (Category.assoc _ _ _).symm)
      rw [section_toBase hσ]
      rfl)
    (by
      refine (ι₀_comp_assoc _ _).trans ?_
      refine (congrArg (_ ≫ ·) (ι₀_nerveHomotopy MarkedFin.mergePromoted)).trans ?_
      refine Eq.symm ?_
      rw [Category.assoc, Category.assoc, promotedLifts.homotopy_comp]
      refine (congrArg (σ ≫ ·) ((ι₀_comp_assoc _ _).trans
        (congrArg (_ ≫ ·) (ι₀_nerveHomotopy MarkedFin.forgetPromoted)))).trans ?_
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (section_toBase hσ)))
    (by rw [ι₀_comp_assoc, Category.assoc, Category.assoc])
    (fun k => by
      rw [lift_whiskerRight_assoc, const_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
      exact h.isCoCartesianEdge_map _ (TransformationArrows.isCoCartesianEdge_homotopy s _ _))
  exact ⟨ι₁ ≫ ζ, σ, hσ, ζ, hζs, hζr, hζ₀, hζc, rfl⟩

variable {act : selfDomain q s r ⟶ M} (ha : IsSelfAction h act)
include ha

/-- The action lies over merging the two marked points. -/
theorem comp_base :
    act ≫ s = selfDomain.toBase q s r ≫ NMarked.relabel NMarked.keepBoth := by
  obtain ⟨σ, -, ζ, hζs, -, -, -, rfl⟩ := ha
  rw [Category.assoc, hζs]
  exact (ι₁_comp_assoc _ _).trans
    (congrArg (_ ≫ ·) (ι₁_nerveHomotopy MarkedFin.mergePromoted))

/-- The action lies over the algebra. -/
theorem comp_algebra : act ≫ r = selfDomain.toAlgebra q s r := by
  obtain ⟨σ, hσ, ζ, -, hζr, -, -, rfl⟩ := ha
  rw [Category.assoc, hζr, ι₁_comp_assoc, ← Category.assoc ι₁, ← Category.assoc σ,
    section_sndVar hσ]
  exact bilinearDomain.sndVar_comp_algebra (selfModule.toBase q) (selfModule.toAlgebra q) s r

/-- The action preserves coCartesian edges. -/
theorem isCoCartesianEdge_map (e : (selfDomain q s r) _⦋1⦌)
    (he : IsCoCartesianEdge (selfDomain.toBase q s r) e) :
    IsCoCartesianEdge s (act.app _ e) := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨σ, hσ, ζ, -, -, hζ₀, hζc, rfl⟩ := ha
  refine isCoCartesianEdge_app_end h.isCoCartesianFibration.1 ζ e ?_ hζc
  rw [hζ₀]
  have hσe : IsCoCartesianEdge (promotedLifts.toBase s) (σ.app _ e) := by
    rw [← promotedLifts.toDomain_toBase h,
      isCoCartesianEdge_comp_iff_of_rlp (promotedLifts.rlp_toDomain h),
      ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hσ]
    exact he
  have := (TransformationArrows.isCoCartesianEdge_toBase_iff h.isCoCartesianFibration _).1 hσe
  exact (congrArg (fun φ : promotedLifts s ⟶ M => IsCoCartesianEdge s (φ.app _ (σ.app _ e)))
    (TransformationArrows.ι₀_homotopy s MarkedFin.forgetPromoted)).mpr this

end IsSelfAction

end InfinityCat
