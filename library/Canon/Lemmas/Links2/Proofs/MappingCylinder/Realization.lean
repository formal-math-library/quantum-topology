/-
The realization of the simplicial mapping cylinder is the mapping cylinder of the realized map.
-/
import Canon.Lemmas.CobordismProgram.Realization.ProdInterval
import Canon.Lemmas.Topology.MappingCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingCylinder

/-!
# The two mapping cylinders

The mapping cylinder `SSet.mappingCylinder_o φ` of a map `φ : A ⟶ B` of simplicial sets and the
mapping cylinder `MappingCylinder f` of a map of topological spaces correspond under geometric
realization: both are pushouts of a cylinder and of the target along one end of the cylinder, the
realization preserves pushouts, and it carries the cylinder `A ⊗ Δ[1]` to the cylinder `|A| × I`.

## Main results

* `isPushout_body_top`: the simplicial mapping cylinder is a pushout.
* `isPushout_cyl_top`: the topological mapping cylinder is a pushout.
* `realizationHomeomorph`: the realization of the mapping cylinder of `φ` is the mapping cylinder of
  the realization of `φ`, with its values on the cylinder and on the target.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open SSet (toTop ι₁)
open SSet.mappingCylinder_o (body top desc)
open CobordismProgram.Realization (prodInterval prodInterval_symm_one)

namespace Published2.Links.MappingCylinder

/-- The mapping cylinder of a continuous map `f : X → Y` is the pushout of a cylinder on `X` and of
`Y`, along the end `1` of the cylinder and the map `f`. -/
theorem isPushout_cyl_top {X Y Z : TopCat.{u}} (f : X ⟶ Y) (i : X ⟶ Z) (e : Z ≃ₜ X × unitInterval)
    (he : ∀ x, e (i x) = (x, 1)) :
    IsPushout i f
      (TopCat.ofHom ⟨fun z => MappingCylinder.cyl f (e z).swap,
        (MappingCylinder.continuous_cyl f).comp (continuous_swap.comp e.continuous)⟩)
      (TopCat.ofHom ⟨MappingCylinder.top f, MappingCylinder.continuous_top f⟩) := by
  have w : ∀ (s : PushoutCocone i f) x, s.inl (e.symm (x, 1)) = s.inr (f x) := fun s x =>
    (congrArg s.inl (e.symm_apply_eq.2 (he x).symm)).trans
      (ConcreteCategory.congr_hom s.condition x)
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s => TopCat.ofHom
    ⟨MappingCylinder.lift (fun p => s.inl (e.symm p.swap)) s.inr (w s),
      MappingCylinder.continuous_lift _ (s.inl.hom.continuous.comp
        (e.symm.continuous.comp continuous_swap)) s.inr.hom.continuous⟩) ?_ (fun _ => rfl) ?_⟩⟩
  · ext x
    exact (congrArg (fun p => MappingCylinder.cyl f p.swap) (he x)).trans
      (MappingCylinder.cyl_one f x)
  · intro s
    ext z
    exact congrArg s.inl (e.symm_apply_apply z)
  · intro s m h₁ h₂
    refine ConcreteCategory.hom_ext _ _ (MappingCylinder.ind (fun p => ?_)
      fun y => ConcreteCategory.congr_hom h₂ y)
    exact (congrArg (fun q => m (MappingCylinder.cyl f q.swap))
      (e.apply_symm_apply p.swap).symm).trans (ConcreteCategory.congr_hom h₁ _)

variable {A B : SSet.{u}} (φ : A ⟶ B)

/-- In the mapping cylinder of `φ` the end `1` of the cylinder is glued to the target along `φ`. -/
theorem ι₁_body : (ι₁ : A ⟶ A ⊗ Δ[1]) ≫ body φ = φ ≫ top φ := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
  exact Prod.ext (SSet.cone.eq_tip_of_mem fun _ => rfl) rfl

/-- Every simplex of the mapping cylinder is one of the cylinder on the source or one of the
target. -/
theorem exists_body_or_top {m : SimplexCategoryᵒᵖ}
    (p : (SSet.mappingCylinder_o φ : SSet.{u}).obj m) :
    (∃ x, (body φ).app m x = p) ∨ ∃ y, (top φ).app m y = p := by
  by_cases h : SSet.stdSimplex.asOrderHom (SSet.ConeSimplex.height p.1.1) 0 = 0
  · exact Or.inl ⟨(SSet.ConeSimplex.below p.1.1 h, SSet.ConeSimplex.height p.1.1),
      Subtype.ext (Prod.ext rfl (p.2 h))⟩
  · refine Or.inr ((SSet.mappingCylinder_o.mem_range_top φ).2 fun i => ?_)
    exact le_antisymm (Fin.le_last _) ((Fin.one_le_of_ne_zero h).trans
      ((SSet.stdSimplex.asOrderHom _).monotone (Fin.zero_le i)))

/-- A map out of the mapping cylinder is determined by its restrictions to the cylinder on the
source and to the target. -/
theorem hom_ext {X : SSet.{u}} {f g : (SSet.mappingCylinder_o φ : SSet.{u}) ⟶ X}
    (h₁ : body φ ≫ f = body φ ≫ g) (h₂ : top φ ≫ f = top φ ≫ g) : f = g := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := exists_body_or_top φ p
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ m) y

/-- The mapping cylinder of `φ : A ⟶ B` is the pushout of the cylinder on `A` and of `B`, along the
end `1` of the cylinder and the map `φ`. -/
theorem isPushout_body_top : IsPushout (ι₁ : A ⟶ A ⊗ Δ[1]) φ (body φ) (top φ) := by
  have h : ∀ s : PushoutCocone (ι₁ : A ⟶ A ⊗ Δ[1]) φ,
      (ι₁ : A ⟶ A ⊗ Δ[1]) ▷ 𝟙_ SSet.{u} ≫ (ρ_ _).hom ≫ s.inl = φ ▷ 𝟙_ _ ≫ (ρ_ _).hom ≫ s.inr :=
    fun s => by simp [s.condition]
  have h₁ : ∀ s, body φ ≫ (ρ_ _).inv ≫ desc ((ρ_ _).hom ≫ s.inl) ((ρ_ _).hom ≫ s.inr) (h s) =
      s.inl := fun s =>
    (rightUnitor_inv_naturality_assoc _ _).trans ((congrArg ((ρ_ _).inv ≫ ·)
      (SSet.mappingCylinder_o.body_desc _ _ _)).trans (Iso.inv_hom_id_assoc _ _))
  have h₂ : ∀ s, top φ ≫ (ρ_ _).inv ≫ desc ((ρ_ _).hom ≫ s.inl) ((ρ_ _).hom ≫ s.inr) (h s) =
      s.inr := fun s =>
    (rightUnitor_inv_naturality_assoc _ _).trans ((congrArg ((ρ_ _).inv ≫ ·)
      (SSet.mappingCylinder_o.top_desc _ _ _)).trans (Iso.inv_hom_id_assoc _ _))
  exact ⟨⟨ι₁_body φ⟩, ⟨PushoutCocone.IsColimit.mk _ _ h₁ h₂
    fun s m hm₁ hm₂ => hom_ext φ (hm₁.trans (h₁ s).symm) (hm₂.trans (h₂ s).symm)⟩⟩

/-- The square of the realized mapping cylinder, as one of the topological mapping cylinder. -/
theorem isPushout_realization :
    IsPushout (toTop.map (ι₁ : A ⟶ A ⊗ Δ[1])) (toTop.map φ)
      (TopCat.ofHom ⟨fun z => MappingCylinder.cyl (toTop.map φ) (prodInterval A z).swap,
        (MappingCylinder.continuous_cyl _).comp
          (continuous_swap.comp (prodInterval A).continuous)⟩)
      (TopCat.ofHom ⟨MappingCylinder.top (toTop.map φ), MappingCylinder.continuous_top _⟩) :=
  isPushout_cyl_top (toTop.map φ) (toTop.map ι₁) (prodInterval A) fun x =>
    ((prodInterval A).symm_apply_eq.1 (prodInterval_symm_one x)).symm

/-- **The two mapping cylinders.** The geometric realization of the mapping cylinder of a map `φ` of
simplicial sets is the mapping cylinder of the realization of `φ`. -/
def realizationHomeomorph :
    toTop.obj (SSet.mappingCylinder_o φ) ≃ₜ MappingCylinder (toTop.map φ) :=
  TopCat.homeoOfIso (((isPushout_body_top φ).map toTop).isoIsPushout _ _ (isPushout_realization φ))

/-- The homeomorphism on the cylinder on the source. -/
theorem realizationHomeomorph_body (x : toTop.obj A) (t : unitInterval) :
    realizationHomeomorph φ (toTop.map (body φ) ((prodInterval A).symm (x, t))) =
      MappingCylinder.cyl (toTop.map φ) (t, x) :=
  (ConcreteCategory.congr_hom (((isPushout_body_top φ).map toTop).inl_isoIsPushout_hom _ _
    (isPushout_realization φ)) ((prodInterval A).symm (x, t))).trans
    (congrArg (fun p => MappingCylinder.cyl (toTop.map φ) p.swap)
      ((prodInterval A).apply_symm_apply (x, t)))

/-- The homeomorphism on the target. -/
theorem realizationHomeomorph_top (y : toTop.obj B) :
    realizationHomeomorph φ (toTop.map (top φ) y) = MappingCylinder.top (toTop.map φ) y :=
  ConcreteCategory.congr_hom (((isPushout_body_top φ).map toTop).inr_isoIsPushout_hom _ _
    (isPushout_realization φ)) y

end Published2.Links.MappingCylinder
