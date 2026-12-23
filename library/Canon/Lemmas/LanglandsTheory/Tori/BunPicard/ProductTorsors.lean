import Canon.Lemmas.ClassicalLanglands.TorsorDesc.Product
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack

/-!
# Torsors of a product of two groups

Let the homomorphisms `π₁`, `π₂` identify a group with the product of two groups. A torsor is the
fibre product of the two torsors induced from it, every pair of torsors is induced from their
fibre product, and maps of torsors are pairs of maps of induced torsors.

## Main definitions

* `LanglandsTheory.BunPicard.ofGroupIso`: a torsor read through an isomorphism of groups.

## Main results

* `LanglandsTheory.BunPicard.isPullback_toInducedAlong`.
* `LanglandsTheory.BunPicard.existsUnique_mapOver_of_induced`.
* `LanglandsTheory.BunPicard.exists_inducedAlong_pair`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped MonObj

namespace LanglandsTheory.BunPicard

section SchemeTorsor

open AlgebraicGeometry AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G G' G₁ G₂ : Over B} [GrpObj G] [GrpObj G'] [GrpObj G₁] [GrpObj G₂]
  {Y Y' : Over B}

/-- A pair of homomorphisms is a homomorphism to the product. -/
theorem isMonHom_lift (π₁ : G ⟶ G₁) (π₂ : G ⟶ G₂) [IsMonHom π₁] [IsMonHom π₂] :
    IsMonHom (lift π₁ π₂) where
  one_hom := by apply CartesianMonoidalCategory.hom_ext <;> simp [IsMonHom.one_hom]
  mul_hom := by apply CartesianMonoidalCategory.hom_ext <;> simp [IsMonHom.mul_hom]

/-- A torsor as a torsor of an isomorphic group. -/
def ofGroupIso (P : SchemeTorsor G' Y) (e : G ⟶ G') [IsMonHom e] [IsIso e] : SchemeTorsor G Y where
  tot := P.tot
  proj := P.proj
  action := GrpObj.RightAction.ofPoints (lift (fst P.tot G) (snd P.tot G ≫ e) ≫ P.act)
    (fun x ↦ by
      simp only [comp_lift_assoc, lift_fst, lift_snd_assoc, MonObj.one_comp]
      exact P.action.act_one_point x)
    (fun x g h ↦ by
      simp only [comp_lift_assoc, lift_fst, lift_snd_assoc, MonObj.mul_comp]
      exact P.action.act_mul x (g ≫ e) (h ≫ e))
  act_proj := by
    change (lift (fst P.tot G) (snd P.tot G ≫ e) ≫ P.act) ≫ P.proj = _
    rw [Category.assoc, P.act_proj, lift_fst_assoc]
  isPullback := by
    change IsPullback (lift (fst P.tot G) (snd P.tot G ≫ e) ≫ P.act) _ _ _
    have : IsIso (lift (fst P.tot G) (snd P.tot G ≫ e)) :=
      ⟨lift (fst P.tot G') (snd P.tot G' ≫ inv e),
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp),
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)⟩
    exact IsPullback.of_iso P.isPullback (asIso (lift (fst P.tot G) (snd P.tot G ≫ e))).symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp [IsIso.eq_inv_comp]) (by simp)
      (by simp)
  flat := P.flat
  surjective := P.surjective
  locallyOfFinitePresentation := P.locallyOfFinitePresentation

/-- The action of a torsor read through an isomorphism of groups. -/
theorem ofGroupIso_act (P : SchemeTorsor G' Y) (e : G ⟶ G') [IsMonHom e] [IsIso e] :
    (ofGroupIso P e).act = lift (fst P.tot G) (snd P.tot G ≫ e) ≫ P.act :=
  rfl

variable (π₁ : G ⟶ G₁) (π₂ : G ⟶ G₂) [IsMonHom π₁] [IsMonHom π₂] [IsIso (lift π₁ π₂)]
  [IsAffineHom G₁.hom] [Flat G₁.hom] [LocallyOfFinitePresentation G₁.hom]
  [IsAffineHom G₂.hom] [Flat G₂.hom] [LocallyOfFinitePresentation G₂.hom]

/-- **A torsor of a product is the fibre product of the induced torsors.** -/
theorem isPullback_toInducedAlong (E : SchemeTorsor G Y) :
    IsPullback (toInducedAlong π₁ E) (toInducedAlong π₂ E) (inducedAlong π₁ E).proj
      (inducedAlong π₂ E).proj := by
  have := isMonHom_lift π₁ π₂
  let T₁ := (inducedAlong π₁ E)
  let T₂ := (inducedAlong π₂ E)
  have w : (toInducedAlong π₁ E) ≫ T₁.proj = (toInducedAlong π₂ E) ≫ T₂.proj := by simp [T₁, T₂]
  let φ : E ⟶ ofGroupIso (T₁.prod T₂) (lift π₁ π₂) :=
    { hom := (T₁.isPullback_prodFst T₂).lift _ _ w
      hom_proj := by
        change _ ≫ T₁.prodFst T₂ ≫ T₁.proj = _
        rw [IsPullback.lift_fst_assoc, toInducedAlong_proj]
      act_hom := by
        rw [ofGroupIso_act]
        change E.act ≫ _ = lift (fst E.tot G ≫ _) (snd E.tot G) ≫
          lift (fst (T₁.prod T₂).tot G) (snd (T₁.prod T₂).tot G ≫ lift π₁ π₂) ≫ (T₁.prod T₂).act
        apply (T₁.isPullback_prodFst T₂).hom_ext
        · simp [act_toInducedAlong, act_prodFst, comp_lift_assoc, T₁]
        · simp [act_toInducedAlong, act_prodSnd, comp_lift_assoc, T₂] }
  exact IsPullback.of_iso_pullback ⟨w⟩ (@asIso _ _ _ _ φ.hom (isIso_hom φ))
    (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _)

/-- **Maps of torsors of a product are pairs of maps of induced torsors.** -/
theorem existsUnique_mapOver_of_induced {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'}
    {f : Y' ⟶ Y} (m₁ : MapOver f (inducedAlong π₁ Q) (inducedAlong π₁ P))
    (m₂ : MapOver f (inducedAlong π₂ Q) (inducedAlong π₂ P)) :
    ∃! m : MapOver f Q P, inducedMapOver π₁ m = m₁ ∧ inducedMapOver π₂ m = m₂ := by
  have hP := isPullback_toInducedAlong π₁ π₂ P
  let q := hP.lift ((toInducedAlong π₁ Q) ≫ m₁.hom) ((toInducedAlong π₂ Q) ≫ m₂.hom)
    (by rw [Category.assoc, Category.assoc, m₁.isPullback.w, m₂.isPullback.w,
      toInducedAlong_proj_assoc, toInducedAlong_proj_assoc])
  have hq : q ≫ P.proj = Q.proj ≫ f := by
    rw [← (toInducedAlong_proj π₁ P), IsPullback.lift_fst_assoc, Category.assoc, m₁.isPullback.w,
      toInducedAlong_proj_assoc]
  have ha : Q.act ≫ q = lift (fst Q.tot G ≫ q) (snd Q.tot G) ≫ P.act := by
    apply hP.hom_ext
    · simp [q, reassoc_of% act_toInducedAlong, act_toInducedAlong, m₁.act_hom, comp_lift_assoc]
    · simp [q, reassoc_of% act_toInducedAlong, act_toInducedAlong, m₂.act_hom, comp_lift_assoc]
  let m : MapOver f Q P := ⟨q, isPullback_of_equivariant q hq ha, ha⟩
  refine ⟨m, ⟨(eq_inducedMapOver m (hP.lift_fst _ _ _).symm).symm,
    (eq_inducedMapOver m (hP.lift_snd _ _ _).symm).symm⟩, fun m' ⟨h₁, h₂⟩ ↦ ?_⟩
  subst h₁ h₂
  refine MapOver.ext (hP.hom_ext ?_ ?_)
  · exact (toInducedAlong_inducedMapOver m').symm.trans (hP.lift_fst _ _ _).symm
  · exact (toInducedAlong_inducedMapOver m').symm.trans (hP.lift_snd _ _ _).symm

/-- **Every pair of torsors is induced from a torsor of the product.** -/
theorem exists_inducedAlong_pair (T₁ : SchemeTorsor G₁ Y) (T₂ : SchemeTorsor G₂ Y) :
    ∃ E : SchemeTorsor G Y, Nonempty ((inducedAlong π₁ E) ≅ T₁) ∧
      Nonempty ((inducedAlong π₂ E) ≅ T₂) := by
  have := isMonHom_lift π₁ π₂
  let E := ofGroupIso (T₁.prod T₂) (lift π₁ π₂)
  refine ⟨E, ?_, ?_⟩
  · obtain ⟨θ, ⟨-, h₂, h₃⟩, -⟩ := existsUnique_induced_desc π₁ (toInducedAlong π₁ E)
      (toInducedAlong_proj π₁ E) (act_toInducedAlong π₁ E) (q := 𝟙 Y) (F := T₁)
      (T₁.prodFst T₂) (by rw [Category.comp_id]; rfl) (by
        change (lift (fst (T₁.prod T₂).tot G) (snd (T₁.prod T₂).tot G ≫ lift π₁ π₂) ≫
          (T₁.prod T₂).act) ≫ T₁.prodFst T₂ = _
        simp [act_prodFst, E]
        rfl)
    rw [Category.comp_id] at h₂
    exact ⟨@asIso _ _ _ _ (⟨θ, h₂, h₃⟩ : (inducedAlong π₁ E) ⟶ T₁) inferInstance⟩
  · obtain ⟨θ, ⟨-, h₂, h₃⟩, -⟩ := existsUnique_induced_desc π₂ (toInducedAlong π₂ E)
      (toInducedAlong_proj π₂ E) (act_toInducedAlong π₂ E) (q := 𝟙 Y) (F := T₂)
      (T₁.prodSnd T₂) (by rw [Category.comp_id]; exact (T₁.isPullback_prodFst T₂).w.symm) (by
        change (lift (fst (T₁.prod T₂).tot G) (snd (T₁.prod T₂).tot G ≫ lift π₁ π₂) ≫
          (T₁.prod T₂).act) ≫ T₁.prodSnd T₂ = _
        simp [act_prodSnd, E]
        rfl)
    rw [Category.comp_id] at h₂
    exact ⟨@asIso _ _ _ _ (⟨θ, h₂, h₃⟩ : (inducedAlong π₂ E) ⟶ T₂) inferInstance⟩

end SchemeTorsor

end LanglandsTheory.BunPicard

end
