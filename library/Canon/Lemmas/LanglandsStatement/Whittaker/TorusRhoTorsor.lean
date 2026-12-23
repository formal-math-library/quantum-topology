import Canon.Lemmas.ClassicalLanglands.TorusTorsor.LocallyTrivial
import Canon.Lemmas.LanglandsStatement.Whittaker.RhoTorsorExists
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusGroup

/-!
# The torus bundle `ρ(ω)` of a torus is trivial

A torsor of a split torus all of whose lines of characters are trivial has a section. For a
torus there are no positive coroots, so this applies to the push-out along `2ρ`.

## Main results

* `AlgebraicGeometry.SplitTorus.exists_section_of_trivial_lines`: the section.
* `LanglandsStatement.IsRhoTorsor.exists_section_of_injective`: the case of a torus.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules ClassicalLanglands LanglandsStatement
open scoped MonObj

namespace AlgebraicGeometry.SplitTorus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  {Y : Over (Spec (CommRingCat.of k))} [IsLocallyNoetherian Y.left]

/-- A torsor whose lines of characters are trivial has a section. -/
theorem exists_section_of_trivial_lines (F : SchemeTorsor (scheme k M) Y)
    (h : ∀ χ : M, Nonempty (F.associatedBundle (FDComod.character k χ) ≅ structureModule Y.left)) :
    ∃ σ : Y ⟶ F.tot, σ ≫ F.proj = 𝟙 Y := by
  classical
  let _ : RightActObj (scheme k M) F.tot :=
    { act := F.act, act_one := F.action.act_one_point, act_mul := F.action.act_mul }
  have := F.flat
  have := F.surjective
  have := F.locallyOfFinitePresentation
  choose U hU s hs using exists_section_nhds (k := k) (M := M) (X := Y) F.proj F.isPullback
  choose g hg _ using fun y ↦ existsUnique_translation_section F (s y) (hs y)
  let b := Module.Free.chooseBasis ℤ M
  let L := fun χ ↦ F.associatedBundle (FDComod.character k χ)
  let t : ∀ i, Γ(L (b i), ⊤) := fun i ↦
    (h (b i)).some.inv.app ⊤ (show Γ(structureModule Y.left, ⊤) from (1 : Γ(Y.left, ⊤)))
  have ht : ∀ i, (L (b i)).IsTrivializingSection (t i) := fun i W hW ↦ by
    have : IsIso ((h (b i)).some.inv.app W) := inferInstance
    convert! (ConcreteCategory.bijective_of_isIso ((h (b i)).some.inv.app W)) using 1
    funext a
    have e : (L (b i)).presheaf.map (homOfLE hW).op (t i) = (h (b i)).some.inv.app W
        (show Γ(structureModule Y.left, W) from resRing hW 1) :=
      (ConcreteCategory.congr_hom
        ((h (b i)).some.inv.mapPresheaf.naturality (homOfLE hW).op) _).symm
    refine (congrArg (a • ·) e).trans ((Hom.app_smul _ a _).symm.trans ?_)
    exact congrArg _ ((congrArg (a * ·) (map_one (resRing hW))).trans (mul_one a))
  let e : ∀ y χ, Γ(L χ, U y) := fun y χ ↦ ⟨_, frameFun_tmul_mem F (hs y) (hg y) χ⟩
  choose r hr using fun y i ↦
    ((isTrivializingSection_frame F (hs y) (hg y) (b i)) (U y) le_rfl).2
      (sectionRes (L (b i)) le_top (t i))
  have hr' : ∀ y i, sectionRes (L (b i)) le_top (t i) = r y i • e y (b i) := fun y i ↦
    (hr y i).symm.trans (congrArg (r y i • ·)
      (ConcreteCategory.congr_hom ((L (b i)).presheaf.map_id _) _))
  have hunit : ∀ y i, IsUnit (r y i) := fun y i ↦ by
    obtain ⟨c, hc⟩ := (ht i (U y) le_top).2 (e y (b i))
    change c • sectionRes (L (b i)) le_top (t i) = _ at hc
    rw [hr', ← mul_smul] at hc
    refine IsUnit.of_mul_eq_one c
      (((isTrivializingSection_frame F (hs y) (hg y) (b i)) (U y) le_rfl).1 ?_)
    change (r y i * c) • sectionRes (L (b i)) le_rfl (e y (b i)) = (1 : Γ(Y.left, U y)) • _
    rw [one_smul, show sectionRes (L (b i)) le_rfl (e y (b i)) = e y (b i) from
      ConcreteCategory.congr_hom ((L (b i)).presheaf.map_id _) _, mul_comm]
    exact hc
  let ρ : ∀ y, openOver (U y) ⟶ scheme k M := fun y ↦
    (charactersEquiv M _).symm ((Units.map (U y).topIso.inv.hom.toMonoidHom).comp
      (AddMonoidHom.toMultiplicativeLeft
        (b.constr ℤ fun i ↦ Additive.ofMul (hunit y i).unit).toAddMonoidHom))
  have hρ : ∀ y i, charFun (U y) (ρ y) (Multiplicative.ofAdd (b i)) = r y i := fun y i ↦ by
    change (U y).topIso.hom (charactersEquiv M _ (ρ y) (Multiplicative.ofAdd (b i)) :
      Γ((openOver (U y)).left, ⊤)) = _
    rw [MulEquiv.apply_symm_apply]
    refine (Iso.inv_hom_id_apply (U y).topIso _).trans ?_
    simp [AddMonoidHom.toMultiplicativeLeft]
  let σ : ∀ y, openOver (U y) ⟶ F.tot := fun y ↦ lift (s y) (ρ y) ≫ F.act
  have hσ : ∀ y, σ y ≫ F.proj = openι (U y) := fun y ↦ by
    simp only [σ, Category.assoc, F.act_proj, lift_fst_assoc, hs]
  have hagree : ∀ y z, openRes (inf_le_left : U y ⊓ U z ≤ U y) ≫ σ y =
      openRes (inf_le_right : U y ⊓ U z ≤ U z) ≫ σ z := by
    intro y z
    obtain ⟨τ, hτ, -⟩ := F.existsUnique_translation
      (openRes (inf_le_left : U y ⊓ U z ≤ U y) ≫ s y)
      (openRes (inf_le_right : U y ⊓ U z ≤ U z) ≫ s z)
      (by rw [Category.assoc, Category.assoc, hs, hs, openRes_openι, openRes_openι])
    have key : openRes (inf_le_left : U y ⊓ U z ≤ U y) ≫ ρ y =
        τ * openRes (inf_le_right : U y ⊓ U z ≤ U z) ≫ ρ z := by
      refine (charactersEquiv M _).injective (MonoidHom.toAdditiveRight.injective
        (AddMonoidHom.toIntLinearMap_injective (b.ext fun i ↦ ?_)))
      refine congrArg Additive.ofMul (Units.ext
        ((ConcreteCategory.bijective_of_isIso (U y ⊓ U z).topIso.hom).1 ?_))
      change charFun (U y ⊓ U z) (openRes inf_le_left ≫ ρ y) (Multiplicative.ofAdd (b i)) =
        charFun (U y ⊓ U z) (τ * openRes inf_le_right ≫ ρ z) (Multiplicative.ofAdd (b i))
      rw [map_mul, MonoidHom.mul_apply, charFun_openRes, charFun_openRes, hρ, hρ]
      refine ((isTrivializingSection_frame F (hs y) (hg y) (b i)) (U y ⊓ U z) inf_le_left).1 ?_
      change resRing inf_le_left (r y i) • sectionRes (L (b i)) inf_le_left (e y (b i)) =
        (_ * resRing inf_le_right (r z i)) • sectionRes (L (b i)) inf_le_left (e y (b i))
      rw [← sectionRes_smul, ← hr', sectionRes_sectionRes, mul_comm, mul_smul]
      refine Eq.trans ?_ (congrArg (resRing inf_le_right (r z i) • ·)
        (res_frame_transition F (hs y) (hs z) (hg y) (hg z) hτ.symm (b i)))
      rw [← sectionRes_smul, ← hr', sectionRes_sectionRes]
    simp only [σ, comp_lift_assoc]
    rw [key, F.action.act_mul, hτ]
  obtain ⟨σ', hσ', -⟩ := existsUnique_openOver_glue
    (U := U) (IsOpenCover.mk (eq_top_iff.2 fun y _ ↦ Opens.mem_iSup.2 ⟨y, hU y⟩)) σ
    fun y z Z' p q hpq ↦ by
      have hp : ∀ x : Z'.left, (p ≫ openι (U y)).left x ∈ U y ⊓ U z := fun x ↦ by
        refine ⟨(p.left x).2, ?_⟩
        rw [hpq]
        exact (q.left x).2
      obtain ⟨w, hw, -⟩ := openOver_lift (U y ⊓ U z) (p ≫ openι (U y))
        (Set.range_subset_iff.2 hp)
      rw [show p = w ≫ openRes inf_le_left from openι_cancel (by rw [Category.assoc, openRes_openι, hw]),
        show q = w ≫ openRes inf_le_right from
          openι_cancel (by rw [Category.assoc, openRes_openι, hw, hpq]),
        Category.assoc, Category.assoc, hagree y z]
  exact ⟨σ', openOver_hom_ext (IsOpenCover.mk (eq_top_iff.2 fun y _ ↦ Opens.mem_iSup.2 ⟨y, hU y⟩))
    fun y ↦ by rw [reassoc_of% hσ' y, hσ, Category.comp_id]⟩

end AlgebraicGeometry.SplitTorus

namespace LanglandsStatement

open HopfAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))} [IsLocallyNoetherian C.left]

/-- For a torus the torus bundle `ρ(ω)` has a section. -/
theorem IsRhoTorsor.exists_section_of_injective {θ : C.left.Modules}
    {F : SchemeTorsor P.torusGroup C} (hF : IsRhoTorsor P θ F)
    (hinj : Function.Injective P.torus) : ∃ σ : C ⟶ F.tot, σ ≫ F.proj = 𝟙 C :=
  SplitTorus.exists_section_of_trivial_lines F fun χ ↦ by
    have h := hF χ
    rw [BorelTorus.positiveCoroots_eq_empty_of_injective hinj, finsum_mem_empty] at h
    exact h

end LanglandsStatement
