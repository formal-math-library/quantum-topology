import Canon.Lemmas.LanglandsSpectral.LS.Closed.InverseImageForms
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.SectionPullback
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.LocalSystemLifts

/-!
# A section over a reduced algebra from its pairings at points with values in fields

Let dualities of horizontal sections with classes of forms be given at local systems over fields.
A function on the forms of a local system over a reduced algebra whose values at all points with
values in fields are given by sections there is linear and kills the relations, as these points
separate elements.  If functionals lift to sections, one section has all these inverse images.

## Main results

* `LanglandsSpectral.eq_zero_of_forall_fieldPoint`: field points separate elements.
* `LanglandsSpectral.exists_universalSection`: the section.
-/

noncomputable section

universe u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- Elements of a reduced algebra with a local system are separated by its morphisms to local
systems over fields. -/
theorem eq_zero_of_forall_fieldPoint [IsReduced A.toBunPoint.algebra] (t : A.toBunPoint.algebra)
    (h : ∀ {A' : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
      (m : A ⟶ A'), IsField A'.toBunPoint.algebra → m.toBunHom.map.hom t = 0) : t = 0 := by
  refine IsNilpotent.eq_zero (mem_nilradical.1 ?_)
  rw [nilradical_eq_sInf, Ideal.mem_sInf]
  intro P hP
  have : P.IsPrime := hP
  let K : CommAlgCat.{u} k := CommAlgCat.of k P.ResidueField
  let f : A.toBunPoint.algebra ⟶ K :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k A.toBunPoint.algebra P.ResidueField)
  obtain ⟨A', m, hm⟩ := A.exists_lift f
  have hA : A'.toBunPoint.algebra = K :=
    IsHomLift.codomain_eq (LocalSystemPoint.toAlgebra X _) f m
  have hA' : IsField A'.toBunPoint.algebra := hA.symm ▸ Field.toIsField P.ResidueField
  have hf : f = m.toBunHom.map ≫ eqToHom hA :=
    (IsHomLift.fac (LocalSystemPoint.toAlgebra X _) f m).trans (Category.id_comp _)
  refine Ideal.algebraMap_residueField_eq_zero.1 ?_
  exact (congrArg (fun g : A.toBunPoint.algebra ⟶ K => g.hom t) hf).trans
    ((congrArg (eqToHom hA).hom (h m hA')).trans (map_zero _))

variable {C : ClassicalLanglands.Picard.TwoChartCover X.hom} {V V' : FDComod.{u, u} k H}

/-- **A family of sections at the field points with values of one function on the forms comes
from one section.** -/
theorem exists_universalSection [IsReduced A.toBunPoint.algebra]
    (Ψ : ∀ B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))),
      IsField B.toBunPoint.algebra → (B.horizontalSections V' ≃ₗ[B.toBunPoint.algebra]
        Module.Dual (CommRingCat.of B.toBunPoint.algebra)
          (overlapForms C V B ⧸ overlapRelations C V B)))
    (hlift : ∀ g : Module.Dual (CommRingCat.of A.toBunPoint.algebra)
        (overlapForms C V A ⧸ overlapRelations C V A),
      ∃ s : A.horizontalSections V', ∀ {A' : LocalSystemPoint X
          ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (m : A ⟶ A')
        (hA' : IsField A'.toBunPoint.algebra) (s' : A'.horizontalSections V'),
        LocalSystemPoint.pullbackSection m V' s.1 = s'.1 →
          ∀ x μ, IsInverseImageForm C V m x μ →
            Ψ A' hA' s' (Submodule.Quotient.mk μ) =
              m.toBunHom.map.hom (g (Submodule.Quotient.mk x)))
    (hspan : ∀ {A' : LocalSystemPoint X
        ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (m : A ⟶ A'),
      IsField A'.toBunPoint.algebra → ∀ μ : overlapForms C V A', μ ∈ Submodule.span
        (CommRingCat.of A'.toBunPoint.algebra) {μ | ∃ x, IsInverseImageForm C V m x μ})
    (g : overlapForms C V A → A.toBunPoint.algebra)
    (hg : ∀ {A' : LocalSystemPoint X
        ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (m : A ⟶ A')
      (hA' : IsField A'.toBunPoint.algebra), ∃ s' : A'.horizontalSections V',
        ∀ x μ, IsInverseImageForm C V m x μ →
          Ψ A' hA' s' (Submodule.Quotient.mk μ) = m.toBunHom.map.hom (g x)) :
    ∃ s : A.horizontalSections V', ∀ {A' : LocalSystemPoint X
        ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (m : A ⟶ A')
      (hA' : IsField A'.toBunPoint.algebra) (s' : A'.horizontalSections V'),
      (∀ x μ, IsInverseImageForm C V m x μ →
        Ψ A' hA' s' (Submodule.Quotient.mk μ) = m.toBunHom.map.hom (g x)) →
        LocalSystemPoint.pullbackSection m V' s.1 = s'.1 := by
  have hsep : ∀ {t t' : A.toBunPoint.algebra}, (∀ {A' : LocalSystemPoint X
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (m : A ⟶ A'),
        IsField A'.toBunPoint.algebra → m.toBunHom.map.hom t = m.toBunHom.map.hom t') → t = t' :=
    fun h => sub_eq_zero.1 (eq_zero_of_forall_fieldPoint _ fun m hA' => by
      rw [map_sub, h m hA', sub_self])
  let l : overlapForms C V A →ₗ[CommRingCat.of A.toBunPoint.algebra]
      CommRingCat.of A.toBunPoint.algebra :=
    { toFun := g
      map_add' := fun x y => hsep fun {A'} m hA' => by
        obtain ⟨s', hs'⟩ := hg m hA'
        obtain ⟨μ, hμ⟩ := exists_isInverseImageForm C V m x
        obtain ⟨ν, hν⟩ := exists_isInverseImageForm C V m y
        rw [map_add, ← hs' _ _ (hμ.add hν), ← hs' _ _ hμ, ← hs' _ _ hν, Submodule.Quotient.mk_add,
          map_add]
      map_smul' := fun t x => hsep fun {A'} m hA' => by
        obtain ⟨s', hs'⟩ := hg m hA'
        obtain ⟨μ, hμ⟩ := exists_isInverseImageForm C V m x
        rw [RingHom.id_apply, smul_eq_mul, map_mul, ← hs' _ _ (hμ.smul t), ← hs' _ _ hμ,
          Submodule.Quotient.mk_smul, map_smul]
        rfl }
  have hker : overlapRelations C V A ≤ LinearMap.ker l := fun x hx =>
    LinearMap.mem_ker.2 (hsep fun {A'} m hA' => by
      obtain ⟨s', hs'⟩ := hg m hA'
      obtain ⟨μ, hμ⟩ := exists_isInverseImageForm C V m x
      rw [map_zero]
      refine (hs' _ _ hμ).symm.trans ?_
      rw [(Submodule.Quotient.mk_eq_zero _).2 (hμ.mem_overlapRelations hx), map_zero])
  obtain ⟨s, hs⟩ := hlift ((overlapRelations C V A).liftQ l hker)
  refine ⟨s, fun {A'} m hA' s' hs' => ?_⟩
  let t : A'.horizontalSections V' := ⟨_, pullbackSection_mem_horizontalSections m V' s⟩
  suffices t = s' from congrArg Subtype.val this
  refine (Ψ A' hA').injective (Submodule.linearMap_qext _ (LinearMap.ext_on
    (Submodule.eq_top_iff'.2 (hspan m hA')) ?_))
  rintro μ ⟨x, hx⟩
  exact (hs m hA' t rfl x μ hx).trans (hs' x μ hx).symm

end LanglandsSpectral

end
