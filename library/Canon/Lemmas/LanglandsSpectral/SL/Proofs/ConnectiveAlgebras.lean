import Canon.Bridge.Proofs.DerivedGeometry.ConnectiveComplexes.Colimits
import Canon.Lemmas.InfinityCat.SectionsSmall.Algebras
import Canon.Lemmas.InfinityCat.SectionsSmall.LocallySmall
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AlgebraColimitsTotal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AlgebraPushforward
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PushforwardConnective

/-!
# Connective algebras over one semifree algebra

Algebras over themselves are connective, and so is the source of a Cartesian edge into a
connective algebra.  The connective algebras over one semifree algebra are closed under small
sifted colimits, as these are computed on underlying modules.

## Main results

* `LanglandsSpectral.mem_connectiveAlgebras_of_isCartesianEdge`
* `LanglandsSpectral.mem_connectiveAlgebras_of_isColimitCocone`
* `LanglandsSpectral.hasSmallFillers_algebraFamilyFibre`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

section Ring

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- The underlying modules of algebras are single modules. -/
theorem algebraFamilyForget_comp_toNFin :
    algebraFamilyForget k ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
  rw [show moduleFamilyToNFin k = moduleFamilyProj k ≫ snd _ _ from (lift_snd _ _).symm,
    ← Category.assoc, algebraFamilyForget_comp, Category.assoc, lift_snd, comp_const]

/-- An algebra over itself is connective. -/
theorem mem_connectiveAlgebras_unitAlgebras (A : (DGAlgebra k) _⦋0⦌) :
    (unitAlgebras k).app _ A ∈ connectiveAlgebras k := by
  show ∀ a, ∀ i : ℤ, i < 0 → ((tupleOf ((algebraFamilyForget k).app _
    ((unitAlgebras k).app _ A))).obj a).toDGModule.HomologyVanishes i
  rw [← NatTrans.comp_app_apply, unitAlgebras_comp_forget]
  exact fun a n hn => homologyVanishes_unitPower _ hn

/-- **The source of a Cartesian edge into a connective algebra is connective.** -/
theorem mem_connectiveAlgebras_of_isCartesianEdge
    {x y : (algebraFamily k : SSet.{u + 1}) _⦋0⦌} (e : Edge x y)
    (he : SSet.IsCartesianEdge (algebraFamilyProj k) e.edge) (hy : y ∈ connectiveAlgebras k) :
    x ∈ connectiveAlgebras k := by
  intro a n hn
  let e' := e.map (algebraFamilyForget k)
  have hmem : e'.edge ∈ (singleModules k).obj (op ⦋1⦌) :=
    (mem_ofSimplex_vertex_iff (NFin.pt.{u + 1} 1) _).2 (by
      show (moduleFamilyToNFin k).app _ ((algebraFamilyForget k).app _ e.edge) = _
      rw [← NatTrans.comp_app_apply, algebraFamilyForget_comp_toNFin, SSet.const_app_one_eq_σ]
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => NFin.{u + 1}.map φ.op (NFin.pt.{u + 1} 1))
        (Subsingleton.elim _ _))
  have h : ∀ b, ((tupleOf ((moduleFamily k).δ 1 e'.edge)).obj b).toDGModule.HomologyVanishes n :=
    homologyVanishes_of_isCartesianEdge (isCartesianEdge_algebraFamilyForget k he) hmem
      ((congrArg (fun z => ∀ b, ((tupleOf z).obj b).toDGModule.HomologyVanishes n)
        e'.tgt_eq).mpr fun b => hy b n hn)
  exact (congrArg (fun z => ∀ b, ((tupleOf z).obj b).toDGModule.HomologyVanishes n)
    e'.src_eq).mp h a

end Ring

variable {k : Type u} [Field k] [CharZero k]

/-- **Connective algebras over one semifree algebra are closed under small sifted colimits.** -/
theorem mem_connectiveAlgebras_of_isColimitCocone
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) {L : SSet.{u + 1}}
    (hL : ∀ n, Small.{u} (L.obj n)) (hs : IsSifted L)
    {c : L ⊗ Δ[1] ⟶
      (InfinityCat.fibre (algebraFamilyProj k) (algebraVertex R) : SSet.{u + 1})}
    {x : (InfinityCat.fibre (algebraFamilyProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌}
    (hc : IsColimitCocone c x)
    (hv : ∀ v : L _⦋0⦌, ((ι₀ ≫ c).app _ v).1 ∈ connectiveAlgebras k) :
    x.1 ∈ connectiveAlgebras k := by
  have := quasicategory_moduleCategory R
  let Φ := algebraForgetAt k (algebraVertex R) ≫ (moduleFibreIso (algebraVertex R)).hom
  have hΦ : Φ ≫ moduleCategoryIncl R =
      (InfinityCat.fibre (algebraFamilyProj k) (algebraVertex R)).ι ≫ algebraFamilyForget k := by
    rw [← algebraFamilyFibreIso_forget, ← cancel_epi (algebraFamilyFibreIso (algebraVertex R)).inv]
    simp only [Φ, algebraForgetAt_eq, moduleCategoryIncl, Category.assoc, Iso.inv_hom_id_assoc]
  let P : (moduleFamily k) _⦋0⦌ → Prop := fun z =>
    ∀ a, ∀ i : ℤ, i < 0 → ((tupleOf z).obj a).toDGModule.HomologyVanishes i
  have hval : ∀ z, P ((moduleCategoryIncl R).app _ (Φ.app _ z)) =
      P ((algebraFamilyForget k).app _ z.1) := fun z =>
    congrArg (fun φ : _ ⟶ moduleFamily k => P (φ.app _ z)) hΦ
  have h := preservesColimitsOfShape_algebraForgetAt R hL hs c x hc
  have h' := preservesColimitsOfShape_of_isIso (moduleFibreIso (algebraVertex R)).hom _ _ h
  rw [Category.assoc] at h'
  obtain ⟨d, hd, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ c ≫ Φ) (c ≫ Φ) (Φ.app _ x) rfl h'.1
  have hd' : IsColimitCocone (coconeCylinder d) (coconeApex d) := by
    rw [hd, ha]
    exact h'
  have hP := DerivedGeometry.isClosedUnderSmallColimits_connective R L hL (ι₀ ≫ c ≫ Φ) d
    (fun v => (hval ((ι₀ ≫ c).app _ v)).mpr (hv v)) hd'.sset
  rw [ha] at hP
  exact (hval x).mp hP

/-- The algebras over one semifree algebra have small fillers. -/
theorem hasSmallFillers_algebraFamilyFibre (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    HasSmallFillers.{u}
      (InfinityCat.fibre (algebraFamilyProj k) (algebraVertex R) : SSet.{u + 1}) := by
  obtain ⟨h, hp⟩ := exists_isPresentable_moduleCategory R
  have : Quasicategory (underlying (modProj (algebraVertex R)) : SSet.{u + 1}) := h
  have := isSymmetricMonoidal_modProj R
  exact (hasSmallFillers_commutativeAlgebras
    (hasSmallFillers_of_locallySmall hp.2.1)).of_iso (algebraFamilyFibreIso _)

end LanglandsSpectral

end
