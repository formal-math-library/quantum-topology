import Canon.ClassicalLanglands.IndScheme
import Canon.Lemmas.AlgebraicGeometry.PairAlgebra
import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.Detection

/-!
# Pairs of points of an ind-scheme

Let an ind-scheme be the filtered union of schemes locally of finite type over a field.  Its points
come from points over algebras of finite type.  The pairs of points of an algebra of finite type
with the same image in the ind-scheme are those of an algebra of finite type, so the pullbacks to
smooth charts detect crystals on it.

## Main results

* `LanglandsStatement.exists_hom_ofFunctor`
* `LanglandsStatement.hasIsomorphismAlgebras_ofFunctor`
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] {F : CommAlgCat.{u} k ⥤ Type u} {J : Type u} [SmallCategory J]
  [IsFiltered J] {Z : J ⥤ Over (Spec (CommRingCat.of k))}
  {ι : ∀ j, (Scheme.schemePoints (CommRingCat.of k)).obj (Z.obj j) ⋙ uliftFunctor.{u} ⟶ F}
  (hZ : IsIndPresentation.{u, u} (k := CommRingCat.of k) (F := F) Z ι)
  (hft : ∀ j, LocallyOfFiniteType (Z.obj j).hom)

include hZ hft

/-- **Points of an ind-scheme of ind-finite type** come from points over algebras of finite
type. -/
theorem exists_hom_ofFunctor (b : (ClassicalPrestack.ofFunctor F).obj) :
    ∃ a : (ClassicalPrestack.ofFunctor F).obj, Nonempty (a ⟶ b) ∧
      Algebra.FiniteType k ((ClassicalPrestack.ofFunctor F).p.obj a) := by
  obtain ⟨A, x⟩ := b
  obtain ⟨j, ⟨z⟩, rfl⟩ := hZ.exists_preimage A x
  have := hft j
  obtain ⟨S, a, rfl⟩ := Scheme.exists_subalgebra_point (X := Z.obj j) z
  let f : CommAlgCat.of k S.1 ⟶ A := CommAlgCat.ofHom S.1.val
  exact ⟨⟨CommAlgCat.of k S.1, (ι j).app _ ⟨a⟩⟩,
    ⟨CategoryOfElements.homMk _ _ f (NatTrans.naturality_apply (ι j) f ⟨a⟩).symm⟩,
    S.1.fg_iff_finiteType.1 S.2⟩

/-- **Pairs of points with the same image** in an ind-scheme of ind-finite type are those of an
algebra of finite type. -/
theorem hasIsomorphismAlgebras_ofFunctor :
    LanglandsTheory.HasIsomorphismAlgebras (ClassicalPrestack.ofFunctor F) := by
  rintro ⟨A, x⟩ hA hA'
  obtain ⟨j, ⟨z⟩, hz⟩ := hZ.exists_preimage A x
  have := hft j
  have hA'' : Algebra.FiniteType k A := hA'
  have hmap {C : CommAlgCat.{u} k} (φ : A ⟶ C) : F.map φ x =
      (ι j).app C ⟨((Scheme.schemePoints (CommRingCat.of k)).obj (Z.obj j)).map φ z⟩ := by
    rw [← hz]
    exact (NatTrans.naturality_apply (ι j) φ ⟨z⟩).symm
  obtain ⟨B, q₁, q₂, hB, hq, h⟩ := Scheme.exists_pairAlgebra z
  refine ⟨⟨A, x⟩, 𝟙 _, hA, hA', Function.injective_id, fun x hx => ⟨x, hx, dvd_rfl⟩, B,
    inferInstance, inferInstance, q₁.hom, q₂.hom, hB, fun b φ ψ e => ?_, fun L _ _ r => ?_⟩
  · have hφ : F.map (φ.1 ≫ e.hom) x = F.map (ψ.1 ≫ e.hom) x :=
      (F.map_comp_apply φ.1 e.hom x).trans
        ((congrArg (F.map e.hom) (φ.2.trans ψ.2.symm)).trans (F.map_comp_apply ψ.1 e.hom x).symm)
    obtain ⟨L, _, _, g, r, h₁, h₂⟩ := h k (φ.1 ≫ e.hom) (ψ.1 ≫ e.hom) (congrArg ULift.down
      (hZ.injective j _ ((hmap (φ.1 ≫ e.hom)).symm.trans (hφ.trans (hmap (ψ.1 ≫ e.hom))))))
    have hg : g.hom = Algebra.ofId k L := Subsingleton.elim _ _
    exact ⟨L, inferInstance, inferInstance, r.hom,
      congr(($h₁).hom).trans congr(($hg).comp (φ.1 ≫ e.hom).hom),
      congr(($h₂).hom).trans congr(($hg).comp (ψ.1 ≫ e.hom).hom)⟩
  · have hr : F.map (q₁ ≫ CommAlgCat.ofHom r) x = F.map (q₂ ≫ CommAlgCat.ofHom r) x := by
      rw [F.map_comp_apply, F.map_comp_apply, hmap, hmap, hq]
    exact ⟨L, inferInstance, inferInstance, AlgHom.id k L,
      ⟨CommAlgCat.of k L, F.map (q₁ ≫ CommAlgCat.ofHom r) x⟩,
      CategoryOfElements.homMk _ _ (q₁ ≫ CommAlgCat.ofHom r) rfl,
      CategoryOfElements.homMk _ _ (q₂ ≫ CommAlgCat.ofHom r) hr.symm, rfl, rfl, rfl⟩

end LanglandsStatement

end
