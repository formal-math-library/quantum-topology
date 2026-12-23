import Canon.Lemmas.DerivedGeometry.Cells.Tower
import Canon.Lemmas.DerivedGeometry.Laft.StageForms
import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.TensorResolutionMaps
import Canon.Lemmas.DerivedGeometry.ReducedPoints.TowerMappingSpace
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Maps from a tower of cell extensions to truncated algebras

Cells of degree greater than `n + 1` do not matter for the maps to an algebra that vanishes above
degree `n`.  So the space of maps from the extension assembled from a tower of cells to an algebra
with no homology above degree `n` is that of the maps from a late stage.

* `FurtherNotions.LocallyFiniteType.bijective_embHom_comp`: algebras that vanish above a degree.
* `FurtherNotions.LocallyFiniteType.isHomotopyEquivalence_mapsPrecomp_embHom`: truncated algebras.
-/

universe v u

open CategoryTheory Opposite Simplicial DerivedGeometry

noncomputable section

namespace FurtherNotions.LocallyFiniteType

section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{u} k} (T : CellTower.{v} B)
  {U : CommDGAlgCat.{u} k} {n N : ℕ}

/-- The map from the base to the extension goes through the stages. -/
theorem emb_stageIncl (m : ℕ) (a : B.obj.carrier) :
    T.emb m ((T.stageIncl m).hom.toAlgHom a) = T.extension.incl.hom.toAlgHom a := by
  induction m with
  | zero => exact T.emb_zero a
  | succ m ih => exact (T.emb_succ_incl m _).trans ih

/-- Maps from the extension to an algebra that vanishes above a degree are known on a late stage,
and are given there by any map. -/
theorem bijective_embHom_comp (hN : n + 2 ≤ N)
    (hU : ∀ i, (n : ℤ) < i → ∀ z ∈ U.obj.deg i, z = 0) :
    Function.Bijective fun F : T.extension.total ⟶ U => T.embHom N ≫ F := by
  -- early generators come from the stage
  have hgen : ∀ p : T.Index, p.1 < N → ∃ g, T.emb N g = T.extension.gen p := fun p hp =>
    T.range_emb_mono (Nat.succ_le_of_lt hp) ⟨_, T.emb_succ_gen p.1 p.2⟩
  refine ⟨fun F F' h => ?_, fun φ => ?_⟩
  · have h' : ∀ x, F.hom.toAlgHom (T.emb N x) = F'.hom.toAlgHom (T.emb N x) := fun x =>
      congrArg (fun G : (T.stage N).R ⟶ U => G.hom.toAlgHom x) h
    refine CellExtension.hom_ext ?_ fun p => ?_
    · refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a => ?_))
      have := h' ((T.stageIncl N).hom.toAlgHom a)
      rwa [emb_stageIncl] at this
    · rcases lt_or_ge p.1 N with hp | hp
      · obtain ⟨g, hg⟩ := hgen p hp
        rw [← hg, h']
      · have hz : ∀ G : T.extension.total ⟶ U, G.hom.toAlgHom (T.extension.gen p) = 0 := fun G =>
          hU p.1 (by omega) _ (G.hom.map_mem (T.extension.gen_mem p))
        rw [hz, hz]
  · have hmem : ∀ {M : ℤ} {x : T.extension.total.obj.carrier}, x ∈ T.extension.total.obj.deg M →
        φ.hom.toAlgHom (T.retract N x) ∈ U.obj.deg M := fun hx => φ.hom.map_mem
      (CellExtension.algLift_mem (E := T.extension) _ (T.stageIncl N).hom.map_mem
        (T.retractValue_mem N) hx)
    have hemb : ∀ x, φ.hom.toAlgHom (T.retract N (T.extension.total.obj.d (T.emb N x))) =
        U.obj.d (φ.hom.toAlgHom (T.retract N (T.emb N x))) := fun x => by
      rw [T.d_emb, T.retract_emb, T.retract_emb, φ.hom.map_d]
    refine ⟨ObjectProperty.homMk
      { toAlgHom := φ.hom.toAlgHom.comp (T.retract N)
        map_mem := hmem
        map_d := CellExtension.map_d (E := T.extension) (φ.hom.toAlgHom.comp (T.retract N)) hmem
          U.obj.d U.obj.d_mul (fun a => ?_) fun p => ?_ }, ?_⟩
    · rw [T.extension.incl.hom.map_d, ← emb_stageIncl T N]
      exact hemb _
    · rcases lt_or_ge p.1 N with hp | hp
      · obtain ⟨g, hg⟩ := hgen p hp
        rw [← hg]
        exact hemb g
      · refine (hU ((p.1 : ℤ) - 1) (by omega) _
          (hmem (T.extension.total.obj.d_mem (T.extension.gen_mem p)))).trans ?_
        refine ((congrArg U.obj.d (hU p.1 (by omega) _ (hmem (T.extension.gen_mem p)))).trans
          (map_zero _)).symm
    · exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x =>
        congrArg φ.hom.toAlgHom (T.retract_emb N x)))

end

variable {k : Type u} [CommRing k]

/-- Composition on the two sides commutes. -/
theorem mapsPrecomp_mapsPostcomp {X Y S P : CommDGAlgCat.{u} k} (e : X ⟶ Y) (f : S ⟶ P) :
    mapsPrecomp S e ≫ mapsPostcomp X f = mapsPostcomp Y f ≫ mapsPrecomp P e := by
  ext d φ
  apply (mapsUnderFormsEquiv X P d).injective
  refine (mapsUnderFormsEquiv_postcomp f d _).trans (Eq.trans ?_
    (mapsUnderFormsEquiv_mapsPrecomp P e d _).symm)
  exact (congrArg (· ≫ _) (mapsUnderFormsEquiv_mapsPrecomp S e d φ)).trans
    ((Category.assoc _ _ _).trans (congrArg (e ≫ ·) (mapsUnderFormsEquiv_postcomp f d φ).symm))

variable [Algebra ℚ k]

/-- A surjection that is bijective on homology is a weak equivalence on the maps out of a semifree
algebra. -/
theorem isWeakEquivalence_mapsPostcomp {R S P : CommDGAlgCat.{u} k} (hR : IsSemifree R) {f : S ⟶ P}
    (hf : Function.Surjective f.hom.toAlgHom) (h : IsHomologyBijective f) :
    HigherCat.IsWeakEquivalence (mapsPostcomp R f) := by
  obtain ⟨σ, hσ, ⟨H⟩⟩ := InfinityCat.exists_section_of_hasLiftingProperty_boundary
    (mapsPostcomp R f) fun m => hasLiftingProperty_mapsPostcomp _ hf
      (h.exists_kernel_primitive hf) hR m
  exact HigherCat.isWeakEquivalence_of_homotopyInverse _ σ
    (HigherCat.HomotopyClass.mk_eq_of_homotopy H) (congrArg HigherCat.HomotopyClass.mk hσ)

variable {B : CommDGAlgCat.{u} k} (T : CellTower.{v} B) (hB : IsSemifree B)

include hB in
/-- The stages over a semifree base are semifree. -/
theorem isSemifree_stage (m : ℕ) : IsSemifree (T.stage m).R := by
  induction m with
  | zero => exact hB
  | succ m ih => exact (T.cells m).isSemifree_total ih

include hB in
/-- **Maps to truncated algebras depend on a late stage.** -/
theorem isHomotopyEquivalence_mapsPrecomp_embHom {n N : ℕ} (hN : n + 2 ≤ N)
    {S : CommDGAlgCat.{u} k} (hS : ∀ i < 0, S.obj.deg i = ⊥)
    (h : IsHomologyBijective (postnikovMap hS n)) :
    InfinityCat.IsHomotopyEquivalence (mapsPrecomp S (T.embHom N)) := by
  have hT := T.extension.isSemifree_total hB
  have hN' := isSemifree_stage T hB N
  have hsurj : Function.Surjective (postnikovMap hS n).hom.toAlgHom :=
    DGQuotient.commQuotientMap_surjective
  have : IsIso (mapsPrecomp (postnikov hS n) (T.embHom N)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact (mapsUnderFormsEquiv _ _ d).symm.bijective.comp ((bijective_embHom_comp T hN fun i hi _ =>
      eq_zero_of_mem_tensorForms_deg (fun _ hj _ => eq_zero_of_lt_deg hS hj) hi).comp
        (mapsUnderFormsEquiv _ _ d).bijective)
  have : SSet.KanComplex (mapsUnderForms T.extension.total S : SSet.{u}) :=
    kanComplex_mapsUnderForms S hT
  have : SSet.KanComplex (mapsUnderForms (T.stage N).R S : SSet.{u}) :=
    kanComplex_mapsUnderForms S hN'
  refine InfinityCat.isHomotopyEquivalence_of_isWeakEquivalence ?_
  refine HigherCat.IsWeakEquivalence.of_comp_right (isWeakEquivalence_mapsPostcomp hN' hsurj h) ?_
  rw [mapsPrecomp_mapsPostcomp]
  exact (isWeakEquivalence_mapsPostcomp hT hsurj h).comp (HigherCat.isWeakEquivalence_of_isIso _)

end FurtherNotions.LocallyFiniteType
