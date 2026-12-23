import Canon.Lemmas.DerivedGeometry.DG.ModuleTransports
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleZeroVertex
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.QCohStable
import Canon.Lemmas.InfinityCat.MarkedDescent.VanishingValues
import Canon.Lemmas.InfinityCat.Stable.ConeConverse
import Canon.Lemmas.InfinityCat.StableSections.ZeroDetection
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy
import Canon.Lemmas.LanglandsTheory.Grassmannian.ShiftedPerverse
import Canon.Lemmas.LanglandsStatement.GrassmannianValueFixtures

/-!
# The zero sheaf is perverse on the Grassmannian

The free modules on no generators are zero objects over each algebra and base change keeps them,
so a crystal that is constant for them is a zero object, whether or not the crystals are known to
be stable.  A zero object is its own suspension and lies in the heart of the perverse
t-structure, so the zero sheaf on the local Hecke space is perverse on the Grassmannian.

## Main results

* `LanglandsTheory.Grassmannian.isZeroVertex_of_isConstant_zeroModules`
* `LanglandsTheory.Grassmannian.isPerverse_of_isZeroVertex`
* `LanglandsTheory.Grassmannian.isPerverseOnGrassmannian_zeroModules`,
  `LanglandsTheory.Grassmannian.isShiftedPerverse_zeroModules`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat SSet LanglandsStatement LanglandsStatement.GrassmannianValueFixtures

namespace LanglandsTheory.Grassmannian

/-- A zero object is a suspension of itself. -/
theorem isSuspension_self {C : SSet.{u}} [Quasicategory C] {x : C _⦋0⦌} (hx : IsZeroVertex C x) :
    InfinityCat.IsSuspension C x x := by
  let z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := SSet.const x
  have hz : ∀ v, z.app _ v = x := fun v => SSet.const_app_vertex x v
  have hc : ∀ v, IsHomInitial C (z.app _ v) := fun v => (hz v).symm ▸ hx.1
  have hpo : IsInitialExtension squareSpan.ι z :=
    isInitialExtension_of_isStronglyInitial fun m v _ => isStronglyInitial_of_isHomInitial (hc _)
  have h := isSuspension_of_square z (by rw [hz]; exact hx) (by rw [hz]; exact hx)
    ((isPushoutSquare_iff_isInitialExtension z).2 hpo)
  simpa only [hz] using h

/-- A zero object is its own iterated suspension. -/
theorem isIteratedSuspension_self {C : SSet.{u}} [Quasicategory C] {x : C _⦋0⦌}
    (hx : IsZeroVertex C x) (n : ℕ) : InfinityCat.IsIteratedSuspension C n x x := by
  induction n with
  | zero => exact ⟨Iso.refl _⟩
  | succ n ih => exact ⟨x, isSuspension_self hx, ih⟩

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The free module on no generators, in the modules with one module for each algebra. -/
private def zeroModule :
    DGAlgebra k ⟶ (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
  Subcomplex.lift (zeroModules k).map (range_le_fibre _ _ _ (zeroModules k).toNFin)

private theorem zeroModule_proj : zeroModule k ≫ moduleOneProj k = 𝟙 _ := by
  rw [zeroModule, moduleOneProj, Subcomplex.lift_ι_assoc, (zeroModules k).toAlgebra]

private theorem isCoCartesianEdge_zeroModule (e : (DGAlgebra k) _⦋1⦌) :
    IsCoCartesianEdge (moduleOneProj k) ((zeroModule k).app _ e) :=
  IsCoCartesianEdge.of_isPullback isPullback_moduleOneProj ((zeroModules k).coCartesian e)

/-- The free module on no generators is zero among the modules over its algebra. -/
private theorem isFibreZero_of_val_eq {v : (DGAlgebra k) _⦋0⦌}
    (w : (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1}) _⦋0⦌)
    (hw : w.1.1 = (zeroModules k).map.app _ v) :
    IsZeroVertex (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1}) w := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  let Z : SemifreeModule R.1.obj :=
    SemifreeModule.free R.1.obj (PEmpty.elim : PEmpty.{u + 1} → ℤ)
  have : IsEmpty Z.basis := inferInstanceAs (IsEmpty PEmpty.{u + 1})
  have h : (moduleFibreIso (algebraVertex R)).hom.app _ w = moduleObject R Z :=
    Subtype.ext (Subtype.ext (hw.trans (CoherentNerve.eq_vertexOf_obj
      (C := (moduleTuples k).Obj) _)))
  have h' := congrArg ((moduleFibreIso (algebraVertex R)).inv.app (op ⦋0⦌)) h
  rw [Iso.hom_inv_id_app_apply] at h'
  exact h' ▸ isZeroVertex_app_iso (moduleFibreIso (algebraVertex R)).symm
    (isZeroVertex_moduleObject_of_isEmpty Z)

/-- The section of free modules on no generators has values zero in the fibres. -/
private theorem isFibreZero_zeroModule (v : (DGAlgebra k) _⦋0⦌) :
    IsFibreZero (moduleOneProj k) ((zeroModule k).app _ v) :=
  ⟨v, ⟨_, (vertex_mem_fibre_iff _ _ _).2
    (congrArg (fun φ : DGAlgebra k ⟶ DGAlgebra k => φ.app (op ⦋0⦌) v) zeroModule_proj)⟩,
    isFibreZero_of_val_eq _ rfl, rfl⟩

/-- CoCartesian edges keep the zero modules. -/
private theorem isFibreZero_moduleOneProj_edge
    (e : (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋1⦌)
    (he : IsCoCartesianEdge (moduleOneProj k) e)
    (h₁ : IsFibreZero (moduleOneProj k)
      ((InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}).δ 1 e)) :
    IsFibreZero (moduleOneProj k)
      ((InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}).δ 0 e) := by
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  have := hq.1
  refine isFibreZero_of_isCoCartesianEdge hq (fun {s t} f => ?_) e he h₁
  obtain ⟨F, hF⟩ := hq.exists_isAssociatedFunctor f
  refine ⟨F, hF, fun v hv => ?_⟩
  have : Quasicategory (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) :=
    quasicategory_fibre _ s
  have : Quasicategory (InfinityCat.fibre (moduleOneProj k) t : SSet.{u + 1}) :=
    quasicategory_fibre _ t
  have hw : ∀ r, (moduleOneProj k).app _ ((zeroModule k).app _ r) = r := fun r =>
    congrArg (fun φ : DGAlgebra k ⟶ DGAlgebra k => φ.app (op ⦋0⦌) r) zeroModule_proj
  let w : (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(zeroModule k).app _ s, (vertex_mem_fibre_iff _ _ _).2 (hw s)⟩
  have hwz : IsZeroVertex _ w :=
    (isFibreZero_iff_isZeroVertex w).1 (isFibreZero_zeroModule s)
  have hF₀ : IsZeroVertex _ (F.app _ w) :=
    (hF.isFibreZero_iff hq w (isCoCartesianEdge_zeroModule f.edge)
      (congrArg (fun φ : DGAlgebra k ⟶ DGAlgebra k => φ.app (op ⦋1⦌) f.edge) zeroModule_proj)
      (by rw [← δ_naturality_apply, f.src_eq])).1
        (by rw [← δ_naturality_apply, f.tgt_eq]; exact isFibreZero_zeroModule t)
  exact isZeroVertex_of_iso ((SSet.hoFunctor.map F).toFunctor.mapIso
    ((isZero_hoObj hwz).iso (isZero_hoObj hv))) hF₀

/-- A crystal constant for the free modules on no generators is a zero object. -/
theorem isZeroVertex_of_isConstant_zeroModules {Y : ClassicalPrestack k}
    {G : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} (hG : IsConstant (zeroModules k) G) :
    IsZeroVertex (Prestack.QCoh Y.deRham : SSet.{u + 1}) G := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj (k := k)
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  obtain ⟨Ψ, hΨ⟩ := Prestack.exists_qcohIso hM Y.deRham
  have hΨG : Ψ.hom.app _ (Ψ.inv.app _ G) = G :=
    congrArg (fun φ : (Prestack.QCoh Y.deRham : SSet.{u + 1}) ⟶ _ => φ.app (op ⦋0⦌) G)
      Ψ.inv_hom_id
  refine hΨG ▸ isZeroVertex_app_iso Ψ (isZeroVertex_coCartesianSections_of_values hq
    (fun s => ⟨_, (isFibreZero_iff_isZeroVertex
      (⟨(zeroModule k).app _ s, (vertex_mem_fibre_iff _ _ _).2
        (congrArg (fun φ : DGAlgebra k ⟶ DGAlgebra k => φ.app (op ⦋0⦌) s) zeroModule_proj)⟩ :
          (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) _⦋0⦌)).1
      (isFibreZero_zeroModule s)⟩)
    isFibreZero_moduleOneProj_edge _ rfl fun y => ?_)
  rw [← hΨ y]
  let v := (Prestack.dgPoints.algebra Y.deRham).app _ y
  let u := (Prestack.underlyingEvaluation Y.deRham y).app _ (Ψ.hom.app _ (Ψ.inv.app _ G))
  refine ⟨v, (moduleFibreIso v).inv.app _ u, isFibreZero_of_val_eq _ ?_, rfl⟩
  refine (congrArg (fun z : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌ => z.1.1)
    (Iso.inv_hom_id_app_apply (moduleFibreIso v) (op ⦋0⦌) u)).trans ?_
  refine (congrArg (fun z => ((Prestack.underlyingEvaluation Y.deRham y).app _ z).1.1) hΨG).trans ?_
  exact (Prestack.evaluation_eq_section Y.deRham y G.1).trans
    (congrArg (fun φ : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) ⟶ moduleFamily k =>
      φ.app (op ⦋0⦌) y) hG)

/-- A coconnective zero object of the crystals is perverse. -/
theorem isPerverse_of_isZeroVertex [IsAlgClosed k] {Y : ClassicalPrestack k}
    {G : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
    (hz : IsZeroVertex (Prestack.QCoh Y.deRham : SSet.{u + 1}) G)
    (hQ : G ∈ perverseCoconnective Y) : IsPerverse Y G := by
  have := Prestack.quasicategory_qcoh Y.deRham
  exact ⟨fun y _ y' _ => ⟨(isZero_hoObj hz).eq_of_src⟩, hQ⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [AlgebraicGeometry.IsProper X.hom]

/-- The zero sheaf restricts to the crystal of the free modules on no generators. -/
private theorem isConstant_grassmannianRestriction (n : ℕ) :
    IsConstant (zeroModules k)
      (grassmannianRestriction (n := n) (sectionObject H X (zeroModules k) _) rfl) := by
  refine (Equiv.symm_apply_apply _ _).trans ?_
  change grassmannianParts k H X n ≫ pullback.snd _ _ ≫ pullback.snd _ _ ≫
    (zeroModules k).map = _
  rw [grassmannianParts, pullback.lift_snd_assoc, pullback.lift_snd_assoc]

/-- **The zero sheaf on the local Hecke space is perverse on the Grassmannian**, for every
number of points. -/
theorem isPerverseOnGrassmannian_zeroModules [IsAlgClosed k]
    [AlgebraicGeometry.SmoothOfRelativeDimension 1 X.hom] (n : ℕ) : IsPerverseOnGrassmannian
      (grassmannianRestriction (n := n) (sectionObject H X (zeroModules k) _) rfl) :=
  have h := isConstant_grassmannianRestriction (H := H) (X := X) n
  isPerverse_of_isZeroVertex (isZeroVertex_of_isConstant_zeroModules h)
    fun _ y _ m _ => h.valueVanishes y m

/-- It is also perverse after the shift. -/
theorem isShiftedPerverse_zeroModules [IsAlgClosed k]
    [AlgebraicGeometry.SmoothOfRelativeDimension 1 X.hom] (n : ℕ) :
    IsShiftedPerverse (n := n) (sectionObject H X (zeroModules k) _) rfl :=
  have := Prestack.quasicategory_qcoh (grassmannianGerbe k H X n).deRham
  ⟨_, isIteratedSuspension_self (isZeroVertex_of_isConstant_zeroModules
    (isConstant_grassmannianRestriction n)) (n + 1), isPerverseOnGrassmannian_zeroModules n⟩

end LanglandsTheory.Grassmannian

end
