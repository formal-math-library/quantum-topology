import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductFlat
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.LanglandsSpectral.SL.AlgebraCartesianCriterion
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.UnderlyingPushforward

/-!
# Algebras over themselves detect equivalences

The underlying module of an algebra over itself is the algebra.  So a map of semifree algebras
is bijective on homology, hence an equivalence, as soon as its edge of algebras over themselves is
Cartesian.

## Main results

* `LanglandsSpectral.isInvertibleEdge_of_isCartesianEdge_unitAlgebras`.
-/

universe u

open CategoryTheory Opposite Simplicial DirectSum SSet MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry InfinityCat CommDGAlgCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- Bijectivity on homology is seen on homogeneous cycles. -/
theorem isHomologyBijective_of_deg {A B : CommDGAlgCat.{u} k} (f : A ⟶ B)
    (h₁ : ∀ n, ∀ y ∈ B.obj.deg n, B.obj.d y = 0 →
      ∃ a b, A.obj.d a = 0 ∧ f.hom.toAlgHom a + B.obj.d b = y)
    (h₂ : ∀ n, ∀ a ∈ A.obj.deg n, A.obj.d a = 0 → ∀ b ∈ B.obj.deg (n + 1),
      B.obj.d b = f.hom.toAlgHom a → ∃ c, A.obj.d c = a) : IsHomologyBijective f := by
  classical
  refine ⟨fun y hy => ?_, fun a ha hb => ?_⟩
  · refine (sum_support_decompose B.obj.deg y) ▸ Finset.sum_induction _
      (fun z => ∃ a b, A.obj.d a = 0 ∧ f.hom.toAlgHom a + B.obj.d b = z) ?_
      ⟨0, 0, map_zero _, by simp⟩ fun n _ => h₁ n _ (decompose B.obj.deg y n).2 ?_
    · rintro _ _ ⟨a, b, ha, rfl⟩ ⟨a', b', ha', rfl⟩
      exact ⟨a + a', b + b', by rw [map_add, ha, ha', add_zero], by rw [map_add, map_add]; abel⟩
    · rw [d_decompose, hy, decompose_zero]
      rfl
  · obtain ⟨b, hb⟩ := hb
    refine (sum_support_decompose A.obj.deg a) ▸ Finset.sum_induction _
      (fun z => ∃ c, A.obj.d c = z) ?_ ⟨0, map_zero _⟩ fun n _ => ?_
    · rintro _ _ ⟨c, rfl⟩ ⟨c', rfl⟩
      exact ⟨c + c', map_add _ _ _⟩
    · refine h₂ n _ (decompose A.obj.deg a n).2 (by rw [d_decompose, ha, decompose_zero]; rfl) _
        (decompose B.obj.deg b (n + 1)).2 ?_
      rw [d_decompose, hb, add_sub_cancel_right, map_decompose]

variable [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- A map of semifree algebras whose edge of units is a quasi-isomorphism is bijective on
homology. -/
theorem isHomologyBijective_of_isQuasiIsoEdge_section
    {R S : {A : CommDGAlgCat.{u} k // IsSemifree A}} (φ : R.1 ⟶ S.1)
    (h : IsQuasiIsoEdge ((UnitPower.section_ k).app (op ⦋1⦌)
      ((algebraEdge φ).edge, NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1)))) :
    IsHomologyBijective φ := by
  let iR : R.1.obj ⟶ ((tensorForms R.1).obj (op ⦋0⦌)).obj := ((constIncl R.1).app (op ⦋0⦌)).hom
  let iS : S.1.obj ⟶ ((tensorForms S.1).obj (op ⦋0⦌)).obj := ((constIncl S.1).app (op ⦋0⦌)).hom
  have hiR : Function.Bijective iR.toAlgHom := DGModule.constIncl_zero_bijective (R := R.1)
  have hiS : Function.Bijective iS.toAlgHom := DGModule.constIncl_zero_bijective (R := S.1)
  let σ := formsMap φ (op ⦋0⦌)
  have hσ : ∀ x, σ.hom.toAlgHom (iR.toAlgHom x) = iS.toAlgHom (φ.hom.toAlgHom x) := fun x =>
    congrArg (fun g : R.1 ⟶ (tensorForms S.1).obj (op ⦋0⦌) => g.hom.toAlgHom x)
      (constIncl_formsMap φ (op ⦋0⦌))
  have hq : ModuleTuple.IsQuasiIso (UnitPower.levelHom (R := R) (S := S) (p := 1) (q := 1) σ
      (𝟙 (FinPtd.of.{u} 1))) := by
    refine cast (congrArg ModuleTuple.IsQuasiIso ?_) h
    rw [CoherentNerve.underlying_map]
    have hT : ((CoherentNerve.underlying (show EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin 2))) (semifreeAlgebras k).Obj from
          (algebraEdge φ).edge)).map
        (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))) =
        algebraMapHom φ := CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _
    rw [CoherentNerve.underlying_map] at hT
    exact congrArg (fun g : @Quiver.Hom (semifreeAlgebras k).Obj _ R S =>
      UnitPower.levelHom (R := R) (S := S) (p := 1) (q := 1) (g.1.app (op ⦋0⦌))
        (𝟙 (FinPtd.of.{u} 1))) hT
  rw [show UnitPower.levelHom (R := R) (S := S) (p := 1) (q := 1) σ (𝟙 (FinPtd.of.{u} 1)) =
      unitLevelHom σ from (UnitPower.eq_levelHom _ _ rfl rfl fun j i => by
        refine (unitLevelHom_toFun σ j _).trans ?_
        erw [genTuple_of_mem i (Koszul.mem_fibre.2 (rfl : (unitLevelHom σ).indexHom j = some j))]
        exact unitMap_gen _ _ _ _).symm] at hq
  have hqa := hq.2 (0 : Fin 1) (0 : Fin 1) rfl
  let M := ((SemifreeModule.unit R.1.obj).baseChange iR).toDGModule
  have hone : ∀ (n : ℤ) (x : ((tensorForms R.1).obj (op ⦋0⦌)).obj.carrier)
      (hx : (Finsupp.single PUnit.unit x : PUnit.{u + 1} →₀ _) ∈ M.deg n),
      ((unitLevelHom σ).maps (0 : Fin 1)).single (0 : Fin 1) n
        (Finsupp.single PUnit.unit x : PUnit.{u + 1} →₀ _) hx =
      (Finsupp.single PUnit.unit (σ.hom.toAlgHom x) : PUnit.{u + 1} →₀ _) := by
    intro n x hx
    refine (unitLevelHom_toFun σ (0 : Fin 1) _).trans ?_
    refine (congrArg (fun z : (((unitTuple R).level (op ⦋0⦌)).obj (0 : Fin 1)).Homog =>
      sectionUnitMap iR iS σ.hom z.val) (Function.update_self (0 : Fin 1) _ _)).trans ?_
    exact Finsupp.mapRange_single (hf := map_zero σ.hom.toAlgHom)
  have hmem : ∀ {A B : DGAlgCat.{u} k} (i : A ⟶ B) {n : ℤ} (x : B.carrier),
      (Finsupp.single PUnit.unit x : PUnit.{u + 1} →₀ B.carrier) ∈
        ((SemifreeModule.unit A).baseChange i).toDGModule.deg n ↔ x ∈ B.deg n := fun i n x =>
    ⟨fun h => by
      have := h PUnit.unit
      exact sub_zero n ▸ Finsupp.single_eq_same (a := PUnit.unit) (b := x) ▸ this,
    fun h _ => (sub_zero n).symm ▸ ((Finsupp.single_eq_same (a := PUnit.unit) (b := x)).symm ▸ h)⟩
  have hd : ∀ {A B : DGAlgCat.{u} k} (i : A ⟶ B) (x : B.carrier),
      ((SemifreeModule.unit A).baseChange i).toDGModule.d
        (Finsupp.single PUnit.unit x : PUnit.{u + 1} →₀ B.carrier) =
      (Finsupp.single PUnit.unit (B.d x) : PUnit.{u + 1} →₀ B.carrier) := fun i x => by
    refine (SemifreeModule.extendD_single _ PUnit.unit x).trans ?_
    refine (congrArg (Finsupp.single PUnit.unit _ + ·) ?_).trans (add_zero _)
    refine (congrArg (_ • ·) (Finsupp.ext fun _ => ?_)).trans (smul_zero _)
    exact map_zero i.toAlgHom
  -- the quasi-isomorphism, read on the algebras at level zero
  have hsur : ∀ n, ∀ y ∈ ((tensorForms S.1).obj (op ⦋0⦌)).obj.deg n,
      ((tensorForms S.1).obj (op ⦋0⦌)).obj.d y = 0 →
      ∃ x w, ((tensorForms R.1).obj (op ⦋0⦌)).obj.d x = 0 ∧
        ((tensorForms S.1).obj (op ⦋0⦌)).obj.d w = σ.hom.toAlgHom x - y := by
    intro n y hy hdy
    obtain ⟨z, hz, w, -, hwd⟩ := (hqa n).1 (Finsupp.single PUnit.unit y : PUnit.{u + 1} →₀ _)
      ⟨(hmem iS y).2 hy, AddMonoidHom.mem_ker.2 ((hd iS y).trans
        ((congrArg _ hdy).trans (Finsupp.single_zero _)))⟩
    change PUnit.{u + 1} →₀ ((tensorForms R.1).obj (op ⦋0⦌)).obj.carrier at z
    change PUnit.{u + 1} →₀ ((tensorForms S.1).obj (op ⦋0⦌)).obj.carrier at w
    obtain ⟨x, rfl⟩ : ∃ x, z = Finsupp.single PUnit.unit x := ⟨_, Finsupp.unique_single z⟩
    obtain ⟨v, rfl⟩ : ∃ v, w = Finsupp.single PUnit.unit v := ⟨_, Finsupp.unique_single w⟩
    refine ⟨x, v, Finsupp.single_injective _ (((hd iR x).symm.trans
      (AddMonoidHom.mem_ker.1 hz.2)).trans (Finsupp.single_zero _).symm), ?_⟩
    exact Finsupp.single_injective _ (((hd iS v).symm.trans hwd).trans
      ((congrArg (fun t : PUnit.{u + 1} →₀ ((tensorForms S.1).obj (op ⦋0⦌)).obj.carrier =>
        t - Finsupp.single PUnit.unit y) (hone n x hz.1)).trans (Finsupp.single_sub _ _ _).symm))
  have hinj : ∀ n, ∀ x ∈ ((tensorForms R.1).obj (op ⦋0⦌)).obj.deg n,
      ((tensorForms R.1).obj (op ⦋0⦌)).obj.d x = 0 →
      ∀ w ∈ ((tensorForms S.1).obj (op ⦋0⦌)).obj.deg (n + 1),
        ((tensorForms S.1).obj (op ⦋0⦌)).obj.d w = σ.hom.toAlgHom x →
          ∃ c, ((tensorForms R.1).obj (op ⦋0⦌)).obj.d c = x := by
    intro n x hx hdx w hw hdw
    obtain ⟨z, -, hzd⟩ := (hqa n).2 (Finsupp.single PUnit.unit x : PUnit.{u + 1} →₀ _)
      ⟨(hmem iR x).2 hx, AddMonoidHom.mem_ker.2 ((hd iR x).trans
        ((congrArg _ hdx).trans (Finsupp.single_zero _)))⟩
      ⟨(Finsupp.single PUnit.unit w : PUnit.{u + 1} →₀ _), (hmem iS w).2 hw,
        (hd iS w).trans ((congrArg _ hdw).trans (hone n x ((hmem iR x).2 hx)).symm)⟩
    change PUnit.{u + 1} →₀ ((tensorForms R.1).obj (op ⦋0⦌)).obj.carrier at z
    obtain ⟨c, rfl⟩ : ∃ c, z = Finsupp.single PUnit.unit c := ⟨_, Finsupp.unique_single z⟩
    exact ⟨c, Finsupp.single_injective _ ((hd iR c).symm.trans hzd)⟩
  refine isHomologyBijective_of_deg φ (fun n y hy hdy => ?_) fun n a ha hda b hb hdb => ?_
  · obtain ⟨x', w', hx', hw⟩ := hsur n _ (iS.map_mem hy)
      ((iS.map_d y).symm.trans ((congrArg _ hdy).trans (map_zero _)))
    obtain ⟨x, rfl⟩ := hiR.2 x'
    obtain ⟨c, rfl⟩ := hiS.2 w'
    refine ⟨x, -c, hiR.1 ((iR.map_d x).trans (hx'.trans (map_zero _).symm)), hiS.1 ?_⟩
    have h : iS.toAlgHom (S.1.obj.d c) =
        iS.toAlgHom (φ.hom.toAlgHom x) - iS.toAlgHom y :=
      (iS.map_d c).trans (hw.trans (congrArg (· - _) (hσ x)))
    rw [map_neg, map_add, map_neg, h]
    abel
  · obtain ⟨c', hc⟩ := hinj n _ (iR.map_mem ha)
      ((iR.map_d a).symm.trans ((congrArg _ hda).trans (map_zero _))) _ (iS.map_mem hb)
      ((iS.map_d b).symm.trans ((congrArg _ hdb).trans (hσ a).symm))
    obtain ⟨c, rfl⟩ := hiR.2 c'
    exact ⟨c, hiR.1 ((iR.map_d c).trans hc)⟩

/-- **Algebras over themselves detect equivalences.** -/
theorem isInvertibleEdge_of_isCartesianEdge_unitAlgebras {A A' : (DGAlgebra k) _⦋0⦌}
    (g : Edge A A')
    (hg : SSet.IsCartesianEdge (algebraFamilyProj k) ((unitAlgebras k).app _ g.edge)) :
    IsInvertibleEdge g := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq A
  obtain ⟨S, rfl⟩ := exists_algebraVertex_eq A'
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq g
  obtain rfl : algebraEdge φ = g := Edge.ext hφ
  refine (isHomologyBijective_of_isQuasiIsoEdge_section φ ?_).isInvertibleEdge_algebraEdge
  have h := (isCartesianEdge_algebraFamilyProj_iff k _).1 hg
  rw [← NatTrans.comp_app_apply, unitAlgebras_comp_forget, NatTrans.comp_app_apply] at h
  exact (congrArg (fun w : NFin.{u + 1} _⦋1⦌ => IsQuasiIsoEdge
    ((UnitPower.section_ k).app (op ⦋1⦌) ((algebraEdge φ).edge, w)))
      (InfinityCat.const_app_one (NFin.pt.{u + 1} 1) (algebraEdge φ).edge)).mp h

end LanglandsSpectral

end
