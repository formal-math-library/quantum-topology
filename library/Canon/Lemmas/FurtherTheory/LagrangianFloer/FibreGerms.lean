/-
Germs of singular cohomology classes of the fibres of a map.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ConstantCycles

/-!
# Germs of classes of fibres

Let `g : Y → X` be continuous.  The cohomology of the germs at `x` of the direct image of the
singular cochains of `Y` consists of the germs of the cohomology classes of `g⁻¹(V)`, where `V` runs
through the neighbourhoods of `x`.

## Main definitions

* `FurtherTheory.LagrangianFloer.classGerm`: the germ of a class.

## Main results

* `FurtherTheory.LagrangianFloer.exists_classGerm_eq`, `classGerm_eq_zero_iff`.
-/

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology TopCat.Sheaf.Microlocal
  FarTopology.CochainSheaf

noncomputable section

namespace FurtherTheory.LagrangianFloer

section Modules

variable {k : Type} [Ring k] {C : CochainComplex (ModuleCat.{0} k) ℤ}

theorem iCycles_injective {i : ℤ} : Function.Injective (C.iCycles i) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

theorem homologyπ_surjective {i : ℤ} : Function.Surjective (C.homologyπ i) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem homologyπ_eq_zero_iff {i j : ℤ} (h : j - 1 = i) (c : C.cycles j) :
    C.homologyπ j c = 0 ↔ ∃ y, C.d i j y = C.iCycles j c := by
  obtain rfl : (ComplexShape.up ℤ).prev j = i := (CochainComplex.prev ℤ j).trans h
  exact (C.sc j).homologyπ_apply_eq_zero_iff c

end Modules

variable (k : Type) [CommRing k] {X Y : TopCat.{0}} (g : Y ⟶ X)

/-- The germs of the direct image of the singular cochains. -/
abbrev fibreGerms (x : X) : CochainComplex (ModuleCat.{0} k) ℤ :=
  ((moduleStalk k x).mapHomologicalComplex (.up ℤ)).obj
    ((directImageFunctor k g).obj (cochainComplex k Y))

variable {x : X} (n : ℕ) {V : Opens X} (hV : x ∈ V)

/-- The germ of a cocycle over an open set. -/
def cocycleGerm : ModuleCat.of k (singularCocyclesB k ((Opens.map g).obj V) k n) ⟶
    (fibreGerms k g x).X n :=
  ModuleCat.ofHom ((toSection k ((Opens.map g).obj V)).comp (Submodule.subtype _)) ≫
    (((directImageFunctor k g).obj (cochainComplex k Y)).X n).presheaf.germ V x hV

theorem cocycleGerm_comp_d :
    cocycleGerm k g n hV ≫ (fibreGerms k g x).d n ((n + 1 : ℕ) : ℤ) = 0 := by
  ext φ
  refine (stalk_d_germ (C := (directImageFunctor k g).obj (cochainComplex k Y)) hV _).trans ?_
  refine (congrArg _ ((diff_toSection k Y φ.1).trans ((congrArg (toSection k _)
    (mem_singularCocycles_iff.1 φ.2)).trans (map_zero _)))).trans ?_
  exact map_zero ((((directImageFunctor k g).obj (cochainComplex k Y)).X
    ((n + 1 : ℕ) : ℤ)).presheaf.germ V x hV).hom

/-- The germ of a cocycle, as a cocycle. -/
def cycleGerm : ModuleCat.of k (singularCocyclesB k ((Opens.map g).obj V) k n) ⟶
    (fibreGerms k g x).cycles n :=
  (fibreGerms k g x).liftCycles (cocycleGerm k g n hV) _ (CochainComplex.next _ _)
    (cocycleGerm_comp_d k g n hV)

variable {k g n}

theorem iCycles_cycleGerm (φ : singularCocyclesB k ((Opens.map g).obj V) k n) :
    (fibreGerms k g x).iCycles n (cycleGerm k g n hV φ) = cocycleGerm k g n hV φ :=
  ConcreteCategory.congr_hom ((fibreGerms k g x).liftCycles_i (cocycleGerm k g n hV) _
    (CochainComplex.next _ _) (cocycleGerm_comp_d k g n hV)) φ

/-- The germ of a coboundary is a coboundary. -/
theorem homologyπ_cycleGerm_eq_zero {φ : singularCocyclesB k ((Opens.map g).obj V) k n}
    (h : φ.1 ∈ singularCoboundariesB k ((Opens.map g).obj V) k n) :
    (fibreGerms k g x).homologyπ n (cycleGerm k g n hV φ) = 0 := by
  refine (homologyπ_eq_zero_iff rfl _).2 ?_
  rw [iCycles_cycleGerm]
  cases n with
  | zero =>
    obtain rfl : φ = 0 := Subtype.ext (mem_singularCoboundaries_zero_iff.1 h)
    exact ⟨0, (map_zero _).trans (map_zero _).symm⟩
  | succ m =>
    obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ_iff.1 h
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring]
    refine ⟨(((directImageFunctor k g).obj (cochainComplex k Y)).X m).presheaf.germ V x hV
      (toSection k _ ψ), (stalk_d_germ (C := (directImageFunctor k g).obj
        (cochainComplex k Y)) hV _).trans (congrArg _ ?_)⟩
    exact (diff_toSection k Y ψ).trans (congrArg (toSection k _) hψ)

variable (k g n) in
/-- The germ of the cohomology class of the part over an open set. -/
def classGerm :
    singularCohomologyB k ((Opens.map g).obj V) k n →ₗ[k] (fibreGerms k g x).homology n :=
  Submodule.liftQ _ (cycleGerm k g n hV ≫ (fibreGerms k g x).homologyπ n).hom
    fun _ h => homologyπ_cycleGerm_eq_zero hV h

/-- Restriction of classes. -/
abbrev classRes {W : Opens X} (h : W ≤ V) :
    singularCohomologyB k ((Opens.map g).obj V) k n →ₗ[k]
      singularCohomologyB k ((Opens.map g).obj W) k n :=
  singularCohomologyB.map k k n (incl ((Opens.map g).map (homOfLE h)).le)

/-- A restricted cocycle has the same germ. -/
theorem cocycleGerm_res {W : Opens X} (h : W ≤ V) (hW : x ∈ W)
    (φ : singularCocyclesB k ((Opens.map g).obj V) k n) :
    cocycleGerm k g n hW (singularCocycleMap k k n (incl ((Opens.map g).map (homOfLE h)).le) φ) =
      cocycleGerm k g n hV φ := by
  refine Eq.trans ?_ (germ_res_sec (C := (directImageFunctor k g).obj (cochainComplex k Y)) h hW _)
  exact congrArg _ (toSection_cochainRes ((Opens.map g).map (homOfLE h)).le φ.1)

/-- A restricted class has the same germ. -/
theorem classGerm_res {W : Opens X} (h : W ≤ V) (hW : x ∈ W)
    (c : singularCohomologyB k ((Opens.map g).obj V) k n) :
    classGerm k g n hW (classRes h c) = classGerm k g n hV c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact congrArg ((fibreGerms k g x).homologyπ n) (iCycles_injective ((iCycles_cycleGerm hW _).trans
    ((cocycleGerm_res hV h hW φ).trans (iCycles_cycleGerm hV φ).symm)))

variable [T2Space Y] (hY : ∀ V : Opens Y, ParacompactSpace V)
include hY

/-- **Every class of germs is the germ of a class.** -/
theorem exists_classGerm_eq (a : (fibreGerms k g x).homology n) :
    ∃ (V : Opens X) (hV : x ∈ V) (c : singularCohomologyB k ((Opens.map g).obj V) k n),
      classGerm k g n hV c = a := by
  let C := (directImageFunctor k g).obj (cochainComplex k Y)
  obtain ⟨z, rfl⟩ := homologyπ_surjective a
  obtain ⟨V, hV, s, hs⟩ := exists_sec_germ_eq (C := C) ((fibreGerms k g x).iCycles n z)
  have hz : (fibreGerms k g x).d n ((n + 1 : ℕ) : ℤ) ((fibreGerms k g x).iCycles n z) = 0 :=
    ConcreteCategory.congr_hom ((fibreGerms k g x).iCycles_d n ((n + 1 : ℕ) : ℤ)) z
  obtain ⟨W, hW, h, _, e⟩ := exists_res_eq (C := C) (hV := hV) (hW := hV)
    (a := TopCat.SheafComplex.diff C n ((n + 1 : ℕ) : ℤ) V s) (b := 0)
    ((stalk_d_germ hV s).symm.trans ((congrArg _ hs).trans (hz.trans (map_zero _).symm)))
  have := hY ((Opens.map g).obj W)
  obtain ⟨φ, hφ⟩ := exists_cocycle_of_diff_eq_zero (U := (Opens.map g).obj W)
    (TopCat.SheafComplex.res C h s)
    (((TopCat.SheafComplex.res_diff (F := C) h s).symm.trans e).trans (map_zero _))
  refine ⟨W, hW, Submodule.Quotient.mk φ,
    congrArg ((fibreGerms k g x).homologyπ n) (iCycles_injective ?_)⟩
  exact (iCycles_cycleGerm hW φ).trans
    ((congrArg _ hφ).trans ((germ_res_sec (C := C) h hW s).trans hs))

/-- **The germ of a class is zero exactly if the class is zero over a smaller open set.** -/
theorem classGerm_eq_zero_iff (c : singularCohomologyB k ((Opens.map g).obj V) k n) :
    classGerm k g n hV c = 0 ↔ ∃ (W : Opens X) (h : W ≤ V), x ∈ W ∧ classRes h c = 0 := by
  let C := (directImageFunctor k g).obj (cochainComplex k Y)
  refine ⟨fun hc => ?_, fun ⟨W, h, hW, e⟩ => (classGerm_res hV h hW c).symm.trans
    ((congrArg (classGerm k g n hW) e).trans (map_zero _))⟩
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨y, hy⟩ := (homologyπ_eq_zero_iff rfl (cycleGerm k g n hV φ)).1 hc
  rw [iCycles_cycleGerm] at hy
  obtain ⟨V', hV', b, rfl⟩ := exists_sec_germ_eq (C := C) y
  obtain ⟨W, hW, h, h', e⟩ := exists_res_eq (C := C) ((stalk_d_germ hV' b).symm.trans hy)
  have := hY ((Opens.map g).obj W)
  exact ⟨W, h', hW, singularCohomologyB.mk_eq_zero_iff.2
    ((exists_diff_eq_toSection_iff (U := (Opens.map g).obj W) _).1
      ⟨TopCat.SheafComplex.res C h b, (TopCat.SheafComplex.res_diff (F := C) h b).symm.trans
        (e.trans (toSection_cochainRes ((Opens.map g).map (homOfLE h')).le φ.1).symm)⟩)⟩

end FurtherTheory.LagrangianFloer

end
