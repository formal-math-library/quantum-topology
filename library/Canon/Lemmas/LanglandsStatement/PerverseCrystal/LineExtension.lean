import Canon.Lemmas.LanglandsStatement.PerverseCrystal.AffinePerverse
import Canon.Lemmas.InfinityCat.HeartMaps

/-!
# An extension of simple perverse crystals on the line

The delta crystal at the origin of the line has a map to `O` that is not zero, so an extension by
`O[-1]` that does not split: the functions with poles at the origin.  This crystal is perverse and
not simple, and its endomorphisms are zero or isomorphisms.

## Main results

* `LanglandsStatement.eq_zero_or_isIso_of_injective`: Schur's lemma on the line.
* `LanglandsStatement.exists_extension_line`: the extension.
-/

universe u

open CategoryTheory Limits Pretriangulated Simplicial Opposite SSet InfinityCat SatakeTheory

noncomputable section

namespace LanglandsStatement

open DerivedGeometry ClassicalPrestack Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- Crystals with isomorphic modules have homology in the same degrees. -/
theorem valueVanishes_iff_of_module_iso {n : ℕ}
    {F G : (QCoh (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌}
    (i : (crystalModule k n).obj (stableObj _ F) ≅ (crystalModule k n).obj (stableObj _ G))
    (m : ℤ) :
    ValueVanishes _ F (affineSpaceChart k n) m ↔ ValueVanishes _ G (affineSpaceChart k n) m := by
  rw [valueVanishes_affineSpaceChart_iff, valueVanishes_affineSpaceChart_iff]
  exact ⟨fun h g => (cancel_mono i.inv).1 ((h _).trans zero_comp.symm),
    fun h g => (cancel_mono i.hom).1 ((h _).trans zero_comp.symm)⟩

/-- The module of an extension has no homology in a degree in which the outer modules have none. -/
theorem valueVanishes_of_distTriang {n : ℕ}
    {F M G : (QCoh (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌}
    {u : (stableObj _ F : StableCrystals k n) ⟶ stableObj _ M}
    {p : (stableObj _ M : StableCrystals k n) ⟶ stableObj _ G}
    {δ : (stableObj _ G : StableCrystals k n) ⟶ (stableObj _ F)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u p δ ∈ distTriang (StableCrystals k n)) {m : ℤ}
    (hF : ValueVanishes _ F (affineSpaceChart k n) m)
    (hG : ValueVanishes _ G (affineSpaceChart k n) m) :
    ValueVanishes _ M (affineSpaceChart k n) m := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := (SheafSuspensions.qcoh_stable_colimits (affineSpacePrestack k n).deRham).1)
    (hD := FurtherNotions.PerfectModules.isStableCategory_moduleCategory (polynomialDGAlgebra k n))
    (preservesSmallColimits_affineSpaceValue k n)
  refine (valueVanishes_affineSpaceChart_iff M m).2 fun g => ?_
  obtain ⟨g, rfl⟩ : ∃ g', g = g' ≫ (crystalModule k n).map u := Triangle.coyoneda_exact₂ _
    ((crystalModule k n).map_distinguished _ hT) g ((valueVanishes_affineSpaceChart_iff G m).1 hG _)
  rw [(valueVanishes_affineSpaceChart_iff F m).1 hF g, zero_comp]

/-- The homology of a crystal on the line is zero if a power of the coordinate kills it. -/
theorem eq_zero_of_pow_smul_eq_zero (F : StableCrystals k 1) {m : ℤ} {j : ℕ}
    (h : ∀ g : (stableUnit (polynomialDGAlgebra k 1))⟦m⟧ ⟶ (crystalModule k 1).obj F,
      (polynomialHomologyEquiv k 1).symm (MvPolynomial.X 0) ^ j • g = 0)
    (g : (stableUnit (polynomialDGAlgebra k 1))⟦m⟧ ⟶ (crystalModule k 1).obj F) : g = 0 := by
  induction j with
  | zero => simpa using h g
  | succ j ih => exact ih (pow_smul_eq_zero_of_succ F h)

variable (k) in
/-- The structure crystal of the line is the suspension of a crystal whose module is the algebra in
degree `-1`. -/
theorem exists_desuspension_structureSheaf :
    ∃ A : (QCoh (affineSpacePrestack k 1).deRham : SSet.{u + 1}) _⦋0⦌,
      Nonempty ((stableObj _ A : StableCrystals k 1)⟦(1 : ℤ)⟧ ≅
        stableObj _ (structureSheaf (affineSpacePrestack k 1).deRham)) ∧
      Nonempty ((stableUnit (polynomialDGAlgebra k 1))⟦(-1 : ℤ)⟧ ≅
        (crystalModule k 1).obj (stableObj _ A)) := by
  have hC := (SheafSuspensions.qcoh_stable_colimits (affineSpacePrestack k 1).deRham).1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hC)
    (hD := FurtherNotions.PerfectModules.isStableCategory_moduleCategory (polynomialDGAlgebra k 1))
    (preservesSmallColimits_affineSpaceValue k 1)
  obtain ⟨A, hA⟩ := exists_isSuspension_to hC (structureSheaf (affineSpacePrestack k 1).deRham)
  obtain ⟨j⟩ := nonempty_stableObj_iso hC hA
  obtain ⟨M, hO, hM⟩ := exists_crystalModule_eq (structureSheaf (affineSpacePrestack k 1).deRham)
  obtain rfl : M = SemifreeModule.unit (polynomialDGAlgebra k 1).1.obj := by
    injection hM.symm.trans (valueTuple_structureSheaf rfl) with _ _ h
    exact congrFun h (⟨0, Nat.one_pos⟩ : Fin 1)
  exact ⟨A, ⟨j⟩, ⟨(shiftFunctor _ (-1 : ℤ)).mapIso (eqToIso hO.symm ≪≫
    (crystalModule k 1).mapIso j.symm ≪≫ ((crystalModule k 1).commShiftIso (1 : ℤ)).app _) ≪≫
      (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by omega)).app _⟩⟩

variable [IsAlgClosed k]

/-- **Schur's lemma** on the line, for a source `F` as in `isSimplePerverse_of_injective`. -/
theorem eq_zero_or_isIso_of_injective
    {F G : (QCoh (affineSpacePrestack k 1).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ m, ValueVanishes _ F (affineSpaceChart k 1) m ↔ m ≠ -1)
    (hinj : ∀ Y ∈ perverseCoconnective (affineSpacePrestack k 1),
      ∀ q : (stableObj _ F : StableCrystals k 1) ⟶ stableObj _ Y, (crystalModule k 1).map q ≠ 0 →
        ∀ g : (stableUnit (polynomialDGAlgebra k 1))⟦(-1 : ℤ)⟧ ⟶ _,
          g ≫ (crystalModule k 1).map q = 0 → g = 0)
    (hG : IsSimplePerverse (affineSpacePrestack k 1) G)
    (q : (stableObj _ F : StableCrystals k 1) ⟶ stableObj _ G) : q = 0 ∨ IsIso q :=
  eq_zero_or_isIso_of_isSimpleIn _ _ (preservesSmallColimits_affineSpaceValue k 1)
    (stableUnit (polynomialDGAlgebra k 1)) coconnectiveAt_line_iff
    (isSimplePerverse_of_injective h hinj).1
    (fun m hm q hq => hinj m hm q (crystalModule_map_ne_zero h hm hq)) hG q

variable (k) in
/-- **A perverse crystal on the line that is not simple, although its endomorphisms are isomorphisms
or zero**, that is, factor through a zero object. -/
theorem exists_extension_line :
    ∃ M : (QCoh (affineSpacePrestack k 1).deRham : SSet.{u + 1}) _⦋0⦌,
      IsPerverse (affineSpacePrestack k 1) M ∧ ¬ IsZeroVertex _ M ∧
        (∀ e : hoObj M ⟶ hoObj M, IsIso e ∨ ∃ Z, IsZeroVertex _ Z ∧
          ∃ (a : hoObj M ⟶ hoObj Z) (b : hoObj Z ⟶ hoObj M), a ≫ b = e) ∧
        ¬ IsSimplePerverse (affineSpacePrestack k 1) M := by
  have hC := (SheafSuspensions.qcoh_stable_colimits (affineSpacePrestack k 1).deRham).1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hC)
    (hD := FurtherNotions.PerfectModules.isStableCategory_moduleCategory (polynomialDGAlgebra k 1))
    (preservesSmallColimits_affineSpaceValue k 1)
  obtain ⟨B, h₁, h₂, h₃, h₀⟩ := exists_originCrystal_line k
  obtain ⟨A, ⟨j⟩, ⟨i⟩⟩ := exists_desuspension_structureSheaf k
  have hvA (m : ℤ) : ValueVanishes _ A (affineSpaceChart k 1) m ↔ m ≠ -1 := by
    have hc := (LanglandsTheory.isChart_affineSpaceChart (k := k) 1).1
    have := hc.isDomain
    obtain ⟨i'⟩ := nonempty_unit_iso_freeSheaf k 1 (-1)
    exact (valueVanishes_iff_of_module_iso (i.symm ≪≫ i') m).trans
      (homologyVanishes_freeSheaf_iff _ (-1) hc.discrete m)
  have hA : IsSimplePerverse (affineSpacePrestack k 1) A :=
    isSimplePerverse_of_injective hvA fun _ _ _ hq _ hg => eq_zero_of_unit_iso i hq hg
  have hB := isSimplePerverse_of_values h₁ h₂ h₃
  have hAB (φ : (stableObj _ A : StableCrystals k 1) ≅ stableObj _ B) : False := by
    let ψ := (crystalModule k 1).mapIso φ
    obtain ⟨l, hl⟩ := exists_pow_smul_eq_zero h₁ (i.hom ≫ ψ.hom)
    refine (hvA (-1)).1 ((valueVanishes_affineSpaceChart_iff A (-1)).2
      (eq_zero_of_pow_smul_eq_zero _ (j := l) fun g => (cancel_mono ψ.hom).1 ?_)) rfl
    have hg : g ≫ ψ.hom = (g ≫ i.inv) ≫ i.hom ≫ ψ.hom := by simp
    rw [Linear.smul_comp, hg, ← Linear.comp_smul, hl, comp_zero, zero_comp]
  obtain ⟨δ, hδ⟩ : ∃ δ : (stableObj _ B : StableCrystals k 1) ⟶ (stableObj _ A)⟦(1 : ℤ)⟧,
      δ ≠ 0 := by
    by_contra! h
    have hz := (FurtherTheory.isZeroVertex_iff_isZero hC).1 (h₀ ⟨fun f g => (cancel_mono j.inv).1
      ((h (f ≫ j.inv)).trans (h (g ≫ j.inv)).symm)⟩)
    exact (h₃ (-1)).1 ((valueVanishes_affineSpaceChart_iff B (-1)).2 fun g =>
      ((crystalModule k 1).map_isZero hz).eq_of_tgt _ _) rfl
  obtain ⟨M, u, p, hT⟩ := distinguished_cocone_triangle₂ δ
  obtain ⟨M, rfl⟩ := exists_stableObj_eq M
  have hM (m : ℤ) (hm : m ≠ -1) : ValueVanishes _ M (affineSpaceChart k 1) m :=
    valueVanishes_of_distTriang hT ((hvA m).2 hm) ((h₃ m).2 hm)
  have hu (w) (hw : IsPerverse (affineSpacePrestack k 1) w) : Function.Injective
      fun g : (stableObj _ w : StableCrystals k 1) ⟶ stableObj _ A => g ≫ u :=
    injective_comp_of_distTriang hT ((mem_leftOrthogonal_iff_forall_eq_zero _
      coconnectiveAt_line_iff).1 hw.1 _ (ObjectProperty.prop_of_iso _
        ((shiftFunctorCompIsoId (StableCrystals k 1) (-1 : ℤ) 1 (by omega)).app _).symm
          ((coconnectiveAt_line_iff B).2 hB.1.2)))
  have hA₀ : ¬ IsZero (stableObj _ A : StableCrystals k 1) := fun h =>
    hδ (((shiftFunctor (StableCrystals k 1) (1 : ℤ)).map_isZero h).eq_of_tgt _ _)
  refine ⟨M, isPerverse_affineSpace_iff (n := 1).2 hM, fun h => hA₀ ?_, fun e => ?_, fun h => ?_⟩
  · exact (IsZero.iff_id_eq_zero _).2 (hu A hA.1
      (((FurtherTheory.isZeroVertex_iff_isZero hC).1 h).eq_of_tgt _ _))
  · have hA' {G} (hG : IsSimplePerverse (affineSpacePrestack k 1) G) :=
      eq_zero_or_isIso_of_injective hvA (fun _ _ _ hq _ hg => eq_zero_of_unit_iso i hq hg) hG
    have hB' {G} (hG : IsSimplePerverse (affineSpacePrestack k 1) G) :=
      eq_zero_or_isIso_of_injective h₃
        (fun _ hY _ hq _ hg => eq_zero_of_values h₁ h₂ h₃ hY hq hg) hG
    obtain ⟨Z, hZ⟩ := hC.exists_zero
    exact (eq_zero_or_isIso_of_extension hT hδ (hA' hA) (hB' hB)
      (fun g => (hA' hB g).resolve_right fun _ => hAB (asIso g))
      (fun g => (hB' hA g).resolve_right fun _ => hAB (asIso g).symm) e).symm.imp_right fun he =>
        ⟨Z, hZ, (0 : stableObj hC M ⟶ stableObj hC Z), (0 : stableObj hC Z ⟶ stableObj hC M),
          (zero_comp (C := StableHomotopy hC)).trans he.symm⟩
  · have := (h.2 A hA.1 u hu).2 fun hz => hA₀ ((FurtherTheory.isZeroVertex_iff_isZero hC).1 hz)
    exact hδ (((Triangle.isZero₃_iff_isIso₁ _ hT).2 this).eq_of_src _ _)

end LanglandsStatement
