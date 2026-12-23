/-
A complex of free sheaves on the spectrum of Z/4 that is acyclic and not K-flat.
-/
import Canon.DerivedGeometry.QuasiCoherentComplexes
import Canon.Lemmas.Algebra.Homology.KFlatQuasiIso
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Category
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.Twist

/-!
# An acyclic complex of free sheaves that is not K-flat

On `Spec ℤ/4` consider the unbounded complex of structure sheaves with all differentials the
multiplication by two.  Its terms are free of rank one and it is exact, but it is not K-flat: an
acyclic K-flat complex stays acyclic after reduction modulo two, where this one has zero
differentials and non-zero terms.
-/

open CategoryTheory Limits Opposite HomologicalComplex AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace FurtherNotions.KFlatTuples

universe u

/-- An acyclic complex of modules whose differentials are even is not K-flat, if one of its terms
has a non-zero map to a module that two annihilates. -/
theorem not_isKFlat_of_even {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (h2 : (2 : S) = 0) {K : CochainComplex (ModuleCat.{u} R) ℤ} (hK : K.Acyclic)
    (hd : ∀ i j, ∃ f, K.d i j = (2 : ℕ) • f) {n : ℤ} {M : ModuleCat.{u} S}
    {g : K.X n ⟶ (ModuleCat.restrictScalars φ).obj M} (hg : g ≠ 0) : ¬ K.IsKFlat := by
  intro h
  have h0 : ∀ {M N : ModuleCat.{u} S} (f : M ⟶ N), (2 : ℕ) • f = 0 := fun f => by
    ext x
    change 2 • f x = 0
    rw [← Nat.cast_smul_eq_nsmul S, Nat.cast_two, h2, zero_smul]
  have hd' : ∀ i j, (CochainComplex.extend φ K).d i j = 0 := fun i j => by
    obtain ⟨f, hf⟩ := hd i j
    exact (congrArg (ModuleCat.extendScalars φ).map hf).trans
      (((ModuleCat.extendScalars φ).map_nsmul (n := 2) (f := f)).trans (h0 _))
  have hZ : IsZero ((ModuleCat.extendScalars φ).obj (K.X n)) :=
    ((exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)).1 (h.acyclic_extend φ hK n)).isZero_X₂
      (hd' _ _) (hd' _ _)
  let e := (ModuleCat.extendRestrictScalarsAdj φ).homEquiv (K.X n) M
  refine hg ?_
  rw [← e.apply_symm_apply g, hZ.eq_of_src (e.symm g) 0]
  exact (Adjunction.homEquiv_unit ..).trans (by rw [Functor.map_zero, Limits.comp_zero])

/-- The spectrum of `ℤ/4`, a point with a nilpotent function. -/
abbrev fourPoint : Scheme.{0} := Spec (CommRingCat.of (ZMod 4))

/-- Four is zero on every open of the spectrum of `ℤ/4`. -/
theorem four_eq_zero (U : fourPoint.Opens) : (4 : Γ(fourPoint, U)) = 0 := by
  have h := congrArg (((Scheme.ΓSpecIso (CommRingCat.of (ZMod 4))).inv ≫
    fourPoint.presheaf.map (homOfLE (le_top (a := U))).op).hom) (show (4 : ZMod 4) = 0 by decide)
  rwa [map_ofNat, map_zero] at h

/-- The structure sheaf, as a sheaf of modules. -/
abbrev functions : fourPoint.Modules := SheafOfModules.unit fourPoint.ringCatSheaf

/-- Multiplication by two on the structure sheaf. -/
abbrev double : functions ⟶ functions := (2 : ℕ) • 𝟙 functions

/-- Multiplication by two on sections. -/
theorem double_app (U : fourPoint.Opens) (x : Γ(fourPoint, U)) :
    (double.app U x : Γ(fourPoint, U)) = 2 * x :=
  (congrArg (fun f : functions ⟶ functions => (f.app U x : Γ(fourPoint, U)))
    (two_nsmul (𝟙 functions))).trans (two_mul x).symm

/-- Multiplying by two twice gives zero. -/
theorem double_double : double ≫ double = 0 := by
  ext U x
  have h : ∀ y : Γ(fourPoint, U), 2 * (2 * y) = 0 := fun y => by
    rw [← mul_assoc, show (2 : Γ(fourPoint, U)) * 2 = 4 by norm_num, four_eq_zero, zero_mul]
  exact (double_app U (double.app U x)).trans
    ((congrArg (fun y : Γ(fourPoint, U) => 2 * y) (double_app U x)).trans (h x))

/-- The unbounded complex of structure sheaves with all differentials multiplication by two. -/
def doubling : CochainComplex fourPoint.Modules ℤ where
  X _ := functions
  d i j := if i + 1 = j then double else 0
  shape i j h := if_neg h
  d_comp_d' i j k hij hjk := by
    rw [if_pos (show i + 1 = j from hij), if_pos (show j + 1 = k from hjk)]
    exact double_double

/-- The terms of the complex are quasi-coherent. -/
theorem isQuasicoherent_doubling (n : ℤ) :
    SheafOfModules.IsQuasicoherent (R := fourPoint.ringCatSheaf) (doubling.X n) :=
  Modules.isQuasicoherent_functionsModule

/-- The sections of the terms over any open are free of rank one. -/
theorem flat_doubling (U : fourPoint.Opens) (n : ℤ) :
    Module.Flat Γ(fourPoint, U) ((sectionsComplex doubling U).X n) :=
  inferInstanceAs (Module.Flat Γ(fourPoint, U) Γ(fourPoint, U))

/-- The differentials on sections are even. -/
theorem sections_d (U : fourPoint.Opens) (n : ℤ) (x : Γ(fourPoint, U)) :
    ((sectionsComplex doubling U).d n (n + 1) x : Γ(fourPoint, U)) = 2 * x :=
  (congrArg (fun f : functions ⟶ functions => (f.app U x : Γ(fourPoint, U))) (if_pos rfl)).trans
    (double_app U x)

/-- The spectrum of `ℤ/4` has one point. -/
instance subsingleton_fourPoint : Subsingleton fourPoint := by
  have key : ∀ (p : PrimeSpectrum (ZMod 4)) (x : ZMod 4), x ∈ p.asIdeal ↔ 2 * x = 0 := by
    intro p x
    have h2 : (2 : ZMod 4) ∈ p.asIdeal :=
      p.2.mem_of_pow_mem 2 (by rw [show (2 : ZMod 4) ^ 2 = 0 by decide]; exact p.asIdeal.zero_mem)
    have hx : 2 * x = 0 → ∃ y, x = 2 * y := by revert x; decide
    have hx' : 2 * x ≠ 0 → x * x = 1 := by revert x; decide
    refine ⟨fun h => by_contra fun h' => ?_, fun h => ?_⟩
    · exact p.2.ne_top ((Ideal.eq_top_iff_one _).2 (hx' h' ▸ p.asIdeal.mul_mem_left x h))
    · obtain ⟨y, rfl⟩ := hx h
      exact p.asIdeal.mul_mem_right y h2
  exact ⟨fun p q => PrimeSpectrum.ext (Ideal.ext fun x => (key p x).trans (key q x).symm)⟩

/-- On every open of the spectrum of `ℤ/4`, the functions killed by two are the even ones. -/
theorem exists_eq_two_mul (U : fourPoint.Opens) (x : Γ(fourPoint, U)) (hx : 2 * x = 0) :
    ∃ y, 2 * y = x := by
  rcases TopologicalSpace.Opens.eq_bot_or_top U with rfl | rfl
  · have : Subsingleton Γ(fourPoint, ⊥) := inferInstance
    exact ⟨0, Subsingleton.elim _ _⟩
  · let e : Γ(fourPoint, ⊤) ≃+* ZMod 4 :=
      (Scheme.ΓSpecIso (CommRingCat.of (ZMod 4))).commRingCatIsoToRingEquiv
    have h : ∀ z : ZMod 4, 2 * z = 0 → ∃ y, 2 * y = z := by decide
    obtain ⟨y, hy⟩ := h (e x) (by rw [← map_zero e, ← hx, map_mul, map_ofNat])
    refine ⟨e.symm y, e.injective ?_⟩
    rw [map_mul, map_ofNat, e.apply_symm_apply, hy]

/-- The complex is exact on sections over every open. -/
theorem acyclic_doubling (U : fourPoint.Opens) : (sectionsComplex doubling U).Acyclic := by
  intro n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  rw [exactAt_iff' _ m (m + 1) (m + 1 + 1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  intro (x : Γ(fourPoint, U)) hx
  obtain ⟨y, hy⟩ := exists_eq_two_mul U x ((sections_d U (m + 1) x).symm.trans hx)
  exact ⟨y, (sections_d U m y).trans hy⟩

/-- The complex of global sections is not K-flat. -/
theorem not_isKFlat_doubling : ¬ (sectionsComplex doubling ⊤).IsKFlat := by
  let χ : Γ(fourPoint, ⊤) →+* ZMod 2 := (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).comp
    (Scheme.ΓSpecIso (CommRingCat.of (ZMod 4))).hom.hom
  let g : ModuleCat.of Γ(fourPoint, ⊤) Γ(fourPoint, ⊤) ⟶
      (ModuleCat.restrictScalars χ).obj (ModuleCat.of (ZMod 2) (ZMod 2)) :=
    ModuleCat.ofHom (X := Γ(fourPoint, ⊤)) (Y := (ModuleCat.restrictScalars χ).obj
      (ModuleCat.of (ZMod 2) (ZMod 2)))
      { toFun := fun x => χ x
        map_add' := map_add χ
        map_smul' := fun r x => map_mul χ r x }
  have hg : g ≠ 0 := fun h => by
    have h1 : g.hom (1 : Γ(fourPoint, ⊤)) = 0 := by rw [h]; rfl
    exact one_ne_zero (α := ZMod 2) ((map_one χ).symm.trans h1)
  refine not_isKFlat_of_even χ (by decide) (acyclic_doubling ⊤) (fun i j => ?_) (n := 0) hg
  let F : fourPoint.Modules ⥤ ModuleCat.{0} Γ(fourPoint, ⊤) :=
    Modules.toPresheafOfModules fourPoint ⋙ PresheafOfModules.evaluation _ (op ⊤)
  have : F.Additive := ⟨rfl⟩
  by_cases h : i + 1 = j
  · exact ⟨F.map (𝟙 functions), (congrArg F.map (if_pos h)).trans F.map_nsmul⟩
  · exact ⟨0, (congrArg F.map (if_neg h)).trans ((F.map_zero _ _).trans (smul_zero _).symm)⟩

/-- **An acyclic complex of free sheaves that is not K-flat.** -/
theorem not_isKFlatQuasicoherent_doubling : ¬ isKFlatQuasicoherent fourPoint doubling :=
  fun h => not_isKFlat_doubling (h.2 ⊤ (isAffineOpen_top _))

end FurtherNotions.KFlatTuples

end
