import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Abelian.Projective.Extend

/-!
# The triangle of a resolution up to one homology object

An augmented complex `⋯ → R₁ → R₀ → X → 0` that is exact except at the place `L ≥ 1` gives in
the derived category a triangle on `R`, `X` and the shift by `L + 1` of an object with a
monomorphism into the homology of `R` at `L`.

## Main results

* `FloerLinks.exists_triangle_of_exactAt`
-/

universe w v u

open CategoryTheory Limits Pretriangulated DerivedCategory
open HomologicalComplex hiding homologyFunctor

namespace FloerLinks

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- **The triangle.** A complex that resolves an object except at one place `L ≥ 1` sits in a
triangle with the object and a shift by `L + 1`. -/
theorem exists_triangle_of_exactAt (R : ChainComplex A ℕ) {X : A} (f : R.X 0 ⟶ X) [Epi f]
    (hf : R.d 1 0 ≫ f = 0) (hex₀ : (ShortComplex.mk _ f hf).Exact) {L : ℕ} (hL : 1 ≤ L)
    (hex : ∀ p, 1 ≤ p → p ≠ L → R.ExactAt p) :
    ∃ (Y : A) (T : Triangle (DerivedCategory A)), T ∈ distTriang _ ∧
      Nonempty (Q.obj (R.extend ComplexShape.embeddingDownNat) ≅ T.obj₁) ∧
      Nonempty ((singleFunctor A 0).obj X ≅ T.obj₂) ∧
      Nonempty (((singleFunctor A 0).obj Y)⟦((L + 1 : ℕ) : ℤ)⟧ ≅ T.obj₃) ∧
      ∃ g : Y ⟶ R.homology L, Mono g := by
  let e := ComplexShape.embeddingDownNat
  let f₀ : R ⟶ (ChainComplex.single₀ A).obj X := (ChainComplex.toSingle₀Equiv R X).symm ⟨f, hf⟩
  let π : R.extend e ⟶ (CochainComplex.singleFunctor A 0).obj X :=
    extendMap f₀ e ≫ (extendSingleIso _ _ _ _ (by simp [e])).hom
  have hq : QuasiIsoAt π 0 := by
    have : QuasiIsoAt f₀ 0 := by
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨hex₀, ‹Epi f›⟩
        refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          ((Category.id_comp _).trans (Category.comp_id _).symm) ?_
        change 𝟙 _ ≫ f = f₀.f 0 ≫ 𝟙 _
        exact (Category.id_comp _).trans
          ((ChainComplex.toSingle₀Equiv_symm_apply_f_zero f hf).symm.trans
            (Category.comp_id _).symm)
      all_goals first | rfl | exact HomologicalComplex.shape _ _ _ (by simp)
    have : QuasiIsoAt (extendMap f₀ e) 0 :=
      (quasiIsoAt_extendMap_iff f₀ e (j := 0) (by simp [e])).2 this
    exact @quasiIsoAt_comp _ _ _ _ _ _ _ _ (extendMap f₀ e) _ 0 _ _ _ this
      ((quasiIsoAt_iff_isIso_homologyMap _ _).2 (Iso.isIso_hom
        ((HomologicalComplex.homologyFunctor A _ 0).mapIso
          (extendSingleIso e X 0 0 (by simp [e])))))
  have hzero : ∀ i : ℤ, i ≠ 0 → i ≠ -(L : ℤ) →
      IsZero ((homologyFunctor A i).obj (Q.obj (R.extend e))) := fun i h0 hiL => by
    refine IsZero.of_iso ?_ ((homologyFunctorFactors A i).app _)
    refine (exactAt_iff_isZero_homology _ _).1 ?_
    by_cases h : ∃ j : ℕ, e.f j = i
    · obtain ⟨j, rfl⟩ := h
      exact (extend_exactAt_iff R e rfl).2 (hex j (by simp [e] at h0; omega)
        (by simp [e] at hiL; omega))
    · exact extend_exactAt R e i fun j hj => h ⟨j, hj⟩
  have hsingle : ∀ i : ℤ, i ≠ 0 → IsZero ((homologyFunctor A i).obj
      ((singleFunctor A 0).obj X)) := fun i hi => by
    rcases lt_or_gt_of_ne hi with h | h
    · exact isZero_of_isGE _ 0 i h
    · exact isZero_of_isLE _ 0 i h
  let F : Q.obj (R.extend e) ⟶ (singleFunctor A 0).obj X :=
    Q.map π ≫ ((singleFunctorIsoCompQ A 0).app X).inv
  have hF : IsIso ((homologyFunctor A 0).map F) := by
    rw [quasiIsoAt_iff_isIso_homologyMap] at hq
    have h : IsIso ((homologyFunctor A 0).map (Q.map π)) := by
      rw [← isIso_comp_right_iff _ ((homologyFunctorFactors A 0).hom.app _),
        homologyFunctorFactors_hom_naturality]
      exact IsIso.comp_isIso' inferInstance hq
    simp only [F, Functor.map_comp]
    infer_instance
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle F
  let T := Triangle.mk F g h
  have hZ : ∀ i : ℤ, i ≠ -((L + 1 : ℕ) : ℤ) → IsZero ((homologyFunctor A i).obj Z) := by
    intro i hi
    have hg : (homologyFunctor A i).map g = 0 := by
      rcases eq_or_ne i 0 with rfl | h0
      · exact (HomologySequence.epi_homologyMap_mor₁_iff T hT 0).1
          (IsIso.epi_of_iso ((homologyFunctor A 0).map F))
      · exact (hsingle i h0).eq_of_src _ _
    have hδ : HomologySequence.δ T i (i + 1) rfl = 0 := by
      rcases eq_or_ne (i + 1) 0 with h1 | h1
      · have : Mono ((homologyFunctor A (i + 1)).map T.mor₁) := by
          rw [h1]
          exact inferInstanceAs (Mono ((homologyFunctor A 0).map F))
        exact (HomologySequence.mono_homologyMap_mor₁_iff T hT i (i + 1) rfl).1 this
      · exact (hzero (i + 1) h1 (by omega)).eq_of_tgt _ _
    exact (HomologySequence.exact₃ T hT i (i + 1) rfl).isZero_X₂ hg hδ
  let q : ℤ := -((L + 1 : ℕ) : ℤ)
  have : Z.IsGE q := (isGE_iff Z q).2 fun i hi => hZ i (ne_of_lt hi)
  have : Z.IsLE q := (isLE_iff Z q).2 fun i hi => hZ i (ne_of_gt hi)
  obtain ⟨Y, ⟨eY⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Z q
  refine ⟨Y, T, hT, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩,
    ⟨((singleFunctors A).shiftIso ((L + 1 : ℕ) : ℤ) q 0 (by simp [q])).app Y ≪≫ eY.symm⟩, ?_⟩
  have hq' : q + 1 = e.f L := by simp [q, e]
  have hmono : Mono (HomologySequence.δ T q (e.f L) hq') :=
    (HomologySequence.exact₃ T hT q (e.f L) hq').mono_g
      ((hsingle q (by simp [q]; omega)).eq_of_src _ _)
  let eY' : Y ≅ (homologyFunctor A q).obj Z :=
    (HomologicalComplex.singleObjHomologySelfIso _ q Y).symm ≪≫
      ((homologyFunctorFactors A q).app _).symm ≪≫
      (homologyFunctor A q).mapIso (((singleFunctorIsoCompQ A q).app Y).symm ≪≫ eY.symm)
  exact ⟨eY'.hom ≫ HomologySequence.δ T q (e.f L) hq' ≫
    (homologyFunctorFactors A (e.f L)).hom.app _ ≫ (R.extendHomologyIso e rfl).hom,
    mono_comp' inferInstance (mono_comp' hmono (mono_comp'
      (@IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_hom ((homologyFunctorFactors A (e.f L)).app _)))
      (@IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_hom _))))⟩

end FloerLinks
