/-
Objects of a block without maps into their negative shifts.
-/
import Canon.Lemmas.FloerLinks.Webster.BelowBounded
import Canon.Lemmas.FloerLinks.Webster.TriangleIso
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Objects concentrated in one degree

An object `X` of the derived category of a block with cohomology in finitely many degrees is a
module placed in one degree when it has no nonzero map to a shift `X(a)[t]` with `t < 0`, provided
that between any two of its nonzero cohomology modules there is a nonzero map, up to a shift of
the grading: otherwise the projection to the last one, such a map and the inclusion of the first
one compose to a nonzero map. Between modules placed in one degree the maps of the derived
category are those of modules.

## Main definitions

* `FloerLinks.Webster.moduleAt`: a module placed in one cohomological degree.

## Main results

* `FloerLinks.Webster.exists_map_moduleAt_eq`, `FloerLinks.Webster.moduleAt_hom_eq_of_Q_map_eq`:
  maps between modules placed in one degree.
* `FloerLinks.Webster.smul_homology_eq_zero`: an element that kills all the maps out of the
  shifts of the regular module kills the cohomology.
* `FloerLinks.Webster.exists_iso_moduleAt_of_rigid`: the concentration.
-/

universe u v

open CategoryTheory Limits HomologicalComplex

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

/-- The module `M` in cohomological degree `n`. -/
abbrev moduleAt (n : ℤ) (M : Mod C Q D ls ν) : Cplx C Q D ls ν :=
  ⟨(HomologicalComplex.single (Mod C Q D ls ν) (ComplexShape.up ℤ) n).obj M,
    scaledComplexes_of_isZero _ n (n + 1) fun i hi =>
      isZero_single_obj_X (ComplexShape.up ℤ) n _ i (by omega)⟩

/-- A map of modules, in cohomological degree `n`. -/
abbrev moduleAtMap (n : ℤ) {M N : Mod C Q D ls ν} (f : M ⟶ N) : moduleAt n M ⟶ moduleAt n N :=
  ObjectProperty.homMk ((HomologicalComplex.single _ (ComplexShape.up ℤ) n).map f)

/-- The shifts of the grading are equivalences. -/
instance isEquivalence_gradingShift (a : ℤ) : (gradingShift C Q D ls ν a).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (gradingShift C Q D ls ν a) (gradingShift C Q D ls ν (-a))
    (gradingShiftNegIso C Q D ls ν a (-a) (by omega)).symm
    (gradingShiftNegIso C Q D ls ν (-a) a (by omega))).isEquivalence_functor

/-- Maps that are equal in the derived category are equal on cohomology. -/
theorem homologyMap_eq_of_Q_map_eq {K L : Cplx C Q D ls ν} {f g : K ⟶ L}
    (h : (scaledQuasiIso C Q D ls ν).Q.map f = (scaledQuasiIso C Q D ls ν).Q.map g) (i : ℤ) :
    homologyMap f.hom i = homologyMap g.hom i := by
  let H := (scaledComplexes C Q D ls ν).ι ⋙ homologyFunctor (Mod C Q D ls ν) (ComplexShape.up ℤ) i
  have hH : (scaledQuasiIso C Q D ls ν).IsInvertedBy H := fun K₁ K₂ φ hφ => by
    have : QuasiIso φ.hom := (scaledQuasiIso_iff C Q D ls ν φ).1 hφ
    exact (inferInstance : IsIso (homologyMap φ.hom i))
  exact congrArg (Localization.Construction.lift H hH).map h

/-- A map into a complex with no incoming differential at `n`, out of one with no outgoing
differential there, vanishes at `n` when it vanishes on cohomology. -/
theorem f_eq_zero_of_homologyMap_eq_zero {K L : CochainComplex (Mod C Q D ls ν) ℤ} {n : ℤ}
    (hK : K.d n (n + 1) = 0) (hL : L.d (n - 1) n = 0) (f : K ⟶ L)
    (hf : homologyMap f n = 0) : f.f n = 0 := by
  have := K.isIso_iCycles n (n + 1) (by simp) hK
  have := L.isIso_homologyπ (n - 1) n (by simp) hL
  have h1 : cyclesMap f n = 0 := by
    rw [← cancel_mono (L.homologyπ n), ← homologyπ_naturality, hf, comp_zero, zero_comp]
  rw [← cancel_epi (K.iCycles n), ← cyclesMap_i, h1, zero_comp, comp_zero]

/-- Maps of modules that become equal in the derived category are equal. -/
theorem moduleAt_hom_eq_of_Q_map_eq (n : ℤ) {M N : Mod C Q D ls ν} {f g : M ⟶ N}
    (h : (scaledQuasiIso C Q D ls ν).Q.map (moduleAtMap n f) =
      (scaledQuasiIso C Q D ls ν).Q.map (moduleAtMap n g)) : f = g := by
  have h' := homologyMap_eq_of_Q_map_eq h n
  let e := homologyFunctorSingleIso (Mod C Q D ls ν) (ComplexShape.up ℤ) n
  have hf := e.hom.naturality f
  have hg := e.hom.naturality g
  simp only [Functor.comp_map, homologyFunctor_map, Functor.id_map] at hf hg
  have h'' : homologyMap ((single _ (ComplexShape.up ℤ) n).map f) n =
      homologyMap ((single _ (ComplexShape.up ℤ) n).map g) n := h'
  rw [← cancel_epi (e.hom.app M)]
  exact hf.symm.trans ((congrArg (· ≫ e.hom.app N) h'').trans hg)

/-- A resolution by projectives of a module in degree `n` with nothing above it. -/
theorem exists_resolution_moduleAt (h : HasUpperResolutions C Q D ls ν) (n : ℤ)
    (M : Mod C Q D ls ν) : ∃ (R : Cplx C Q D ls ν) (ε : R ⟶ moduleAt n M),
      IsProjectiveCplx R ∧ QuasiIso ε.hom ∧ ∀ i, n < i → IsZero (R.obj.X i) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨B, N, hM⟩ := (moduleAt n M).property
  obtain ⟨R, ε, hε, -, hP, hzero, hlow⟩ :=
    FloerLinks.exists_projective_resolution_bounded (D := (D : ℤ)) (isLow_biprod C Q D ls ν)
      (isLow_of_isZero C Q D ls ν) (moduleAt n M).obj (B - c) (n + 1)
      (fun i hi => isZero_single_obj_X (ComplexShape.up ℤ) n _ i (by omega))
      (fun i => by
        rw [show B - c - D * i = B - D * i - c by ring]
        exact hc _ _ fun j hj => hM i j (Or.inr (by omega)))
  exact ⟨⟨R, B - c, n + 1, fun i j hij => hij.elim
    (fun hi => deg_eq_bot_of_isZero C Q D ls ν (hzero i hi) j)
    (fun hj => hlow i j (by omega))⟩, ObjectProperty.homMk ε, hP, hε,
    fun i hi => hzero i (by omega)⟩

/-- Every map of the derived category between modules in one degree is one of modules. -/
theorem exists_map_moduleAt_eq (h : HasUpperResolutions C Q D ls ν) (n : ℤ)
    {M N : Mod C Q D ls ν}
    (φ : (scaledQuasiIso C Q D ls ν).Q.obj (moduleAt n M) ⟶
      (scaledQuasiIso C Q D ls ν).Q.obj (moduleAt n N)) :
    ∃ f : M ⟶ N, (scaledQuasiIso C Q D ls ν).Q.map (moduleAtMap n f) = φ := by
  obtain ⟨R, ε, hR, hε, hzero⟩ := exists_resolution_moduleAt h n M
  have : IsIso ((scaledQuasiIso C Q D ls ν).Q.map ε) :=
    Localization.inverts _ (scaledQuasiIso C Q D ls ν) _ ((scaledQuasiIso_iff C Q D ls ν ε).2 hε)
  obtain ⟨a, ha⟩ := exists_map_eq_of_isProjectiveCplx hR
    ((scaledQuasiIso C Q D ls ν).Q.map ε ≫ φ)
  have hiso : IsIso (homologyMap ε.hom n) :=
    (quasiIsoAt_iff_isIso_homologyMap ε.hom n).1 (hε.quasiIsoAt n)
  let e := homologyFunctorSingleIso (Mod C Q D ls ν) (ComplexShape.up ℤ) n
  let f : M ⟶ N :=
    e.inv.app M ≫ @inv _ _ _ _ (homologyMap ε.hom n) hiso ≫ homologyMap a.hom n ≫ e.hom.app N
  have hH : homologyMap ((single _ (ComplexShape.up ℤ) n).map f) n =
      @inv _ _ _ _ (homologyMap ε.hom n) hiso ≫ homologyMap a.hom n := by
    refine (cancel_mono (e.hom.app N)).1 ((e.hom.naturality f).trans ?_)
    refine ((Category.assoc _ _ _).trans ?_).symm
    exact (Iso.hom_inv_id_app_assoc e M _).symm
  have hfa : ε.hom ≫ (single _ (ComplexShape.up ℤ) n).map f = a.hom := by
    refine to_single_hom_ext (sub_eq_zero.1 ((sub_f_apply _ _ n).symm.trans
      (f_eq_zero_of_homologyMap_eq_zero ((hzero (n + 1) (by omega)).eq_of_tgt _ _)
        (single_obj_d _ _ _ _ _) _ ?_)))
    rw [homologyMap_sub, sub_eq_zero, homologyMap_comp, hH]
    exact @IsIso.hom_inv_id_assoc _ _ _ _ _ hiso _ _
  refine ⟨f, ?_⟩
  rw [← cancel_epi ((scaledQuasiIso C Q D ls ν).Q.map ε), ← ha, ← Functor.map_comp]
  exact congrArg _ (ObjectProperty.hom_ext _ hfa)

/-- A complex with terms in one degree only is a module in that degree. -/
theorem nonempty_iso_moduleAt (T : Cplx C Q D ls ν) (n : ℤ)
    (h : ∀ i, i ≠ n → IsZero (T.obj.X i)) : Nonempty (T ≅ moduleAt n (T.obj.X n)) := by
  let f : T.obj ⟶ (moduleAt n (T.obj.X n)).obj :=
    mkHomToSingle (𝟙 _) fun i hi => (h i (by have : i + 1 = n := hi; omega)).eq_of_src _ _
  have : ∀ i, IsIso (f.f i) := fun i => by
    by_cases hi : i = n
    · subst hi
      show IsIso ((mkHomToSingle (𝟙 _) _).f i)
      rw [mkHomToSingle_f]
      infer_instance
    · exact IsZero.isIso (h i hi)
        (isZero_single_obj_X (ComplexShape.up ℤ) n _ i hi) _
  exact ⟨ObjectProperty.isoMk _ (HomologicalComplex.Hom.isoOfComponents (fun i => asIso (f.f i))
    fun i j _ => f.comm i j)⟩

/-- A shift of a module in one degree is a module in one degree. -/
theorem exists_shift_moduleAt_iso (n a t : ℤ) (M : Mod C Q D ls ν) :
    ∃ M' : Mod C Q D ls ν, Nonempty ((gradingShift C Q D ls ν (-a)).obj M ≅ M') ∧
      Nonempty ((shiftComplex C Q D ls ν a t).obj (moduleAt n M) ≅ moduleAt (n - t) M') := by
  refine ⟨((shiftComplex C Q D ls ν a t).obj (moduleAt n M)).obj.X (n - t),
    ⟨(gradingShift C Q D ls ν (-a)).mapIso
      (singleObjXIsoOfEq (ComplexShape.up ℤ) n M (n - t + t) (by omega)).symm⟩,
    nonempty_iso_moduleAt _ _ fun i hi => (gradingShift C Q D ls ν (-a)).map_isZero
      (isZero_single_obj_X (ComplexShape.up ℤ) n M (i + t) (by omega))⟩

variable (C Q D ls ν) in
/-- The regular module with its degrees raised by `n`. -/
abbrev regularShift (n : ℤ) : Mod C Q D ls ν :=
  (gradingShift C Q D ls ν n).obj
    ⟨GradedModuleCatB.regular (grading C Q D ls ν), isFiniteDimensional_regular C Q D ls ν⟩

/-- Multiplication on the right by an element of degree zero. -/
def regularMul (n : ℤ) (c : TensorProductAlgebra Q ls ν) (hc : c ∈ grading C Q D ls ν 0) :
    regularShift C Q D ls ν n ⟶ regularShift C Q D ls ν n :=
  ObjectProperty.homMk ⟨LinearMap.toSpanSingleton (TensorProductAlgebra Q ls ν)
    (TensorProductAlgebra Q ls ν) c, fun m b hb => by
      have h := TensorProductAlgebra.mul_mem_grading Q ls (form C D) (symmetrizer C D) hb hc
      rw [add_zero] at h
      exact h⟩

/-- An element of degree zero that kills all the maps out of a shift of the regular module sends
the cycles in the bidegree of that shift to boundaries. -/
theorem exists_d_eq_smul (K : Cplx C Q D ls ν) (i n : ℤ) (c : TensorProductAlgebra Q ls ν)
    (hc : c ∈ grading C Q D ls ν 0)
    (h : ∀ φ : moduleAt i (regularShift C Q D ls ν n) ⟶ K,
      (scaledQuasiIso C Q D ls ν).Q.map (moduleAtMap i (regularMul n c hc) ≫ φ) =
        (scaledQuasiIso C Q D ls ν).Q.map 0)
    (z : (K.obj.X i).obj) (hn : z ∈ (K.obj.X i).obj.deg n)
    (hz : ∀ i', (K.obj.d i i').hom.1 z = 0) :
    ∃ y, (K.obj.d (i - 1) i).hom.1 y = c • z := by
  let g : regularShift C Q D ls ν n ⟶ K.obj.X i := ObjectProperty.homMk
    ⟨LinearMap.toSpanSingleton (TensorProductAlgebra Q ls ν) (K.obj.X i).obj z, fun m b hb => by
      have := (K.obj.X i).obj.smul_mem hb hn
      rw [sub_add_cancel] at this
      exact this⟩
  have hg : ∀ i', g ≫ K.obj.d i i' = 0 := fun i' =>
    ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun b => by
      show (K.obj.d i i').hom.1 ((show TensorProductAlgebra Q ls ν from b) • z) = 0
      rw [map_smul, hz, smul_zero])
  let φ : moduleAt i (regularShift C Q D ls ν n) ⟶ K :=
    ObjectProperty.homMk (mkHomFromSingle g fun i' _ => hg i')
  obtain ⟨H⟩ := homotopy_of_Q_map_eq (R := moduleAt i (regularShift C Q D ls ν n))
    (isProjectiveCplx_regularAt i n) _ _ (h φ)
  let e := (singleObjXSelf (ComplexShape.up ℤ) i (regularShift C Q D ls ν n)).inv
  have h1 : e ≫ (moduleAtMap i (regularMul n c hc) ≫ φ).hom.f i = regularMul n c hc ≫ g := by
    show e ≫ ((single _ (ComplexShape.up ℤ) i).map (regularMul n c hc)).f i ≫
      (mkHomFromSingle g fun i' _ => hg i').f i = _
    rw [single_map_f_self, mkHomFromSingle_f]
    simp [e]
  have h2 := H.comm i
  rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)] at h2
  have h3 : regularMul n c hc ≫ g = (e ≫ H.hom i (i - 1)) ≫ K.obj.d (i - 1) i := by
    rw [← h1, h2, show (moduleAt i (regularShift C Q D ls ν n)).obj.d i (i + 1) = 0 from
      single_obj_d _ _ _ _ _]
    simp
  let one : (regularShift C Q D ls ν n).obj := (1 : TensorProductAlgebra Q ls ν)
  refine ⟨(e ≫ H.hom i (i - 1)).hom.1 one, ?_⟩
  have h4 : (regularMul n c hc ≫ g).hom.1 one = c • z := by
    show (show TensorProductAlgebra Q ls ν from (1 : TensorProductAlgebra Q ls ν) * c) • z = c • z
    rw [one_mul]
  exact ((congrArg (fun q => q.hom.1 one) h3).symm.trans h4 :)

/-- A complex with cohomology in the degrees from `p` to `q` has a model with terms only
there. -/
theorem exists_model (K : Cplx C Q D ls ν) {p q : ℤ} (hpq : p ≤ q)
    (hlo : ∀ i, i < p → K.obj.ExactAt i) (hhi : ∀ i, q < i → K.obj.ExactAt i) :
    ∃ T : Cplx C Q D ls ν, (∀ i, i < p ∨ q < i → IsZero (T.obj.X i)) ∧
      Nonempty ((scaledQuasiIso C Q D ls ν).Q.obj K ≅ (scaledQuasiIso C Q D ls ν).Q.obj T) ∧
      ∀ i, Nonempty (K.obj.homology i ≅ T.obj.homology i) := by
  obtain ⟨N, hN⟩ := exists_forall_isZero_of_le K
  let T₁ : Cplx C Q D ls ν := ⟨K.obj.truncGE p, scaledComplexes_of_isZero _ p (max N (p + 1))
    fun i hi => hi.elim (fun hi => CochainComplex.isZero_of_isStrictlyGE _ p i hi)
      fun hi => (hN i (by omega)).of_iso (K.obj.truncGEXIso p i (by omega))⟩
  let π : K ⟶ T₁ := ObjectProperty.homMk (K.obj.πTruncGE p)
  have hπ : QuasiIso (K.obj.πTruncGE p) := quasiIso_πTruncGE_of_exactAt K.obj hlo
  have h₁ : ∀ i, Nonempty (K.obj.homology i ≅ T₁.obj.homology i) := fun i =>
    ⟨@asIso _ _ _ _ (homologyMap (K.obj.πTruncGE p) i)
      ((quasiIsoAt_iff_isIso_homologyMap _ i).1 (hπ.quasiIsoAt i))⟩
  have hLE : T₁.obj.IsLE q := by
    rw [CochainComplex.isLE_iff]
    intro i hi
    rw [exactAt_iff_isZero_homology]
    exact ((exactAt_iff_isZero_homology _ i).1 (hhi i hi)).of_iso (h₁ i).some.symm
  have hzero : ∀ i, i < p ∨ q < i → IsZero ((T₁.obj.truncLE q).X i) := fun i hi =>
    hi.elim (fun hi => (CochainComplex.isZero_of_isStrictlyGE T₁.obj p i hi).of_iso
        (T₁.obj.truncLEXIso q i (by omega)))
      fun hi => CochainComplex.isZero_of_isStrictlyLE _ q i hi
  let T : Cplx C Q D ls ν := ⟨T₁.obj.truncLE q, scaledComplexes_of_isZero _ p (q + 1)
    fun i hi => hzero i (by omega)⟩
  let ι : T ⟶ T₁ := ObjectProperty.homMk (T₁.obj.ιTruncLE q)
  have hι : QuasiIso (T₁.obj.ιTruncLE q) := inferInstance
  have : IsIso ((scaledQuasiIso C Q D ls ν).Q.map π) :=
    Localization.inverts _ (scaledQuasiIso C Q D ls ν) _ ((scaledQuasiIso_iff C Q D ls ν π).2 hπ)
  have : IsIso ((scaledQuasiIso C Q D ls ν).Q.map ι) :=
    Localization.inverts _ (scaledQuasiIso C Q D ls ν) _ ((scaledQuasiIso_iff C Q D ls ν ι).2 hι)
  exact ⟨T, hzero, ⟨asIso ((scaledQuasiIso C Q D ls ν).Q.map π) ≪≫
      (asIso ((scaledQuasiIso C Q D ls ν).Q.map ι)).symm⟩,
    fun i => ⟨(h₁ i).some ≪≫ (@asIso _ _ _ _ (homologyMap (T₁.obj.ιTruncLE q) i)
      ((quasiIsoAt_iff_isIso_homologyMap _ i).1 (hι.quasiIsoAt i))).symm⟩⟩

/-- In a complex in the degrees from `p` to `q` without maps to its negative shifts the maps from
the last cohomology to the shifts of the first vanish. -/
theorem homology_hom_eq_zero_of_rigid (T : Cplx C Q D ls ν) {p q : ℤ}
    (hT : ∀ i, i < p ∨ q < i → IsZero (T.obj.X i)) (a : ℤ)
    (h : ∀ f g : (scaledQuasiIso C Q D ls ν).Q.obj T ⟶
      (shift C Q D ls ν a (p - q)).obj ((scaledQuasiIso C Q D ls ν).Q.obj T), f = g)
    (φ : T.obj.homology q ⟶ (gradingShift C Q D ls ν (-a)).obj (T.obj.homology p)) : φ = 0 := by
  let G := gradingShift C Q D ls ν (-a)
  have hdq : T.obj.d q (q + 1) = 0 := (hT (q + 1) (Or.inr (by omega))).eq_of_tgt _ _
  have hdp : T.obj.d (p - 1) p = 0 := (hT (p - 1) (Or.inl (by omega))).eq_of_src _ _
  have := T.obj.isIso_homologyι q (q + 1) (by simp) hdq
  have := T.obj.isIso_homologyπ (p - 1) p (by simp) hdp
  let T' := (shiftComplex C Q D ls ν a (p - q)).obj T
  let j := CategoryTheory.inv (T.obj.homologyπ p) ≫ T.obj.iCycles p ≫
    (T.obj.XIsoOfEq (show p = q + (p - q) by omega)).hom
  let θ : T.obj.X q ⟶ T'.obj.X q :=
    T.obj.pOpcycles q ≫ CategoryTheory.inv (T.obj.homologyι q) ≫ φ ≫ G.map j
  have hj : ∀ i, G.map j ≫ T'.obj.d q i = 0 := fun i => by
    have hd : j ≫ ((p - q).negOnePow • T.obj.d (q + (p - q)) (i + (p - q))) = 0 := by
      simp [j]
    exact (G.map_comp _ _).symm.trans ((congrArg G.map hd).trans (G.map_zero _ _))
  let ψ : T ⟶ T' := ObjectProperty.homMk
    ((mkHomToSingle (T.obj.pOpcycles q) fun i _ => T.obj.d_pOpcycles i q) ≫
      mkHomFromSingle (CategoryTheory.inv (T.obj.homologyι q) ≫ φ ≫ G.map j) fun i _ =>
        (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (φ ≫ ·) (hj i)).trans comp_zero))).trans comp_zero))
  have hψ : ψ.hom.f q = θ := by
    show (mkHomToSingle _ _).f q ≫ (mkHomFromSingle _ _).f q = _
    rw [mkHomToSingle_f, mkHomFromSingle_f]
    simp [θ]
  have hH : homologyMap ψ.hom q = 0 := by
    refine (homologyMap_eq_of_Q_map_eq (h ((scaledQuasiIso C Q D ls ν).Q.map ψ)
      ((scaledQuasiIso C Q D ls ν).Q.map (0 : T ⟶ T'))) q).trans ?_
    exact homologyMap_zero _ _ _
  have hT' : T'.obj.d (q - 1) q = 0 :=
    (G.map_isZero (hT (q - 1 + (p - q)) (Or.inl (by omega)))).eq_of_src _ _
  have h0 : θ = 0 := hψ.symm.trans (f_eq_zero_of_homologyMap_eq_zero hdq hT' ψ.hom hH)
  have hm : Mono (G.map j) := inferInstance
  exact (cancel_mono (G.map j)).1 ((cancel_epi (CategoryTheory.inv (T.obj.homologyι q))).1
    ((cancel_epi (T.obj.pOpcycles q)).1 (h0.trans (by simp; rfl))))

/-- An object with cohomology in degrees bounded below, without nonzero maps to its negative
shifts and with maps between any two of its nonzero cohomology modules, is a module in one
degree. -/
theorem exists_iso_moduleAt_of_rigid (K : Cplx C Q D ls ν) (b : ℤ)
    (hlo : ∀ i, i < b → K.obj.ExactAt i)
    (hlink : ∀ p q, ¬ IsZero (K.obj.homology p) → ¬ IsZero (K.obj.homology q) →
      ∃ (a : ℤ) (φ : K.obj.homology q ⟶ (gradingShift C Q D ls ν (-a)).obj (K.obj.homology p)),
        φ ≠ 0)
    (h : ∀ a t : ℤ, t < 0 → ∀ f g : (scaledQuasiIso C Q D ls ν).Q.obj K ⟶
      (shift C Q D ls ν a t).obj ((scaledQuasiIso C Q D ls ν).Q.obj K), f = g) :
    ∃ (n : ℤ) (M : Mod C Q D ls ν), Nonempty ((scaledQuasiIso C Q D ls ν).Q.obj K ≅
      (scaledQuasiIso C Q D ls ν).Q.obj (moduleAt n M)) := by
  classical
  obtain ⟨N, hN⟩ := exists_forall_isZero_of_le K
  let S := (Finset.Ico b N).filter fun i => ¬ IsZero (K.obj.homology i)
  have hS : ∀ i, i ∉ S → K.obj.ExactAt i := fun i hi => by
    by_cases hb : i < b
    · exact hlo i hb
    by_cases hn : N ≤ i
    · exact ExactAt.of_isZero (hN i hn)
    · exact (exactAt_iff_isZero_homology _ i).2 (by_contra fun hne => hi (Finset.mem_filter.2
        ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, hne⟩))
  obtain ⟨p, q, hpq, hlo', hhi', hends⟩ : ∃ p q, p ≤ q ∧ (∀ i, i < p → i ∉ S) ∧
      (∀ i, q < i → i ∉ S) ∧ (p < q → p ∈ S ∧ q ∈ S) := by
    rcases S.eq_empty_or_nonempty with hne | hne
    · exact ⟨0, 0, le_rfl, by simp [hne], by simp [hne], fun h => absurd h (lt_irrefl 0)⟩
    · exact ⟨S.min' hne, S.max' hne, S.min'_le _ (S.max'_mem hne),
        fun i hi hmem => absurd (S.min'_le i hmem) (not_le.2 hi),
        fun i hi hmem => absurd (S.le_max' i hmem) (not_le.2 hi),
        fun _ => ⟨S.min'_mem hne, S.max'_mem hne⟩⟩
  obtain ⟨T, hT, ⟨e⟩, he⟩ := exists_model K hpq (fun i hi => hS i (hlo' i hi))
    fun i hi => hS i (hhi' i hi)
  rcases hpq.lt_or_eq with hlt | rfl
  · exfalso
    obtain ⟨hp, hq⟩ := hends hlt
    obtain ⟨a, φ, hφ⟩ := hlink p q (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2
    obtain ⟨ep⟩ := he p
    obtain ⟨eq'⟩ := he q
    let S' := shift C Q D ls ν a (p - q)
    have h0 : eq'.inv ≫ φ ≫ (gradingShift C Q D ls ν (-a)).map ep.hom = 0 :=
      homology_hom_eq_zero_of_rigid T hT a (fun f g => by
        have := h a (p - q) (by omega) (e.hom ≫ f ≫ S'.map e.inv) (e.hom ≫ g ≫ S'.map e.inv)
        rwa [cancel_epi, cancel_mono] at this) _
    exact hφ ((cancel_mono ((gradingShift C Q D ls ν (-a)).map ep.hom)).1
      (((cancel_epi eq'.inv).1 (h0.trans comp_zero.symm)).trans zero_comp.symm))
  · obtain ⟨e'⟩ := nonempty_iso_moduleAt T p fun i hi => hT i (by omega)
    exact ⟨p, _, ⟨e ≪≫ (scaledQuasiIso C Q D ls ν).Q.mapIso e'⟩⟩

/-- An element of degree zero that kills all the maps out of the shifts of the regular module in
degree `i` kills the cohomology in degree `i`. -/
theorem smul_homology_eq_zero (K : Cplx C Q D ls ν) (i : ℤ) (c : TensorProductAlgebra Q ls ν)
    (hc : c ∈ grading C Q D ls ν 0)
    (h : ∀ (n : ℤ) (φ : moduleAt i (regularShift C Q D ls ν n) ⟶ K),
      (scaledQuasiIso C Q D ls ν).Q.map (moduleAtMap i (regularMul n c hc) ≫ φ) =
        (scaledQuasiIso C Q D ls ν).Q.map 0)
    (x : (K.obj.homology i).obj) : c • x = 0 := by
  let F := TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν
  have := preservesHomology_forget C Q D ls ν
  have hπ : Epi (F.map (K.obj.homologyπ i)) := inferInstance
  obtain ⟨(u : (K.obj.cycles i).obj), rfl⟩ := (ModuleCat.epi_iff_surjective _).1 hπ x
  have hι : Mono (F.map (K.obj.iCycles i)) := inferInstance
  obtain ⟨S, hS⟩ := GradedModule.exists_sum_component (K.obj.cycles i).obj.isInternal u
  show c • (K.obj.homologyπ i).hom.1 u = 0
  rw [← hS, map_sum, Finset.smul_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  set v := GradedModule.component (K.obj.cycles i).obj.isInternal n u
  have hv : v ∈ (K.obj.cycles i).obj.deg n := GradedModule.component_mem _ n u
  obtain ⟨y, hy⟩ := exists_d_eq_smul K i n c hc (h n) ((K.obj.iCycles i).hom.1 v)
    ((K.obj.iCycles i).hom.2 n v hv) fun i' =>
      congrArg (fun m : K.obj.cycles i ⟶ K.obj.X i' => m.hom.1 v) (K.obj.iCycles_d i i')
  have hz : (K.obj.toCycles (i - 1) i).hom.1 y = c • v :=
    (ModuleCat.mono_iff_injective _).1 hι
      (((congrArg (fun m : K.obj.X (i - 1) ⟶ K.obj.X i => m.hom.1 y)
        (K.obj.toCycles_i (i - 1) i)).trans hy).trans (map_smul _ c v).symm)
  rw [← map_smul, ← hz]
  exact congrArg (fun m : K.obj.X (i - 1) ⟶ K.obj.homology i => m.hom.1 y)
    (K.obj.toCycles_comp_homologyπ (i - 1) i)

end FloerLinks.Webster

end
