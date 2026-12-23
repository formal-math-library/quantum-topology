/-
A right adjoint of a cup gives the module of its ends finite projective dimension.
-/
import Canon.Lemmas.FurtherTheory.Webster.CupUnit
import Canon.Lemmas.FloerLinks.Webster.Rigidity
import Canon.Lemmas.FloerLinks.Webster.ShiftCompose
import Canon.Lemmas.KhovanovStudies.WebsterCrossingAdjoint.Blocks
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Right adjoints of a cup and projective dimension

A cup over the empty row sends the ground field to the module `L_λ` of its ends, up to a shift. The
maps from the ground field in high cohomological degrees to a fixed object of the row above are all
equal, so if the cup has a right adjoint, the same holds for the maps from `L_λ` to a fixed object.
If `L_λ` has nonzero extensions in infinitely many degrees, placing the modules that it extends in
the degrees of one complex gives an object for which this fails.

## Main results

* `FurtherNotions.WebsterAdjoint.exists_cplx_ne`: the object, for a module of infinite projective
  dimension.
* `FurtherNotions.WebsterAdjoint.exists_hasProjectiveDimensionLT_of_adjunction`: a cup with a right
  adjoint has a module of finite projective dimension.
-/

universe u v w

open CategoryTheory Limits

noncomputable section

namespace FurtherNotions.WebsterAdjoint

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open FloerLinks.Webster
open ShortProofs.WebsterClass (moduleObject)

/-- A complex with one term is a retract of each complex without differentials with the same term in
that degree. -/
theorem exists_retract_of_isZero {𝒞 : Type*} [Category 𝒞] [HasZeroMorphisms 𝒞]
    {N M : CochainComplex 𝒞 ℤ} {p : ℤ} (hN : ∀ i, i ≠ p → IsZero (N.X i))
    (hM : ∀ i j, M.d i j = 0) (e : N.X p ≅ M.X p) :
    ∃ (ι : N ⟶ M) (π : M ⟶ N), ι ≫ π = 𝟙 N := by
  have hd : ∀ i j, N.d i j = 0 := fun i j => by
    by_cases hi : i = p
    · by_cases hj : j = p
      · exact N.shape i j fun h => by
          have : i + 1 = j := h
          omega
      · exact (hN j hj).eq_of_tgt _ _
    · exact (hN i hi).eq_of_src _ _
  refine ⟨⟨fun i => if h : i = p then
      (N.XIsoOfEq h).hom ≫ e.hom ≫ (M.XIsoOfEq h.symm).hom else 0, fun i j _ => by
        rw [hM, hd, comp_zero, zero_comp]⟩,
    ⟨fun i => if h : i = p then
      (M.XIsoOfEq h).hom ≫ e.inv ≫ (N.XIsoOfEq h.symm).hom else 0, fun i j _ => by
        rw [hM, hd, comp_zero, zero_comp]⟩, HomologicalComplex.hom_ext _ _ fun i => ?_⟩
  by_cases h : i = p
  · subst h
    simp
  · exact (hN i h).eq_of_src _ _

section Block

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

attribute [local instance] HasDerivedCategory.standard

/-- A map in the derived category of all complexes between two bounded ones comes from one of
`C↑`. -/
theorem exists_toFullDerived_map_eq {K L : Cplx C Q D ls ν} (a b : ℤ)
    (hK : ∀ i, i < a ∨ b < i → IsZero (K.obj.X i)) (hL : ∀ i < a, IsZero (L.obj.X i))
    (f : DerivedCategory.Q.obj K.obj ⟶ DerivedCategory.Q.obj L.obj) :
    ∃ g : (scaledQuasiIso C Q D ls ν).Q.obj K ⟶ (scaledQuasiIso C Q D ls ν).Q.obj L,
      (toFullDerived C Q D ls ν).map g = f := by
  have : K.obj.IsStrictlyGE a :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => hK i (Or.inl hi)
  have : K.obj.IsStrictlyLE b :=
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi => hK i (Or.inr hi)
  have : L.obj.IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff _ _).2 hL
  obtain ⟨X, _, _, s, hs, g, rfl⟩ :=
    DerivedCategory.right_fac_of_isStrictlyLE_of_isStrictlyGE a b f
  let X' : Cplx C Q D ls ν := ⟨X, scaledComplexes_of_isZero X a (b + 1) fun i hi => hi.elim
    (fun hi => CochainComplex.isZero_of_isStrictlyGE X a i hi)
    fun hi => CochainComplex.isZero_of_isStrictlyLE X b i (by omega)⟩
  let s' : X' ⟶ K := ObjectProperty.homMk s
  let g' : X' ⟶ L := ObjectProperty.homMk g
  have : IsIso ((scaledQuasiIso C Q D ls ν).Q.map s') :=
    Localization.inverts _ (scaledQuasiIso C Q D ls ν) _ ((scaledQuasiIso_iff C Q D ls ν s').2
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ s).1 hs))
  refine ⟨inv ((scaledQuasiIso C Q D ls ν).Q.map s') ≫ (scaledQuasiIso C Q D ls ν).Q.map g', ?_⟩
  rw [Functor.map_comp, Functor.map_inv]
  rfl

/-- A nonzero extension gives two different maps of the derived category of the block. -/
theorem exists_ne_of_ext_ne_zero [HasExt.{w} (Mod C Q D ls ν)] {X Y : Mod C Q D ls ν} {n : ℕ}
    {e : Abelian.Ext X Y n} (he : e ≠ 0) :
    ∃ f g : (scaledQuasiIso C Q D ls ν).Q.obj (moduleAt 0 X) ⟶
      (scaledQuasiIso C Q D ls ν).Q.obj (moduleAt (-n) Y), f ≠ g := by
  let s := ((DerivedCategory.singleFunctors (Mod C Q D ls ν)).shiftIso (n : ℤ) (-n) 0
    (by simp)).app Y
  have hX : ∀ i : ℤ, i < -n ∨ 0 < i → IsZero ((moduleAt 0 X).obj.X i) := fun i hi =>
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i (by omega)
  have hY : ∀ i : ℤ, i < -n → IsZero ((moduleAt (-n) Y).obj.X i) := fun i hi =>
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-n) _ i (by omega)
  obtain ⟨f, hf⟩ := exists_toFullDerived_map_eq (-n) 0 hX hY (e.hom ≫ s.hom)
  obtain ⟨g, hg⟩ := exists_toFullDerived_map_eq (-n) 0 hX hY 0
  refine ⟨f, g, fun h => he (Abelian.Ext.ext ?_)⟩
  rw [← cancel_mono s.hom, Abelian.Ext.zero_hom, Limits.zero_comp]
  exact hf.symm.trans ((congrArg _ h).trans hg)

/-- The shifts of a block are faithful. -/
theorem faithful_shift (b t : ℤ) : (shift C Q D ls ν b t).Faithful :=
  Functor.Faithful.of_comp_iso (derivedShiftAdd C Q D ls ν b t (-b) (-t) ≪≫
    eqToIso (by rw [add_neg_cancel, add_neg_cancel]) ≪≫ derivedShiftZero C Q D ls ν)

/-- A shift of the grading makes a complex of `C↑` vanish in all bidegrees `(i, j)` with
`D i + j ≤ 0`. -/
theorem exists_shiftComplex_deg_eq_bot (K : Cplx C Q D ls ν) (t : ℤ) :
    ∃ b : ℤ, ∀ i j : ℤ, D * i + j ≤ 0 →
      (((shiftComplex C Q D ls ν b t).obj K).obj.X i).obj.deg j = ⊥ := by
  obtain ⟨M, N, h⟩ := K.property
  refine ⟨M - D * t, fun i j hij => h (i + t) (j - -(M - D * t)) (Or.inr ?_)⟩
  rw [mul_add]
  omega

/-- **A module of infinite projective dimension has different maps to one object from shifts of
itself in arbitrarily high cohomological degrees.** -/
theorem exists_cplx_ne {L : Mod C Q D ls ν} (h : ∀ n, ¬HasProjectiveDimensionLT L n) :
    ∃ M : Cplx C Q D ls ν, ∀ N : ℤ, ∃ b t : ℤ, t ≤ N ∧
      ∃ f g : (shift C Q D ls ν b t).obj ((scaledQuasiIso C Q D ls ν).Q.obj (moduleAt 0 L)) ⟶
        (scaledQuasiIso C Q D ls ν).Q.obj M, f ≠ g := by
  let W := scaledQuasiIso C Q D ls ν
  have := HasExt.standard (Mod C Q D ls ν)
  have h₁ : ∀ m : ℕ, ∃ (n : ℕ) (Y : Mod C Q D ls ν)
      (f g : W.Q.obj (moduleAt 0 L) ⟶ W.Q.obj (moduleAt (-n) Y)), 2 * m ≤ n ∧ f ≠ g := fun m => by
    have h₂ := h (2 * m)
    rw [hasProjectiveDimensionLT_iff] at h₂
    push Not at h₂
    obtain ⟨n, hn, Y, e, he⟩ := h₂
    obtain ⟨f, g, hfg⟩ := exists_ne_of_ext_ne_zero he
    exact ⟨n, Y, f, g, hn, hfg⟩
  choose n Y f g hn hfg using h₁
  choose b hb using fun m : ℕ =>
    exists_shiftComplex_deg_eq_bot (moduleAt (-(n m : ℤ)) (Y m)) (m - n m)
  let T : ℕ → Cplx C Q D ls ν := fun m =>
    (shiftComplex C Q D ls ν (b m) (m - n m)).obj (moduleAt (-(n m : ℤ)) (Y m))
  have hT : ∀ (m : ℕ) (i : ℤ), i ≠ -m → IsZero ((T m).obj.X i) := fun m i hi =>
    (gradingShift C Q D ls ν _).map_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) _ _ _ fun
        (h : i + ((m : ℤ) - n m) = -(n m : ℤ)) => hi (by omega))
  let M : Cplx C Q D ls ν := ⟨CochainComplex.zeroDiff fun i => (T (-i).toNat).obj.X i, 0, 1,
    fun i j hij => hij.elim
      (fun hi => deg_eq_bot_of_isZero C Q D ls ν (hT _ i (by omega)) j) (hb _ i j)⟩
  refine ⟨M, fun N => ?_⟩
  let m := (-N).toNat
  obtain ⟨ι, π, hι⟩ := exists_retract_of_isZero (N := (T m).obj) (M := M.obj) (hT m)
    (fun _ _ => rfl) (eqToIso (by
      show _ = (T (- -(m : ℤ)).toNat).obj.X _
      rw [neg_neg, Int.toNat_natCast]))
  let ι' : T m ⟶ M := ObjectProperty.homMk ι
  let π' : M ⟶ T m := ObjectProperty.homMk π
  have hι' : W.Q.map ι' ≫ W.Q.map π' = 𝟙 _ := (W.Q.map_comp _ _).symm.trans
    ((congrArg W.Q.map (ObjectProperty.hom_ext _ hι)).trans (W.Q.map_id _))
  have := faithful_shift (C := C) (Q := Q) (D := D) (ls := ls) (ν := ν) (b m) (m - n m)
  refine ⟨b m, m - n m, by have := hn m; omega,
    (shift C Q D ls ν (b m) (m - n m)).map (f m) ≫ W.Q.map ι',
    (shift C Q D ls ν (b m) (m - n m)).map (g m) ≫ W.Q.map ι', fun he => hfg m ?_⟩
  have := IsSplitMono.mk' ⟨W.Q.map π', hι'⟩
  exact (shift C Q D ls ν (b m) (m - n m)).map_injective ((cancel_mono (W.Q.map ι')).1 he)

/-- Without black strands every module is projective. -/
theorem projective_mod_zero (M : Mod C Q D ls 0) : Projective M := by
  have : IsSemisimpleRing (TensorProductAlgebra Q ls 0) :=
    (RingEquiv.ofBijective (algebraMap k (TensorProductAlgebra Q ls 0))
      (TensorProductAlgebra.algebraMap_zero_bijective Q ls)).isSemisimpleRing
  exact (projective_mod_iff C Q D ls 0 M).2 (Module.projective_of_isSemisimpleRing _ _)

/-- The maps from the ground field in high cohomological degrees to an object are all equal. -/
theorem exists_forall_map_unitObj_eq [DecidableEq I] (X : Cat C Q D ls) :
    ∃ N : ℤ, ∀ b t : ℤ, t ≤ N → ∀ f g : (shiftAll C Q D ls b t).obj (unitObj C Q D ls) ⟶ X,
      f = g := by
  let W := scaledQuasiIso C Q D ls (0 : Multiset I)
  obtain ⟨K, hK⟩ := (Localization.Construction.objEquiv W).surjective (X 0)
  obtain ⟨N, hN⟩ := exists_forall_isZero_of_le K
  refine ⟨-N, fun b t ht f g => funext fun μ => ?_⟩
  by_cases hμ : μ = 0
  · subst hμ
    let V : Cplx C Q D ls 0 := ⟨_, scaledComplexes_unit C Q D ls⟩
    let U : Cplx C Q D ls 0 := (shiftComplex C Q D ls 0 b t).obj V
    have hV : W.Q.obj V = unitObj C Q D ls (0 : Multiset I) := by
      rw [unitObj, dif_pos rfl]
    let e : W.Q.obj U ≅ (shift C Q D ls 0 b t).obj (unitObj C Q D ls (0 : Multiset I)) :=
      (shift C Q D ls 0 b t).mapIso (eqToIso hV)
    let e' : X 0 ≅ W.Q.obj K := eqToIso hK.symm
    have key : ∀ φ : W.Q.obj U ⟶ W.Q.obj K, φ = W.Q.map 0 := fun φ => by
      obtain ⟨a, rfl⟩ := exists_map_eq_of_isProjectiveCplx (R := U)
        (fun i => projective_mod_zero _) φ
      refine congrArg _ (ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun i => ?_))
      by_cases hi : i + t = 0
      · exact (hN i (by omega)).eq_of_tgt _ _
      · refine IsZero.eq_of_src ((gradingShift C Q D ls 0 (-b)).map_isZero ?_) _ _
        show IsZero (if i + t = 0 then _ else GradedModuleCatB.fdZero k _)
        rw [if_neg hi]
        exact isZero_of_deg_eq_bot C Q D ls 0 _ fun _ => rfl
    have h₁ := (key (e.hom ≫ f 0 ≫ e'.hom)).trans (key (e.hom ≫ g 0 ≫ e'.hom)).symm
    exact (cancel_mono e'.hom).1 ((cancel_epi e.hom).1 h₁)
  · exact (isZero_shift C Q D ls μ b t (isZero_unitObj C Q D ls hμ)).eq_of_src _ _

/-- The object of a module is the module in degree `0` of its block. -/
theorem nonempty_moduleObject_iso [DecidableEq I] (M : Mod C Q D ls ν) :
    Nonempty (moduleObject C Q D ls M ν ≅ (scaledQuasiIso C Q D ls ν).Q.obj (moduleAt 0 M)) := by
  rw [moduleObject, Function.update_self]
  refine (FurtherTheory.WebsterCups.nonempty_iso_of_d_eq_zero (fun _ _ => rfl)
    (fun _ _ => HomologicalComplex.single_obj_d _ _ _ _ _) fun p => ?_).map
      (scaledQuasiIso C Q D ls ν).Q.mapIso
  by_cases hp : p = 0
  · subst hp
    exact ⟨(HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).symm⟩
  · refine ⟨IsZero.iso ?_ (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp)⟩
    show IsZero (if p = 0 then _ else GradedModuleCatB.fdZero k _)
    rw [if_neg hp]
    exact isZero_of_deg_eq_bot C Q D ls ν _ fun _ => rfl

end Block

section Cup

variable {I : Type u} [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {w : List I} {lam mu : I → ℕ}

/-- The functor of a cup over the empty row is exact and graded. -/
theorem isExactGraded_of_isCup
    {Φ : Cat C Q D (![lam, mu] ∘ gapSkip (0 : Fin 1)) ⥤ Cat C Q D ![lam, mu]}
    (h : IsCup C D Q w ![lam, mu] (0 : Fin 1) Φ) : IsExactGraded C Q D Φ := by
  refine isExactGraded_isCup (fun ν => ?_) h
  obtain ⟨K, hK, -⟩ := h.1 ν
  refine ⟨K, hK, isBlockExactGraded_of_isDerivedTensor C Q D ?_ _ hK⟩
  have : IsSemisimpleRing (TensorProductAlgebra Q (![lam, mu] ∘ gapSkip (0 : Fin 1)) ν) := by
    rcases eq_or_ne ν 0 with rfl | hν
    · exact (RingEquiv.ofBijective (algebraMap k (TensorProductAlgebra Q _ 0))
        (TensorProductAlgebra.algebraMap_zero_bijective Q _)).isSemisimpleRing
    · have := TensorProductAlgebra.subsingleton_of_no_red Q
        (![lam, mu] ∘ gapSkip (0 : Fin 1)) hν
      infer_instance
  exact hasUpperResolutions_of_hasProjectiveDimensionLT C Q D _ ν 0 fun M =>
    projective_iff_hasProjectiveDimensionLT_one.1
      ((IsProjective.iff_projective _).1 (Module.projective_of_isSemisimpleRing _ _))

/-- **A cup over the empty row with a right adjoint has a module of finite projective
dimension.** -/
theorem exists_hasProjectiveDimensionLT_of_adjunction
    {Φ : Cat C Q D (![lam, mu] ∘ gapSkip (0 : Fin 1)) ⥤ Cat C Q D ![lam, mu]}
    (h : IsCup C D Q w ![lam, mu] (0 : Fin 1) Φ)
    {R : Cat C Q D ![lam, mu] ⥤ Cat C Q D (![lam, mu] ∘ gapSkip (0 : Fin 1))} (a : Φ ⊣ R) :
    ∃ n, HasProjectiveDimensionLT (pairObj C D Q w lam mu) n := by
  by_contra! hL
  obtain ⟨M, hM⟩ := exists_cplx_ne hL
  let c := zeroObj C Q D ![lam, mu]
  have hc : ∀ ν, IsZero (c ν) := isZero_zeroObj C Q D _
  let X := (insertFactor c (content C w lam)).obj ((scaledQuasiIso C Q D ![lam, mu] _).Q.obj M)
  obtain ⟨N, hN⟩ := exists_forall_map_unitObj_eq (R.obj X)
  let b₀ : ℤ := D * twoRho C w lam
  let t₀ : ℤ := -(twoRhoCheck C w lam : ℤ)
  obtain ⟨b, t, ht, f, g, hfg⟩ := hM (N + t₀)
  refine hfg ?_
  obtain ⟨e⟩ := FurtherTheory.WebsterCups.nonempty_iso_isCup_unitObj C D Q w h
  obtain ⟨s⟩ := classOf_eq_iff.1 ((classOf_comp _ _).symm.trans
    ((classOf_shiftAll_natural (isExactGraded_of_isCup h) (b - b₀) (t - t₀)).trans
      (classOf_comp _ _)))
  let E : Φ.obj ((shiftAll C Q D _ (b - b₀) (t - t₀)).obj (unitObj C Q D _)) ≅
      (shiftAll C Q D ![lam, mu] b t).obj
        (moduleObject C Q D ![lam, mu] (pairObj C D Q w lam mu)) :=
    s.app _ ≪≫ (shiftAll C Q D ![lam, mu] (b - b₀) (t - t₀)).mapIso e ≪≫
      (shiftAllAdd C Q D ![lam, mu] b₀ t₀ (b - b₀) (t - t₀)).app _ ≪≫
        eqToIso (by rw [add_sub_cancel, add_sub_cancel])
  have key : ∀ φ ψ : (shiftAll C Q D ![lam, mu] b t).obj
      (moduleObject C Q D ![lam, mu] (pairObj C D Q w lam mu)) ⟶ X,
      φ = ψ := fun φ ψ => (cancel_epi E.hom).1
    ((a.homEquiv _ _).injective (hN _ _ (by omega) _ _))
  obtain ⟨i⟩ := nonempty_moduleObject_iso (pairObj C D Q w lam mu)
  exact (cancel_epi ((shift C Q D ![lam, mu] (content C w lam) b t).mapIso i).hom).1
    ((KhovanovStudies.WebsterCrossingAdjoint.homToInsert c hc _ _ _).injective (key _ _))

end Cup

end FurtherNotions.WebsterAdjoint
