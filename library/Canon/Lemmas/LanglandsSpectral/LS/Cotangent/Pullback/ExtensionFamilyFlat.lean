import Canon.Lemmas.DerivedGeometry.FlatDescent.PushoutBaseChange
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.ExtensionDegrees
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.ExtensionSplitting

/-!
# The family of extensions by complexes is flat

Over a field a complex splits off one without differential, whose extensions have in each degree
the homology of a split extension.  So the family of extensions by complexes sends maps to
pushouts on `H₀` and flat maps to flat maps.

## Main results

* `LanglandsSpectral.isPushout_extensionUnit`, `LanglandsSpectral.isFlatMap_extensionFamily`.
-/

universe u

open CategoryTheory Limits TrivSqZeroExt CommDGAlgCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

/-- A base change along one side of a pushout square of rings is one along the other. -/
theorem isSemilinearBaseChange_of_isPushout_symm {R S A B : Type u} [CommRing R]
    [CommRing S] [CommRing A] [CommRing B] {α : R →+* S} {ρ : R →+* A} {v : S →+* B} {β : A →+* B}
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N] [Module R M]
    [Module S N] (hM : ∀ (r : R) (m : M), r • m = ρ r • m) (hN : ∀ (s : S) (x : N), s • x = v s • x)
    (h : IsPushout (CommRingCat.ofHom α) (CommRingCat.ofHom ρ) (CommRingCat.ofHom v)
      (CommRingCat.ofHom β))
    {g : M →ₛₗ[β] N} (g' : M →ₛₗ[α] N) (hg : g'.IsSemilinearBaseChange) (hg' : ∀ m, g' m = g m) :
    g.IsSemilinearBaseChange := by
  let := α.toAlgebra
  let := ρ.toAlgebra
  let := v.toAlgebra
  let := β.toAlgebra
  let := (β.comp ρ).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun r =>
    (ConcreteCategory.congr_hom h.w r).symm
  have : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun r m => (hM r m).symm
  have : Algebra.IsPushout R S A B := CommRingCat.isPushout_iff_isPushout.1 h
  rw [LinearMap.isSemilinearBaseChange_iff] at hg ⊢
  let e := (Algebra.IsPushout.cancelBaseChange R S A B M).symm
  refine (Function.Bijective.of_comp_iff g.tensorLift e.bijective).1
    ((congrArg Function.Bijective (funext fun x => ?_)).mp hg)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s m =>
    simp only [Function.comp_apply]
    rw [Algebra.IsPushout.cancelBaseChange_symm_tmul]
    show s • g' m = v s • g m
    rw [hg', hN]
  | add x y hx hy => simp only [Function.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]

/-- Base change passes along semilinear comparisons bijective on the modules over a pushout square
of rings. -/
theorem isSemilinearBaseChange_of_isPushout_comparison {R S A B : Type u} [CommRing R]
    [CommRing S] [CommRing A] [CommRing B] {α : R →+* S} {ρ : R →+* A} {v : S →+* B} {β : A →+* B}
    {M N M' N' : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
    [Module R M] [Module S N] [Module A M'] [Module B N']
    (h : IsPushout (CommRingCat.ofHom α) (CommRingCat.ofHom ρ) (CommRingCat.ofHom v)
      (CommRingCat.ofHom β))
    {f : M →ₛₗ[α] N} {g : M' →ₛₗ[β] N'} (eM : M →ₛₗ[ρ] M') (eN : N →ₛₗ[v] N')
    (hM : Function.Surjective eM) (hN : Function.Bijective eN)
    (hsq : ∀ m, eN (f m) = g (eM m)) (hf : f.IsSemilinearBaseChange) :
    g.IsSemilinearBaseChange := by
  let := Module.compHom M' ρ
  let := Module.compHom N' v
  let g' : M' →ₛₗ[α] N' :=
    { toFun := g
      map_add' := map_add g
      map_smul' := fun r m => (g.map_smulₛₗ (ρ r) m).trans
        (congrArg (· • g m) (ConcreteCategory.congr_hom h.w r).symm) }
  exact isSemilinearBaseChange_of_isPushout_symm (fun _ _ => rfl) (fun _ _ => rfl) h g'
    (hf.of_equiv g' (RingHom.id R) (RingHom.id S) eM.toAddMonoidHom eN.toAddMonoidHom
      Function.surjective_id hM hN (fun _ => rfl) eM.map_smulₛₗ eN.map_smulₛₗ hsq) fun _ => rfl

section Comparison

variable {k : Type u} [CommRing k] {P P' Q Q' : CommDGAlgCat.{u} k} {F : P ⟶ P'} {G : Q ⟶ Q'}
  {i : P ⟶ Q} {i' : P' ⟶ Q'}

/-- Base change in a degree moves along comparisons bijective in that degree over a pushout on
`H₀`. -/
theorem isSemilinearBaseChange_homologyModuleMap_of_isPushout (w : F ≫ i' = i ≫ G)
    (hP : IsPushout (zeroRingMap i) (zeroRingMap F) (zeroRingMap G) (zeroRingMap i')) (q : ℤ)
    (hi : Function.Bijective (homologyModuleMap i q))
    (hi' : Function.Bijective (homologyModuleMap i' q))
    (hF : (homologyModuleMap F q).IsSemilinearBaseChange) :
    (homologyModuleMap G q).IsSemilinearBaseChange :=
  isSemilinearBaseChange_of_isPushout_comparison hP.flip (homologyModuleMap i q)
    (homologyModuleMap i' q) hi.2 hi' (fun m => homologyModuleMap_square w q m) hF

end Comparison

section Zero

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K]
  {S₀ : StrictSemifree k} (e : S₀.obj.zeroHomology ≃ₐ[k] K)
  {H : ChainComplex (ModuleCat.{u} K) ℕ} (hH : ∀ i j, H.d i j = 0) {c c' : Under S₀} (f : c ⟶ c')

/-- The inclusions of degrees are natural. -/
theorem underShiftNat_degreeIncl (q : ℕ) :
    underShiftNat e (H.X q) f q ≫ degreeIncl (underZeroMap e c') hH q =
      degreeIncl (underZeroMap e c) hH q ≫ underExtensionMap e H f :=
  degreeIncl_natural hH q _ _

/-- The units factor through the units of the degrees. -/
theorem splitUnitApp_degreeIncl (q : ℕ) (c : Under S₀) :
    splitUnitApp e (H.X q) q c ≫ degreeIncl (underZeroMap e c) hH q =
      underExtensionUnit e H c :=
  hom_ext_apply fun _ => TrivSqZeroExt.ext
    ((fst_degreeInclAlgHom q _).trans ((fst_inl _ _).trans (fst_inl _ _).symm))
    ((snd_degreeInclAlgHom q _).trans ((congrArg _ (snd_inl _ _)).trans
      ((map_zero _).trans (snd_inl _ _).symm)))

/-- The units of split extensions give pushouts on `H₀`. -/
theorem isPushout_splitUnitApp (N : Type u) [AddCommGroup N] [Module K N] (q : ℕ) :
    IsPushout (zeroRingMap (splitUnitApp e N q c)) (zeroRingMap f.right.hom)
      (zeroRingMap (underShiftNat e N f q)) (zeroRingMap (splitUnitApp e N q c')) := by
  have hw : f.right.hom ≫ splitUnitApp e N q c' = splitUnitApp e N q c ≫ underShiftNat e N f q :=
    (splitUnit e N q).naturality f
  by_cases hq : (q : ℤ) = 0
  · let i : CommRingCat.of c.right.obj.zeroHomology ≅ zeroRing c.right.obj :=
      (zeroClassEquiv c.right.obj).toCommRingCatIso
    let i' : CommRingCat.of c'.right.obj.zeroHomology ≅ zeroRing c'.right.obj :=
      (zeroClassEquiv c'.right.obj).toCommRingCatIso
    refine (isPushout_shiftZeroClass _ (underModuleMap e N f) (ExtendedModule.map_smul _ _)
      (ExtendedModule.isSemilinearBaseChange_map _ _) hq).of_iso i (Iso.refl _) i' (Iso.refl _)
      ?_ ?_ ?_ ?_
    · exact CommRingCat.hom_ext (RingHom.ext fun r =>
        (homologyZeroMap_splitUnitApp e N q c r).symm)
    · exact CommRingCat.hom_ext (RingHom.ext fun r =>
        zeroClassEquiv_zeroHomologyMap f.right.hom r)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact CommRingCat.hom_ext (RingHom.ext fun r =>
        (homologyZeroMap_splitUnitApp e N q c' r).symm)
  · exact CellExtension.isPushout_zeroRingMap_of_bijective hw.symm
      (bijective_splitUnitApp e N q hq c) (bijective_splitUnitApp e N q hq c')

include hH in
/-- The extensions by a complex without differential give pushouts on `H₀`. -/
theorem isPushout_underExtensionUnit_of_zero :
    IsPushout (zeroRingMap (underExtensionUnit e H c)) (zeroRingMap f.right.hom)
      (zeroRingMap (underExtensionMap e H f)) (zeroRingMap (underExtensionUnit e H c')) := by
  rw [← splitUnitApp_degreeIncl e hH 0 c, ← splitUnitApp_degreeIncl e hH 0 c', zeroRingMap_comp,
    zeroRingMap_comp]
  exact (isPushout_splitUnitApp e f (H.X 0) 0).paste_horiz
    (CellExtension.isPushout_zeroRingMap_of_bijective (underShiftNat_degreeIncl e hH f 0).symm
      (bijective_homologyZeroMap_degreeIncl hH) (bijective_homologyZeroMap_degreeIncl hH))

include hH in
/-- The extensions by a complex without differential keep flat maps flat. -/
theorem isFlatMap_underExtensionMap_of_zero (hf : IsFlatMap f.right.hom) :
    IsFlatMap (underExtensionMap e H f) := by
  refine ⟨MorphismProperty.of_isPushout (P := CommRingCat.flat)
    (isPushout_underExtensionUnit_of_zero e hH f) hf.1, fun n => ?_⟩
  rcases Int.lt_or_le n 0 with hn | hn
  · have := subsingleton_homologyModule (A := underExtension e H c) fun a ha =>
      (Submodule.eq_bot_iff _).1 (complexExtension_connective k _ n hn) a ha
    have := subsingleton_homologyModule (A := underExtension e H c') fun a ha =>
      (Submodule.eq_bot_iff _).1 (complexExtension_connective k _ n hn) a ha
    exact LinearMap.isSemilinearBaseChange_of_subsingleton _
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have hP := isPushout_underExtensionUnit_of_zero e hH f
  rw [← splitUnitApp_degreeIncl e hH q c, ← splitUnitApp_degreeIncl e hH q c', zeroRingMap_comp,
    zeroRingMap_comp] at hP
  have w := underShiftNat_degreeIncl e hH f q
  exact isSemilinearBaseChange_homologyModuleMap_of_isPushout w
    (hP.of_left (((zeroRingMap_comp _ _).symm.trans (congrArg zeroRingMap w.symm)).trans
      (zeroRingMap_comp _ _)) (isPushout_splitUnitApp e f (H.X q) q))
    (q : ℤ) (bijective_homologyModuleMap_degreeIncl hH q)
    (bijective_homologyModuleMap_degreeIncl hH q)
    ((isFlatMap_underShiftNat e (H.X q) f hf q).2 q)

end Zero

variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]
  {S₀ : StrictSemifree k} (e : S₀.obj.zeroHomology ≃ₐ[k] K)
  (C : ChainComplex (ModuleCat.{u} K) ℕ) {c c' : Under S₀} (f : c ⟶ c')

/-- A complex receives a complex without differential by natural comparisons. -/
theorem exists_underExtension_comparison :
    ∃ (H : ChainComplex (ModuleCat.{u} K) ℕ) (_ : ∀ i j, H.d i j = 0)
      (κ : ∀ c : Under S₀, underExtension e H c ⟶ underExtension e C c),
      (∀ c, IsHomologyBijective (κ c)) ∧
        (∀ c, underExtensionUnit e H c ≫ κ c = underExtensionUnit e C c) ∧
          ∀ {c c' : Under S₀} (f : c ⟶ c'),
            underExtensionMap e H f ≫ κ c' = κ c ≫ underExtensionMap e C f := by
  obtain ⟨H, ι, π, h, hzero, hπι, hπd, hsum⟩ := exists_zero_differential_splitting C
  refine ⟨H, hzero,
    fun c => (complexExtensionFunctor k).map ((extendComplexes (underZeroMap e c)).map ι),
    fun c => isHomologyBijective_extended_of_splitting _ ι π h hzero hπι hπd hsum,
    fun c => underExtensionUnit_comp e ι c, fun {c c'} f => ?_⟩
  exact ((extendedSquaresMap (ComposableArrows.mk₁ ι) (zeroHomologyMap f.right.hom)
    (zeroHomologyMap_comp_underZeroMap f)).naturality
      (homOfLE (Fin.zero_le (1 : Fin 2)))).symm

/-- The extensions by a complex give pushouts on `H₀`. -/
theorem isPushout_underExtensionUnit :
    IsPushout (zeroRingMap (underExtensionUnit e C c)) (zeroRingMap f.right.hom)
      (zeroRingMap (underExtensionMap e C f)) (zeroRingMap (underExtensionUnit e C c')) := by
  obtain ⟨H, hH, κ, hκ, hu, hn⟩ := exists_underExtension_comparison e C
  rw [← hu c, ← hu c', zeroRingMap_comp, zeroRingMap_comp]
  exact (isPushout_underExtensionUnit_of_zero e hH f).paste_horiz
    (CellExtension.isPushout_zeroRingMap_of_bijective (hn f).symm
      (bijective_homologyZeroMap_of_isHomologyBijective (hκ c))
      (bijective_homologyZeroMap_of_isHomologyBijective (hκ c')))

/-- The extensions by a complex keep flat maps flat. -/
theorem isFlatMap_underExtensionMap (hf : IsFlatMap f.right.hom) :
    IsFlatMap (underExtensionMap e C f) := by
  obtain ⟨H, hH, κ, hκ, -, hn⟩ := exists_underExtension_comparison e C
  exact isFlatMap_of_square (hn f) (bijective_homologyZeroMap_of_isHomologyBijective (hκ c))
    (bijective_homologyZeroMap_of_isHomologyBijective (hκ c'))
    (fun q => Or.inr ⟨q, homologyModuleMap (κ c) q, homologyModuleMap (κ c') q,
      bijective_homologyModuleMap_of_isHomologyBijective (hκ c) q,
      bijective_homologyModuleMap_of_isHomologyBijective (hκ c') q,
      fun x => homologyModuleMap_square (hn f) q x⟩)
    (isFlatMap_underExtensionMap_of_zero e hH f hf)

variable {J : Type} [SmallCategory J] (D : WithInitial J ⥤ ChainComplex (ModuleCat.{u} K) ℕ)

/-- **Flat maps give pushouts on `H₀` at every level of the family.** -/
theorem isPushout_extensionUnit (l : WithInitial J) :
    IsPushout (zeroRingMap ((levelUnit (extensionUnit e D) l).app c)) (zeroRingMap f.right.hom)
      (zeroRingMap (((extensionFamily e D).flip.obj l).map f))
      (zeroRingMap ((levelUnit (extensionUnit e D) l).app c')) := by
  rw [levelUnit_extensionUnit, levelUnit_extensionUnit]
  exact isPushout_underExtensionUnit e (D.obj l) f

/-- **The levels of the family keep flat maps flat.** -/
theorem isFlatMap_extensionFamily (l : WithInitial J) (hf : IsFlatMap f.right.hom) :
    IsFlatMap (((extensionFamily e D).flip.obj l).map f) :=
  isFlatMap_underExtensionMap e (D.obj l) f hf

end LanglandsSpectral

end
