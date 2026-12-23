import Canon.Lemmas.ClassicalLanglands.DModule.InjectiveSections
import Canon.Lemmas.ClassicalLanglands.SixOperations.CechResolution
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageRestrictionKInjective
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamStalk
import Canon.Lemmas.LanglandsSatake.Kunneth.KilledSections
import Canon.Lemmas.LanglandsSatake.Kunneth.SurjectiveKernels
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Extensions from affine opens of a chart are adapted to homomorphisms out of the bimodule

Let `T` be a bimodule along `f : X ⟶ Y`, `X` a scheme with the ring of differential operators,
`D` an open meeting every affine open in an affine one and `M` a quasi-coherent module. Suppose
that every point of `Y` has small neighbourhoods `V` with `D ⊓ f⁻¹V` affine and inside an open on
which `T` is presented by commuting sections `a`, locally regular on the right, each surjective
on the common kernel of those before it in the sections of `M` over `D ⊓ f⁻¹V`. Then the
extension of `M` from `D` has an injective resolution that `Hom(T, -)` keeps exact in positive
degrees.

## Main results

* `LanglandsSatake.exists_resolution_extendFromOpen`
* `LanglandsSatake.exists_adapted_resolution_extendFromOpen`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands ClassicalLanglands.SixOperations
  ClassicalLanglands.SixOperations.SheafRightQuotient

namespace LanglandsSatake

/-- An injective resolution of an isomorphic object gives one with the same cocomplex. -/
theorem exists_injectiveResolution_of_iso {C : Type*} [Category C] [Abelian C] {M M' : C}
    (e : M ≅ M') {p : CochainComplex C ℕ → Prop} (h : ∃ R : InjectiveResolution M', p R.cocomplex) :
    ∃ R : InjectiveResolution M, p R.cocomplex := by
  obtain ⟨R, hR⟩ := h
  exact ⟨{ cocomplex := R.cocomplex
           injective := R.injective
           ι := (CochainComplex.single₀ _).map e.hom ≫ R.ι
           quasiIso := inferInstance }, hR⟩

section

variable {X : TopCat.{u}} (D : Opens X) (S : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The extension from an open keeps injective objects. -/
theorem injective_extendFromOpen (I : SheafOfModules.{u} S) [Injective I] :
    Injective ((extendFromOpen D S).obj I) := by
  have : Injective ((restrictModules D S).obj I) :=
    (extendByZeroModulesAdjunction D S).map_injective I inferInstance
  exact Injective.of_iso ((restrictDirectImageIso D S).app I)
    ((restrictModulesAdjunction D S).map_injective _ this)

end

section

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f S.obj R.obj)

/-- If a homomorphism dies under a map of modules, so does the value at `e` of its restriction. -/
theorem app_evalExtended_eq_zero {U D : Opens X} (e : T.carrier.obj (op U))
    {N N' : SheafOfModules.{u} S} (g : N ⟶ N') {V V' : Opens Y} (h : V' ≤ V)
    (hV' : D ⊓ (Opens.map f).obj V' ≤ U) (φ : T.homSections ((extendFromOpen D S).obj N).val V)
    (hφ : ((T.sheafHom.map ((extendFromOpen D S).map g)).val.app (op V)).hom φ = 0) :
    (g.val.app (op (D ⊓ (Opens.map f).obj V'))).hom
      (evalExtended T e N hV' (T.homRestrict _ (homOfLE h) φ)) = 0 := by
  refine (evalExtended_map T e N hV' g (T.homRestrict _ (homOfLE h) φ)).symm.trans ?_
  refine (congrArg (evalExtended T e N' hV') ?_).trans (map_zero _)
  exact (congrArg (T.homRestrict _ (homOfLE h)) hφ).trans (map_zero _)

end

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} (D : X.left.Opens)
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- The augmentation of an injective resolution is a monomorphism onto the first kernel. -/
theorem exists_augmentation (R : InjectiveResolution M) :
    ∃ (ε : M ⟶ R.cocomplex.X 0) (_ : Mono ε) (w : ε ≫ R.cocomplex.d 0 1 = 0),
      (ShortComplex.mk ε _ w).Exact :=
  ⟨R.ι.f 0, inferInstanceAs (Mono (R.ι.f 0)), R.ι_f_zero_comp_complex_d, R.exact₀⟩

/-- The extension of the augmentation is a monomorphism. -/
theorem mono_map_extendFromOpen {M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (ε : M ⟶ M') [Mono ε] : Mono ((extendFromOpen D (differentialOperatorSheaf X)).map ε) := by
  have : PreservesLimitsOfSize.{0, 0} (directImageModules D (differentialOperatorSheaf X)) :=
    (restrictModulesAdjunction D _).rightAdjoint_preservesLimits
  rw [← NatIso.naturality_1 (restrictDirectImageIso D _) ε]
  infer_instance

/-- The extension keeps the first kernel of a resolution. -/
theorem exact_map_extendFromOpen_zero
    {M₀ M₁ : SheafOfModules.{u} (differentialOperatorSheaf X)} (ε : M ⟶ M₀) [Mono ε] (g : M₀ ⟶ M₁)
    (w : ε ≫ g = 0) (h : (ShortComplex.mk ε g w).Exact) :
    ((ShortComplex.mk ε g w).map (extendFromOpen D (differentialOperatorSheaf X))).Exact := by
  refine exact_of_locally_exact _ fun W s hs x hx => ?_
  obtain ⟨V, hV, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset hx
  obtain ⟨t, ht⟩ := (ShortComplex.ab_exact_iff _).1
    (h.map_of_mono_of_preservesKernel (sectionsAt (D ⊓ V)) ‹Mono ε› inferInstance)
    (resHom M₀ (inf_le_inf_left D hVW) s)
    ((PresheafOfModules.naturality_apply g.val (homOfLE (inf_le_inf_left D hVW)).op s).trans
      ((congrArg _ hs).trans (map_zero _)))
  exact ⟨V, hVW, hxV, t, ht⟩

/-- The extension keeps an injective resolution of a quasi-coherent module exact, if the open
meets every affine open in an affine one. -/
theorem exact_map_extendFromOpen_succ (hD : ∀ W : X.left.Opens, IsAffineOpen W →
      IsAffineOpen (D ⊓ W)) (hM : isQuasicoherentDModule X M) (R : InjectiveResolution M) (n : ℕ) :
    ((ShortComplex.mk _ _ (R.cocomplex.d_comp_d n (n + 1) (n + 1 + 1))).map
      (extendFromOpen D (differentialOperatorSheaf X))).Exact := by
  obtain ⟨ε, _, w, hε⟩ := exists_augmentation R
  refine exact_of_locally_exact _ fun W s hs x hx => ?_
  obtain ⟨V, hV, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset hx
  obtain ⟨t, ht⟩ := exists_app_d_eq_of_injective hM R.cocomplex (fun m => R.injective m)
    ε w hε (fun m => R.exact_succ m) (hD V hV) n
    (resHom (R.cocomplex.X (n + 1)) (inf_le_inf_left D hVW) s)
    ((PresheafOfModules.naturality_apply (R.cocomplex.d (n + 1) (n + 1 + 1)).val
      (homOfLE (inf_le_inf_left D hVW)).op s).trans ((congrArg _ hs).trans (map_zero _)))
  exact ⟨V, hVW, hxV, t, ht⟩

/-- The extension of an injective resolution of a quasi-coherent module is one of the extension,
if the open meets every affine open in an affine one. -/
theorem exists_resolution_extendFromOpen (hD : ∀ W : X.left.Opens, IsAffineOpen W →
      IsAffineOpen (D ⊓ W)) (hM : isQuasicoherentDModule X M) (R : InjectiveResolution M) :
    ∃ R' : InjectiveResolution ((extendFromOpen D (differentialOperatorSheaf X)).obj M),
      R'.cocomplex =
        ((extendFromOpen D (differentialOperatorSheaf X)).mapHomologicalComplex _).obj
          R.cocomplex := by
  let E := extendFromOpen D (differentialOperatorSheaf X)
  let K := (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
  obtain ⟨ε, _, w, hε⟩ := exists_augmentation R
  have w' : E.map ε ≫ K.d 0 1 = 0 := ((ShortComplex.mk ε _ w).map E).zero
  have hmono : Mono (E.map ε) := mono_map_extendFromOpen D ε
  have h₀ : (ShortComplex.mk (E.map ε) (K.d 0 1) w').Exact :=
    exact_map_extendFromOpen_zero D ε _ w hε
  refine ⟨{ cocomplex := K
            injective := fun n => injective_extendFromOpen D _ (R.cocomplex.X n)
            ι := (CochainComplex.fromSingle₀Equiv K (E.obj M)).symm ⟨E.map ε, w'⟩
            quasiIso := ⟨fun n => ?_⟩ }, rfl⟩
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    rotate_left
    · rfl
    · rfl
    · exact K.shape 0 0 (by simp)
    refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 ⟨h₀, hmono⟩
    exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp; rfl) (by simp; rfl)
  | succ n =>
    rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _),
      HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
    exact exact_map_extendFromOpen_succ D hD hM R n

variable {Y : TopCat.{u}} {f : X.left.toPresheafedSpace.carrier ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (T : RelativeBimodule f (differentialOperatorSheaf X).obj S.obj)
  (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf)
  {d : ℕ}

include hT in
/-- **Adapted extensions.** The extension from `D` has an injective resolution that `Hom(T, -)`
keeps exact in positive degrees. -/
theorem exists_adapted_resolution_extendFromOpen
    (hD : ∀ W : X.left.Opens, IsAffineOpen W → IsAffineOpen (D ⊓ W))
    (hM : isQuasicoherentDModule X M)
    (hsurj : ∀ (V : Opens Y), ∀ y ∈ V, ∃ V' ≤ V, y ∈ V' ∧
      IsAffineOpen (D ⊓ (Opens.map f).obj V' : X.left.Opens) ∧
      ∃ (U : X.left.Opens) (e : T.carrier.obj (op U))
        (a : Fin d → (differentialOperatorSheaf X).obj.obj (op U))
        (hU : D ⊓ (Opens.map f).obj V' ≤ U), IsPresentedBy (T.overInverseImage hT) e a ∧
          (∀ i i', Commute (a i) (a i')) ∧
          IsLocallyRightRegular (differentialOperatorSheaf X) a ∧
          SurjectiveBelow (resElts (differentialOperatorSheaf X) a hU)
            (M.val.obj (op (D ⊓ (Opens.map f).obj V')))) :
    ∃ R' : InjectiveResolution ((extendFromOpen D (differentialOperatorSheaf X)).obj M),
      ∀ n, ((T.sheafHom.mapHomologicalComplex (ComplexShape.up ℕ)).obj R'.cocomplex).ExactAt
        (n + 1) := by
  obtain ⟨R⟩ : Nonempty (InjectiveResolution M) :=
    have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
    ⟨InjectiveResolution.of M⟩
  obtain ⟨R', hR'⟩ := exists_resolution_extendFromOpen D hD hM R
  obtain ⟨ε, _, w, hε⟩ := exists_augmentation R
  refine ⟨R', fun n => ?_⟩
  rw [hR', HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
  refine exact_of_locally_exact _ fun V φ hφ y hy => ?_
  obtain ⟨V', hV', hyV', haff, U, e, a, hWU, hP, hc, hreg, hsur⟩ := hsurj V y hy
  let W := D ⊓ (Opens.map f).obj V'
  let φ' := T.homRestrict _ (homOfLE hV') φ
  let s := evalExtended T e (R.cocomplex.X (n + 1)) hWU φ'
  let δ : ∀ m, ↥((R.cocomplex.X m).val.obj (op W)) →ₗ[(differentialOperatorSheaf X).obj.obj (op W)]
      ↥((R.cocomplex.X (m + 1)).val.obj (op W)) := fun m =>
    ((R.cocomplex.d m (m + 1)).val.app (op W)).hom
  have hs : s ∈ killedSections _ a hWU := evalExtended_mem T _ hWU hT hP φ'
  have hds : δ (n + 1) s = 0 :=
    app_evalExtended_eq_zero T e (R.cocomplex.d (n + 1) (n + 1 + 1)) hV' hWU φ hφ
  have hε₀ : ∀ x, δ 0 x = 0 ↔ x ∈ Set.range (ε.val.app (op W)).hom := fun x =>
    ⟨fun hx => (ShortComplex.ab_exact_iff _).1
        (hε.map_of_mono_of_preservesKernel (sectionsAt W) ‹Mono ε› inferInstance) x hx,
      fun ⟨m, hm⟩ => hm ▸ congr(($w).val.app (op W) m)⟩
  obtain ⟨t, htk, htd⟩ := exists_killed_preimage (commute_resElts _ a hc hWU)
    (ε.val.app (op W)).hom δ
    ((AddCommGrpCat.mono_iff_injective _).1 ((sectionsAt W).map_mono ε))
    hε₀
    (fun m x => congr(($(R.cocomplex.d_comp_d m (m + 1) (m + 1 + 1))).val.app (op W) x))
    (fun m x hx => exists_app_d_eq_of_injective hM R.cocomplex (fun j => R.injective j)
      ε w hε (fun j => R.exact_succ j) haff m x hx)
    hsur
    (fun m i x hx => exists_smul_eq_of_injective _ hc hreg (R.cocomplex.X m) i hWU x hx)
    d le_rfl n s (fun l _ => (mem_killedSections _ hWU).1 hs l) hds
  obtain ⟨ψ, rfl⟩ := exists_evalExtended_eq T _ hWU hT hP
    ((mem_killedSections _ hWU).2 fun l => htk l l.2)
  refine ⟨V', hV', hyV', ψ, injective_evalExtended T _ hWU hT hP ?_⟩
  exact (evalExtended_map T e _ hWU (R.cocomplex.d n (n + 1)) ψ).trans htd

end LanglandsSatake

end
