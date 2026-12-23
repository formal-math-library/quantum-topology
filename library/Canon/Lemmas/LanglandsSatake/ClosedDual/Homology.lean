import Canon.ClassicalLanglands.DModule.Duality
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.SingleHomology
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorAcyclic
import Canon.Lemmas.ClassicalLanglands.DModule.DualityChartComplex
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.RightComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageModulesExact
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus

/-!
# The restriction of the complex behind duality, in cohomology

For a bimodule `T` presented by `d` pullbacks on a part `D`, `RHom(T, f⁻¹-)|D` factors through the
exact functor `f⁻¹|D`. So a complex with one module near `D`, in degree `a`, is seen there as
that module: its cohomology is `T' ⊗ M` in degree `a + d` and, without higher Tor, zero elsewhere.
For an immersion `g : X ⟶ Y` and the complex `D_Y ⊗ ω⁻¹[dim Y]`, whose stalks are free of rank
one in one degree, this gives the cohomology of `RHom(D_{Y←X}, g⁻¹-)` on each part of constant
dimensions.

The statements are those of `SixOperations.ClosedDualHomology`, with the inclusion of the one
module a variable. An isomorphism of derived functors always enters a lemma as a hypothesis: given
in place, its type is unfolded by the kernel at every application.

## Main results

* `LanglandsSatake.isIso_map_homology_firstDualityComplex`
* `LanglandsSatake.isZero_homology_firstDualityComplex`
* `LanglandsSatake.nonempty_transferTensor_iso_homology`
-/

noncomputable section

universe w w' w'' v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u

open CategoryTheory Limits TopologicalSpace Opposite ComplexShape DerivedCategory

namespace LanglandsSatake

open ClassicalLanglands ClassicalLanglands.RelativeBimodule
open ClassicalLanglands.SixOperations ClassicalLanglands.SixOperations.SheafRightQuotient
open ClassicalLanglands.DerivedTensor
  (moduleStalk stalkObj ringStalk ringGerm moduleGerm moduleGerm_smul moduleGerm_res ringGerm_res
    exists_ringGerm_eq exists_moduleGerm_eq moduleGerm_eq_zero_iff)
open SheafOfModules AlgebraicGeometry DerivedGeometry LanglandsStatement

/-- A composite of three functors inverts a map if it does so under other names, of the categories
too. Proved by `rfl`, the hypotheses compare the functors themselves, not their values. -/
theorem isIso_map₃_congr {A A' : Type v₁} {B B' : Type v₂} {C C' : Type v₃} {D D' : Type v₄}
    {cA : Category.{u₁} A} {cA' : Category.{u₁} A'} {cB : Category.{u₂} B}
    {cB' : Category.{u₂} B'} {cC : Category.{u₃} C} {cC' : Category.{u₃} C'}
    {cD : Category.{u₄} D} {cD' : Category.{u₄} D'} {F : A ⥤ B} {G : B ⥤ C} {H : C ⥤ D}
    {F' : A' ⥤ B'} {G' : B' ⥤ C'} {H' : C' ⥤ D'} {M N : A} {M' N' : A'} {a : M ⟶ N}
    {a' : M' ⟶ N'} (h : IsIso (H.map (G.map (F.map a)))) (hA : A = A') (hB : B = B')
    (hC : C = C') (hD : D = D') (hcA : HEq cA cA') (hcB : HEq cB cB') (hcC : HEq cC cC')
    (hcD : HEq cD cD') (hF : HEq F F') (hG : HEq G G') (hH : HEq H H') (hM : HEq M M')
    (hN : HEq N N') (ha : HEq a a') : IsIso (H'.map (G'.map (F'.map a'))) := by
  subst hA hB hC hD hcA hcB hcC hcD hF hG hH hM hN ha
  exact h

/-- A composite vanishing at a value of `S` vanishes at what receives, from an object isomorphic to
that value, a map which the composite inverts. -/
theorem isZero_map₃_of_isIso {A B C D E : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] (F : B ⥤ C) (G : C ⥤ D) (H : D ⥤ E) {S : A ⥤ B} {M : A} {M' N : B}
    (hz : IsZero ((S ⋙ F ⋙ G ⋙ H).obj M)) {u : M' ⟶ N} (hu : IsIso (H.map (G.map (F.map u))))
    (w : S.obj M ≅ M') : IsZero (H.obj (G.obj (F.obj N))) :=
  (IsZero.of_iso hz ((F ⋙ G ⋙ H).mapIso w).symm).of_iso (asIso (H.map (G.map (F.map u)))).symm

section Exact

variable {A B C : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  [Category* C] [Abelian C] [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B]
  [HasDerivedCategory.{w''} C]

/-- An exact functor inverts in the derived category the maps it inverts in every degree. -/
theorem isIso_mapDerivedCategory_Q_map (F : A ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {K L : CochainComplex A ℤ} (φ : K ⟶ L)
    (hφ : ∀ j, IsIso (F.map (φ.f j))) : IsIso (F.mapDerivedCategory.map (Q.map φ)) := by
  have : ∀ j, IsIso (((F.mapHomologicalComplex (up ℤ)).map φ).f j) := hφ
  have := HomologicalComplex.Hom.isIso_of_components ((F.mapHomologicalComplex (up ℤ)).map φ)
  exact (NatIso.isIso_map_iff F.mapDerivedCategoryFactors φ).2
    (Functor.map_isIso Q ((F.mapHomologicalComplex (up ℤ)).map φ))

variable (r : B ⥤ C) [r.Additive] [PreservesFiniteLimits r] [PreservesFiniteColimits r]
  {Φ Ψ : DerivedCategory A ⥤ DerivedCategory B}

/-- An exact functor after `Φ` inverts in cohomology what it inverts. -/
theorem isIso_map_homology_map {M N : DerivedCategory A} (a : M ⟶ N)
    (ha : IsIso (r.mapDerivedCategory.map (Φ.map a))) (i : ℤ) :
    IsIso (r.map ((homologyFunctor B i).map (Φ.map a))) :=
  (NatIso.isIso_map_iff (r.mapDerivedHomologyIso i) _).1
    (Functor.map_isIso (homologyFunctor C i) (r.mapDerivedCategory.map (Φ.map a)))

/-- Functors that agree on objects bounded above after an exact functor and a shift by `d` agree
at modules in one degree in the cohomology of degrees that differ by `d`. -/
theorem nonempty_singleHomologyIso [Ψ.CommShift ℤ] {d : ℤ}
    (e : (TStructure.t (C := A)).minus.ι ⋙ (Φ ⋙ r.mapDerivedCategory) ⋙ shiftFunctor _ d ≅
      (TStructure.t (C := A)).minus.ι ⋙ Ψ ⋙ r.mapDerivedCategory)
    {a i c : ℤ} (hc : a + d + c = i) :
    Nonempty (singleFunctor A a ⋙ Φ ⋙ homologyFunctor B i ⋙ r ≅
      singleFunctor A 0 ⋙ Ψ ⋙ homologyFunctor B c ⋙ r) :=
  let bdd : A ⥤ (TStructure.t (C := A)).minus.FullSubcategory :=
    (TStructure.t (C := A)).minus.lift (singleFunctor A a) fun M =>
      ⟨a, inferInstanceAs (TStructure.t.IsLE ((singleFunctor A a).obj M) a)⟩
  let e' : singleFunctor A a ⋙ (Φ ⋙ r.mapDerivedCategory) ⋙ shiftFunctor _ d ≅
      singleFunctor A a ⋙ Ψ ⋙ r.mapDerivedCategory := Functor.isoWhiskerLeft bdd e
  ⟨Functor.isoWhiskerLeft (singleFunctor A a) (Functor.isoWhiskerLeft Φ
      ((r.mapDerivedHomologyIso i).symm ≪≫ Functor.isoWhiskerLeft r.mapDerivedCategory
        ((homologyFunctor C 0).shiftIso d (a + c) i (by omega)).symm)) ≪≫
    Functor.isoWhiskerRight e' (homologyFunctor C (a + c)) ≪≫
    Functor.isoWhiskerLeft (singleFunctor A a)
      (Functor.isoWhiskerLeft Ψ (r.mapDerivedHomologyIso (a + c))) ≪≫
    Functor.isoWhiskerRight ((singleFunctors A).shiftIso (-a) a 0 (neg_add_cancel a)).symm _ ≪≫
    Functor.isoWhiskerLeft (singleFunctor A 0)
      (Functor.isoWhiskerRight (Ψ.commShiftIso (-a)) (homologyFunctor B (a + c) ⋙ r) ≪≫
      Functor.isoWhiskerLeft Ψ (Functor.isoWhiskerRight
        ((homologyFunctor B 0).shiftIso (-a) (a + c) c (by omega)) r))⟩

end Exact

section Part

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj R'.obj} {D : Opens X} {d : ℕ}

/-- A module with zero stalks on an open vanishes there. -/
theorem isZero_restrictModules_of_stalks {N : SheafOfModules.{u} R'}
    (hN : ∀ x ∈ D, IsZero ((stalkAb R' x).obj N)) : IsZero ((restrictModules D R').obj N) :=
  (IsZero.iff_id_eq_zero _).2 <| SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W =>
    ModuleCat.hom_ext <| LinearMap.ext fun s => by
      refine TopCat.Presheaf.section_ext ⟨N.val.presheaf, N.isSheaf⟩ ((openImage D).obj W.unop) s 0
        fun x hx => ?_
      obtain ⟨y, -, rfl⟩ := hx
      exact congr(($((IsZero.iff_id_eq_zero _).1 (hN y.1 y.2)))
        (TopCat.Presheaf.germ N.val.presheaf _ y.1 _ s)) |>.trans (map_zero _).symm

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R')]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]

/-- A map inverted by `f⁻¹|D` in every degree is inverted by any functor which factors through
it. -/
theorem isIso_mapDerivedCategory_map
    [HasDerivedCategory.{w''} (SheafOfModules.{u} (restrictSheafRing D R'))]
    [HasDerivedCategory.{w''}
      (SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj)))]
    {Φ : DerivedCategory (SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj))) ⥤
      DerivedCategory (SheafOfModules.{u} (restrictSheafRing D R'))}
    (e : Nonempty (kInjectiveDerived T.embeddingRestriction ⋙
        (restrictModules D R').mapDerivedCategory ≅
      (inverseImageTo f R D).mapDerivedCategory ⋙ Φ))
    {K L : CochainComplex (SheafOfModules.{u} R) ℤ} (φ : K ⟶ L)
    (hφ : ∀ j, IsIso ((inverseImageTo f R D).map (φ.f j))) :
    IsIso ((restrictModules D R').mapDerivedCategory.map
      ((kInjectiveDerived T.embeddingRestriction).map (Q.map φ))) := by
  obtain ⟨e⟩ := e
  have := isIso_mapDerivedCategory_Q_map (inverseImageTo f R D) φ hφ
  exact (NatIso.isIso_map_iff e (Q.map φ)).2
    (Functor.map_isIso Φ ((inverseImageTo f R D).mapDerivedCategory.map (Q.map φ)))

variable (h : IsPresentedByPullbacks T D d)

include h

/-- `RHom(T, f⁻¹-)|D` factors through `f⁻¹|D`. -/
theorem nonempty_embeddingRestrictionPartIso
    [HasDerivedCategory.{w''} (SheafOfModules.{u} (restrictSheafRing D R'))]
    [HasDerivedCategory.{w''}
      (SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj)))]
    [(DerivedCategory.Qh
      (C := SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj)))).IsLeftAdjoint] :
    Nonempty (kInjectiveDerived T.embeddingRestriction ⋙
        (restrictModules D R').mapDerivedCategory ≅
      (inverseImageTo f R D).mapDerivedCategory ⋙
        kInjectiveDerived (partBimodule T D).sheafHom) :=
  ⟨embeddingRestrictionPartIso h⟩

/-- **A complex which near `D` is one module in degree `a`** is seen there as that module. -/
theorem isIso_map_homology {a : ℤ} {K : CochainComplex (SheafOfModules.{u} R) ℤ}
    (ι : (CochainComplex.singleFunctor _ a).obj (K.X a) ⟶ K) [IsIso (ι.f a)]
    (hK : ∀ j, j ≠ a → ∀ x ∈ D, IsZero ((stalkAb R (f x)).obj (K.X j))) (i : ℤ) :
    IsIso ((restrictModules D R').map ((DerivedCategory.homologyFunctor _ i).map
      ((kInjectiveDerived T.embeddingRestriction).map (Q.map ι)))) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing D R'))
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj)))
  have := isLeftAdjoint_Qh_sheafOfModules (restrictSheafRing D (inverseImageRing f R.obj))
  refine isIso_map_homology_map (restrictModules D R') (Q.map ι)
    (isIso_mapDerivedCategory_map (nonempty_embeddingRestrictionPartIso h) ι fun j => ?_) i
  by_cases hj : j = a
  · subst hj
    exact Functor.map_isIso (inverseImageTo f R D) (ι.f j)
  · exact Limits.IsZero.isIso
      ((inverseImageTo f R D).map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj))
      (isZero_restrictModules_of_stalks fun x hx =>
        (hK j hj x hx).of_iso ((inverseImageModulesStalkIso f R x).app (K.X j)).symm) _

variable {k : Type u} [Field k] (α : constRing Y k ⟶ R.obj)
  {T' : RelativeBimodule f R'.obj R.obj} (hT' : TopCat.Presheaf.IsSheaf T'.carrier.presheaf)
  (hiso : ∀ {I : SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj)) ⥤
      CochainComplex (SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj))) ℤ}
    (η : HomologicalComplex.single _ (up ℤ) 0 ⟶ I) [∀ M, QuasiIso (η.app M)]
    (hI : ∀ M q, Injective ((I.obj M).X q)),
    Nonempty (IsoOn (topBimodule η hI h.exists_presentation)
      ((T'.overInverseImage hT').restrictSheafOpen (id_comp_inclusion' D)) ⊤))

include hiso α

/-- On `D`, at modules in degree `a`, the cohomology in degree `a + d + c` of `RHom(T, f⁻¹-)` is
that of `T' ⊗^L -` in degree `c`, naturally. -/
theorem nonempty_homology_single_iso (a i c : ℤ) (hc : a + d + c = i) :
    Nonempty (DerivedCategory.singleFunctor _ a ⋙ kInjectiveDerived T.embeddingRestriction ⋙
        DerivedCategory.homologyFunctor _ i ⋙ restrictModules D R' ≅
      DerivedCategory.singleFunctor _ 0 ⋙ derivedTensor α T' ⋙
        DerivedCategory.homologyFunctor _ c ⋙ restrictModules D R') := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing D R'))
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj)))
  have := isLeftAdjoint_Qh_sheafOfModules (restrictSheafRing D (inverseImageRing f R.obj))
  obtain ⟨e⟩ := nonempty_minusEmbeddingRestrictionPartIso h α hT' hiso
  exact nonempty_singleHomologyIso (restrictModules D R') e hc

/-- On `D` the cohomology in degree `a + d` of `RHom(T, f⁻¹M)`, for `M` in degree `a`,
is `T' ⊗ M`, naturally. -/
theorem nonempty_tensor_iso_homology_single (a b : ℤ) (hab : a + d = b) :
    Nonempty (T'.sheafTensorOnSheaves ⋙ restrictModules D R' ≅
      DerivedCategory.singleFunctor _ a ⋙ kInjectiveDerived T.embeddingRestriction ⋙
        DerivedCategory.homologyFunctor _ b ⋙ restrictModules D R') := by
  obtain ⟨e⟩ := nonempty_homology_single_iso h α hT' hiso a b 0 (by omega)
  exact ⟨Functor.isoWhiskerRight (derivedTensorSingleHomologyIso α T').symm
    (restrictModules D R') ≪≫ e.symm⟩

/-- A complex which near `D` is one module without higher Tor, in degree `a`, has on `D` no
cohomology outside degree `a + d`. -/
theorem isZero_homology_of_single {a : ℤ} {K : CochainComplex (SheafOfModules.{u} R) ℤ}
    (ι : (CochainComplex.singleFunctor _ a).obj (K.X a) ⟶ K) [IsIso (ι.f a)]
    (hK : ∀ j, j ≠ a → ∀ x ∈ D, IsZero ((stalkAb R (f x)).obj (K.X j))) {i : ℤ}
    (hi : i ≠ a + d)
    (hM : ∀ x ∈ D, T'.IsTorAcyclicAt x
      ((moduleStalk R.obj (f x)).obj ((SheafOfModules.forget R).obj (K.X a)))) :
    IsZero ((restrictModules D R').obj ((DerivedCategory.homologyFunctor _ i).obj
      ((kInjectiveDerived T.embeddingRestriction).obj (Q.obj K)))) := by
  obtain ⟨e⟩ := nonempty_homology_single_iso h α hT' hiso a i (i - a - d) (by omega)
  have hz := (isZero_restrictModules_of_stalks (R' := R') (D := D) fun x hx =>
    ClassicalLanglands.RelativeBimodule.isZero_stalk_homology_derivedTensor_single α T' (K.X a) x
      (hM x hx) (i := i - a - d) (by omega)).of_iso (e.app (K.X a))
  exact isZero_map₃_of_isIso (kInjectiveDerived T.embeddingRestriction)
    (DerivedCategory.homologyFunctor _ i) (restrictModules D R') hz (isIso_map_homology h ι hK i)
    ((DerivedCategory.singleFunctorIsoCompQ _ a).app (K.X a))

end Part

section Immersion

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth Y.hom]

/-- A stalk is projective if near the point every section is a unique multiple of one of them. -/
theorem projective_stalkObj_of_bijective {Z : TopCat.{u}} {R : TopCat.Presheaf RingCat.{u} Z}
    {M : PresheafOfModules.{u} R} {U : Opens Z} {z : Z} (hz : z ∈ U) (g : M.obj (op U))
    (hg : ∀ (V : Opens Z) (h : V ≤ U),
      Function.Bijective fun r : R.obj (op V) => r • M.map (homOfLE h).op g) :
    Projective (stalkObj M z) := by
  let l : ringStalk R z →ₗ[ringStalk R z] stalkObj M z :=
    LinearMap.toSpanSingleton _ _ (moduleGerm M U z hz g)
  have hl : ∀ (V : Opens Z) (h : V ≤ U) (hV : z ∈ V) (r : R.obj (op V)),
      l (ringGerm R z V hV r) = moduleGerm M V z hV (r • M.map (homOfLE h).op g) :=
    fun V h hV r => (congrArg (ringGerm R z V hV r • ·) (moduleGerm_res h hV g).symm).trans
      (moduleGerm_smul hV r _).symm
  have hinj : Function.Injective l := (injective_iff_map_eq_zero l).2 fun t ht => by
    obtain ⟨V, hV, s, rfl⟩ := exists_ringGerm_eq t
    have hVU : z ∈ V ⊓ U := ⟨hV, hz⟩
    rw [← ringGerm_res inf_le_left hVU s] at ht ⊢
    obtain ⟨W, hW, hzW, h₀⟩ := (moduleGerm_eq_zero_iff _ _).1
      ((hl _ inf_le_right hVU _).symm.trans ht)
    rw [← ringGerm_res hW hzW]
    refine (congrArg (ringGerm R z W hzW) ((hg W (hW.trans inf_le_right)).1 (a₂ := 0) ?_)).trans
      (map_zero _)
    refine Eq.trans ?_ (zero_smul _ _).symm
    refine Eq.trans ?_ h₀
    refine Eq.trans ?_ (PresheafOfModules.map_smul M (homOfLE hW).op _ _).symm
    exact congrArg (R.map (homOfLE hW).op (R.map (homOfLE inf_le_left).op s) • ·)
      (PresheafOfModules.map_comp_apply M (homOfLE inf_le_right).op (homOfLE hW).op g)
  have hsurj : Function.Surjective l := fun t => by
    obtain ⟨V, hV, m, rfl⟩ := exists_moduleGerm_eq t
    obtain ⟨r, hr⟩ := (hg (V ⊓ U) inf_le_right).2 (M.map (homOfLE inf_le_left).op m)
    have hVU : z ∈ V ⊓ U := ⟨hV, hz⟩
    exact ⟨ringGerm R z _ hVU r, (hl _ inf_le_right hVU r).trans
      ((congrArg (moduleGerm M _ z _) hr).trans (moduleGerm_res inf_le_left _ m))⟩
  exact (IsProjective.iff_projective _).1
    (Module.Projective.of_equiv (LinearEquiv.ofBijective l ⟨hinj, hsurj⟩))

/-- In the degree of the dimension `D_Y ⊗ ω⁻¹[dim Y]` has projective stalks. -/
theorem projective_moduleStalk_firstDualityComplex {y : Y.left} {n : ℕ}
    (hy : y ∈ dimensionLocus Y n) :
    Projective ((moduleStalk (differentialOperatorSheaf Y).obj y).obj
      ((SheafOfModules.forget (differentialOperatorSheaf Y)).obj
        ((firstDualityComplex Y).X (-(n : ℤ))))) := by
  obtain ⟨m, U, hU, hyU, hUa, ⟨c⟩⟩ :=
    exists_coordinateChart (X := Y) (U := ⊤) (x := y) trivial
  have hn : U ≤ dimensionLocus Y m := hU.trans inf_le_right
  obtain rfl := dimensionLocus_unique (hn hyU) hy
  have supp : ∀ {V : Y.left.Opens}, V ≤ U → ∀ x ∈ V, x ∈ dualityLocus Y (-(m : ℤ)) :=
    fun hV x hx => le_dualityLocus_neg hn (hV hx)
  refine projective_stalkObj_of_bijective (M := ((firstDualityComplex Y).X _).val) hyU
    (show (supportedInSubmodule (dualityTarget Y) (dualityLocus Y (-(m : ℤ)))).obj (op U) from
      ⟨dualityGenerator hUa c hn, fun x hx h => absurd (supp le_rfl x hx) h⟩) fun V hV => ?_
  refine (Function.Bijective.of_comp_iff' (f := fun t : (supportedInSubmodule (dualityTarget Y)
    (dualityLocus Y (-(m : ℤ)))).obj (op V) => t.1) ⟨Subtype.val_injective, fun t =>
      ⟨⟨t, fun x hx h => absurd (supp hV x hx) h⟩, rfl⟩⟩ _).1 ?_
  exact bijective_smul_dualityGenerator hUa c hn hV

/-- Away from that degree it has zero stalks on the part of that dimension. -/
theorem isZero_stalkAb_firstDualityComplex {y : Y.left} {n : ℕ} (hy : y ∈ dimensionLocus Y n)
    {j : ℤ} (hj : j ≠ -(n : ℤ)) :
    IsZero ((stalkAb (differentialOperatorSheaf Y) y).obj ((firstDualityComplex Y).X j)) :=
  isZero_stalkAb_sectionsSupportedIn (dualityTarget Y) (notMem_dualityLocus le_rfl hj hy)

variable [Smooth X.hom] (g : X ⟶ Y) [IsImmersion g.left]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).IsLeftAdjoint]
  {p : ℕ × ℕ}
  (h : IsPresentedByPullbacks (transferBimoduleLeft g) (dimensionPairLocus g p) (p.2 - p.1))
  (ι : (CochainComplex.singleFunctor _ (-(p.2 : ℤ))).obj
      ((firstDualityComplex Y).X (-(p.2 : ℤ))) ⟶ firstDualityComplex Y)
  [IsIso (ι.f (-(p.2 : ℤ)))]

include h

omit [IsImmersion g.left] in
/-- On a part of dimensions `(m, n)` the cohomology of `RHom(D_{Y←X}, g⁻¹-)` at
`D_Y ⊗ ω⁻¹[dim Y]` is that at its term in degree `-n`, included by `ι`. -/
theorem isIso_map_homology_firstDualityComplex (i : ℤ) :
    IsIso ((restrictModules (dimensionPairLocus g p) (differentialOperatorSheaf X)).map
      ((DerivedCategory.homologyFunctor _ i).map
        ((kInjectiveDerived (transferBimoduleLeft g).embeddingRestriction).map (Q.map ι)))) := by
  have hι := isIso_map_homology h ι
    (fun _ hj _ hx => isZero_stalkAb_firstDualityComplex hx.2 hj) i
  refine isIso_map₃_congr hι ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl

variable (hT' : TopCat.Presheaf.IsSheaf (transferBimodule g).carrier.presheaf)
  (hiso : ∀ {I : SheafOfModules.{u} (restrictSheafRing (dimensionPairLocus g p)
      (inverseImageRing g.left.base (differentialOperatorSheaf Y).obj)) ⥤
        CochainComplex (SheafOfModules.{u} (restrictSheafRing (dimensionPairLocus g p)
          (inverseImageRing g.left.base (differentialOperatorSheaf Y).obj))) ℤ}
    (η : HomologicalComplex.single _ (up ℤ) 0 ⟶ I) [∀ M, QuasiIso (η.app M)]
    (hI : ∀ M q, Injective ((I.obj M).X q)),
    Nonempty (IsoOn (topBimodule η hI h.exists_presentation)
      (((transferBimodule g).overInverseImage hT').restrictSheafOpen
        (id_comp_inclusion' (dimensionPairLocus g p))) ⊤))

include hiso

/-- On a part of dimensions `(m, n)` the cohomology in degree `-m` of `RHom(D_{Y←X}, g⁻¹M)`, for
`M` in degree `-n`, is `D_{X→Y} ⊗ M`, naturally. -/
theorem nonempty_transferTensor_iso_homology (hL : dimensionPairLocus g p ≠ ⊥) :
    Nonempty ((transferBimodule g).sheafTensorOnSheaves ⋙
        restrictModules (dimensionPairLocus g p) (differentialOperatorSheaf X) ≅
      DerivedCategory.singleFunctor _ (-(p.2 : ℤ)) ⋙
        kInjectiveDerived (transferBimoduleLeft g).embeddingRestriction ⋙
          DerivedCategory.homologyFunctor _ (-(p.1 : ℤ)) ⋙
            restrictModules (dimensionPairLocus g p) (differentialOperatorSheaf X)) :=
  nonempty_tensor_iso_homology_single h (constantsHom Y) hT' hiso _ _ (by
    obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 hL
    have := le_of_mem_dimensionPairLocus g hx
    omega)

include ι in
/-- On a part of dimensions `(m, n)` there is no other cohomology at `D_Y ⊗ ω⁻¹[dim Y]`. -/
theorem isZero_homology_firstDualityComplex {i : ℤ} (hi : i ≠ -(p.1 : ℤ)) :
    IsZero ((restrictModules (dimensionPairLocus g p) (differentialOperatorSheaf X)).obj
      ((DerivedCategory.homologyFunctor _ i).obj
        ((kInjectiveDerived (transferBimoduleLeft g).embeddingRestriction).obj
          (Q.obj (firstDualityComplex Y))))) := by
  by_cases hL : dimensionPairLocus g p = ⊥
  · exact isZero_restrictModules_of_stalks fun x hx => absurd (hL.le hx) id
  obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 hL
  have := le_of_mem_dimensionPairLocus g hx
  exact isZero_homology_of_single h (constantsHom Y) hT' hiso ι
    (fun _ hj _ hy => isZero_stalkAb_firstDualityComplex hy.2 hj) (by omega) fun x hx =>
      have := projective_moduleStalk_firstDualityComplex hx.2
      IsTorAcyclicAt.of_projective _ _

end Immersion

end LanglandsSatake

end
