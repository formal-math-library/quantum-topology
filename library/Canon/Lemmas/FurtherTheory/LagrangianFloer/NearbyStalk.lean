/-
Stalks of the nearby cycles of a sum of squares.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SectionValues
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TrivialCover
import Canon.Lemmas.FurtherTheory.LagrangianFloer.VanishingStalk

/-!
# Stalks of the nearby cycles of a sum of squares

The nearby cycles of a sum of `m > 1` squares, with coefficients in the local system of a double
cover, have the cohomology of a sphere of dimension `m - 1`: that of the local system in degree zero
and that of the vanishing cycles in degree `m - 1`.

## Main results

* `FurtherTheory.LagrangianFloer.homology_stalk_nearbyCycles`
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal FarTopology.CochainSheaf

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

/-- A map is injective on the cohomology above a degree where its cone has none. -/
theorem injective_homologyMap_of_isZero_cone {R : Type} [Ring R]
    {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) {n m : ℤ} (hm : n + 1 = m)
    (h : IsZero ((CochainComplex.mappingCone f).homology n)) :
    Function.Injective (HomologicalComplex.homologyMap f m) := by
  let H := HomotopyCategory.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) 0
  let e := fun i => HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} R) (ComplexShape.up ℤ) i
  have h1 : Mono ((H.shift m).map (CochainComplex.mappingCone.triangleh f).mor₁) :=
    (H.homologySequence_mono_shift_map_mor₁_iff _
      (HomotopyCategory.mappingCone_triangleh_distinguished f) n m hm).2
        ((h.of_iso ((e n).app (CochainComplex.mappingCone f))).eq_of_src _ _)
  have h2 : Mono (HomologicalComplex.homologyMap f m) :=
    (NatIso.naturality_1 (e m) f).subst (motive := fun g => Mono g) (mono_comp' inferInstance
      (mono_comp' h1 inferInstance))
  exact (ModuleCat.mono_iff_injective _).1 h2

/-- If the source of a map has cohomology only in degree zero, and its cone only in a degree
`m > 0`, then the target has the cohomology of both. -/
theorem homology_of_cone {R : Type} [Ring R] {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L)
    {m : ℤ} (hm : 0 < m) (hK : ∀ j ≠ 0, IsZero (K.homology j))
    (hC : ∀ j ≠ m, IsZero ((CochainComplex.mappingCone f).homology j)) :
    Nonempty (L.homology 0 ≃ₗ[R] K.homology 0) ∧
      Nonempty (L.homology m ≃ₗ[R] (CochainComplex.mappingCone f).homology m) ∧
      ∀ j ≠ 0, j ≠ m → IsZero (L.homology j) := by
  have hK' (j : ℤ) (hj : j ≠ 0) := ModuleCat.subsingleton_of_isZero (hK j hj)
  have hf (j : ℤ) (hj : j ≠ m) (c : L.homology j) :
      ∃ a, HomologicalComplex.homologyMap f j a = c :=
    have := ModuleCat.subsingleton_of_isZero (hC j hj)
    (FarTopology.SkeinFloer.homologyMap_coneInr_eq_zero_iff f j c).1 (Subsingleton.elim _ _)
  refine ⟨⟨(LinearEquiv.ofBijective (HomologicalComplex.homologyMap f 0).hom
    ⟨injective_homologyMap_of_isZero_cone f (n := -1) rfl (hC _ (by omega)), hf 0 hm.ne⟩).symm⟩,
    ⟨LinearEquiv.ofBijective
      (HomologicalComplex.homologyMap (CochainComplex.mappingCone.inr f) m).hom ⟨?_, ?_⟩⟩,
    fun j h₀ hj => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    obtain ⟨a, rfl⟩ := (FarTopology.SkeinFloer.homologyMap_coneInr_eq_zero_iff f m c).1 hc
    have := hK' m hm.ne'
    rw [Subsingleton.elim a 0, map_zero]
  · have := hK' (m + 1) (by omega)
    exact FarTopology.SkeinFloer.surjective_homologyMap_coneInr f m
      (Function.injective_of_subsingleton _)
  · have := hK' j h₀
    have := Function.Surjective.subsingleton (f := HomologicalComplex.homologyMap f j) (hf j hj)
    exact ModuleCat.isZero_of_subsingleton _

/-- The stalks of a constant sheaf. -/
theorem nonempty_stalk_unitSheaf {k : Type} [CommRing k] (X : TopCat.{0}) (x : X) :
    Nonempty (ModuleCat.of k k ≅ (moduleStalk k x).obj (unitSheaf k X)) := by
  have h₁ := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} k)
    (constantPresheaf k X)
  have h₂ : IsIso ((constantPresheaf k X).germ ⊤ x trivial) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun _ _ => germ_constantPresheaf_injective _,
      fun z => (exists_germ_constantPresheaf_eq z).imp fun _ h => h ⊤ trivial⟩
  exact ⟨@asIso _ _ _ _ _ (IsIso.comp_isIso' h₂ h₁)⟩

variable {k : Type} [CommRing k] {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}
  (hp : IsDoubleCovering p) {P : TopCat.{0}} (i : P ⟶ TopCat.of U) (x : P)

/-- The local system of a double cover has rank one. -/
theorem homology_stalk_localSystem : Nonempty (((stalkFunctor k x).obj
    ((inverseImageFunctor k i).obj (localSystem k hp))).homology 0 ≃ₗ[k] k) := by
  obtain ⟨y, hy⟩ : (p ⁻¹' {i x}).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hp.2]; simp)
  let G : C(Unit, U) := .const Unit (i x)
  let m : C(Unit × Bool, Q) := ⟨fun b => if b.2 then y else hp.sheetSwap y, by fun_prop⟩
  have hm (b : Unit × Bool) : p (m b) = G b.1 := by
    obtain ⟨⟨⟩, _ | _⟩ := b
    · exact (hp.apply_otherPoint y).trans hy
    · exact hy
  have hm' (b c : Unit × Bool) (_ : b.1 = c.1) (h : m b = m c) : b = c := by
    obtain ⟨⟨⟩, _ | _⟩ := b <;> obtain ⟨⟨⟩, _ | _⟩ := c
    · rfl
    · exact (hp.otherPoint_ne y h).elim
    · exact (hp.otherPoint_ne y h.symm).elim
    · rfl
  have := isIso_adjunct_localSystemMap (k := k) (hp := hp) (isDoubleCovering_fst Unit) G m hm hm'
  let F := unitSheaf k (TopCat.of Unit)
  let t : localSystem k (isDoubleCovering_fst Unit) ≅ (CochainComplex.singleFunctor _ 0).obj F :=
    (trivialLocalSystemIso k _ (s := ⟨fun _ => ((), true), by fun_prop⟩) fun _ => rfl).symm
  obtain ⟨c⟩ := nonempty_stalk_unitSheaf (k := k) (TopCat.of Unit) ()
  let e : (stalkFunctor k x).obj ((inverseImageFunctor k i).obj (localSystem k hp)) ≅
      (HomologicalComplex.single _ (.up ℤ) 0).obj (ModuleCat.of k k) :=
    (stalkImageIso k i x).app _ ≪≫ ((stalkImageIso k (TopCat.ofHom G) ()).app _).symm ≪≫
      (stalkFunctor k (U := TopCat.of Unit) ()).mapIso (@asIso _ _ _ _ _ this ≪≫ t) ≪≫
      (HomologicalComplex.singleMapHomologicalComplex (moduleStalk k (X := TopCat.of Unit) ())
        (.up ℤ) 0).app F ≪≫ (HomologicalComplex.single _ (.up ℤ) 0).mapIso c.symm
  exact ⟨((HomologicalComplex.homologyFunctor _ _ 0).mapIso e ≪≫
    HomologicalComplex.singleObjHomologySelfIso _ _ _).toLinearEquiv⟩

/-- **The nearby cycles of a function which is a sum of `m > 1` squares in some coordinates** have
the cohomology of a sphere of dimension `m - 1`. -/
theorem homology_stalk_nearbyCycles [MetrizableSpace U] {f : U → ℂ} (hf : Continuous f)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hU : ∀ x : U, ∃ e : OpenPartialHomeomorph U E, x ∈ e.source) {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {y₀ : Y} {m : ℕ} (hm : 1 < m)
    {e : OpenPartialHomeomorph (Y × (Fin m → ℂ)) U} (h₀ : (y₀, (0 : Fin m → ℂ)) ∈ e.source)
    (he : ∀ p ∈ e.source, f (e p) = ∑ i, p.2 i ^ 2) (hx : e (y₀, 0) = i x) (j : ℤ) :
    (j = 0 ∨ j = (m : ℤ) - 1 → Nonempty (((stalkFunctor k x).obj ((nearbyCycles k
      (U := TopCat.of U) f i).obj (localSystem k hp))).homology j ≃ₗ[k] k)) ∧
    (j ≠ 0 → j ≠ (m : ℤ) - 1 → IsZero (((stalkFunctor k x).obj ((nearbyCycles k
      (U := TopCat.of U) f i).obj (localSystem k hp))).homology j)) := by
  obtain ⟨⟨c⟩, hc⟩ := homology_stalk_vanishingCycles (k := k) hf hU hp i x h₀ he hx
  obtain ⟨l⟩ := homology_stalk_localSystem (k := k) hp i x
  let a := (toNearbyCycles k (U := TopCat.of U) f i).app (localSystem k hp)
  obtain ⟨⟨e₀⟩, ⟨e₁⟩, h⟩ := homology_of_cone ((stalkFunctor k x).map a) (m := (m : ℤ) - 1)
    (by omega) (fun j hj => isZero_homology_localSystem hj) fun j hj =>
      (hc j hj).of_iso (stalkConeEquiv a x j).symm.toModuleIso
  refine ⟨?_, h j⟩
  rintro (rfl | rfl)
  exacts [⟨e₀.trans l⟩, ⟨(e₁.trans (stalkConeEquiv a x _).symm).trans c⟩]

end FurtherTheory.LagrangianFloer

end
