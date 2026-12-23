import Canon.AlgebraicTopology.StableHomotopy.AndersonDual
import Canon.Lemmas.CobordismProgram.SpectrumMaps.HomotopyCategory
import Canon.Lemmas.FurtherNotions.CharacterDual.Characters
import Canon.Lemmas.FurtherNotions.CharacterDual.Cofibre
import Canon.Lemmas.FurtherNotions.CharacterDual.Coproduct
import Canon.Lemmas.StableHomotopy.SphereShiftClasses
import Canon.Lemmas.StableHomotopy.StemCharacter

/-!
# Spectra that represent the characters of `π_0`

For a divisible abelian group `M`, Brown representability gives a spectrum `I_M` with
`[B, I_M] ≅ Hom (π_0 B, M)` for every spectrum `B`: the homotopy category of spectra has
coproducts, its spheres are compact, and they detect the spectra with trivial homotopy groups.

## Main results

* `FurtherNotions.CharacterDual.exists_representsCharacters`
-/

open CategoryTheory Limits Opposite Triangulated.CompactThick SequentialSpectrum CobordismProgram

noncomputable section

namespace FurtherNotions.CharacterDual

/-- The morphisms between two spectra in the homotopy category form a small set. -/
instance : LocallySmall.{0} HomotopyCategory.{0} where
  hom_small X Y := by
    let E := singularSpectrum.obj (ofHo X)
    have : IsIso (toHomotopyCategory.map (realisationCounit.app (ofHo X))) :=
      weakEquivalences.Q_inverts _ (weakEquivalences_realisationCounit (ofHo X))
    let e : (X ⟶ Y) ≃ HomotopyClasses (spectrumRealisation.obj E) (ofHo Y) :=
      (asIso (toHomotopyCategory.map (realisationCounit.app (ofHo X)))).symm.homFromEquiv
    exact small_of_surjective (e.symm.surjective.comp
      (coherentMapsSpace.bijective_homotopyMap E (ofHo Y)).2)

/-- The spheres of all dimensions. -/
def spheres : ℕ ⊕ ℕ → HomotopyCategory.{0} :=
  Sum.elim (fun k => toHomotopyCategory.obj (suspension^[k] sphereSpectrum))
    fun k => toHomotopyCategory.obj (loop^[k] sphereSpectrum)

/-- The suspension of a sphere is a sphere. -/
theorem exists_iso_spheres (i : ℕ ⊕ ℕ) :
    ∃ j, Nonempty (hoSuspension.obj (spheres i) ≅ spheres j) := by
  match i with
  | .inl k => exact ⟨.inl (k + 1), ⟨eqToIso (congrArg toHomotopyCategory.obj
      (Function.iterate_succ_apply' suspension k sphereSpectrum).symm)⟩⟩
  | .inr 0 => exact ⟨.inl 1, ⟨Iso.refl _⟩⟩
  | .inr (k + 1) => exact ⟨.inr k, ⟨hoSuspension.mapIso (eqToIso (congrArg toHomotopyCategory.obj
      (Function.iterate_succ_apply' loop k sphereSpectrum))) ≪≫
        hoSuspensionLoopEquivalence.counitIso.app (spheres (.inr k))⟩⟩

/-- Every sphere is the suspension of a sphere. -/
theorem exists_spheres_iso (i : ℕ ⊕ ℕ) :
    ∃ j, Nonempty (hoSuspension.obj (spheres j) ≅ spheres i) := by
  match i with
  | .inl 0 => exact ⟨.inr 1, ⟨hoSuspensionLoopEquivalence.counitIso.app (spheres (.inl 0))⟩⟩
  | .inl (k + 1) => exact ⟨.inl k, ⟨eqToIso (congrArg toHomotopyCategory.obj
      (Function.iterate_succ_apply' suspension k sphereSpectrum).symm)⟩⟩
  | .inr k => exact ⟨.inr (k + 1), ⟨hoSuspension.mapIso (eqToIso (congrArg toHomotopyCategory.obj
      (Function.iterate_succ_apply' loop k sphereSpectrum))) ≪≫
        hoSuspensionLoopEquivalence.counitIso.app (spheres (.inr k))⟩⟩

/-- The spheres detect zero objects. -/
theorem isZero_of_spheres (Z : HomotopyCategory.{0}) (h : ∀ i (f : spheres i ⟶ Z), f = 0) :
    IsZero Z := by
  have hsub (n : ℤ) : Subsingleton ((ofHo Z).homotopyGroup n) := by
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · obtain ⟨e, -⟩ := exists_equiv_homotopyClasses_iterate_suspension_sphereSpectrum k (ofHo Z)
      exact ⟨fun a b => e.symm.injective ((h (.inl k) _).trans (h (.inl k) _).symm)⟩
    · obtain ⟨e, -⟩ := exists_equiv_homotopyClasses_iterate_loop_sphereSpectrum k (ofHo Z)
      exact ⟨fun a b => e.symm.injective ((h (.inr k) _).trans (h (.inr k) _).symm)⟩
  obtain ⟨e⟩ := (nonempty_iso_point_iff (ofHo Z)).2 hsub
  exact (pointIsTerminalHo.isZero).of_iso e

/-- The bijection `[S, X] ≃ π_0 X` is natural for the morphisms of the homotopy category. -/
theorem sphereHomotopyClassesEquiv_comp_hom {X Y : SequentialSpectrum.{0}}
    (f : HomotopyClasses sphereSpectrum X) (g : HomotopyClasses X Y) :
    sphereHomotopyClassesEquiv Y (f ≫ g) =
      ((hoHomotopyGroupCommGrp 0).map g).hom (sphereHomotopyClassesEquiv X f) := by
  rw [sphereHomotopyClassesEquiv_apply, sphereHomotopyClassesEquiv_apply]
  exact (Functor.map_comp_apply (hoHomotopyGroup 0) f g sphereUnit).trans
    (hoHomotopyGroup_map_apply 0 g _)

/-- The spheres are compact. -/
theorem factorsFiniteSums_spheres (i : ℕ ⊕ ℕ) :
    factorsFiniteSums.{0} HomotopyCategory.{0} (spheres i) := by
  match i with
  | .inl k =>
    induction k with
    | zero => exact factorsFiniteSums_sphere
    | succ k ih =>
      exact (factorsFiniteSums HomotopyCategory).prop_of_iso (eqToIso (congrArg
        toHomotopyCategory.obj (Function.iterate_succ_apply' suspension k sphereSpectrum).symm))
          (factorsFiniteSums_obj hoSuspensionLoopEquivalence ih)
  | .inr k =>
    induction k with
    | zero => exact factorsFiniteSums_sphere
    | succ k ih =>
      exact (factorsFiniteSums HomotopyCategory).prop_of_iso (eqToIso (congrArg
        toHomotopyCategory.obj (Function.iterate_succ_apply' loop k sphereSpectrum).symm))
          (factorsFiniteSums_obj hoSuspensionLoopEquivalence.symm ih)

/-- **The characters of `π_0` are representable.** -/
theorem exists_representsCharacters (M : Type) [CommGroup M]
    (hM : Module.Baer ℤ (Additive M)) :
    ∃ (K : SequentialSpectrum.{0}) (θ : K.homotopyGroup 0 →* M), K.RepresentsCharacters θ := by
  let s : HomotopyCategory.{0} := toHomotopyCategory.obj sphereSpectrum
  have hsmall (i : ℕ ⊕ ℕ) : Small.{0} ((s ⟶ spheres i) →+ Additive M) :=
    small_of_injective DFunLike.coe_injective
  have (i : ℕ ⊕ ℕ) : Small.{0} ((characters s (Additive M)).obj (op (spheres i))) := hsmall i
  obtain ⟨Z, z, hz⟩ := exists_representation exists_isExact factorsFiniteSums_spheres
    exists_iso_spheres exists_spheres_iso isZero_of_spheres
    (isCohomological_characters hoSuspension factorsFiniteSums_sphere hM)
  change (s ⟶ Z) →+ Additive M at z
  let Φ (B : SequentialSpectrum.{0}) (χ : (s ⟶ toHomotopyCategory.obj B) →+ Additive M) :
      B.homotopyGroup 0 →* M :=
    MonoidHom.mk' (fun x => (χ ((sphereHomotopyClassesEquiv B).symm x)).toMul) fun x y => by
      rw [sphereHomotopyClassesEquiv_symm_mul, map_add, toMul_add]
  have hΦ (B : SequentialSpectrum.{0}) : Function.Bijective (Φ B) := by
    refine ⟨fun χ χ' h => AddMonoidHom.ext fun f => ?_, fun χ => ?_⟩
    · have := DFunLike.congr_fun h (sphereHomotopyClassesEquiv B f)
      change (χ ((sphereHomotopyClassesEquiv B).symm (sphereHomotopyClassesEquiv B f))).toMul =
        (χ' ((sphereHomotopyClassesEquiv B).symm (sphereHomotopyClassesEquiv B f))).toMul at this
      rwa [Equiv.symm_apply_apply] at this
    · refine ⟨AddMonoidHom.mk' (fun f => Additive.ofMul (χ (sphereHomotopyClassesEquiv B f)))
        fun f g => ?_, MonoidHom.ext fun x => ?_⟩
      · rw [sphereHomotopyClassesEquiv_add, map_mul, ofMul_mul]
      · exact congrArg χ ((sphereHomotopyClassesEquiv B).apply_symm_apply x)
  refine ⟨ofHo Z, Φ (ofHo Z) z, fun B => ?_⟩
  have key (g : HomotopyClasses B (ofHo Z)) :
      (Φ (ofHo Z) z).comp ((hoHomotopyGroupCommGrp 0).map g).hom =
        Φ B (pull (H := characters s (Additive M)) z (toHomotopyCategory.obj B) g) := by
    refine MonoidHom.ext fun x => congrArg (fun f => (z f).toMul) ?_
    obtain ⟨f, rfl⟩ := (sphereHomotopyClassesEquiv B).surjective x
    exact (Equiv.symm_apply_eq _).2 ((sphereHomotopyClassesEquiv_comp_hom f g).symm.trans (congrArg
      (fun f' : s ⟶ toHomotopyCategory.obj B => sphereHomotopyClassesEquiv (ofHo Z) (f' ≫ g))
      ((sphereHomotopyClassesEquiv B).symm_apply_apply f).symm))
  exact (funext key : _ = _) ▸ (hΦ B).comp (hz (toHomotopyCategory.obj B))

end FurtherNotions.CharacterDual
