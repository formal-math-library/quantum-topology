import Canon.HigherCat.CechLocal
import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.Lemmas.HigherCat.CartesianGoodCover
import Canon.Lemmas.HigherCat.CechSieve
import Canon.Lemmas.HigherCat.HomotopyColimitAdjoint
import Canon.Lemmas.HigherCat.LeftProper
import Canon.Lemmas.SimplicialPresheaf.MappingSpaceInvariance

/-!
# The homotopy colimit inverts local weak equivalences

For a Kan complex `W` the coextension `j ↦ Hom(N(j/J), W)` is injectively fibrant, and it is local
for every map that the homotopy colimit inverts. Its mapping spaces are the function complexes
out of homotopy colimits, so the homotopy colimit inverts every weak equivalence that is local
for such maps. On cartesian spaces the augmentations of the Čech nerves of good open covers are
such maps, by the nerve theorem, so the Borel homotopy colimit inverts the Čech-local weak
equivalences.

## Main results

* `HigherCat.isWeakEquivalence_homotopyColimit_map_of_local`.
* `CartesianSpace.isWeakEquivalence_borelHomotopyColimit_map_of_cech`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits SimplicialPresheaf

noncomputable section

namespace HigherCat

variable {X Y : SSet.{u}}

/-- Restriction between function complexes, in the two forms of Mathlib. -/
theorem pre_app_eq_eHomWhiskerRight (f : X ⟶ Y) (W : SSet.{u}) :
    (MonoidalClosed.pre f).app W = eHomWhiskerRight SSet.{u} f W := by
  apply uncurry_injective
  rw [uncurry_pre]
  ext c ⟨x, φ⟩
  rfl

/-- A map that is a monomorphism and a weak homotopy equivalence extends maps into Kan
complexes. -/
theorem IsWeakEquivalence.exists_extension {f : X ⟶ Y} [Mono f] (hf : IsWeakEquivalence f)
    {W : SSet.{u}} [SSet.KanComplex W] (a : X ⟶ W) : ∃ b : Y ⟶ W, f ≫ b = a := by
  have := fibration_pre_app f W
  have hlift := hasLiftingProperty_of_fibration_of_isWeakEquivalence (hf.pre_app W)
    (initial.to (𝟙_ SSet.{u}))
  have sq : CommSq (initial.to _) (initial.to (𝟙_ SSet.{u})) ((MonoidalClosed.pre f).app W)
      (curry ((ρ_ X).hom ≫ a)) := ⟨initial.hom_ext _ _⟩
  refine ⟨(ρ_ Y).inv ≫ uncurry sq.lift, ?_⟩
  have h := congrArg uncurry sq.fac_right
  rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq, uncurry_curry] at h
  rw [rightUnitor_inv_naturality_assoc, h, Iso.inv_hom_id_assoc]

variable {J : Type u} [SmallCategory J]

/-- The coextension of a Kan complex is injectively fibrant. -/
theorem injectiveFibrations_coextension (W : SSet.{u}) [SSet.KanComplex W] :
    injectiveFibrations J (terminal.from (homotopyColimit.coextension (J := J) W)) := by
  intro A B i hi
  obtain ⟨hmono, hwe⟩ := hi
  refine ⟨fun {a b} sq => ?_⟩
  have : ∀ j, Mono (i.app j) := hmono
  have := homotopyColimit.mono_map i
  obtain ⟨c, hc⟩ := (isWeakEquivalence_homotopyColimit_map i fun j =>
    (SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).1 (hwe j)).exists_extension
      ((homotopyColimit.adjointHomEquiv A W).symm a)
  refine ⟨⟨⟨homotopyColimit.adjointHomEquiv B W c, ?_, terminal.hom_ext _ _⟩⟩⟩
  rw [← homotopyColimit.adjointHomEquiv_precomp, hc, Equiv.apply_symm_apply]

/-- The coextension of a Kan complex sees every map that the homotopy colimit inverts as a weak
equivalence of mapping spaces. -/
theorem weakEquivalences_mappingSpacePrecomp_coextension (W : SSet.{u}) [SSet.KanComplex W]
    {A A' : J ⥤ SSet.{u}} (s : A ⟶ A')
    (hs : IsWeakEquivalence ((homotopyColimit J).map s)) :
    SSet.weakEquivalences (mappingSpacePrecomp s (homotopyColimit.coextension (J := J) W)) := by
  refine (SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).2 ?_
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_of_isIso (homotopyColimit.mappingSpaceIso A W).hom) ?_
  rw [homotopyColimit.mappingSpacePrecomp_mappingSpaceIso, ← pre_app_eq_eHomWhiskerRight]
  exact (isWeakEquivalence_of_isIso _).comp (hs.pre_app W)

/-- **The homotopy colimit inverts the weak equivalences that are local for maps that it
inverts.** -/
theorem isWeakEquivalence_homotopyColimit_map_of_local {S : MorphismProperty (J ⥤ SSet.{u})}
    (hS : ∀ ⦃A B : J ⥤ SSet.{u}⦄ (s : A ⟶ B), S s → IsWeakEquivalence ((homotopyColimit J).map s))
    {A B : J ⥤ SSet.{u}} {φ : A ⟶ B} (hφ : localWeakEquivalences S φ) :
    IsWeakEquivalence ((homotopyColimit J).map φ) := by
  refine isWeakEquivalence_of_pre_app fun W _ => ?_
  have h := (SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).1
    (hφ (homotopyColimit.coextension W) ⟨injectiveFibrations_coextension W,
      fun A B s hs => weakEquivalences_mappingSpacePrecomp_coextension W s (hS s hs)⟩)
  rw [pre_app_eq_eHomWhiskerRight]
  refine IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_of_isIso (homotopyColimit.mappingSpaceIso B W).hom) ?_
  exact (congrArg IsWeakEquivalence (homotopyColimit.mappingSpacePrecomp_mappingSpaceIso φ W)).mp
    (h.comp (isWeakEquivalence_of_isIso _))

end HigherCat

namespace CartesianSpace

open HigherCat

/-- The homotopy colimit inverts the augmentation of the Čech nerve of a good open cover. -/
theorem isWeakEquivalence_homotopyColimit_map_cech {V : CartesianSpace} {R : Presieve V}
    (hR : R ∈ goodOpenCover.coverings V) :
    IsWeakEquivalence ((homotopyColimit CartesianSpaceᵒᵖ).map
      (Presheaf.cechNerveAugmentation fun i : R.uncurry => i.1.2)) := by
  refine cechNerve.isWeakEquivalence_homotopyColimit_map_augmentation _ (Sieve.generate R) ?_
    (isWeakEquivalence_toUnit_nerve_elements_goodOpenCover hR)
  exact fun W g => ⟨fun ⟨B, h, φ, hφ, e⟩ => ⟨⟨⟨B, φ⟩, hφ⟩, h, e⟩,
    fun ⟨i, h, e⟩ => ⟨_, h, _, i.2, e⟩⟩

/-- **The Borel homotopy colimit inverts the Čech-local weak equivalences.** -/
theorem isWeakEquivalence_borelHomotopyColimit_map_of_cech {G : SSet.{0}} [MonObj G]
    {F F' : CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} G} {φ : F ⟶ F'}
    (hφ : cechWeakEquivalences G φ) :
    IsEquivariantWeakEquivalence ((borelHomotopyColimit CartesianSpaceᵒᵖ G).map φ) :=
  (isWeakEquivalence_homotopyColimit_map_of_local
    (fun _ _ _ ⟨p⟩ => isWeakEquivalence_homotopyColimit_map_cech p.2.2) hφ).tensor_right _

/-- The objectwise weak equivalences are Čech-local weak equivalences. -/
theorem cechWeakEquivalences_of_objectwise {G : SSet.{0}} [MonObj G]
    {F F' : CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} G}
    (φ : F ⟶ F') (h : ∀ U, HigherCat.IsEquivariantWeakEquivalence (φ.app U)) :
    cechWeakEquivalences G φ := fun _ hZ =>
  (SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).2
    (SimplicialPresheaf.isWeakEquivalence_mappingSpacePrecomp_of_app h hZ.1)

end CartesianSpace
