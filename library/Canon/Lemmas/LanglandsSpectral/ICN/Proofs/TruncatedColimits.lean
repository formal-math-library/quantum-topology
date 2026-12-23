import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.Laft.CoconeModel
import Canon.Lemmas.LanglandsSpectral.ICN.CornerColimits
import Canon.Lemmas.LanglandsSpectral.ICN.LegShapes
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ColimitHomology
import Canon.Lemmas.LanglandsSpectral.LS.Laft.ConvergentOfPostnikovLocal

/-!
# Local finite type from Postnikov locality and connected deformations

A Postnikov local prestack with connected deformations along split extensions that carries
filtered colimits of ordinary algebras to colimits of spaces is locally almost of finite type: a
filtered colimit of `n`-truncated animated algebras has a model of semifree algebras whose
homology commutes with it, and each of its members is the stage `n` of its Postnikov tower.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, Chapter 2,
Section 1.7.

## Main results

* `LanglandsSpectral.preservesFilteredColimitsOfTruncated_of_isPostnikovLocal`
* `LanglandsSpectral.isLocallyAlmostOfFiniteType_of_isPostnikovLocal`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.animatedAlgebras InfinityCat
open SSet hiding π₀

attribute [local instance] uliftCategory

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

/-- An algebra whose animated algebra is `n`-truncated is its stage `n`. -/
theorem isHomologyBijective_postnikovMap_of_isTruncated (R : (semifreeAlgebras k).Obj) (n : ℕ)
    (h : IsTruncated n ((toAnimated k).app (op ⦋0⦌) (algebraVertex R))) :
    IsHomologyBijective (postnikovMap (toStrictSemifree R).deg_eq_bot n) := by
  refine isHomologyBijective_of_bijective_homologyModuleMap _ fun q => ?_
  rcases le_or_gt q (n : ℤ) with hq | hq
  · exact bijective_homologyModuleMap_postnikovMap _ hq
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg n) hq.le)
    have := subsingleton_homologyModule_of_homotopyGroup R i (h i (by exact_mod_cast hq))
    have : Subsingleton ((postnikov (toStrictSemifree R).deg_eq_bot n).homologyModule (i : ℤ)) :=
      CommDGAlgCat.subsingleton_homologyModule fun _ ha =>
        eq_zero_of_lt_deg (toStrictSemifree R).deg_eq_bot hq ha
    exact ⟨fun a b _ => Subsingleton.elim (α := R.1.homologyModule (i : ℤ)) a b,
      fun b => ⟨(0 : R.1.homologyModule (i : ℤ)), Subsingleton.elim
        (α := (postnikov (toStrictSemifree R).deg_eq_bot n).homologyModule (i : ℤ)) _ b⟩⟩

/-- Weak equivalence at the start depends on the cocone alone. -/
theorem isWeakEquivalence_start_of_cocone_eq {K S Y : SSet.{u + 1}} {p : Y ⟶ S}
    {h h' : K ⊗ Δ[1] ⟶ S} (e : h = h')
    (hw : HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p (snd (Δ[0] : SSet.{u + 1}) K ▷ Δ[1] ≫ h)) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p (snd (Δ[0] : SSet.{u + 1}) K ▷ Δ[1] ≫ h')) ι₀) :=
  e ▸ hw

/-- **A family of `n`-truncated algebras is that of their stages `n`.** -/
theorem areNaturallyEquivalent_comp_stage {L : SSet.{u + 1}} (g : L ⟶ DGAlgebra k) (n : ℕ)
    (hg : ∀ v, IsTruncated n ((g ≫ toAnimated k).app (op ⦋0⦌) v)) :
    AreNaturallyEquivalent (g ≫ toAnimated k)
      (g ≫ (postnikovTowerForms k).corner (WithInitial.of (op n))) := by
  refine ⟨g ▷ Δ[1] ≫ (postnikovTowerForms k).cornerHomotopy (WithInitial.homTo (op n)), ?_, ?_,
    fun v => ?_⟩
  · rw [SSet.ι₀_comp_assoc, FormsFamily.ι₀_cornerHomotopy, corner_star_postnikovTowerForms]
  · rw [SSet.ι₁_comp_assoc, FormsFamily.ι₁_cornerHomotopy]
    rfl
  · obtain ⟨R, hR⟩ : ∃ R : (semifreeAlgebras k).Obj, algebraVertex R = g.app _ v :=
      ⟨_, (CoherentNerve.eq_ofNerve_zero _).symm⟩
    rw [lift_whiskerRight_assoc, SSet.const_comp, ← hR]
    refine (postnikovTowerForms k).isInvertibleEdge_cornerHomotopy (WithInitial.homTo (op n)) R
      (toStrictSemifree R).deg_eq_bot (postnikov_connective (toStrictSemifree R).deg_eq_bot n) ?_
    refine isHomologyBijective_postnikovMap_of_isTruncated R n ?_
    rw [hR]
    exact hg v

section Legs

/-- What holds at every value of a surjection holds everywhere. -/
theorem forall_of_surjective {A B : Type*} {P : B → Prop} (s : A → B) (hs : Function.Surjective s)
    (h : ∀ a, P (s a)) : ∀ v, P v :=
  hs.forall.2 h

variable {J : Type u} [SmallCategory J] [IsFiltered J]
  {g : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ DGAlgebra k} {R : (DGAlgebra k).obj (op ⦋0⦌)}

/-- The legs of a colimit of animated algebras generate homology. -/
theorem legsGenerate_of_isColimitCocone (hg : ι₁ ≫ g = SSet.const R)
    (hh : InfinityCat.IsColimitCocone (g ≫ toAnimated k) ((toAnimated k).app _ R)) (p : ℕ) :
    LegsGenerate g hg p :=
  exists_stage_homology hg hh p

/-- The legs of a colimit of animated algebras separate homology. -/
theorem legsSeparate_of_isColimitCocone (hg : ι₁ ≫ g = SSet.const R)
    (hh : InfinityCat.IsColimitCocone (g ≫ toAnimated k) ((toAnimated k).app _ R)) (p : ℕ) :
    LegsSeparate g hg p := by
  unfold LegsSeparate
  refine forall_of_surjective nerveEquiv.symm nerveEquiv.symm.surjective ?_
  intro a x x' hx
  refine (exists_homology_eq_later hg hh p (a := a) x x' hx).elim fun b hb => ?_
  refine hb.elim fun f hf => ?_
  refine ⟨nerveEquiv.symm b, nerve.edgeMk f, ?_⟩
  exact hf

end Legs

/-- **Filtered colimits of truncated algebras.** -/
theorem preservesFilteredColimitsOfTruncated_of_isPostnikovLocal {Y : Prestack k}
    (hY : IsPostnikovLocal Y.obj) (hinj : ∀ m : ℕ, InjectiveOnShift Y.obj ((m : ℤ) + 1))
    (hCl : CarriesAlgebraColimits Y) (n : ℕ) :
    Prestack.PreservesFilteredColimitsOfTruncated n Y := by
  intro J _ _ h x hh
  have := animatedAlgebras.quasicategory k
  have hW : leftFibrations Y.obj.hom := Y.property
  obtain ⟨g, R, hg, hcol, htr, hback⟩ := exists_cocone_model (isEquivalence_toAnimated k)
    (isColimitCocone_comp_truncated_ι hh)
  refine hback Y ?_
  have htrunc : ∀ v, IsTruncated n ((g ≫ toAnimated k).app (op ⦋0⦌) v) := fun v =>
    htr n v ((vertex_mem_fullSubcomplex_iff (P := {A | IsTruncated n A}) _).1 (h.app _ v).2)
  let χ := liftShape J
  have : IsFiltered (ULift.{u + 1} J) := IsFiltered.of_equivalence ULift.equivalence
  have : EssentiallySmall.{u} (ULift.{u + 1} J) := EssentiallySmall.mk' ULift.equivalence.symm
  have hst := isWeakEquivalence_start_stage hCl hY hinj (J := ULift.{u + 1} J)
    (fun p => (legsGenerate_of_isColimitCocone hg hcol p).whiskerRight χ)
    (fun p => (legsSeparate_of_isColimitCocone hg hcol p).whiskerRight χ) n
  have hst' := isWeakEquivalence_start_of_shapeIso χ.hom Y.proj
    (g ≫ (postnikovTowerForms k).corner (WithInitial.of (op n)))
    (isWeakEquivalence_start_of_cocone_eq (Category.assoc _ _ _) hst)
  refine isWeakEquivalence_start_of_cocone_eq (p := Y.proj) (Category.id_comp _) ?_
  exact (Eventual.isWeakEquivalence_start_iff_of_areNaturallyEquivalent (W := Y.obj) hW
    (areNaturallyEquivalent_comp_stage g n htrunc) (𝟙 _)).2
    (isWeakEquivalence_start_of_cocone_eq (p := Y.proj) (Category.id_comp _).symm hst')

/-- **Local finite type.** A Postnikov local prestack over a field of characteristic zero with
connected deformations along split extensions, carrying filtered colimits of ordinary algebras to
colimits of spaces, is locally almost of finite type. -/
theorem isLocallyAlmostOfFiniteType_of_isPostnikovLocal {Y : Prestack k}
    (hY : IsPostnikovLocal Y.obj) (hinj : ∀ m : ℕ, InjectiveOnShift Y.obj ((m : ℤ) + 1))
    (hCl : CarriesAlgebraColimits Y) : Prestack.IsLocallyAlmostOfFiniteType Y :=
  ⟨isConvergent_of_isPostnikovLocal (isEquivalence_toAnimated k) hY,
    preservesFilteredColimitsOfTruncated_of_isPostnikovLocal hY hinj hCl⟩

end LanglandsSpectral

end
