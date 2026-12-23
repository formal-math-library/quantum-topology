import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.Laft.CoconeModel
import Canon.Bridge.Proofs.DerivedGeometry.Laft.SpaceClasses
import Canon.Bridge.Proofs.DerivedGeometry.SemifreeModels
import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.SpecPostnikovLocal
import Canon.Lemmas.DerivedGeometry.ProperPushforward.AlmostFiniteTypeModels
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowModels
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.LanglandsSpectral.LS.Laft.ConvergentOfPostnikovLocal
import Canon.Lemmas.LanglandsSpectral.SL.AtlasAccessible
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.FiniteStages
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.Proofs.CompactCells
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.Proofs.MorphismTransfer
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.Proofs.StageMaps

/-!
# Affine prestacks almost of finite type

Let `A` be an animated algebra almost of finite type over a Noetherian `ℚ`-algebra.  It has a model
with finitely many cells in each degree.  Maps to an `n`-truncated algebra depend on the cells of
degree at most `n + 1`, which form a compact algebra, so the prestack `Spec A` carries filtered
colimits of `n`-truncated algebras to colimits of spaces.  As affine prestacks are convergent,
`Spec A` is locally almost of finite type.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, Chapter 2,
Section 1.7.

* `FurtherNotions.LocallyFiniteType.preservesFilteredColimitsOfTruncated_of_isAlmostFiniteType`:
  filtered colimits.
* `FurtherNotions.LocallyFiniteType.isLocallyAlmostOfFiniteType_spec`: local finite type.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits SSet
open InfinityCat CommDGAlgCat DerivedGeometry
open DerivedGeometry.GroundModules (ground)

noncomputable section

namespace FurtherNotions.LocallyFiniteType

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A semifree algebra whose animated algebra is `n`-truncated is its stage `n`. -/
theorem isHomologyBijective_postnikovMap {R : (semifreeAlgebras k).Obj} {n : ℕ}
    (h : animatedAlgebras.IsTruncated n ((toAnimated k).app (op ⦋0⦌) (algebraVertex R))) :
    IsHomologyBijective (postnikovMap R.2.deg_eq_bot n) := by
  refine isHomologyBijective_of_bijective_homologyModuleMap _ fun q => ?_
  rcases le_or_gt q (n : ℤ) with hq | hq
  · exact bijective_homologyModuleMap_postnikovMap _ hq
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg n) hq.le)
  have : Subsingleton (R.1.homologyModule (i : ℤ)) :=
    (homotopyGroupEquiv (algebraVertex R : (DGAlgebra k).obj (op ⦋0⦌)) (0 : Fin 1) i).toEquiv
      |>.subsingleton_congr.2 (h i (by exact_mod_cast hq))
  have : Subsingleton ((postnikov R.2.deg_eq_bot n).homologyModule (i : ℤ)) :=
    CommDGAlgCat.subsingleton_homologyModule fun _ ha => eq_zero_of_lt_deg R.2.deg_eq_bot hq ha
  exact ⟨fun a b _ => Subsingleton.elim (α := R.1.homologyModule (i : ℤ)) a b,
    fun b => ⟨(0 : R.1.homologyModule (i : ℤ)), Subsingleton.elim
      (α := (postnikov R.2.deg_eq_bot n).homologyModule (i : ℤ)) _ b⟩⟩

variable (T : CellTower.{u} (ground k).1) [hT : ∀ m, Finite (T.Cell (T.stage m).state)]

/-- A stage, as a semifree algebra. -/
abbrev semifreeStage (m : ℕ) : (semifreeAlgebras k).Obj :=
  ⟨(T.stage m).R, isSemifree_stage T (ground k).2 m⟩

include hT in
/-- The stages of a tower with finitely many cells in each degree are compact. -/
theorem isCardinalCompact_stage (m : ℕ) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 (algebraVertex (semifreeStage T m)) := by
  induction m with
  | zero => exact isCardinalCompact_ground
  | succ m ih => exact isCardinalCompact_ofCycles m (R := semifreeStage T m) ih _ _

include hT in
/-- **Maps out of an algebra with finitely many cells in each degree commute with filtered colimits
of truncated algebras.** -/
theorem isWeakEquivalence_start {J : Type u} [SmallCategory J] [IsFiltered J]
    {g : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ DGAlgebra k} {x : (DGAlgebra k) _⦋0⦌}
    (hg : InfinityCat.IsColimitCocone g x) {n : ℕ}
    (htr : ∀ v, animatedAlgebras.IsTruncated n ((g ≫ toAnimated k).app (op ⦋0⦌) v)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd
      (altSlice.forget (SSet.const (algebraVertex T.extension.semifreeTotal) :
        (Δ[0] : SSet.{u + 1}) ⟶ DGAlgebra k))
      (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ g)) ι₀) := by
  have := quasicategory_dgAlgebra k
  have : ∀ R S : (semifreeAlgebras k).Obj, SSet.KanComplex (SimplicialCategory.sHom R S) :=
    fun R S => kanComplex_mapsUnderForms S.1 R.2
  refine isWeakEquivalence_start_of_sPrecomp (r := semifreeStage T (n + 2))
    (s := T.extension.semifreeTotal) (homOfMap (T.embHom (n + 2))) g (fun v S hS => ?_) ?_
  · rw [sPrecomp_homOfMap]
    refine isHomotopyEquivalence_mapsPrecomp_embHom T (ground k).2 le_rfl S.2.deg_eq_bot
      (isHomologyBijective_postnikovMap ?_)
    exact (congrArg (fun w => animatedAlgebras.IsTruncated n ((toAnimated k).app (op ⦋0⦌) w)) hS).mp
      (htr v)
  · have := small_nerve_asSmall J
    exact LanglandsSpectral.isWeakEquivalence_start_of_isCardinalCompact (κ := Cardinal.aleph0.{u})
      isCardinalFiltered_aleph0_nerve hg (altSlice.leftFibrations_forget _)
      (HomInitial.isStronglyInitial_identity _) (isCardinalCompact_stage T (n + 2))

open SSet.Truncated (HomotopyCategory)

/-- **Affine prestacks almost of finite type carry filtered colimits of truncated algebras to
colimits of spaces.** -/
theorem preservesFilteredColimitsOfTruncated_of_isAlmostFiniteType [IsNoetherianRing k]
    {A : (animatedAlgebras k) _⦋0⦌} (hA : animatedAlgebras.IsAlmostFiniteType A) (n : ℕ) :
    Prestack.PreservesFilteredColimitsOfTruncated n (Prestack.Spec A) := by
  intro J _ _ h x hh
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  -- a model with finitely many cells in each degree
  obtain ⟨R, e, he⟩ := exists_semifreeModel A
  obtain ⟨hR₀, hR⟩ := (isAlmostFiniteType_toAnimated_iff (algebraVertex R)).1
    ((animatedAlgebras.isAlmostFiniteType_iff_of_isInvertibleEdge e
      ((isInvertibleEdge_iff_edge _).2 he)).2 hA)
  have hneg : ∀ S : (semifreeAlgebras k).Obj, ∀ i : ℤ, i < 0 → ∀ a ∈ S.1.obj.deg i, a = 0 :=
    fun S i hi a ha => (Submodule.eq_bot_iff _).1 (S.2.deg_eq_bot i hi) a ha
  obtain ⟨T, p, hp, hT⟩ := exists_finite_cellTower (Q := (ground k).1) hR₀ hR (hneg R)
    (fromGround R.1) (hneg (ground k)) (inferInstanceAs (Algebra.FiniteType k k))
  let E := T.extension.semifreeTotal
  let e' := (algebraEdge (R := E) (S := R) p).map (toAnimated k)
  have he' : SSet.IsInvertibleEdge _ e'.edge := (isInvertibleEdge_iff_edge _).1
    ((hp.isInvertibleEdge_algebraEdge (R := E) (S := R)).map (toAnimated k))
  have := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 he
  have := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 he'
  let θ := HomotopyCategory.homMk e'.toTruncated ≫ HomotopyCategory.homMk e.toTruncated
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq (inv θ)
  have : IsIso (HomotopyCategory.homMk ε.toTruncated) := hε ▸ inferInstance
  have hη : IsUniversalArrow (toAnimated k) ε :=
    (isUniversalArrow_id_of_isHomotopyEquivalence (toAnimated k) fun w =>
      isFullyFaithful_iff.1 (isEquivalence_toAnimated k).isFullyFaithful_mapSpace (algebraVertex E)
        w).precomp_of_isIso ε
      ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _))
  -- the colimit, in dg algebras
  obtain ⟨g, S, hg, hcol, htr, hback⟩ := exists_cocone_model (isEquivalence_toAnimated k)
    (isColimitCocone_comp_truncated_ι hh)
  refine hback _ ?_
  have sq : IsPullback
      (pullback.fst (Prestack.Spec A).proj (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ g ≫ toAnimated k))
      (pullback.snd (Prestack.Spec A).proj (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ g ≫ toAnimated k))
      (Prestack.Spec A).proj ((snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ g) ≫ toAnimated k) := by
    rw [Category.assoc]
    exact IsPullback.of_hasPullback _ _
  have hstart := isWeakEquivalence_start T
    (((isEquivalence_toAnimated k).isColimitCocone_comp_iff hg).1 hcol) (n := n) fun v =>
      htr n v ((vertex_mem_fullSubcomplex_iff (P := {A | animatedAlgebras.IsTruncated n A}) _).1
        (h.app _ v).2)
  exact isWeakEquivalence_totals_comp hη (IsPullback.of_hasPullback _ _) sq hstart

/-- **Affine prestacks almost of finite type are locally almost of finite type.** -/
theorem isLocallyAlmostOfFiniteType_spec {k : Type u} [Field k] [CharZero k]
    {A : (animatedAlgebras k) _⦋0⦌} (hA : animatedAlgebras.IsAlmostFiniteType A) :
    Prestack.IsLocallyAlmostOfFiniteType (Prestack.Spec A) :=
  ⟨LanglandsSpectral.isConvergent_of_isPostnikovLocal (isEquivalence_toAnimated k)
    (isPostnikovLocal_spec (isEquivalence_toAnimated k) A),
    preservesFilteredColimitsOfTruncated_of_isAlmostFiniteType hA⟩

end FurtherNotions.LocallyFiniteType
