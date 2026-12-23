import Canon.DerivedGeometry.AlmostFiniteType
import Canon.Lemmas.DerivedGeometry.ReducedPoints.LaftPoints
import Canon.Lemmas.DerivedGeometry.SpecRestrictedPoints
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.Proofs.CompactCorepresented
import Canon.Lemmas.SatakeTheory.IndCompletion.FilteredColimitsNerve
import Canon.Lemmas.SSet.FilteredContractible
import Canon.Lemmas.SSet.FilteredNerveHomotopy
import Canon.Lemmas.SSet.NerveSmall
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Prestacks locally of finite type and filtered colimits

The values of a prestack on the `n`-truncated algebras are the left Kan extension of those on the
algebras almost of finite type exactly when the prestack takes filtered colimits of `n`-truncated
algebras to colimits of spaces. This compares the two descriptions of prestacks locally of finite
type.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 2,
Corollary 1.6.4.

## Main results

* `FurtherNotions.LocallyFiniteType.finiteRestriction n Y`: the points over the `n`-truncated algebras
  almost of finite type, among those over all `n`-truncated ones.
* `FurtherNotions.LocallyFiniteType.preservesFilteredColimitsOfTruncated_spec`: affine prestacks of
  compact objects.
* `FurtherNotions.LocallyFiniteType.preservesFilteredColimitsOfTruncated_iff`: the comparison.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open DerivedGeometry DerivedGeometry.animatedAlgebras DerivedGeometry.Prestack

noncomputable section

namespace FurtherNotions.LocallyFiniteType

/-- The nerve of a filtered category is weakly contractible. -/
theorem isWeakEquivalence_toUnit_nerve (J : Type u) [SmallCategory J] [IsFiltered J] :
    HigherCat.IsWeakEquivalence (toUnit (nerve (AsSmall.{u + 1} J) : SSet.{u + 1})) := by
  have h := CobordismProgram.isWeakEquivalence_of_sSet
    (isContractible_of_finite_nullhomotopic
      (K := (nerve (AsSmall.{u + 1} J) : SSet.{u + 1})) fun S _ s =>
        exists_homotopy_const_nerve_of_isFiltered S s)
  rw [toUnit_unique (toUnit _) (stdSimplex.isTerminalObj₀.from _ ≫ toUnit _)]
  exact h.comp Eventual.isWeakEquivalence_toUnit_point

section

variable {C C' K L Y Y' : SSet.{u}}

/-- The base change of a map over `C'` along the base change of a left fibration. -/
theorem isWeakEquivalence_fst_iff_of_isPullback (g : K ⟶ L) (l : L ⟶ C') {c : C' ⟶ C} {p : Y ⟶ C}
    {p' : Y' ⟶ C'} {b : Y' ⟶ Y} (sq : IsPullback b p' p c) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p' l) g) ↔
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p (l ≫ c)) g) := by
  let e₁ := ((IsPullback.of_hasPullback p' l).paste_horiz sq).isoPullback
  have he₁ : e₁.hom ≫ pullback.snd p (l ≫ c) = pullback.snd p' l ≫ 𝟙 L :=
    (IsPullback.isoPullback_hom_snd _).trans (Category.comp_id _).symm
  have sq₀ : IsPullback (pullback.fst (pullback.snd p' l) g ≫ e₁.hom)
      (pullback.snd (pullback.snd p' l) g) (pullback.snd p (l ≫ c)) g := by
    simpa using (IsPullback.of_hasPullback (pullback.snd p' l) g).paste_horiz
      (IsPullback.of_horiz_isIso ⟨he₁⟩)
  have e := sq₀.isoPullback_hom_fst
  refine ⟨fun hw => (HigherCat.isWeakEquivalence_of_isIso sq₀.isoPullback.hom).of_comp_left ?_,
    fun hw => (HigherCat.isWeakEquivalence_of_isIso e₁.hom).of_comp_right ?_⟩
  · rw [e]
    exact hw.comp (HigherCat.isWeakEquivalence_of_isIso _)
  · rw [← e]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp hw

end

variable {k : Type u} [CommRing k]

/-- The points over a diagram are the base change of those over all algebras. -/
theorem isPullback_point (Y : Prestack k) {N : SSet.{u + 1}} (g : N ⟶ animatedAlgebras k) :
    IsPullback (restrictedPoints.point Y g) (restrictedPoints.base Y g) Y.proj g :=
  isPullback_fibreProduct Y.proj g

/-- The restriction of the points of a prestack over a diagram `g` along a map of diagrams. -/
def restrictionMap (Y : Prestack k) {M N : SSet.{u + 1}} (a : M ⟶ N) (g : N ⟶ animatedAlgebras k) :
    (restrictedPoints Y (a ≫ g) : SSet.{u + 1}) ⟶ restrictedPoints Y g :=
  (isPullback_point Y g).lift (restrictedPoints.point Y (a ≫ g))
    (restrictedPoints.base Y (a ≫ g) ≫ a) ((isPullback_point Y (a ≫ g)).w.trans (by simp))

/-- The restriction of the points is the base change. -/
theorem isPullback_restrictionMap (Y : Prestack k) {M N : SSet.{u + 1}} (a : M ⟶ N)
    (g : N ⟶ animatedAlgebras k) :
    IsPullback (restrictionMap Y a g) (restrictedPoints.base Y (a ≫ g))
      (restrictedPoints.base Y g) a := by
  refine IsPullback.of_right ?_ ((isPullback_point Y g).lift_snd _ _ _) (isPullback_point Y g)
  rw [restrictionMap, IsPullback.lift_fst]
  exact isPullback_point Y (a ≫ g)

variable {n : ℕ}

/-- The points of a prestack over the `n`-truncated algebras take a cocone to a colimit when the
points over all algebras do. -/
theorem isWeakEquivalence_start_iff_pointsAtStart (Y : Prestack k) {K : SSet.{u + 1}}
    (h : K ⊗ Δ[1] ⟶ (truncated (k := k) n : SSet.{u + 1})) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd
      (restrictedPoints.base Y (truncated n).ι) (snd (Δ[0] : SSet.{u + 1}) K ▷ Δ[1] ≫ h)) ι₀) ↔
      SSet.IsWeakEquivalence (pointsAtStart Y (h ≫ (truncated n).ι)) :=
  (isWeakEquivalence_fst_iff_of_isPullback _ _ (isPullback_point Y (truncated n).ι)).trans
    ((isWeakEquivalence_fst_iff_pointsAtStart Y _ (Category.assoc _ _ _).symm).trans
      (Ulift.isWeakEquivalence_iff_higherCat _).symm)

/-- The points of `Spec A` over the `n`-truncated algebras are generated by the identity of `A`. -/
theorem exists_leftAnodyne_spec (A : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌) :
    ∃ e : (Δ[0] : SSet.{u + 1}) ⟶ restrictedPoints (Spec A.1) (truncated n).ι,
      leftAnodyne e ∧ e ≫ restrictedPoints.base (Spec A.1) (truncated n).ι = SSet.const A := by
  have := animatedAlgebras.quasicategory k
  let v : (restrictedPoints (Spec A.1) (truncated n).ι : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(Spec.identityPoint A.1, A), Spec.proj_identityPoint A.1⟩
  have hv : InfinityCat.IsStronglyInitial v :=
    isStronglyInitial_restrictedPoints (InfinityCat.isEquivalence_of_isIso (𝟙 _))
      (Category.id_comp _) v (InfinityCat.HomInitial.isStronglyInitial_identity _)
  refine ⟨yonedaEquiv.symm v, hv.leftAnodyne, ?_⟩
  rw [yonedaEquiv_symm_comp]
  exact InfinityCat.altSliceOver.yonedaEquiv_symm_eq_const A

/-- The points of a prestack over the `n`-truncated algebras form a left fibration. -/
theorem leftFibrations_base (Y : Prestack k) :
    leftFibrations (restrictedPoints.base Y (truncated (k := k) n).ι) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_point _ _) Y.property

/-- An affine prestack that preserves filtered colimits of `n`-truncated algebras gives such a
functor corepresented by an `n`-truncated algebra. -/
theorem corepresentedPreserves_of_spec {A : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌}
    (hA : PreservesFilteredColimitsOfTruncated n (Spec A.1)) {J : Type u} [SmallCategory J]
    [IsFiltered J] {h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ (truncated (k := k) n : SSet.{u + 1})}
    {x : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌} (hx : InfinityCat.IsColimitCocone h x) :
    CorepresentedPreserves (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ h) A := by
  obtain ⟨e, he, heA⟩ := exists_leftAnodyne_spec A
  exact ⟨_, _, e, leftFibrations_base _, he, heA,
    (isWeakEquivalence_start_iff_pointsAtStart _ h).2 (hA J h x hx)⟩

/-- The affine prestack of a compact object among the `n`-truncated algebras preserves their
filtered colimits. -/
theorem preservesFilteredColimitsOfTruncated_spec
    {A : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌}
    (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0 A) :
    PreservesFilteredColimitsOfTruncated n (Spec A.1) := by
  intro J _ _ h x hx
  have := animatedAlgebras.quasicategory k
  have : Small.{u} (AsSmall.{u + 1} J) := inferInstanceAs (Small.{u} (ULift J))
  have : LocallySmall.{u} (AsSmall.{u + 1} J) :=
    ⟨fun a b => inferInstanceAs (Small.{u} (ULift (AsSmall.down.obj a ⟶ AsSmall.down.obj b)))⟩
  obtain ⟨e, he, heA⟩ := exists_leftAnodyne_spec A
  refine (isWeakEquivalence_start_iff_pointsAtStart _ h).1
    (isWeakEquivalence_start_of_leftAnodyne (leftFibrations_base _) he fun y => ?_)
  rw [heA]
  exact corepresentedPreserves_of_isCardinalCompact hA
    (small_nerve_obj_of_locallySmall.{u, u + 1, u + 1} (AsSmall.{u + 1} J))
    SatakeTheory.IndCompletion.isCardinalFiltered_nerve.{u, u + 1, u + 1} hx

variable (k n) in
/-- The algebras almost of finite type among the `n`-truncated ones. -/
abbrev finiteTruncated : (truncated (k := k) n : SSet.{u + 1}).Subcomplex :=
  InfinityCat.fullSubcomplex _ {A | IsAlmostFiniteType A.1}

variable (n) in
/-- The points of a prestack over the `n`-truncated algebras almost of finite type, among those over
all `n`-truncated algebras. The prestack is the left Kan extension of its restriction to the former
when this map is universal among maps to left fibrations. -/
def finiteRestriction (Y : Prestack k) :
    Over.mk (restrictedPoints.base Y ((finiteTruncated k n).ι ≫ (truncated n).ι) ≫
      (finiteTruncated k n).ι) ⟶ Over.mk (restrictedPoints.base Y (truncated n).ι) :=
  Over.homMk (restrictionMap Y (finiteTruncated k n).ι (truncated n).ι)
    (isPullback_restrictionMap Y _ _).w

/-- An `n`-truncated algebra is a *filtered colimit of algebras almost of finite type* if it is the
colimit, among the `n`-truncated algebras, of a small filtered diagram of algebras almost of finite
type. -/
def IsFilteredColimitOfFinite (x : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
    (h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ (truncated (k := k) n : SSet.{u + 1})),
    InfinityCat.IsColimitCocone h x ∧ ∀ j, IsAlmostFiniteType ((ι₀ ≫ h).app _ j).1

/-- **Locally of finite type means preserving filtered colimits**, if algebras almost of finite type
corepresent functors that preserve filtered colimits of `n`-truncated algebras and every
`n`-truncated algebra is a filtered colimit of those almost of finite type. -/
theorem preservesFilteredColimitsOfTruncated_iff (Y : Prestack k)
    (hc : ∀ A : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌, IsAlmostFiniteType A.1 →
      PreservesFilteredColimitsOfTruncated n (Spec A.1))
    (hgen : ∀ x : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌, IsFilteredColimitOfFinite x) :
    PreservesFilteredColimitsOfTruncated n Y ↔ IsUniversalMapTo ⊤ (finiteRestriction n Y) := by
  have := animatedAlgebras.quasicategory k
  refine ⟨fun hY => isUniversalMapTo_of_isWeakEquivalence_start (leftFibrations_base Y)
    (isPullback_restrictionMap Y _ _) fun x => ?_, fun hY J _ _ h x hx => ?_⟩
  · obtain ⟨J, _, _, h, hx, hf⟩ := hgen x
    refine ⟨nerve (AsSmall.{u + 1} J), snd _ _ ▷ Δ[1] ≫ h, isWeakEquivalence_toUnit_nerve J,
      ⟨nerveEquiv.symm IsFiltered.nonempty.some⟩, ?_, fun t => ?_,
      (isWeakEquivalence_start_iff_pointsAtStart Y h).2 (hY J h x hx),
      fun s hs => corepresentedPreserves_of_spec (hc s hs) hx⟩
    · rw [ι₁_comp_assoc, hx.1]
      rfl
    · exact hf t.2
  · exact (isWeakEquivalence_start_iff_pointsAtStart Y h).1
      (isWeakEquivalence_start_of_isUniversalMapTo hY fun y =>
        corepresentedPreserves_of_spec (hc _
          ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (y.1.2).2)) hx)

end FurtherNotions.LocallyFiniteType

end
