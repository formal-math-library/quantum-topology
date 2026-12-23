import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.LocallyCoCartesianSections
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.LanglandsSpectral.CF.EmptyColours
import Canon.Lemmas.LanglandsSpectral.TORI.LocallyCoCartesianEquivalence
import Canon.Lemmas.LanglandsSpectral.TORI.StrictInverse

/-!
# Intertwining Hecke functors by an inverse map of families

An equivalence from the spectral side to the family over the sources of a Satake functor that is
the identity on colours and scalars has an inverse of the same kind.  The inverse is a map of
families that carries values to values and preserves colimits, so it intertwines Hecke functors
as soon as it agrees with the given functor over the module alone.

## Main results

* `LanglandsSpectral.exists_intertwinesHecke_of_equivalence`: the inverse intertwines.
* `LanglandsSpectral.exists_equivalence_intertwinesHecke`: an equivalence that does, from a
  fibrewise equivalence of coCartesian fibrations.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {A B P L Q C : SSet.{u + 1}}
  {qA : A ⟶ nerve HeckeActionOperad.{u + 1}} {qB : B ⟶ nerve HeckeActionOperad.{u + 1}}
  {coloursA : A ⟶ Q} {scalarsA : A ⟶ C} {S : representationFamily X BG ⟶ Q}
  {coloursB : B ⟶ representationFamily X BG} {scalarsB : B ⟶ C}
  {includeA : P ⟶ fibre qA moduleVertex} {includeB : L ⟶ fibre qB moduleVertex}
  {e : P ⟶ fibre (pullback.fst coloursA S ≫ qA) moduleVertex}
  {Ψ : B ⟶ satakeDomain coloursA S}

/-- **The inverse of an equivalence of families intertwines Hecke functors**: it is enough that
over the module alone `e` is `c` followed by the equivalence. -/
theorem exists_intertwinesHecke_of_equivalence
    [SSet.InnerFibration (pullback.fst coloursA S ≫ qA)] (hqB : InfinityCat.IsIsofibration qB)
    (hr : InfinityCat.IsIsofibration (lift qB (lift coloursB scalarsB))) (hΨ : IsEquivalence Ψ)
    (hq : Ψ ≫ pullback.fst coloursA S ≫ qA = qB)
    (hcol : Ψ ≫ pullback.snd coloursA S = coloursB)
    (hsc : Ψ ≫ pullback.fst coloursA S ≫ scalarsA = scalarsB)
    (hv : HasActionValues (pullback.fst coloursA S ≫ qA))
    (hu : IsUnitalAt (pullback.fst coloursA S ≫ qA) (pullback.snd coloursA S)
      (IsTrivialColour X η))
    (he : e ≫ (fibre _ moduleVertex).ι ≫ pullback.fst coloursA S =
      includeA ≫ (fibre qA moduleVertex).ι)
    {c : P ⟶ L}
    (hc : AreNaturallyEquivalent e (c ≫ includeB ≫ fibreMap Ψ hq moduleVertex)) :
    ∃ Φ, IntertwinesHecke qB X η qA scalarsA coloursB scalarsB includeA includeB Φ e c := by
  obtain ⟨Φ, hΦ, hΦe, hΨΦ⟩ := exists_strict_isEquivalenceOver
    (s := lift (pullback.fst coloursA S ≫ qA)
      (lift (pullback.snd coloursA S) (pullback.fst coloursA S ≫ scalarsA)))
    hr hqB (lift_fst _ _) (lift_fst _ _) hΨ (by rw [comp_lift, comp_lift, hq, hcol, hsc])
  have hΦ' := congrArg (· ≫ snd _ _) hΦ
  simp only [lift_snd, comp_lift] at hΦ'
  have hcolours : Φ ≫ coloursB = pullback.snd coloursA S := by
    simpa using congrArg (· ≫ fst _ _) hΦ'
  have := (isCoCartesianFibration_representationFamily X BG).1
  have := hqB.2.2.1
  have hfib := fun s => hΦe.isEquivalence_fibreMap s
  refine ⟨Φ, ⟨hΦe.1, preservesLocallyCoCartesianEdges_of_isEquivalenceOver hΦe, fun s => ?_⟩,
    hcolours ▸ CatTransfer.areNaturallyEquivalentOver_rfl _,
    by simpa using congrArg (· ≫ snd _ _) hΦ',
    hv, hu, he, ?_⟩
  · have := quasicategory_fibre (pullback.fst coloursA S ≫ qA) s
    have := quasicategory_fibre qB s
    exact (hfib s).preservesSmallColimits
  · have := quasicategory_fibre qB moduleVertex
    have h₁ : AreNaturallyEquivalent
        (fibreMap Ψ hq moduleVertex ≫ fibreMap Φ hΦe.1 moduleVertex) (𝟙 _) := by
      have h := AreNaturallyEquivalentOver.fibreMap (p := qB)
        (hF := show (Ψ ≫ Φ) ≫ qB = qB by rw [Category.assoc, hΦe.1, hq])
        (hG := Category.id_comp qB) hΨΦ moduleVertex
      convert h using 1 <;> simp [← cancel_mono (fibre qB moduleVertex).ι]
    have h₂ := hc.comp_right (fibreMap Φ hΦe.1 moduleVertex)
    simp only [Category.assoc] at h₂
    have h₃ := (h₁.comp_left includeB).comp_left c
    rw [Category.comp_id] at h₃
    exact h₂.trans h₃

/-- **An equivalence that intertwines Hecke functors**, from a map of coCartesian fibrations that
is an equivalence on each fibre and is the given equivalence `d` over the module alone. -/
theorem exists_equivalence_intertwinesHecke
    (hA : IsCoCartesianFibration (pullback.fst coloursA S ≫ qA)) (hB : IsCoCartesianFibration qB)
    (hr : InfinityCat.IsIsofibration (lift qB (lift coloursB scalarsB)))
    (hq : Ψ ≫ pullback.fst coloursA S ≫ qA = qB)
    (hΨc : PreservesLocallyCoCartesianEdges qB (pullback.fst coloursA S ≫ qA) Ψ)
    (hΨ : ∀ s, IsEquivalence (fibreMap Ψ hq s))
    (hcol : Ψ ≫ pullback.snd coloursA S = coloursB)
    (hsc : Ψ ≫ pullback.fst coloursA S ≫ scalarsA = scalarsB)
    (hu : IsUnitalAt (pullback.fst coloursA S ≫ qA) (pullback.snd coloursA S)
      (IsTrivialColour X η))
    (he : e ≫ (fibre _ moduleVertex).ι ≫ pullback.fst coloursA S =
      includeA ≫ (fibre qA moduleVertex).ι)
    {d : L ⟶ P} (hd : IsEquivalence d)
    (hde : AreNaturallyEquivalent (includeB ≫ fibreMap Ψ hq moduleVertex) (d ≫ e)) :
    ∃ (c : P ⟶ L) (Φ : satakeDomain coloursA S ⟶ B), IsEquivalence c ∧
      IntertwinesHecke qB X η qA scalarsA coloursB scalarsB includeA includeB Φ e c := by
  have := hA.1
  obtain ⟨hL, hP, g, h₁, h₂⟩ := id hd
  have := quasicategory_fibre (pullback.fst coloursA S ≫ qA) moduleVertex
  refine ⟨g, ?_⟩
  have hΨ' : IsEquivalence Ψ := by
    subst hq
    exact isEquivalence_of_fibrewise hA hB (fun a ha =>
      (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA _).2
        (hΨc a ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hB a).1 ha))) hΨ
  have hc : AreNaturallyEquivalent e (g ≫ includeB ≫ fibreMap Ψ hq moduleVertex) := by
    have h := (h₂.comp_right e).symm.trans
      ((Category.assoc g d e).symm ▸ (hde.symm.comp_left g))
    simpa using h
  obtain ⟨Φ, hΦ⟩ := exists_intertwinesHecke_of_equivalence
    (isIsofibration_of_isCoCartesianFibration hB) hr hΨ' hq hcol hsc
    (hasActionValues_of_isCoCartesianFibration hA) hu he hc
  exact ⟨Φ, ⟨hP, hL, d, h₂.symm, h₁.symm⟩, hΦ⟩

end LanglandsSpectral

end
