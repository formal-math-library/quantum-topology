import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.LocallyCoCartesianSections
import Canon.Lemmas.LanglandsSpectral.TORI.LocallyCoCartesianEquivalence
import Canon.Lemmas.LanglandsSpectral.TORI.StrictInverse

/-!
# Inverses of equivalences of families that keep colours up to equivalence

A Langlands functor is read on colours up to natural equivalence over the operators.  An
equivalence of families that is strict on scalars and keeps colours up to such an equivalence has
an inverse of the same kind, so it gives a map of families in the direction of a Langlands
functor.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.

## Main results

* `LanglandsTheory.exists_inverse_keeping_colours`: the inverse.
* `LanglandsTheory.exists_heckeMap_keeping_colours`: as a map of families over the Hecke operators.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsStatement LanglandsSpectral

noncomputable section

namespace LanglandsTheory

section General

variable {A B C D K R S T : SSet.{u}}

/-- Natural equivalence over a base is kept by composition with a map of inner fibrations over a
map of bases. -/
theorem areNaturallyEquivalentOver_comp_base {q : A ⟶ S} {r : R ⟶ T} [InnerFibration r]
    {m : S ⟶ T} (φ : A ⟶ R) (hφ : φ ≫ r = q ≫ m) {F G : C ⟶ A}
    (h : AreNaturallyEquivalentOver q F G) :
    AreNaturallyEquivalentOver r (F ≫ φ) (G ≫ φ) := by
  obtain ⟨H, h₀, h₁, hHq, hH⟩ := h.exists_invertibleTransformation
  refine areNaturallyEquivalentOver_of_transformation (H ≫ φ) (by rw [reassoc_of% h₀])
    (by rw [reassoc_of% h₁]) ?_ fun x => ?_
  · rw [Category.assoc, hφ, reassoc_of% hHq, Category.assoc, hφ]
  · exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map φ) (yonedaEquiv_comp _ _).symm
      ((hH x).map φ)

/-- **An equivalence over the base that keeps colours up to equivalence has an inverse that does,
and that is strict over the target of an isofibration.** -/
theorem exists_inverse_keeping_colours {q : A ⟶ S} {qB : B ⟶ S} {r : B ⟶ K} {s : A ⟶ K}
    {ρ : K ⟶ S} [InnerFibration q] (hqB : InfinityCat.IsIsofibration qB)
    (hr : InfinityCat.IsIsofibration r) (hρ : r ≫ ρ = qB) (hρ' : s ≫ ρ = q) {Ψ : B ⟶ A}
    (hΨ : IsEquivalence Ψ) (hs : Ψ ≫ s = r) [Quasicategory R] {qR : R ⟶ T} {m : S ⟶ T}
    {coloursA : A ⟶ R} {coloursB : B ⟶ R} (hA : coloursA ≫ qR = q ≫ m)
    (hcol : AreNaturallyEquivalentOver qR (Ψ ≫ coloursA) coloursB) :
    ∃ Φ : A ⟶ B, Φ ≫ r = s ∧ IsEquivalenceOver q qB Φ ∧
      AreNaturallyEquivalentOver qB (Ψ ≫ Φ) (𝟙 B) ∧
      AreNaturallyEquivalentOver qR (Φ ≫ coloursB) coloursA := by
  obtain ⟨Φ, hΦ, hΦe, hΨΦ⟩ := exists_strict_isEquivalenceOver hr hqB hρ hρ' hΨ hs
  have := hΨ.2.1
  have := hΨ.1
  have := hcol.innerFibration
  have hΨq : Ψ ≫ q = qB := by rw [← hρ', reassoc_of% hs, hρ]
  obtain ⟨hΦq, G, hG, hG₁, hG₂⟩ := id hΦe
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left (Φ ≫ Ψ) hG₁
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_right G hG
    (CatTransfer.areNaturallyEquivalentOver_comp_left Φ hΨΦ)
  simp only [Category.comp_id, Category.assoc] at h₁ h₂
  have h₃ : AreNaturallyEquivalentOver q (Φ ≫ Ψ) (𝟙 A) :=
    areNaturallyEquivalentOver_trans (areNaturallyEquivalentOver_trans h₁ h₂)
      (areNaturallyEquivalentOver_symm hG₁)
  have h₄ := areNaturallyEquivalentOver_comp_base coloursA hA h₃
  rw [Category.assoc, Category.id_comp] at h₄
  exact ⟨Φ, hΦ, hΦe, hΨΦ, areNaturallyEquivalentOver_trans
    (areNaturallyEquivalentOver_symm (CatTransfer.areNaturallyEquivalentOver_comp_left Φ hcol))
    h₄⟩

end General

variable {A B P L R C T : SSet.{u + 1}} {qA : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {qB : B ⟶ nerve HeckeActionOperad.{u + 1}} {qR : R ⟶ nerve FactorisationOperad.{u + 1}}
  {projC : C ⟶ T} {m : nerve HeckeActionOperad.{u + 1} ⟶ T}
  {coloursA : A ⟶ R} {coloursB : B ⟶ R} {scalarsA : A ⟶ C} {scalarsB : B ⟶ C}
  {e : P ⟶ fibre qA moduleVertex} {includeB : L ⟶ fibre qB moduleVertex} {Ψ : B ⟶ A}

/-- **A map of families in the direction of a Langlands functor.**  The inverse of an equivalence
of families that keeps scalars and, up to equivalence, colours is a map of families of the same
kind, and over the module alone it takes `e` to `c` when `e` is `c` followed by the
equivalence. -/
theorem exists_heckeMap_keeping_colours [InnerFibration qA]
    (hqB : InfinityCat.IsIsofibration qB)
    {hsB : scalarsB ≫ projC = qB ≫ m} (hsA : scalarsA ≫ projC = qA ≫ m)
    (hr : InfinityCat.IsIsofibration (Limits.pullback.lift scalarsB qB hsB))
    (hΨ : IsEquivalence Ψ)
    (hq : Ψ ≫ qA = qB) (hsc : Ψ ≫ scalarsA = scalarsB) [Quasicategory R]
    (hA : coloursA ≫ qR = qA ≫ nerveMap HeckeActionOperad.algebraPart)
    (hcol : AreNaturallyEquivalentOver qR (Ψ ≫ coloursA) coloursB)
    {c : P ⟶ L} (hc : AreNaturallyEquivalent e (c ≫ includeB ≫ fibreMap Ψ hq moduleVertex)) :
    ∃ (Φ : A ⟶ B) (h : IsHeckeMap qA qB Φ),
      IsEquivalence Φ ∧
      AreNaturallyEquivalentOver qR (Φ ≫ coloursB) coloursA ∧
      Φ ≫ scalarsB = scalarsA ∧
      AreNaturallyEquivalent (e ≫ fibreMap Φ h.proj moduleVertex) (c ≫ includeB) := by
  obtain ⟨Φ, hΦ, hΦe, hΨΦ, hΦcol⟩ := exists_inverse_keeping_colours
    (ρ := Limits.pullback.snd projC m) (s := Limits.pullback.lift scalarsA qA hsA) hqB hr
    (Limits.pullback.lift_snd _ _ _) (Limits.pullback.lift_snd _ _ _) hΨ
    (Limits.pullback.hom_ext
      (by rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst, hsc])
      (by rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd, hq])) hA hcol
  have := hqB.2.2.1
  have := hΨ.1
  have := hΨ.2.1
  have hfib := fun s => hΦe.isEquivalence_fibreMap s
  refine ⟨Φ, ⟨hΦe.1, preservesLocallyCoCartesianEdges_of_isEquivalenceOver hΦe, fun s => ?_⟩,
    hΦe.isEquivalence, hΦcol,
    by rw [← Limits.pullback.lift_fst scalarsB qB hsB, reassoc_of% hΦ,
      Limits.pullback.lift_fst], ?_⟩
  · have := quasicategory_fibre qA s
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

end LanglandsTheory

end
