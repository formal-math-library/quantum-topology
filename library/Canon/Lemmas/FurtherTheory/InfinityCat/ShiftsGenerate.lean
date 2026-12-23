import Canon.Lemmas.FurtherTheory.InfinityCat.DetectingShifts
import Canon.Lemmas.FurtherTheory.InfinityCat.GeneratorEquivalence
import Canon.Lemmas.FurtherTheory.InfinityCat.UnitGenerator
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryClosure
import Canon.Lemmas.InfinityCat.StableColimitClosure

/-!
# Compact objects whose shifts detect zero objects are compact generators

See more: Lurie, *Higher algebra*, Proposition 1.4.4.1.

## Main results

* `FurtherTheory.isCompactGenerator_of_shifts`
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat InfinityFoundations
  CategoryTheory.Triangulated.CompactThick
open scoped Cardinal

namespace FurtherTheory

section

variable {C : SSet.{u}}

/-- A class of objects that is closed under equivalence and spans a stable subcategory contains an
object exactly when it contains its suspension. -/
theorem mem_iff_of_isSuspension (hC : IsStableCategory C) {P : C _⦋0⦌ → Prop}
    (hP : IsStableSubcategory C P) (hiso : ∀ a b, Nonempty (hoObj a ≅ hoObj b) → P a → P b)
    {x y : C _⦋0⦌} (h : InfinityCat.IsSuspension C x y) : P x ↔ P y := by
  have := hC.quasicategory
  obtain ⟨F, hF, rfl, rfl⟩ := h
  have hzero : ∀ z, IsZeroVertex C z → P z := fun z hz => by
    obtain ⟨o, ho, hPo⟩ := hP.zero_mem
    exact hiso o z (nonempty_iso_of_isZeroVertex ho hz) hPo
  obtain ⟨⟨h₀₁, hp⟩, h₁₀⟩ := (vertex_mem_fullSubcomplex_iff_pred _ _).1 hF
  refine ⟨fun hx => ?_, fun hy => ?_⟩
  · exact hP.cofiber_mem _ ⟨_, _, _, _, _, _, _, h₀₁, hp⟩ hx (hzero _ h₁₀)
  · exact hP.fiber_mem _ _ h₀₁ ((hC.pullback_iff_pushout _ _ h₀₁).2 hp) (hzero _ h₁₀) hy

/-- Such a class contains an object exactly when it contains its shifts. -/
theorem mem_iff_of_isShift (hC : IsStableCategory C) {P : C _⦋0⦌ → Prop}
    (hP : IsStableSubcategory C P) (hiso : ∀ a b, Nonempty (hoObj a ≅ hoObj b) → P a → P b)
    {n : ℤ} {x y : C _⦋0⦌} (h : InfinityCat.IsShift C n x y) : P x ↔ P y := by
  have key : ∀ (m : ℕ) (x y : C _⦋0⦌), IsIteratedSuspension C m x y → (P x ↔ P y) := fun m => by
    induction m with
    | zero => exact fun x y h => ⟨hiso x y h, hiso y x (h.map Iso.symm)⟩
    | succ m ih =>
      rintro x y ⟨z, hz, h⟩
      exact (mem_iff_of_isSuspension hC hP hiso hz).trans (ih z y h)
  match n with
  | .ofNat m => exact key m x y h
  | .negSucc m => exact (key (m + 1) y x h).symm

end

/-- **A compact object whose shifts detect zero objects is a compact generator.** -/
theorem isCompactGenerator_of_shifts {C : SSet.{u + 1}} (hst : SSet.IsStableCategory C)
    (hco : SSet.IsCocomplete.{u} C) {z : C _⦋0⦌} [LocallySmall.{u} (hoFunctor.obj C)]
    (hfin : letI := hoPreadditive hst
      factorsFiniteSums.{u} (hoFunctor.obj C) (hoObj z))
    (hdet : ∀ X : hoFunctor.obj C, (∀ (n : ℤ) (y : C _⦋0⦌), InfinityCat.IsShift C n z y →
      Subsingleton ((hoObj y : hoFunctor.obj C) ⟶ X)) → IsZero X) :
    IsCompactGenerator.{u} z := by
  obtain ⟨hcg, hc⟩ := isCompactlyGenerated_of_shifts hst hco hfin hdet
  have := hst.quasicategory
  let _ : HasShift (hoFunctor.obj C) ℤ := suspensionHasShift hst
  let _ : Preadditive (hoFunctor.obj C) := hoPreadditive hst
  have := hasZeroObject_hoFunctor hst.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hst n
  let φ := suspensionShiftIso hst
  let _ : Pretriangulated (hoFunctor.obj C) := cofiberPretriangulated hst φ
  have : HasCoproducts.{u} (hoFunctor.obj C) := DiscreteDiagram.hasCoproducts.{u, u + 1} hco
  obtain ⟨S, _, hSz, hS⟩ := exists_detectsInvertible_shifts.{u} hst hdet
  refine ⟨(hc z).2 hfin, fun P hz hcol hfib y => ?_⟩
  have hP : IsStableSubcategory C P := isStableSubcategory_of_colimits hst P
    (fun K hK p c hc hv => hcol K hK p c hv hc)
    fun _ _ _ _ _ _ _ _ _ τ₁ τ₂ h₀ hp hx hy => hfib _ _ _ _ _ _ _ _ _ τ₁ τ₂ h₀ hp hx hy
  have hiso : ∀ a b : C _⦋0⦌, Nonempty (hoObj a ≅ hoObj b) → P a → P b :=
    fun _ _ ⟨i⟩ ha => prop_of_iso_of_colimits hcol i ha
  have hfill : HasSmallFillers.{u} C := hasSmallFillers_of_locallySmall hcg.2.2.1
  have hcolims : ∀ K : SSet.{u + 1}, (∀ d, Small.{u} (K.obj d)) → HasColimitsOfShape K C :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hco hK
  obtain ⟨G, hGsmall, hG, hGP, hclosed⟩ := exists_small_colimitClosed Cardinal.isRegular_aleph0
    hfill hcolims {g | SSet.IsCardinalCompact.{u} ℵ₀ g ∧ P g}
    (fun N hN h x hh hk => ⟨hh.isCardinalCompact Cardinal.isRegular_aleph0 hN fun v => (hk v).1,
      prop_of_isColimitCocone hcol (fun d => small_obj_of_hasCardinalLT hN d) hh
        fun v => (hk v).2⟩) S (fun s hs => by
      obtain ⟨n, hn⟩ := hSz s hs
      obtain ⟨e⟩ := (isShift_iff φ hst n z s).1 hn
      exact ⟨(hc s).2 ((factorsFiniteSums.{u} (hoFunctor.obj C)).prop_of_iso e
        ((factorsFiniteSums.{u} (hoFunctor.obj C)).le_shift n _ hfin)),
          (mem_iff_of_isShift hst hP hiso hn).1 hz⟩)
  obtain ⟨K, hK, h, -, hh, hk⟩ := exists_isColimitCocone_of_detecting Cardinal.isRegular_aleph0
    hfill hcolims G (fun s hs => (hGP hs).1) hclosed
    (fun a b e he => hS e fun s hs => he s (hG hs)) y
  exact prop_of_isColimitCocone hcol hK hh fun v => (hGP (hk v)).2

end FurtherTheory
