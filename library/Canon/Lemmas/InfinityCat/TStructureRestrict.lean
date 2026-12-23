import Canon.Lemmas.InfinityCat.RestrictionWhisker
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryExact
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy

/-!
# t-structures on stable full subcategories

The shifts in a full subcategory of a stable infinity-category that contains a zero object and is
closed under isomorphisms, cofibres and fibres are those of the whole category.  If it contains the
connective objects of a t-structure, it inherits the t-structure.

## Main results

* `InfinityCat.isShift_fullSubcomplex_iff`: shifts in a stable full subcategory.
* `InfinityCat.isTStructure_fullSubcomplex`: the restricted t-structure.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} (hC : IsStableCategory C) {R : Set (C _⦋0⦌)}
  (h₀ : ∃ v ∈ R, IsZeroVertex C v)
  (hiso : ∀ {x y : C _⦋0⦌}, (hoObj x ≅ hoObj y) → x ∈ R → y ∈ R)
  (hcof : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) →
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
    z.app _ (unitSquareVertex 0 0) ∈ R → z.app _ (unitSquareVertex 1 0) ∈ R →
    z.app _ (unitSquareVertex 1 1) ∈ R)
  (hfib : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) →
    IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
    z.app _ (unitSquareVertex 1 0) ∈ R → z.app _ (unitSquareVertex 1 1) ∈ R →
    z.app _ (unitSquareVertex 0 0) ∈ R)
include hC h₀ hiso hcof

/-- Suspensions in a stable full subcategory are those of the whole category. -/
theorem isSuspension_fullSubcomplex_iff {x y : (fullSubcomplex C R : SSet.{u}) _⦋0⦌} :
    IsSuspension _ x y ↔ IsSuspension C x.1 y.1 := by
  have := hC.quasicategory
  have hi := isFullInclusion_infinityCat_fullSubcomplex R
  have hmem {v : C _⦋0⦌} : v ∈ Set.range ((fullSubcomplex C R).ι.app (op ⦋0⦌)) ↔ v ∈ R := by
    refine ⟨?_, fun hv => ⟨⟨v, (vertex_mem_fullSubcomplex_iff v).2 hv⟩, rfl⟩⟩
    rintro ⟨v, rfl⟩
    exact (vertex_mem_fullSubcomplex_iff _).1 v.2
  obtain ⟨v, hvR, hv⟩ := h₀
  have hz w (hw : IsZeroVertex C w) : w ∈ Set.range ((fullSubcomplex C R).ι.app (op ⦋0⦌)) :=
    hmem.2 (hiso (nonempty_iso_of_isZeroVertex hv hw).some hvR)
  constructor
  · rintro ⟨F, hF, rfl, rfl⟩
    obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := (mem_suspensionDiagrams_iff F).1 hF
    exact isSuspension_of_square (homOfVertex F ≫ (fullSubcomplex C R).ι)
      ((hi.isZeroVertex_app_iff ⟨v, hv⟩ hz).2 h₀₁) ((hi.isZeroVertex_app_iff ⟨v, hv⟩ hz).2 h₁₀)
      ((hi.isPushoutSquare_comp_iff hC hz (fun z hz h h0 h1 =>
        hmem.2 (hcof z hz h (hmem.1 h0) (hmem.1 h1))) _ h₀₁).2 hpo)
  · rintro ⟨F, hF, hx, hy⟩
    obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := (mem_suspensionDiagrams_iff F).1 hF
    obtain ⟨w, hw⟩ := hi.exists_square_lift (homOfVertex F) fun a b => by
      fin_cases a <;> fin_cases b
      exacts [⟨x, hx.symm⟩, hz _ h₀₁, hz _ h₁₀, ⟨y, hy.symm⟩]
    have key := isSuspension_of_square w
      (hi.isZeroVertex_of_app (by rw [← hw] at h₀₁; exact h₀₁))
      (hi.isZeroVertex_of_app (by rw [← hw] at h₁₀; exact h₁₀))
      (hi.isPushoutSquare_of_comp (by rw [hw]; exact hpo))
    have e (a b : Fin 2) : (w.app _ (unitSquareVertex a b)).1 = squareCorner C F a b :=
      congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app _ (unitSquareVertex a b)) hw
    rwa [show w.app _ (unitSquareVertex 0 0) = x from Subtype.ext ((e 0 0).trans hx),
      show w.app _ (unitSquareVertex 1 1) = y from Subtype.ext ((e 1 1).trans hy)] at key

/-- A suspension of an object of a stable full subcategory lies in it. -/
theorem mem_of_isSuspension {x y : C _⦋0⦌} (hxy : IsSuspension C x y) (hx : x ∈ R) : y ∈ R := by
  have := hC.quasicategory
  obtain ⟨F, hF, rfl, rfl⟩ := hxy
  obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := (mem_suspensionDiagrams_iff F).1 hF
  obtain ⟨v, hvR, hv⟩ := h₀
  exact hcof _ h₀₁ hpo hx (hiso (nonempty_iso_of_isZeroVertex hv h₁₀).some hvR)

omit h₀ hiso hcof in
/-- Objects of a full subcategory are isomorphic when they are so in the whole category. -/
theorem nonempty_iso_fullSubcomplex_iff {x y : (fullSubcomplex C R : SSet.{u}) _⦋0⦌} :
    Nonempty (hoObj x ≅ hoObj y) ↔ Nonempty (hoObj x.1 ≅ hoObj y.1) := by
  have := hC.quasicategory
  let F := (hoFunctor.map (fullSubcomplex C R).ι).toFunctor
  have hF (a b) : Function.Bijective (F.map : (a ⟶ b) → _) := by
    obtain ⟨a, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
    exact bijective_map_ι_fullSubcomplex a b
  have : F.Faithful := ⟨fun h => (hF _ _).1 h⟩
  have : F.Full := ⟨fun m => (hF _ _).2 m⟩
  exact ⟨fun ⟨e⟩ => ⟨F.mapIso e⟩, fun ⟨e⟩ => ⟨F.preimageIso e⟩⟩

/-- Shifts in a stable full subcategory are those of the whole category. -/
theorem isShift_fullSubcomplex_iff (n : ℤ) {x y : (fullSubcomplex C R : SSet.{u}) _⦋0⦌} :
    IsShift _ n x y ↔ IsShift C n x.1 y.1 := by
  have key (m : ℕ) {x y : (fullSubcomplex C R : SSet.{u}) _⦋0⦌} :
      IsIteratedSuspension _ m x y ↔ IsIteratedSuspension C m x.1 y.1 := by
    induction m generalizing x with
    | zero => exact nonempty_iso_fullSubcomplex_iff hC
    | succ m ih =>
      refine ⟨fun ⟨z, hz, h⟩ =>
        ⟨z.1, (isSuspension_fullSubcomplex_iff hC h₀ hiso hcof).1 hz, ih.1 h⟩, fun ⟨z, hz, h⟩ => ?_⟩
      let z' : (fullSubcomplex C R : SSet.{u}) _⦋0⦌ := ⟨z, (vertex_mem_fullSubcomplex_iff z).2
        (mem_of_isSuspension hC h₀ hiso hcof hz ((vertex_mem_fullSubcomplex_iff _).1 x.2))⟩
      exact ⟨z', (isSuspension_fullSubcomplex_iff hC h₀ hiso hcof).2 hz, ih.2 h⟩
  cases n with
  | ofNat m => exact key m
  | negSucc m => exact key (m + 1)

include hfib in
/-- **A stable full subcategory that contains the connective objects inherits the t-structure.** -/
theorem isTStructure_fullSubcomplex {P Q : Set (C _⦋0⦌)} (h : IsTStructure C P Q) (hP : P ⊆ R) :
    IsTStructure (fullSubcomplex C R : SSet.{u}) {v | v.1 ∈ P} {v | v.1 ∈ Q} where
  isStableCategory := isStableCategory_fullSubcomplex hC h₀ hiso hcof hfib
  connective_of_iso e hx := h.connective_of_iso ((nonempty_iso_fullSubcomplex_iff hC).1 e) hx
  coconnective_of_iso e hx := h.coconnective_of_iso ((nonempty_iso_fullSubcomplex_iff hC).1 e) hx
  connective_suspension hs hx :=
    h.connective_suspension ((isSuspension_fullSubcomplex_iff hC h₀ hiso hcof).1 hs) hx
  coconnective_loop hs hx :=
    h.coconnective_loop ((isSuspension_fullSubcomplex_iff hC h₀ hiso hcof).1 hs) hx
  hom_subsingleton hx hy hs := by
    have := hC.quasicategory
    exact @Function.Injective.subsingleton _ _ _ (bijective_map_ι_fullSubcomplex _ _).1
      (h.hom_subsingleton hx hy ((isSuspension_fullSubcomplex_iff hC h₀ hiso hcof).1 hs))
  exists_triangle x := by
    have := hC.quasicategory
    have hi := isFullInclusion_infinityCat_fullSubcomplex R
    obtain ⟨F, ⟨h₀₁, hpo⟩, h₁₀, hF, y, hy, hs⟩ := h.exists_triangle x.1
    have hx : squareCorner C F 1 0 ∈ R := h₁₀ ▸ (vertex_mem_fullSubcomplex_iff _).1 x.2
    obtain ⟨v, hvR, hv⟩ := h₀
    have hF' := hcof _ h₀₁ hpo (hP hF) hx
    obtain ⟨w, hw⟩ := hi.exists_square_lift (homOfVertex F) fun a b => by
      refine ⟨⟨_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩, rfl⟩
      fin_cases a <;> fin_cases b
      exacts [hP hF, hiso (nonempty_iso_of_isZeroVertex hv h₀₁).some hvR, hx, hF']
    have e (a b : Fin 2) : (squareCorner _ (diagramVertex w) a b).1 = squareCorner C F a b := by
      rw [squareCorner, homOfVertex_diagramVertex_eq]
      exact congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app _ (unitSquareVertex a b)) hw
    refine ⟨diagramVertex w, ⟨hi.isZeroVertex_of_app ?_, ?_⟩, Subtype.ext ((e 1 0).trans h₁₀),
      (congrArg (· ∈ P) (e 0 0)).mpr hF, ⟨y, (vertex_mem_fullSubcomplex_iff _).2
        (mem_of_isSuspension hC ⟨v, hvR, hv⟩ hiso hcof hs hF')⟩, hy,
      (isSuspension_fullSubcomplex_iff hC ⟨v, hvR, hv⟩ hiso hcof).2 ?_⟩
    · exact (congrArg (IsZeroVertex C) (e 0 1)).mpr h₀₁
    · rw [homOfVertex_diagramVertex_eq]
      exact hi.isPushoutSquare_of_comp (by rw [hw]; exact hpo)
    · rwa [e 1 1]

end InfinityCat
