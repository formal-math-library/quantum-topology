/-
The complex of the resolutions of a closed composite.
-/
import Canon.Lemmas.FoamCategories.Sl2.CubeBracket

/-!
# The complex of the resolutions of a closed composite

Composing the complexes of single ladders and of crossings gives a complex of foams with one shifted
web for each resolution of a composite, and signed saddles between them.  For a closed composite
the foams from the empty web into it have the homology of the Khovanov bracket of its diagram.

* `FurtherTheory.FreeFoam.exists_resolutionComplex`: the complex.
* `FurtherTheory.FreeFoam.exists_resolutionComplex_bracket`: its homology.
* `FurtherTheory.FreeFoam.nonempty_iso_biproduct`: the terms of a complex of webs.
-/

open CategoryTheory Bicategory Limits PresentedBicategory MatrixFactorization FoamCat FoamCat.Sl2
open Diagram

noncomputable section

namespace FurtherTheory.FreeFoam

variable {m : ℕ} {ℓ : Labels m}

/-- **The complex of the resolutions** of a composite. -/
theorem exists_resolutionComplex {w : List (Letter m)} {B : List (Block m)} (hB : Resolves ℓ w B) :
    ∀ {μ : Labels m}, wordAct Letter.act w (some ℓ) = some μ →
      ∃ (K : BoundedHomComplex (FoamZero.obj m (some ℓ)) (FoamZero.obj m (some μ)))
        (mat : (Fin (crossingCount B) → Bool) → (Fin (crossingCount B) → Bool) → Cell m),
        IsWebComplex K.1 (fun s => resolve B (bits s)) (fun s => cubeDegree B (bits s)) mat ∧
          IsCubeMatrix ℓ B mat := by
  induction hB with
  | nil =>
    intro μ hw
    obtain rfl := Option.some.inj hw
    have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
      hasZeroObject_of_hasFiniteBiproducts _
    have h : wordAct Rung.act ([] : List (Rung m)) (some ℓ) = some ℓ := rfl
    exact ⟨⟨_, isBounded_single (FoamZero.web [] 0 h) 0⟩, fun _ _ => 0,
      (isWebComplex_single h).reindex (Equiv.equivPUnit.{1, 1} (Fin 0 → Bool)) (fun _ => rfl)
        (fun _ => rfl) fun _ _ => rfl, fun _ _ h => absurd rfl h, fun _ c => c.elim0⟩
  | @ladder L w B v μ ν hB hμ hν hL hlen hnode hv ih =>
    intro ν' hw
    rw [wordAct_cons, hμ, hν] at hw
    obtain rfl := Option.some.inj hw
    have : HasZeroObject (FoamZero.obj m (some μ) ⟶ FoamZero.obj m (some ν)) :=
      hasZeroObject_of_hasFiniteBiproducts _
    obtain ⟨K, mat, hK, hmat⟩ := ih hμ
    exact ⟨_, exists_cube_cons_ladder hK hmat
      (L := ⟨_, isBounded_single (FoamZero.web v 0 hv) 0⟩) (isWebComplex_single hv)⟩
  | @crossing a w B μ hB hμ hl hr ih =>
    intro ν hw
    rw [wordAct_cons, hμ, crossing_act_eq_self hl hr] at hw
    obtain rfl := Option.some.inj hw
    obtain ⟨K, mat, hK, hmat⟩ := ih hμ
    exact ⟨_, exists_cube_cons_crossing (fun σ => (hB.wordAct_resolve σ).trans hμ) hK hmat
      (L := ⟨_, isBounded_crossingComplex a hl hr⟩) (isWebComplex_crossingComplex a hl hr)⟩

/-- **The homology of the complex of resolutions** of a closed composite: the homology of the foams
from the empty web of degree `k` into it is that of the bracket of the diagram, moved by the number
of crossings `T_i⁻¹`. -/
theorem exists_resolutionComplex_bracket (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {w : List (Letter m)}
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) {B : List (Block m)} (hB : Resolves ℓ w B) :
    ∃ (C : CochainComplex (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ℤ)
      (mat : (Fin (crossingCount B) → Bool) → (Fin (crossingCount B) → Bool) → Cell m),
      IsWebComplex C (fun s => resolve B (bits s)) (fun s => cubeDegree B (bits s)) mat ∧
        IsCubeMatrix ℓ B mat ∧ ∀ h k : ℤ, Nonempty ((((preadditiveCoyoneda.obj (Opposite.op
          (FoamZero.web [] (-k) rfl : FoamZero.obj m (some ℓ) ⟶
            FoamZero.obj m (some ℓ)))).mapHomologicalComplex (ComplexShape.up ℤ)).obj C).homology
              h ≃+ KhovanovB.bracketHomology ℤ (linkDiagram ℓ w)
                (h - cubeDegree B fun _ => false) (k - cubeDegree B fun _ => false)) := by
  obtain ⟨K, mat, hK, hmat⟩ := exists_resolutionComplex hB hw
  exact ⟨K.1, mat, hK, hmat, nonempty_homology_equiv_bracket h02 hw hB hK hmat (linkDiagram ℓ w)
    (hB.crossingCount_eq_numCrossings h02 hw)
    (fun ⟨c⟩ => hB.exists_hasLines h02 hw ⟨(linkDiagram ℓ w).edgeOf (c, 0)⟩)
    fun s n ψ _ => hB.nonempty_circle_equiv h02 hw s ψ⟩

/-- The terms of a complex of webs are the sums of the webs of their degree. -/
theorem nonempty_iso_biproduct {x y : Option (Labels m)} {S : Type} [Fintype S] [DecidableEq S]
    {C : CochainComplex (FoamZero.obj m x ⟶ FoamZero.obj m y) ℤ} {word : S → List (Rung m)}
    {deg : S → ℤ} {mat : S → S → Cell m} (h : IsWebComplex C word deg mat)
    (hw : ∀ s, wordAct Rung.act (word s) x = y) (p : ℤ) :
    Nonempty (C.X p ≅ ⨁ fun s : {s // deg s = p} => FoamZero.web (word s) (-p) (hw s)) := by
  obtain ⟨A, hw', -, φ, rfl, -⟩ := h
  let e (s : {s // A.deg s = p}) : A.obj s ≅ FoamZero.web (word s) (-p) (hw s) :=
    φ s ≪≫ eqToIso (by rw [s.2])
  refine ⟨⟨biproduct.lift fun s => A.π p s ≫ (e s).hom, biproduct.desc fun s =>
    (e s).inv ≫ A.ι p s, ?_, ?_⟩⟩
  · rw [biproduct.lift_desc, ← A.sum_π_ι p]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Finset.sum_subtype (Finset.univ.filter fun s => A.deg s = p) (by simp)
      fun s => A.π p s ≫ A.ι p s]
    refine Finset.sum_filter_of_ne fun s _ h => ?_
    by_contra hs
    exact h (by rw [A.ι_eq_zero p s (Ne.symm hs), comp_zero])
  · refine biproduct.hom_ext' _ _ fun s => biproduct.hom_ext _ _ fun t => ?_
    simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id]
    by_cases hst : s = t
    · subst hst
      rw [reassoc_of% A.ι_π_self' s.2.symm, Iso.inv_hom_id, biproduct.ι_π_self]
    · rw [reassoc_of% A.ι_π_of_ne p s t fun h => hst (Subtype.ext h), zero_comp, comp_zero,
        biproduct.ι_π_ne _ hst]

end FurtherTheory.FreeFoam
