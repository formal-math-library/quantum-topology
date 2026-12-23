/-
The rank of the foams from the identity web to a closed web when the parameter is zero.
-/
import Canon.FoamCategories.Sl2.ParameterQuotient
import Canon.Lemmas.FoamCategories.Sl2.CubeHom
import Canon.Lemmas.FoamCategories.Sl2.DiagramCircles
import Canon.Lemmas.FoamCategories.Sl2.WebDecompositions
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Ranks of state spaces

With vanishing parameter the foams from the shifted identity webs to a closed web form a free
abelian group with a basis of dotted cups, so its rank is `2` to the number of circles.  For a
resolution of a link diagram these are the circles of the smoothing.

* `FurtherTheory.Sl2Foam.bijective_toAddMonoid`: functions on a finite graded set as a direct sum.
* `FurtherTheory.Sl2Foam.exists_chainHom`: the foams from a shifted identity web to a closed web.
* `FurtherTheory.Sl2Foam.finrank_stateSpace_resolve`: all of them together, for the resolutions of
  a link diagram.
* `FurtherTheory.Sl2Foam.bijective_smul_id`: the foams of degree zero from the identity web to
  itself.
-/

open CategoryTheory PresentedBicategory FoamCat.Sl2
open scoped DirectSum

noncomputable section

namespace FurtherTheory.Sl2Foam

/-- Groups of functions on the degrees of a finite graded set add up to all functions. -/
theorem bijective_toAddMonoid {S : Type*} [Fintype S] {deg : S → ℤ} {H : ℤ → Type*}
    [∀ t, AddCommGroup (H t)] {J : ∀ t, H t →+ (S → ℤ)} (hinj : ∀ t, Function.Injective (J t))
    (hrange : ∀ t F, F ∈ Set.range (J t) ↔ ∀ L, F L ≠ 0 → deg L = t) :
    Function.Bijective (DirectSum.toAddMonoid J) := by
  classical
  have hzero : ∀ {t : ℤ} (h : H t) {L : S}, deg L ≠ t → J t h L = 0 := fun {t} h L hL =>
    not_not.1 fun hne => hL ((hrange t _).1 ⟨h, rfl⟩ L hne)
  have hval : ∀ (x : ⨁ t, H t) (L : S),
      DirectSum.toAddMonoid J x L = J (deg L) (x (deg L)) L := fun x L => by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of t h =>
      rw [DirectSum.toAddMonoid_of]
      by_cases hL : deg L = t
      · subst hL
        rw [DirectSum.of_eq_same]
      · rw [hzero h hL, DirectSum.of_eq_of_ne _ _ _ hL, map_zero, Pi.zero_apply]
    | add x y hx hy =>
      rw [map_add, Pi.add_apply, hx, hy, DirectSum.add_apply, map_add, Pi.add_apply]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => DFunLike.ext _ _ fun t => ?_, fun F => ?_⟩
  · refine hinj t ((funext fun L => ?_).trans (map_zero (J t)).symm)
    by_cases hL : deg L = t
    · subst hL
      rw [← hval, hx]
    · exact hzero _ hL
  · have hex : ∀ L : S, ∃ h : H (deg L), J (deg L) h = Pi.single L (F L) := fun L =>
      (hrange _ _).2 fun L' hL' => by
        by_contra hne
        exact hL' (Pi.single_eq_of_ne (fun e => hne (by rw [e])) _)
    choose h hh using hex
    refine ⟨∑ L, DirectSum.of H (deg L) (h L), ?_⟩
    rw [map_sum]
    simp only [DirectSum.toAddMonoid_of, hh]
    exact Finset.univ_sum_single F

variable {m n : ℕ} {ℓ : Labels m} {w : List (Rung m)}

/-- The foams from the shifted identity webs to a closed web, read as the labellings of its
circles of the right degree. -/
theorem exists_chainHom (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hw : wordAct Rung.act w (some ℓ) = some ℓ) :
    ∃ (n : ℕ) (_ : LadderColourings ℓ w ≃ (Fin n → Bool))
      (J : ∀ t : ℤ, ((FoamZero.web [] t (wordAct_nil _) :
        FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶ FoamZero.web w 0 hw) →+
          ((Fin n → Bool) → ℤ)),
      (∀ t, Function.Injective (J t)) ∧
        ∀ t F, F ∈ Set.range (J t) ↔ ∀ L, F L ≠ 0 → 2 * (xCount L : ℤ) - n = t := by
  obtain ⟨n, ψ, hψ⟩ := exists_checkerCube h02 hw
  obtain ⟨q, p, h⟩ := exists_dottedCups Colouring.genericVar_ne Colouring.genericVar_add
    (fun f => Colouring.eq_zero_of_eval₂_genericVar) h02 hw hψ.isCube
  choose J hinj hrange _ using fun t => h.exists_chainHom h02 hw t 0
  exact ⟨n, ψ, J, hinj, fun t F => by rw [hrange, sub_zero]⟩

/-- **The rank of a state space.**  The foams from the shifted identity webs to a closed web whose
colourings are those of `n` circles are a free abelian group of rank `2 ^ n`. -/
theorem exists_finrank_stateSpace (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hw : wordAct Rung.act w (some ℓ) = some ℓ) :
    ∃ (n : ℕ) (_ : LadderColourings ℓ w ≃ (Fin n → Bool)),
      let H := ⨁ t : ℤ, ((FoamZero.web [] t (wordAct_nil _) :
        FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶ FoamZero.web w 0 hw)
      Module.Free ℤ H ∧ Module.finrank ℤ H = 2 ^ n := by
  obtain ⟨n, ψ, J, hinj, hrange⟩ := exists_chainHom h02 hw
  refine ⟨n, ψ, ?_⟩
  intro H
  let e : H ≃ₗ[ℤ] ((Fin n → Bool) → ℤ) :=
    (AddEquiv.ofBijective _ (bijective_toAddMonoid hinj hrange)).toIntLinearEquiv
  exact ⟨.of_equiv e.symm, by rw [e.finrank_eq]; simp⟩

/-- **The state spaces of the resolutions of a link diagram.**  Each smoothing of the crossings of
the diagram of a composite gives a closed web, and the foams from the shifted identity webs to it
are a free abelian group of rank `2` to the number of circles of the smoothing. -/
theorem finrank_stateSpace_resolve (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {w : List (Letter m)}
    {B : List (Block m)} (hB : Resolves ℓ w B) (hw : wordAct Letter.act w (some ℓ) = some ℓ)
    (s : (linkDiagram ℓ w).State) :
    Module.Free ℤ (⨁ t : ℤ, ((FoamZero.web [] t (wordAct_nil _) :
      FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶
        FoamZero.web (resolve B (FoamCat.stateBit s)) 0 ((hB.wordAct_resolve _).trans hw))) ∧
    Module.finrank ℤ (⨁ t : ℤ, ((FoamZero.web [] t (wordAct_nil _) :
      FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶
        FoamZero.web (resolve B (FoamCat.stateBit s)) 0 ((hB.wordAct_resolve _).trans hw))) =
      2 ^ Fintype.card ((linkDiagram ℓ w).Circle s) := by
  obtain ⟨n, ψ, hfree, hrank⟩ :=
    exists_finrank_stateSpace h02 ((hB.wordAct_resolve (FoamCat.stateBit s)).trans hw)
  obtain ⟨σ⟩ := hB.nonempty_circle_equiv h02 hw s ψ
  exact ⟨hfree, by rw [hrank, Fintype.card_congr σ, Fintype.card_fin]⟩

/-- Over labels without `1` and with vanishing parameter, the foams of degree zero from the
identity web to itself are the multiples of the identity, each of them once. -/
theorem bijective_smul_id (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) (t : ℤ) :
    Function.Bijective fun k : ℤ => k • 𝟙 (FoamZero.web [] t (wordAct_nil _) :
      FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) := by
  have h1 : ∀ j, ℓ j ≠ 1 := fun j hj => by rcases h02 j with e | e <;> simp [e] at hj
  have hmem : ∀ k : ℤ, k • (1 : Cell m) ∈ cellsDeg (some ℓ) [] [] (t - t) := fun k =>
    Submodule.smul_mem _ k (cellsDeg_of_eq (one_mem_cellsDeg _ _) (sub_self t).symm)
  let F : ℤ →+ ((FoamZero.web [] t (wordAct_nil _) :
      FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶ FoamZero.web [] t (wordAct_nil _)) :=
    { toFun := fun k => webHom (hmem k)
      map_zero' := (webHom_eq_iff (hd := zero_mem _)).2 (by simp) |>.trans webHom_zero
      map_add' := fun k k' => ((webHom_eq_iff (hd := add_mem (hmem k) (hmem k'))).2
        (by simp [add_smul])).trans (webHom_add _ _) }
  have hF : ∀ k, F k = k • 𝟙 _ := fun k => by
    have hone : F 1 = 𝟙 _ := ((webHom_eq_iff (hc := hmem 1) (hd := cellsDeg_of_eq
      (one_mem_cellsDeg _ _) (sub_self t).symm)).2 (by simp)).trans webHom_one
    rw [← hone, ← map_zsmul, smul_eq_mul, mul_one]
  simp only [← hF]
  refine ⟨(injective_iff_map_eq_zero F).2 fun k hk => ?_, fun η => ?_⟩
  · by_contra hne
    have h := (webHom_eq_iff (hc := hmem k)).1 (hk.trans webHom_zero.symm)
    rw [sub_zero] at h
    exact Colouring.smul_one_notMem_relationsZero h1 (fun c hc => bottom_of_mem_foamCells hc) hne h
  · obtain ⟨c, hc, rfl⟩ := exists_webHom η
    obtain ⟨k, hk⟩ := exists_smul_one h02 hc.1
    exact ⟨k, ((webHom_eq_iff (hd := hmem k)).2 hk).symm⟩

end FurtherTheory.Sl2Foam
