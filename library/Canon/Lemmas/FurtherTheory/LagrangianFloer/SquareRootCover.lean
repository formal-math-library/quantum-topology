/-
Double covers of square roots of functions.
-/
import Canon.Lemmas.Covering.PullbackAlong
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SquareRootCone
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Double covers with a square root

The square roots of a nowhere vanishing function form a double cover.  A double cover on which this
function has a square root that changes its sign with the sheet is isomorphic to it.

## Main results

* `FurtherTheory.LagrangianFloer.isDoubleCovering_sqrt`.
* `FurtherTheory.LagrangianFloer.exists_isIso_sqrtCover`.
-/

open CategoryTheory

noncomputable section

namespace FurtherTheory.LagrangianFloer

open FarTopology.SkeinFloer (sqrtCover sqrtDeck)

section Cover

variable {U Q : Type*} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U} {φ : U → ℂ}

/-- The square roots of a nowhere vanishing function form a double cover. -/
theorem isDoubleCovering_sqrt (hφ : Continuous φ) (h0 : ∀ u, φ u ≠ 0) :
    IsDoubleCovering fun a : {a : U × ℂ // a.2 ^ 2 = φ a.1} => a.1.1 := by
  have h2 : ((2 : ℕ) : ℂ) ≠ 0 := by norm_num
  let e : {a : U × ℂ // a.2 ^ 2 = φ a.1} ≃ₜ {z : U × {x : ℂ // x ≠ 0} //
      (⟨φ z.1, h0 z.1⟩ : {x : ℂ // x ≠ 0}) = ⟨z.2.1 ^ 2, pow_ne_zero 2 z.2.2⟩} :=
    { toFun := fun a => ⟨(a.1.1, ⟨a.1.2, fun h => h0 a.1.1 (by rw [← a.2, h]; simp)⟩),
        Subtype.ext a.2.symm⟩
      invFun := fun z => ⟨(z.1.1, z.1.2.1), (congrArg Subtype.val z.2).symm⟩
      left_inv := fun a => rfl
      right_inv := fun z => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨((isCoveringMap_npow 2 h2).pullback_fst (q := fun u => (⟨φ u, h0 u⟩ : {x : ℂ // x ≠ 0}))
    (hφ.subtype_mk _)).comp_homeomorph e, fun u => ?_⟩
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (φ u) two_pos
  have hc0 : c ≠ 0 := fun h => h0 u (by rw [← hc, h]; simp)
  refine Set.ncard_eq_two.2 ⟨⟨(u, c), hc⟩, ⟨(u, -c), by rw [neg_sq, hc]⟩, fun h => ?_, ?_⟩
  · exact self_ne_neg.2 hc0 (congrArg (fun a => a.1.2) h)
  · ext ⟨⟨v, z⟩, hz⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, Subtype.mk.injEq,
      Prod.mk.injEq, ← and_or_left]
    refine ⟨fun h => ⟨h, sq_eq_sq_iff_eq_or_eq_neg.1 ?_⟩, fun h => h.1⟩
    rw [hc, ← h]
    exact hz

/-- A continuous square root on a double cover which changes its sign with the sheet identifies the
cover with that of all square roots. -/
theorem isHomeomorph_sqrt (hp : IsDoubleCovering p) (hφ : Continuous φ) (h0 : ∀ u, φ u ≠ 0)
    {s : Q → ℂ} (hs : Continuous s) (hsq : ∀ y, s y ^ 2 = φ (p y))
    (hneg : ∀ y, s (hp.sheetSwap y) = -s y) :
    IsHomeomorph fun y => (⟨(p y, s y), hsq y⟩ : {a : U × ℂ // a.2 ^ 2 = φ a.1}) := by
  have hc : Continuous fun y => (⟨(p y, s y), hsq y⟩ : {a : U × ℂ // a.2 ^ 2 = φ a.1}) :=
    (hp.1.continuous.prodMk hs).subtype_mk _
  have hs0 : ∀ y, s y ≠ 0 := fun y h => h0 (p y) (by rw [← hsq, h]; simp)
  have hl := IsLocalHomeomorph.of_comp (g := fun a : {a : U × ℂ // a.2 ^ 2 = φ a.1} => a.1.1)
    (f := fun y => ⟨(p y, s y), hsq y⟩) hp.1.isLocalHomeomorph
    (isDoubleCovering_sqrt hφ h0).1.isLocalHomeomorph hc
  refine ⟨hc, hl.isOpenMap, fun y z h => ?_, fun a => ?_⟩
  · by_contra hyz
    have h1 : p y = p z := congrArg (fun a => a.1.1) h
    have h2 : z = hp.sheetSwap y := Set.eq_of_ne_of_ncard_preimage_eq_two hp.2 (Ne.symm hyz) h1.symm
      (hp.otherPoint_ne y) (hp.apply_otherPoint y)
    have h3 : s y = s z := congrArg (fun a => a.1.2) h
    rw [h2, hneg] at h3
    exact self_ne_neg.2 (hs0 y) h3
  · obtain ⟨y, hy⟩ : (p ⁻¹' {a.1.1}).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [hp.2]; norm_num)
    have hy : p y = a.1.1 := hy
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((hsq y).trans ((congrArg φ hy).trans a.2.symm)) with h | h
    · exact ⟨y, Subtype.ext (Prod.ext hy h)⟩
    · exact ⟨hp.sheetSwap y, Subtype.ext (Prod.ext ((hp.apply_otherPoint y).trans hy)
        ((hneg y).trans (by rw [h, neg_neg])))⟩

end Cover

/-- A double cover with a square root is isomorphic to the cover of the square roots. -/
theorem exists_isIso_sqrtCover {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}
    (hp : IsDoubleCovering p) {φ : U → ℂ} (hφ : Continuous φ) (h0 : ∀ u, φ u ≠ 0) {s : Q → ℂ}
    (hs : Continuous s) (hsq : ∀ y, s y ^ 2 = φ (p y)) (hneg : ∀ y, s (hp.sheetSwap y) = -s y) :
    ∃ u : coverOver hp ⟶ sqrtCover (U := TopCat.of U) φ, IsIso u ∧
      coverSwap hp ≫ u = u ≫ sqrtDeck (U := TopCat.of U) φ := by
  let u : coverOver hp ⟶ sqrtCover (U := TopCat.of U) φ :=
    Over.homMk (TopCat.ofHom ⟨_, (isHomeomorph_sqrt hp hφ h0 hs hsq hneg).continuous⟩)
  have : IsIso ((Over.forget _).map u) :=
    (TopCat.isIso_iff_isHomeomorph _).2 (isHomeomorph_sqrt hp hφ h0 hs hsq hneg)
  refine ⟨u, isIso_of_reflects_iso u (Over.forget _), ?_⟩
  ext y
  exact Subtype.ext (Prod.ext (hp.apply_otherPoint y) (hneg y))

end FurtherTheory.LagrangianFloer

end
