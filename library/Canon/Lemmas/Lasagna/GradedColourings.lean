/-
The lasagna algebra of colourings in every bidegree, for every level.
-/
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringTheory
import Canon.Lemmas.Lasagna.ShiftedTheory

/-!
# Colourings in every bidegree

Fix a finite set `C` of colours.  In the lasagna algebra of this file the module of a link consists
in every bidegree of the functions on the colourings of its components.  A diagram acts by the sums
over the colourings of its surface, except that two labels of odd homological degree give zero.  So
for every `N` there is a lasagna algebra in which components that are exchanged move classes and the
shift of the quantum degree is seen.

## Main definitions

* `Lasagna.gradedColourings C R N`: the lasagna algebra.
-/

open scoped Manifold ContDiff DirectSum
open Metric AlgebraicTopology FloerLinks.ColouringTheory

noncomputable section

namespace Lasagna

open ShiftedTheory

/-- Equal elements of a direct sum of copies of one module have the same value and, if it is not
zero, the same place. -/
theorem eq_of_of_copies_eq {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] {a b : ι} {x y : M}
    (h : DirectSum.of (fun _ : ι => M) a x = DirectSum.of (fun _ : ι => M) b y) :
    x = y ∧ (y ≠ 0 → a = b) := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨DirectSum.of_injective _ h, fun _ => rfl⟩
  · have ha := congrArg (fun z : ⨁ _ : ι, M => z a) h
    have hb := congrArg (fun z : ⨁ _ : ι, M => z b) h
    simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hab,
      DirectSum.of_eq_of_ne _ _ _ hab.symm] at ha hb
    exact ⟨ha.trans hb, fun hy => absurd hb.symm hy⟩

variable {C : Type} [Finite C] {R : Type} [CommRing R] {ι : Type} [Fintype ι] {L : ι → SphereLink}
  {T : SphereLink}

open Classical in
/-- A diagram takes functions on the colourings of the inner links to their state sum, or to zero if
two of them are odd. -/
def colourSum (D : Diagram L T) (d : ι → ℤ × ℤ) :
    MultilinearMap R (fun i => LocallyConstant (L i).carrier C → R)
      (LocallyConstant T.carrier C → R) :=
  if AtMostOneOdd d then MultilinearMap.pi fun c => ∑ f ∈ extensions D c,
    (MultilinearMap.mkPiAlgebra R ι R).compLinearMap fun i => LinearMap.proj (inp D i f) else 0

open Classical in
theorem colourSum_apply (D : Diagram L T) (d : ι → ℤ × ℤ)
    (v : ∀ i, LocallyConstant (L i).carrier C → R) :
    colourSum D d v = if AtMostOneOdd d then stateSum D v else 0 := by
  unfold colourSum
  split_ifs with h
  · funext c
    simp [stateSum]
  · rfl

variable (C R) in
/-- **The lasagna algebra of colourings by `C` in every bidegree**, for any `N`. -/
def gradedColourings (N : ℕ) : Theory.{0} R N where
  space K _ := ModuleCat.of R (LocallyConstant K.carrier C → R)
  transport g _ K K' hK _ := LinearEquiv.funCongrLeft R R (pullback C g hK)
  transport_refl' _ _ _ _ x := funext fun c => congrArg x (LocallyConstant.ext fun _ => rfl)
  transport_trans' _ _ _ _ _ _ _ _ _ _ _ _ x :=
    funext fun c => congrArg x (LocallyConstant.ext fun _ => rfl)
  evaluate D d := colourSum D d
  evaluate_isotopic' := by
    intro ι _ _ L T D D' h d v
    obtain ⟨hb, F, H, hF, hF0, hfix, hc, -⟩ := h
    have e : eulerCharacteristic D.surface.carrier = eulerCharacteristic D'.surface.carrier :=
      eulerCharacteristic_eq_of_homeomorph
        (((F 1).toHomeomorph.image D.surface.carrier).trans (Homeomorph.setCongr hc))
    have hv : colourSum D' d v = colourSum D d v := by
      rw [colourSum_apply, colourSum_apply]
      congr 1
      funext c
      refine (stateSum_congr D D' (F 1) (F 1).continuous (F 1).injective.injOn hc (Equiv.refl ι)
        (fun _ => id) (fun _ => continuous_id) (fun i => Set.mapsTo_id _) (fun i p _ => ?_) id
        continuous_id (Set.image_id _) (fun p _ => (hfix 1 p).1) v _ (fun i k => ?_) c).trans ?_
      · exact ((hfix 1 p).2 i).trans (hb i _ (sphere_subset_closedBall p.2))
      · exact congrArg _ (LocallyConstant.ext fun _ => rfl)
      · exact congrArg _ (LocallyConstant.ext fun _ => rfl)
    simp only [Surface.degree, e, hv]
  evaluate_natural' := by
    intro ι ι' _ _ _ _ L L' T T' D D' f e g g₀ hG _ _ hfg₀ hg₀ hT d d' v v' h
    classical
    have hv := fun i => eq_of_of_copies_eq (h i)
    have key : stateSum D' v' = fun c' => stateSum D v (pullback C g₀ hT c') := by
      funext c'
      refine (stateSum_congr D D' f f.continuous f.injective.injOn hG.1 e (fun i => g i)
        (fun i => (g i).continuous)
        (fun i p hp => (image_carrier (hG.2.2.2.2.2.2 i)).subset ⟨p, hp, rfl⟩)
        (fun i p _ => hG.2.2.2.2.1 i p) g₀ g₀.continuous (image_carrier hT) (fun p _ => hfg₀ p)
        v _ (fun i k => congrFun (hv i).1 k) c').trans rfl
    change DirectSum.of (fun _ : ℤ × ℤ => LocallyConstant T'.carrier C → R) _ (colourSum D' d' v') =
      _ • DirectSum.of (fun _ : ℤ × ℤ => LocallyConstant T'.carrier C → R) _
        (LinearEquiv.funCongrLeft R R (pullback C g₀ hT) (colourSum D d v))
    by_cases h0 : ∃ i, v i = 0
    · obtain ⟨i, hi⟩ := h0
      have h1 : colourSum D d v = 0 := (colourSum D d).map_coord_zero i hi
      have h2 : colourSum D' d' v' = 0 := (colourSum D' d').map_coord_zero (e i) ((hv i).1.trans (by
        rw [hi]
        exact map_zero _))
      rw [h1, h2, map_zero, map_zero, map_zero, smul_zero]
    rw [not_exists] at h0
    have hdeg : ∀ i, d' (e i) = d i := fun i => (hv i).2 fun hi => h0 i
      ((LinearEquiv.map_eq_zero_iff _).1 hi)
    have hiff : AtMostOneOdd d' ↔ AtMostOneOdd d := by
      refine ⟨fun hd a b ha hb => e.injective (hd _ _ (by rwa [hdeg]) (by rwa [hdeg])),
        fun hd a b ha hb => e.symm.injective (hd _ _ ?_ ?_)⟩ <;>
        simpa [← hdeg] using by assumption
    rw [colourSum_apply, colourSum_apply, key]
    by_cases hd : AtMostOneOdd d
    · have hs : ∑ i, d' i = ∑ i, d i := (e.sum_comp d').symm.trans
        (Finset.sum_congr rfl fun i _ => hdeg i)
      have he : eulerCharacteristic D.surface.carrier = eulerCharacteristic D'.surface.carrier :=
        eulerCharacteristic_eq_of_homeomorph
          ((f.toHomeomorph.image D.surface.carrier).trans (Homeomorph.setCongr hG.1))
      rw [koszulSign_eq_one fun i j hij _ => ?_, Units.val_one, one_smul, if_pos hd,
        if_pos (hiff.2 hd)]
      · simp only [Surface.degree, hs, he]
        rfl
      · by_contra hodd
        obtain ⟨hi, hj⟩ := Int.odd_mul.1 (Int.not_even_iff_odd.1 hodd)
        exact hij.ne (hd i j hi hj)
    · rw [if_neg hd, if_neg fun hd' => hd (hiff.1 hd'), map_zero, map_zero, map_zero, smul_zero]
  evaluate_radial' := by
    intro K D hD p x
    have hx : colourSum D (fun _ => p) (fun _ => x) = x := by
      rw [colourSum_apply, if_pos (show AtMostOneOdd fun _ : Unit => p from fun _ _ _ _ => rfl)]
      exact funext fun c => stateSum_radial hD x c
    have hp : (D.surface.degree N fun _ : Unit => p) = p := by
      simp [Surface.degree, eulerCharacteristic_of_isRadial hD, Prod.mk_zero_zero]
    change DirectSum.of (fun _ : ℤ × ℤ => LocallyConstant K.carrier C → R) _
      (colourSum D (fun _ => p) fun _ => x) = _
    rw [hx, hp]
  evaluate_comp' := by
    intro ι₁ ι₂ _ _ _ _ L₁ L₂ K T D₁ D₂ D h d₁ d₂ v₁ v₂
    classical
    have hdeg : D.surface.degree N (Sum.elim d₁ d₂) =
        D₂.surface.degree N fun i : Option ι₂ => i.elim (D₁.surface.degree N d₁) d₂ := by
      simp only [Surface.degree, eulerCharacteristic_insertion D₁ D₂ D h, Fintype.sum_sum_type,
        Fintype.sum_option, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some,
        mul_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      constructor <;> ring
    change DirectSum.of (fun _ : ℤ × ℤ => LocallyConstant T.carrier C → R) _
        (colourSum D (Sum.elim d₁ d₂) _) =
      DirectSum.of (fun _ : ℤ × ℤ => LocallyConstant T.carrier C → R) _ (colourSum D₂ _ _)
    rw [hdeg]
    congr 1
    rw [colourSum_apply, colourSum_apply]
    by_cases h₁ : AtMostOneOdd d₁
    · have hq : Odd (D₁.surface.degree N d₁).1 ↔ Odd (∑ i, d₁ i).1 := by simp [Surface.degree]
      simp only [atMostOneOdd_elim_iff h₁ hq]
      congr 1
      funext c
      refine (stateSum_insertion D₁ D₂ D h v₁ v₂ c).trans ?_
      congr 1
      funext i
      rcases i with _ | i
      · exact ((colourSum_apply D₁ d₁ v₁).trans (if_pos h₁)).symm
      · rfl
    · rw [if_neg fun hs => h₁ fun a b ha hb => Sum.inl.inj (hs (.inl a) (.inl b) ha hb)]
      split_ifs
      · exact (funext fun c => stateSum_eq_zero D₂ (i := none)
          ((colourSum_apply D₁ d₁ v₁).trans (if_neg h₁)) c).symm
      · rfl

end Lasagna

end
