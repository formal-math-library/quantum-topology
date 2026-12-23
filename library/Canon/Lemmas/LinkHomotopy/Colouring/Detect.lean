/-
Link-homotopic string links with straight first strings have one class in the reduced free group.
-/
import Canon.Lemmas.LinkHomotopy.Colouring.LastStrand
import Canon.Lemmas.LinkHomotopy.Colouring.PlaneHom
import Canon.Knot.DiscStringLink.Splitting

/-!
# The reduced class of the last string is an invariant of link homotopy

For string links whose first strings are straight, the value of the last string in the standard
colouring of the vertical lines is the value of its projection in the punctured disc.  The first
is invariant under link homotopy and the second detects the reduced free group along any meridian
homomorphism.  So the reduced class of the last string is an invariant: the kernel of deleting
the last string maps injectively.

## Main results

* `LinkHomotopy.mk_eq_of_linkHomotopic`: equal string links give equal reduced classes.
-/

open Set Metric
open scoped unitInterval
open DiscStringLink (openDisc puncturedDisc IsArcSystem IsMeridianHom IsLastStringClass
  HomotopyClass centres)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin (n + 1) ↪ openDisc}

/-- A straight string fills its chord. -/
theorem range_path_of_isStraight {L : DiscStringLink p} {i : Fin (n + 1)} (hL : L.IsStraight i) :
    range ((Config.ofDisc L).path i) =
      segment ℝ ((centres p i, 0) : ℂ × ℝ) (centres p i, 1) := by
  have hfst : ∀ t, ((Config.ofDisc L).path i t).1 = centres p i := fun t => hL t
  rw [← Prod.image_mk_segment_right, segment_eq_Icc zero_le_one]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, ((Config.ofDisc L).mem i t).2, Prod.ext (hfst t).symm rfl⟩
  · rintro _ ⟨h, hh, rfl⟩
    have hc : Continuous fun t => ((Config.ofDisc L).path i t).2 :=
      continuous_snd.comp ((Config.ofDisc L).path i).continuous
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 hc
      (show h ∈ Icc ((Config.ofDisc L).path i 0).2 ((Config.ofDisc L).path i 1).2 by simpa using hh)
    exact ⟨t, Prod.ext (hfst t) ht⟩

/-- **The reduced class of the last string is invariant under link homotopy.** -/
theorem mk_eq_of_linkHomotopic {b : puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)}
    {a : Fin n → C(I, ℂ)} (ha : IsArcSystem (fun j : Fin n => (p j.castSucc : ℂ)) b a)
    {e : FreeGroup (Fin n) →* (FundamentalGroup _ b)ᵐᵒᵖ} (he : IsMeridianHom a e)
    {L L' : DiscStringLink p} (hL : ∀ j : Fin n, L.IsStraight j.castSucc)
    (hL' : ∀ j : Fin n, L'.IsStraight j.castSucc) {w w' : FreeGroup (Fin n)}
    (hw : IsLastStringClass L (e w)) (hw' : IsLastStringClass L' (e w'))
    (h : HomotopyClass.mk L = HomotopyClass.mk L') :
    ReducedFreeGroup.mk _ w = ReducedFreeGroup.mk _ w' := by
  obtain ⟨l, hl, hnd, hall⟩ := exists_sorted_list fun j : Fin n => centres p j.castSucc
  obtain ⟨Φ, hΦ, hinj⟩ := exists_planeHom (b := b) (q := fun j : Fin n => (p j.castSucc : ℂ))
    hl hnd hall
  obtain ⟨C₀, hC₀⟩ :=
    exists_reducedColouring_vertical (p := fun j : Fin n => centres p j.castSucc) hl
  set c := planeValue (fun j : Fin n => centres p j.castSucc) l
    fun i => ReducedFreeGroup.mk _ (FreeGroup.of i)
  have hval : C₀.value = fun x y => c x.1 y.1 :=
    funext fun x => funext fun y => C₀.value_eq_of_val_eq (hC₀ ∅ x y)
  have hclass : ∀ (M : DiscStringLink p) (v : FreeGroup (Fin n)), IsLastStringClass M (e v) →
      pathValue C₀.value _ _ ((Config.ofDisc M).path (Fin.last n)) = Φ (e v) := by
    rintro M v ⟨-, γ, hγ, hv⟩
    rw [hv, hΦ, hval, pathValue_map c continuous_fst]
    exact VanKampen.congr_of_forall_eq (pathValue c) _ _ fun t => (hγ t).symm
  have key := pathValue_eq_of_homotopic (p := centres p)
    (fun _ _ hx _ hy => FreeGroup.reducedNormal_commute hx hy)
    (fun i => (p i.castSucc).2) C₀
    (fun i => range_path_of_isStraight (hL i)) (fun i => range_path_of_isStraight (hL' i))
    (Config.homotopic_ofDisc_iff.2 (HomotopyClass.mk_eq_mk_iff.1 h))
  rw [hclass L w hw, hclass L' w' hw'] at key
  have h1 := (hinj a e ha he (w'⁻¹ * w)).1 (by
    rw [map_mul, map_mul, map_inv, map_inv, key, inv_mul_cancel])
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  exact h1.symm

end LinkHomotopy

end
