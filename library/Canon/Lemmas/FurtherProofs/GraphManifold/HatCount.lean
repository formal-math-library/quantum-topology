/-
The hat complex of counts with levels has as many classes as the plus group tells.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact.Basic
import Canon.Lemmas.KnotFloer.HatCone.KilledHomology

/-!
# The number of classes of the hat complex

The hat complex of counts with levels is the part of the plus complex killed by `U`.  So its
homology has as many elements as the classes of the plus group killed by `U` times those of its
quotient modulo the multiples of `U`.

## Main result

* `FloerAnalysis.FlavourLevels.natCard_hat_eq_killedCard`
-/

noncomputable section

open Finsupp HeegaardFloer KnotFloer.HatCone

namespace FloerAnalysis.FlavourLevels

variable {G K : Type*} [Finite G] {c : G → G → ℤ → ZMod 2}

/-- **The hat group is counted by the plus group**, the hat complex being given on any set in
bijection with the generators. -/
theorem natCard_hat_eq_killedCard (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : ∀ v, levelDifferential c Flavour.plus.levels
      (levelDifferential c Flavour.plus.levels v) = 0)
    (e : K ≃ G) {D : (K →₀ ZMod 2) →ₗ[ZMod 2] (K →₀ ZMod 2)}
    (hD : ∀ x y, D (single x 1) y = c (e x) (e y) 0) :
    Nat.card (differentialHomology D) =
      killedCard (ZMod 2) (levelHomology c Flavour.plus.levels) := by
  classical
  set P := Flavour.plus.levels
  have hU := (commute_hat_plus (c := c) hneg).2
  have hP : ∀ i : P, (0 : ℤ) ≤ i := fun i => i.2
  have hUa : ∀ v (x : G) (i : P), lowerLevel (ZMod 2) G P v (x, i) =
      v (x, ⟨(i : ℤ) + 1, add_nonneg (hP i) zero_le_one⟩) := fun v x i => by
    rw [lowerLevel_eq, levelShift_apply, dif_pos (show (i : ℤ) - -1 ∈ P from
      sub_nonneg.2 ((neg_nonpos.2 zero_le_one).trans (hP i)))]
    simp
  let ι : K → G × P := fun k => (e k, ⟨0, le_refl (0 : ℤ)⟩)
  have hι : Function.Injective ι := fun k k' h => e.injective (congrArg Prod.fst h)
  have h0 : ∀ (v : K →₀ ZMod 2) (y : G) (i : P), mapDomain ι v (y, i) =
      if (i : ℤ) = 0 then v (e.symm y) else 0 := fun v y i => by
    split_ifs with hi
    · rw [← mapDomain_apply hι v (e.symm y)]
      exact congrArg _ (Prod.ext (e.apply_symm_apply y).symm (Subtype.ext hi))
    · exact mapDomain_of_notMem_range _ _ fun ⟨k, hk⟩ => hi (congrArg (fun p => (p.2 : ℤ)) hk).symm
  let E : (K →₀ ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker (lowerLevel (ZMod 2) G P) :=
    LinearEquiv.ofBijective ((lmapDomain (ZMod 2) (ZMod 2) ι).codRestrict _ fun v =>
      LinearMap.mem_ker.2 <| Finsupp.ext fun ⟨x, i⟩ => by
        rw [hUa, lmapDomain_apply, h0, if_neg (by have := hP i; simp only; omega)]
        rfl)
      ⟨fun v w h => mapDomain_injective hι (congrArg Subtype.val h), fun v =>
        ⟨comapDomain ι v.1 hι.injOn, Subtype.ext <| mapDomain_comapDomain ι hι v.1
          fun ⟨x, i⟩ hp => ⟨e.symm x, Prod.ext (e.apply_symm_apply x) (Subtype.ext ?_)⟩⟩⟩
  · refine (Nat.card_congr (homologyEquivOfEquiv E (lhom_ext' fun k => LinearMap.ext_ring
      (Subtype.ext (Finsupp.ext fun ⟨y, i⟩ => ?_)))).toEquiv).trans
      (natCard_killedPart hU hsq fun v =>
        ⟨levelShift (ZMod 2) G 1 P P v, Finsupp.ext fun ⟨x, i⟩ => ?_⟩)
    · have h1 : mapDomain ι (single k (1 : ZMod 2)) = single (ι k) 1 := mapDomain_single
      refine (h0 (D (single k 1)) y i).trans (Eq.trans ?_
        (congrArg (fun w => levelDifferential c P w (y, i)) h1).symm)
      rw [levelDifferential_single_apply fun x y i _ =>
        finite_of_bddBelow hneg bddBelow_levels.2 x y i, one_mul, hD, e.apply_symm_apply]
      have := hP i
      split_ifs with hi
      · simp [hi]
      · exact (hneg _ _ _ (by simp only; omega)).symm
    · rw [hUa, levelShift_apply, dif_pos (show (i : ℤ) + 1 - 1 ∈ P by simp)]
      simp
  · by_contra hi
    have h := hP i
    have hi' : (0 : ℤ) ≤ i - 1 := by
      have : (i : ℤ) ≠ 0 := fun h => hi h.symm
      omega
    have h1 := (hUa v.1 x ⟨(i : ℤ) - 1, hi'⟩).symm.trans
      (DFunLike.congr_fun (LinearMap.mem_ker.1 v.2) _)
    simp only [sub_add_cancel] at h1
    exact mem_support_iff.1 hp h1

end FloerAnalysis.FlavourLevels

end
