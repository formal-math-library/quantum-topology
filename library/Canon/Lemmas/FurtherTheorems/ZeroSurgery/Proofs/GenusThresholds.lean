/-
The maps of the surgery cone on the hat homology are not zero from the genus on.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.Proofs.OuterHooks
import Canon.Lemmas.KnotFloer.HatCone.GenusOneHooks

/-!
# The thresholds of the surgery cone and the last level

When the levels of a full knot complex beyond `g` are acyclic, the kernel of `vₛ` is acyclic for
`g ≤ s`, so `Vₛ = 0` and `v̂ₛ` is not zero.  The complex with the two filtrations exchanged gives
`ĥₛ ≠ 0` for `s ≤ -g`.

## Main results

* `KnotFloer.HatCone.vHat_ne_zero_of_le`
* `KnotFloer.HatCone.hHat_ne_zero_of_le`
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis Module

namespace KnotFloer.HatCone

open SurgeryFormula PlusCone

variable {G : Type*} {C : KnotComplex G} {g s : ℤ}
  (hpt : ∀ a, g < |a| → regionRank (infinityDifferential C.differential) C.alexander
    {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} = 0)

include hpt in
/-- From the last level on the kernel of `vₛ` is acyclic. -/
theorem mem_range_of_vertical_eq_zero (hs : g ≤ s) {z : (aComplex C s).Chain}
    (hd : (aTower C s).d z = 0) (hv : (verticalMap C s).1 z = 0) :
    z ∈ LinearMap.range (aTower C s).d := by
  have := C.finite_generator
  have := FarFloer.Cosmetic.finite_regionBasis_left (C := C) s (S := belowColumn s) subset_rfl
  have h0 : regionRank (infinityDifferential C.differential) C.alexander (belowColumn s) = 0 :=
    regionRank_eq_zero_of_points C.infinityDifferential_sq (infinityDifferential_le C)
      ⟨fun p hp q hq t ht => ⟨ht.2.1.trans_lt hq.1, hp.2.trans ht.1.2⟩⟩ (Set.toFinite _)
      fun p hp => (regionRank_singleton (infinityDifferential_translate C) p).trans
        (hpt _ (lt_abs.2 (Or.inl (by have := hp.1; have := hp.2; omega))))
  have := finite_differentialHomology (regionDifferential C (belowColumn s))
  have hsub : Subsingleton (differentialHomology (regionDifferential C (belowColumn s))) :=
    Module.finrank_zero_iff.1 h0
  let S := regionBasis C.alexander (belowColumn s)
  have hSA : S ⊆ regionBasis C.alexander (aRegion s) := fun p hp => by
    simp only [S, regionBasis, aRegion, belowColumn, Set.mem_ofPred_eq, le_max_iff] at *
    omega
  have hcomm := LinearMap.congr_fun (projection_id_comm (C := C) (S := belowColumn s)
    (T := aRegion s) fun p hp r hr hle => by
      simp only [belowColumn, aRegion, Set.mem_ofPred_eq, le_max_iff] at hp hr ⊢
      have := Prod.le_def.1 hle
      omega)
  have hz : projection LinearMap.id S (aComplex C s).basis
      (projection LinearMap.id (aComplex C s).basis S z) = z := by
    refine projection_id_projection_id _ fun p hp => ?_
    by_contra hne
    refine hp ?_
    have hB : (p.1.1, p.1.2 - 0) ∈ (bComplex C).basis := by
      rw [sub_zero]
      have h0 : (0 : ℤ) ≤ max p.1.2 (p.1.2 + C.alexander p.1.1 - s) := p.2
      have h1 : ¬ (p.1.2 < 0 ∧ s ≤ p.1.2 + C.alexander p.1.1) := hne
      show (0 : ℤ) ≤ p.1.2
      omega
    rw [← PlusCone.projection_shift_apply 0 _ _ z p hB, ← verticalMap_eq_shift, hv]
    rfl
  set w := projection LinearMap.id (aComplex C s).basis S z
  have hw : regionDifferential C (belowColumn s) w = 0 :=
    projection_id_injective_of_subset hSA (((hcomm w).trans ((congrArg (aTower C s).d hz).trans
      hd)).trans (map_zero _).symm)
  obtain ⟨u, hu⟩ := homologyMk_eq_zero_iff.1 (Subsingleton.elim (homologyMk _ ⟨w, hw⟩) 0)
  exact ⟨projection LinearMap.id S _ u, (hcomm u).symm.trans ((congrArg _ hu).trans hz)⟩

include hpt in
/-- From the last level on `Vₛ = 0`. -/
theorem vee_eq_zero_of_le (hcol : HasSphereColumn C) (hs : g ≤ s) : vee C s = 0 := by
  obtain ⟨b, hb, -⟩ := hcol.choose_spec.exists_sphereSeq
  obtain ⟨t, ht⟩ := exists_towerLift hb s
  have h := vee_nonneg hcol s
  by_contra hne
  exact (ht.isLeast_vee hb).1 (mem_range_of_vertical_eq_zero hpt hs (ht.d_eq _)
    ((ht.map_v _).trans (hb.eq_zero _ (by omega))))

include hpt in
/-- From the last level on `v̂ₛ` is not zero. -/
theorem vHat_ne_zero_of_le (hcol : HasSphereColumn C) (hs : g ≤ s) : vHat hcol s ≠ 0 :=
  vHat_ne_zero_of_vee hcol (vee_eq_zero_of_le hpt hcol hs)

include hpt in
/-- Down from the opposite of the last level `ĥₛ` is not zero. -/
theorem hHat_ne_zero_of_le (hcol : HasSphereColumn C) (hC : HasFlipEquivalence C) (hs : s ≤ -g) :
    hHat hcol hC s ≠ 0 := by
  have := C.finite_generator
  obtain ⟨t, rfl⟩ : ∃ t, s = -t := ⟨-s, (neg_neg s).symm⟩
  have hcol' := FarFloer.Cosmetic.hasSphereColumn_swap hcol hC
  have h0 : vee C.swap t = 0 := by
    refine vee_eq_zero_of_le (g := g) (fun a ha => ?_) hcol' (by omega)
    have := finite_point (A := C.alexander) (G := G) a 0
    have h := FarFloer.Cosmetic.regionRank_swap C {p : ℤ × ℤ | p.1 = a ∧ p.2 = 0}
    rw [show Prod.swap ⁻¹' {p : ℤ × ℤ | p.1 = a ∧ p.2 = 0} =
      {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} from Set.ext fun p => and_comm] at h
    rw [h, ← hpt (-a) (by rwa [abs_neg]),
      ← regionRank_point_translate (infinityDifferential_translate C) a (-a), add_neg_cancel]
  obtain ⟨b, hb, -⟩ := hcol.choose_spec.exists_sphereSeq
  obtain ⟨u, hu⟩ := exists_towerLift hb (-t)
  obtain ⟨b', hb', -⟩ := hcol'.choose_spec.exists_sphereSeq
  obtain ⟨u', hu'⟩ := exists_towerLift hb' t
  have hpow : ∀ (n : ℕ) v, FarFloer.Cosmetic.swapChain C t (((aTower C (-t)).U ^ n) v) =
      ((aTower C.swap t).U ^ n) (FarFloer.Cosmetic.swapChain C t v) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro v
      rw [pow_succ, Module.End.mul_apply, ih, FarFloer.Cosmetic.swapChain_U,
        ← Module.End.mul_apply, ← pow_succ]
  have hmem : -vee C (-t) ∈ towerLevels C (-t) := by
    rw [hu.towerLevels_eq hb]
    exact (hu.isLeast_vee hb).1
  have hmem' : -vee C (-t) + t ∈ towerLevels C.swap t := fun n => by
    obtain ⟨z, hz, hd, hne⟩ := hmem n
    refine ⟨FarFloer.Cosmetic.swapChain C t z, ?_, ?_, fun ⟨w, hw⟩ => hne ?_⟩
    · convert FarFloer.Cosmetic.swapChain_mem_deg hz using 4
      ring
    · rw [← FarFloer.Cosmetic.swapChain_d, hd, map_zero]
    · refine ⟨(FarFloer.Cosmetic.swapChain C t).symm w,
        (FarFloer.Cosmetic.swapChain C t).injective ?_⟩
      rw [FarFloer.Cosmetic.swapChain_d, LinearEquiv.apply_symm_apply, hw, hpow]
  rw [hu'.towerLevels_eq hb'] at hmem'
  have h1 := (hu'.isLeast_vee hb').2 hmem'
  have h2 := vee_add_nonneg hcol hC (-t)
  exact hHat_ne_zero_of_vee hcol hC (by omega)

end KnotFloer.HatCone

end
