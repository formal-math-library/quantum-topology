import Canon.Lemmas.Links3.Braid.SatelliteConj

/-!
# The permutation of the braid word of a satellite

A bundle of strands follows the strand that it replaces, and the pattern permutes the strands of the
bundle.  If all bundles have the same size and one of them contains a pattern, then the closure of
the satellite word is a knot exactly if the closures of the pattern and of the companion are knots.

## Main results

* `Published2.Braid.strandPerm_satelliteWord`: the permutation.
* `Published2.Braid.sameCycle_satelliteWord_iff`: satellites that are knots.
-/

open Finset Function

namespace Published2.Braid

open _root_.Braid

variable {n m : ℕ}

/-- The place of a strand of a bundle. -/
theorem val_cableSlot_refl (c : Fin n → ℕ) (i : Fin n) (j : Fin (c i)) :
    (cableSlot c rfl (.refl _) ⟨i, j⟩ : ℕ) = ∑ k ∈ Iio i, c k + j := by
  rw [cableSlot_val, cableOffset_refl]

/-- Braids on consecutive bundles permute the strands of every bundle. -/
theorem toPerm_onBundles (c : Fin n → ℕ) (β : ∀ i, BraidGroup (c i)) (x : Σ i, Fin (c i)) :
    BraidGroup.toPerm _ (onBundles c β) (cableSlot c rfl (.refl _) x) =
      cableSlot c rfl (.refl _) ⟨x.1, BraidGroup.toPerm _ (β x.1) x.2⟩ := by
  have key : (BraidGroup.toPerm _).comp (onBundles c) =
      (cableSlot c rfl (.refl _)).permCongrHom.toMonoidHom.comp
        ((Equiv.Perm.sigmaCongrRightHom fun i => Fin (c i)).comp
          (MonoidHom.piMap fun i => BraidGroup.toPerm (c i))) := by
    refine MonoidHom.pi_ext fun i y => Equiv.ext fun k => ?_
    obtain ⟨⟨a, j⟩, rfl⟩ := (cableSlot c rfl (.refl _)).surjective k
    rw [MonoidHom.comp_apply, onBundles_mulSingle]
    change _ = cableSlot c rfl (.refl _) (Equiv.Perm.sigmaCongrRight
      (fun b => BraidGroup.toPerm _ ((Pi.mulSingle i y : ∀ i, BraidGroup (c i)) b))
        ((cableSlot c rfl (.refl _)).symm _))
    rw [Equiv.symm_apply_apply]
    refine Fin.ext ?_
    change _ = (cableSlot c rfl (.refl _)
      ⟨a, BraidGroup.toPerm _ ((Pi.mulSingle i y : ∀ i, BraidGroup (c i)) a) j⟩ : ℕ)
    rw [val_cableSlot_refl]
    obtain rfl | hi := eq_or_ne a i
    · have h := BraidGroup.toPerm_shiftHom_apply (sum_Iio_add_le_sum c a) y j
      rw [Pi.mulSingle_eq_same]
      exact .trans (congrArg (fun k => (BraidGroup.toPerm _ _ k : ℕ))
        (Fin.ext (val_cableSlot_refl c a j))) (congrArg Fin.val h)
    · rw [Pi.mulSingle_eq_of_ne hi, map_one, BraidGroup.toPerm_shiftHom_apply_of_notMem,
        val_cableSlot_refl]
      · rfl
      · rw [val_cableSlot_refl]
        obtain h | h := lt_or_gt_of_ne hi
        · have := sum_Iio_add_le c h
          omega
        · have := sum_Iio_add_le c h
          omega
  refine (DFunLike.congr_fun (DFunLike.congr_fun key β) _).trans ?_
  change cableSlot c rfl (.refl _) (Equiv.Perm.sigmaCongrRight
      (fun b => BraidGroup.toPerm _ (β b)) ((cableSlot c rfl (.refl _)).symm _)) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- **The permutation of a satellite word**: the strand `j` of the bundle `i` ends in the bundle
that follows the strand `i`, at the place where the pattern ends. -/
theorem strandPerm_satelliteWord (c : Fin n → ℕ) (u : ∀ i, List (Fin (c i - 1) × Bool))
    (w : List (Fin (n - 1) × Bool)) (i : Fin n) (j : Fin (c i)) :
    strandPerm (satelliteWord c u w) (cableSlot c rfl (.refl _) ⟨i, j⟩) =
      cableSlot c rfl (strandPerm w) ⟨i, strandPerm (u i) j⟩ := by
  have h : (BraidGroup.toPerm _ (onBundles c fun i => BraidGroup.mk _ (FreeGroup.mk (u i))))⁻¹
      (cableSlot c rfl (.refl _) ⟨i, j⟩) =
        cableSlot c rfl (.refl _) ⟨i, strandPerm (u i) j⟩ := by
    rw [Equiv.Perm.inv_eq_iff_eq, toPerm_onBundles, strandPerm_eq_toPerm_inv, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply]
  rw [strandPerm_eq_toPerm_inv, mk_satelliteWord, map_mul, mul_inv_rev, toPerm_cableBraid,
    cableExchange_inv, Equiv.Perm.mul_apply, h, GridPosition.slotsAfter_eq_trans_strandPerm,
    cableExchange, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.refl_trans]

/-! ### Satellites that are knots -/

/-- The strands of bundles of one size. -/
def bandStrand (n m : ℕ) : Fin n × Fin m ≃ Fin (∑ _ : Fin n, m) :=
  (Equiv.sigmaEquivProd _ _).symm.trans (cableSlot (fun _ => m) rfl (.refl _))

variable (p : List (Fin (m - 1) × Bool)) (w : List (Fin (n - 1) × Bool)) (k : Fin n)

/-- The permutation of a satellite word with one pattern. -/
theorem strandPerm_satelliteWord_update (x : Fin n × Fin m) :
    strandPerm (satelliteWord (fun _ => m) (update (fun _ => []) k p) w) (bandStrand n m x) =
      bandStrand n m (strandPerm w x.1, if x.1 = k then strandPerm p x.2 else x.2) := by
  refine (strandPerm_satelliteWord (fun _ => m) _ w x.1 x.2).trans (Fin.ext ?_)
  change _ = (cableSlot (fun _ => m) rfl (.refl _) ⟨_, _⟩ : ℕ)
  rw [cableSlot_val, cableSlot_val]
  have h := QuantumInvariant.cableOffset_trans_strandPerm (fun _ => m) w (fun _ => rfl) x.1
  rw [Equiv.refl_trans] at h
  rw [h]
  obtain h' | h' := eq_or_ne x.1 k
  · simp [h']
  · simp [h']

/-- Powers of the permutation of the satellite word follow the companion and permute by powers of
the pattern. -/
theorem exists_pow_strandPerm_satelliteWord (t : ℕ) (x : Fin n × Fin m) : ∃ s : ℕ,
    (strandPerm (satelliteWord (fun _ => m) (update (fun _ => []) k p) w) ^ t) (bandStrand n m x) =
      bandStrand n m ((strandPerm w ^ t) x.1, (strandPerm p ^ s) x.2) := by
  induction t with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    obtain ⟨s, hs⟩ := ih
    rw [pow_succ', Equiv.Perm.mul_apply, hs, strandPerm_satelliteWord_update]
    split_ifs
    · exact ⟨s + 1, by rw [pow_succ' _ t, pow_succ' _ s]; rfl⟩
    · exact ⟨s, by rw [pow_succ' _ t]; rfl⟩

variable {w}

/-- If the companion closes to a knot, every strand is joined to the same parallel of the band with
the pattern. -/
theorem sameCycle_bandStrand (hw : ∀ i j, (strandPerm w).SameCycle i j) (x : Fin n × Fin m) :
    (strandPerm (satelliteWord (fun _ => m) (update (fun _ => []) k p) w)).SameCycle
      (bandStrand n m x) (bandStrand n m (k, x.2)) := by
  classical
  have hex : ∃ t : ℕ, (strandPerm w ^ t) x.1 = k := (hw x.1 k).exists_nat_pow_eq
  have h : ∀ t, (∀ l < t, (strandPerm w ^ l) x.1 ≠ k) →
      (strandPerm (satelliteWord (fun _ => m) (update (fun _ => []) k p) w) ^ t)
        (bandStrand n m x) = bandStrand n m ((strandPerm w ^ t) x.1, x.2) := fun t ht => by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih fun l hl => ht l (by omega),
        strandPerm_satelliteWord_update, if_neg (ht t (by omega)), pow_succ' _ t]
      rfl
  refine ⟨(Nat.find hex : ℤ), ?_⟩
  rw [zpow_natCast, h _ fun l hl => Nat.find_min hex hl, Nat.find_spec hex]

/-- **The closure of a satellite word is a knot exactly if the pattern and the companion close to
knots.** -/
theorem sameCycle_satelliteWord_iff (hm : 0 < m) (w : List (Fin (n - 1) × Bool)) :
    (∀ i j, (strandPerm (satelliteWord (fun _ => m) (update (fun _ => []) k p) w)).SameCycle i j) ↔
      (∀ a b, (strandPerm p).SameCycle a b) ∧ ∀ i j, (strandPerm w).SameCycle i j := by
  constructor
  · intro h
    refine ⟨fun a b => ?_, fun i j => ?_⟩
    · obtain ⟨t, ht⟩ := (h (bandStrand n m (k, a)) (bandStrand n m (k, b))).exists_nat_pow_eq
      obtain ⟨s, hs⟩ := exists_pow_strandPerm_satelliteWord p w k t (k, a)
      rw [ht] at hs
      exact ⟨s, by rw [zpow_natCast]; exact (congrArg Prod.snd
        ((bandStrand n m).injective hs)).symm⟩
    · obtain ⟨t, ht⟩ :=
        (h (bandStrand n m (i, ⟨0, hm⟩)) (bandStrand n m (j, ⟨0, hm⟩))).exists_nat_pow_eq
      obtain ⟨s, hs⟩ := exists_pow_strandPerm_satelliteWord p w k t (i, ⟨0, hm⟩)
      rw [ht] at hs
      exact ⟨t, by rw [zpow_natCast]; exact (congrArg Prod.fst
        ((bandStrand n m).injective hs)).symm⟩
  · rintro ⟨hp, hw⟩ i j
    set π := strandPerm (satelliteWord (fun _ => m) (update (fun _ => []) k p) w)
    have step : ∀ a, π.SameCycle (bandStrand n m (k, a)) (bandStrand n m (k, strandPerm p a)) :=
      fun a => by
        have h := sameCycle_bandStrand p k hw (strandPerm w k, strandPerm p a)
        have h1 := strandPerm_satelliteWord_update p w k (k, a)
        rw [if_pos rfl] at h1
        rw [← h1] at h
        exact Equiv.Perm.sameCycle_apply_left.1 h
    have hpow : ∀ (t : ℕ) a,
        π.SameCycle (bandStrand n m (k, a)) (bandStrand n m (k, (strandPerm p ^ t) a)) := by
      intro t a
      induction t with
      | zero => exact Equiv.Perm.SameCycle.refl _ _
      | succ t ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih.trans (step _)
    obtain ⟨x, rfl⟩ := (bandStrand n m).surjective i
    obtain ⟨y, rfl⟩ := (bandStrand n m).surjective j
    obtain ⟨t, ht⟩ := (hp x.2 y.2).exists_nat_pow_eq
    exact (sameCycle_bandStrand p k hw x).trans
      ((ht ▸ hpow t x.2).trans (sameCycle_bandStrand p k hw y).symm)

end Published2.Braid
