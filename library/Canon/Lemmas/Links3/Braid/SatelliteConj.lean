import Canon.Lemmas.Links3.Braid.CabledWord
import Canon.Lemmas.QuantumInvariant.TypeACabling.CableCommute
import Canon.Published2.Braid.Satellite

/-!
# The braid of a satellite

The braid of a satellite word is the product of the braids of the patterns, on consecutive bundles
of strands, and of the cabled braid.  A pattern passes through the cabled braid along its strand, so
the place where it is inserted does not matter for the closure, and neither does a conjugation of
the pattern.

## Main results

* `Published2.Braid.mk_satelliteWord`: the braid of a satellite word.
* `Published2.Braid.isConj_satelliteWord_move`: a pattern may be inserted at the next place of its
  strand.
* `Published2.Braid.isConj_satelliteWord`: conjugate patterns give conjugate satellites.
-/

open Finset Function

namespace Published2.Braid

open _root_.Braid Published3.Links.CabledWord

variable {n m : ℕ}

/-- A bundle stands before the later ones. -/
theorem sum_Iio_add_le (c : Fin n → ℕ) {i j : Fin n} (h : i < j) :
    ∑ k ∈ Iio i, c k + c i ≤ ∑ k ∈ Iio j, c k := by
  rw [add_comm, ← sum_insert notMem_Iio_self]
  refine sum_le_sum_of_subset fun k hk => ?_
  simp only [mem_insert, mem_Iio] at hk ⊢
  exact hk.elim (fun h' => h' ▸ h) fun h' => h'.trans h

/-- A bundle stands among all strands. -/
theorem sum_Iio_add_le_sum (c : Fin n → ℕ) (i : Fin n) : ∑ k ∈ Iio i, c k + c i ≤ ∑ k, c k := by
  rw [add_comm, ← sum_insert notMem_Iio_self]
  exact sum_le_sum_of_subset (subset_univ _)

/-- Braids on consecutive bundles of strands, with `c i` strands in the `i`-th one. -/
noncomputable def onBundles (c : Fin n → ℕ) : (∀ i, BraidGroup (c i)) →* BraidGroup (∑ i, c i) :=
  MonoidHom.noncommPiCoprod (fun i => BraidGroup.shiftHom _ (sum_Iio_add_le_sum c i))
    fun _ _ hij x y => (lt_or_gt_of_ne hij).elim
      (fun h => commute_shiftHom _ _ (sum_Iio_add_le c h) x y)
      fun h => (commute_shiftHom _ _ (sum_Iio_add_le c h) y x).symm

/-- Braids on consecutive bundles, as a product. -/
theorem onBundles_eq_prod (c : Fin n → ℕ) (β : ∀ i, BraidGroup (c i)) :
    onBundles c β = ((List.finRange n).map fun i =>
      BraidGroup.shiftHom _ (sum_Iio_add_le_sum c i) (β i)).prod := by
  have h := noncommProd_toFinset (List.finRange n)
    (fun i => BraidGroup.shiftHom _ (sum_Iio_add_le_sum c i) (β i))
    (fun _ _ _ _ hij => (lt_or_gt_of_ne hij).elim
      (fun h => commute_shiftHom _ _ (sum_Iio_add_le c h) _ _)
      fun h => (commute_shiftHom _ _ (sum_Iio_add_le c h) _ _).symm) (List.nodup_finRange n)
  simp only [List.toFinset_finRange] at h
  exact h

/-- Words side by side represent braids on consecutive bundles. -/
theorem mk_sideBySide (c : Fin n → ℕ) (u : ∀ i, List (Fin (c i - 1) × Bool)) :
    BraidGroup.mk _ (FreeGroup.mk (sideBySide c u)) =
      onBundles c fun i => BraidGroup.mk _ (FreeGroup.mk (u i)) := by
  rw [onBundles_eq_prod, BraidGroup.mk_eq_lift, FreeGroup.lift_mk, sideBySide, List.map_flatMap,
    List.flatMap_def, List.prod_flatten, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  rw [← mk_map_shiftLetter, BraidGroup.mk_eq_lift, FreeGroup.lift_mk]
  rfl

/-- Cables of words of one braid represent one braid. -/
theorem mk_labelledCableWord_eq (c : Fin n → ℕ) {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    BraidGroup.mk _ (FreeGroup.mk (KnotsQuivers.labelledCableWord c w)) =
      BraidGroup.mk _ (FreeGroup.mk (KnotsQuivers.labelledCableWord c w')) :=
  (cableBraid_eq_mk_labelledCableWord c (.refl _) w).symm.trans
    ((cableBraid_eq_of_mk_eq c _ h _).trans (cableBraid_eq_mk_labelledCableWord c (.refl _) w'))

/-- **The braid of a satellite word**: the patterns on consecutive bundles, then the cabled
braid. -/
theorem mk_satelliteWord (c : Fin n → ℕ) (u : ∀ i, List (Fin (c i - 1) × Bool))
    (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk _ (FreeGroup.mk (satelliteWord c u w)) =
      onBundles c (fun i => BraidGroup.mk _ (FreeGroup.mk (u i))) *
        cableBraid c rfl w (.refl _) := by
  rw [satelliteWord, ← FreeGroup.mul_mk, map_mul, mk_sideBySide]
  exact congrArg _ (cableBraid_eq_mk_labelledCableWord c (.refl _) w).symm

/-- A braid that is moved to one bundle. -/
theorem onBundles_mulSingle (c : Fin n → ℕ) (i : Fin n) (β : BraidGroup (c i)) :
    onBundles c (Pi.mulSingle i β) = BraidGroup.shiftHom _ (sum_Iio_add_le_sum c i) β :=
  MonoidHom.noncommPiCoprod_mulSingle ..

/-- A product with at most one factor that is not one. -/
theorem prod_ofFn_eq {M : Type*} [Monoid M] {l : ℕ} {f : Fin l → M} {i : Fin l}
    (hf : ∀ j ≠ i, f j = 1) : (List.ofFn f).prod = f i := by
  induction l with
  | zero => exact i.elim0
  | succ l ih =>
    rw [List.ofFn_succ, List.prod_cons]
    cases i using Fin.cases with
    | zero =>
      rw [List.prod_eq_one, mul_one]
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact hf _ (Fin.succ_ne_zero i)
    | succ i =>
      rw [hf 0 (Fin.succ_ne_zero i).symm, one_mul]
      exact ih fun j hj => hf _ fun h => hj (Fin.succ_injective _ h)

/-- The braid of a satellite word whose patterns are inserted at some of the places. -/
theorem mk_satelliteWord_ofFn {c : Fin n → ℕ} {u : ∀ i, List (Fin (c i - 1) × Bool)} {l : ℕ}
    {b : Fin l → Fin n} (hb : Injective b) (hu : ∀ i ∉ Set.range b, u i = [])
    (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk _ (FreeGroup.mk (satelliteWord c u w)) =
      (List.ofFn fun i => BraidGroup.shiftHom _ (sum_Iio_add_le_sum c (b i))
        (BraidGroup.mk _ (FreeGroup.mk (u (b i))))).prod * cableBraid c rfl w (.refl _) := by
  let β : ∀ i, BraidGroup (c i) := fun i => BraidGroup.mk _ (FreeGroup.mk (u i))
  have h : β = (List.ofFn fun i => Pi.mulSingle (b i) (β (b i))).prod := by
    funext i
    rw [Pi.list_prod_apply, List.map_ofFn]
    by_cases hi : i ∈ Set.range b
    · obtain ⟨i, rfl⟩ := hi
      refine .trans (Pi.mulSingle_eq_same (M := fun i => BraidGroup (c i)) (b i) _).symm (.symm ?_)
      exact prod_ofFn_eq fun j hj => Pi.mulSingle_eq_of_ne (hb.ne hj).symm _
    · rw [List.prod_eq_one]
      · simp [β, hu i hi, ← FreeGroup.one_eq_mk]
      · intro x hx
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
        exact Pi.mulSingle_eq_of_ne (fun h => hi ⟨j, h.symm⟩) _
  rw [mk_satelliteWord]
  refine congrArg (· * _) ((congrArg _ h).trans ?_)
  rw [map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun i => onBundles_mulSingle c _ _)

/-- The strands before a bundle are those before a cable in its first slot. -/
theorem cableOffset_refl (c : Fin n → ℕ) (i : Fin n) :
    cableOffset c (.refl _) i = ∑ k ∈ Iio i, c k := by
  refine sum_nbij (fun k : Fin i => (⟨k, k.2.trans i.2⟩ : Fin n)) (fun k _ => ?_)
    (fun k _ l _ h => ?_) (fun j hj => ?_) fun _ _ => rfl
  · exact mem_Iio.2 k.2
  · exact Fin.ext (Fin.mk.inj h)
  · exact ⟨⟨j, (by simpa using hj : j < i)⟩, mem_coe.2 (mem_univ _), rfl⟩

/-- **Braids pass through a cabled braid along their strands.** -/
theorem onBundles_mul_cableBraid (w : List (Fin (n - 1) × Bool)) (β : Fin n → BraidGroup m) :
    onBundles (fun _ => m) (β ∘ strandPerm w) * cableBraid (fun _ => m) rfl w (.refl _) =
      cableBraid (fun _ => m) rfl w (.refl _) * onBundles (fun _ => m) β := by
  set C := cableBraid (fun _ : Fin n => m) rfl w (.refl _)
  have hs : ∀ {o o' : ℕ} (_ : o = o') (h : o + m ≤ ∑ _ : Fin n, m) (h' : o' + m ≤ ∑ _ : Fin n, m)
      (x : BraidGroup m), BraidGroup.shiftHom o h x = BraidGroup.shiftHom o' h' x := by
    rintro o _ rfl h h' x
    rfl
  let r : (Fin n → BraidGroup m) →* Fin n → BraidGroup m :=
    MonoidHom.pi fun i => Pi.evalMonoidHom (fun _ => BraidGroup m) (strandPerm w i)
  have key : (onBundles fun _ => m).comp r =
      (MulAut.conj C).toMonoidHom.comp (onBundles fun _ => m) := by
    refine MonoidHom.pi_ext fun i x => ?_
    obtain ⟨i, rfl⟩ := (strandPerm w).surjective i
    have h1 : r (Pi.mulSingle (strandPerm w i) x) = Pi.mulSingle i x := by
      funext j
      change Pi.mulSingle (M := fun _ => BraidGroup m) (strandPerm w i) x (strandPerm w j) = _
      simp [Pi.mulSingle_apply]
    have h2 := QuantumInvariant.shiftHom_mul_cableBraid (fun _ : Fin n => m) rfl w (.refl _) i x
    rw [hs (QuantumInvariant.cableOffset_trans_strandPerm _ w (fun _ => rfl) i) _
      (cableOffset_add_le rfl _ _), hs (cableOffset_refl _ _) _ (sum_Iio_add_le_sum _ _),
      hs (cableOffset_refl _ _) _ (sum_Iio_add_le_sum _ _)] at h2
    rw [MonoidHom.comp_apply, h1, MonoidHom.comp_apply, onBundles_mulSingle, onBundles_mulSingle]
    exact (eq_mul_inv_iff_mul_eq.2 h2.eq.symm)
  exact eq_mul_inv_iff_mul_eq.1 (DFunLike.congr_fun key β)

/-- **A pattern may be inserted at the next place of its strand**, in front of the pattern there:
the braid of the satellite changes by a conjugation. -/
theorem isConj_satelliteWord_move (u : Fin n → List (Fin (m - 1) × Bool))
    (w : List (Fin (n - 1) × Bool)) (k : Fin n) (p : List (Fin (m - 1) × Bool)) :
    IsConj (BraidGroup.mk _ (FreeGroup.mk (satelliteWord (fun _ => m) (update u k (u k ++ p)) w)))
      (BraidGroup.mk _ (FreeGroup.mk (satelliteWord (fun _ => m)
        (update u (strandPerm w k) (p ++ u (strandPerm w k))) w))) := by
  let β : Fin n → BraidGroup m := fun i => BraidGroup.mk m (FreeGroup.mk (u i))
  let γ : BraidGroup m := BraidGroup.mk m (FreeGroup.mk p)
  have h1 : (fun i => BraidGroup.mk m (FreeGroup.mk (update u k (u k ++ p) i))) =
      β * Pi.mulSingle k γ := by
    funext i
    obtain rfl | hi := eq_or_ne i k
    · simp [β, γ, ← FreeGroup.mul_mk]
    · simp [β, hi]
  have h2 : (fun i => BraidGroup.mk m (FreeGroup.mk
      (update u (strandPerm w k) (p ++ u (strandPerm w k)) i))) =
        Pi.mulSingle (strandPerm w k) γ * β := by
    funext i
    obtain rfl | hi := eq_or_ne i (strandPerm w k)
    · simp [β, γ, ← FreeGroup.mul_mk]
    · simp [β, hi]
  have h3 : Pi.mulSingle k γ =
      (Pi.mulSingle (strandPerm w k) γ : Fin n → BraidGroup m) ∘ strandPerm w := by
    funext j
    simp [Pi.mulSingle_apply]
  rw [mk_satelliteWord, mk_satelliteWord, h1, h2, map_mul, map_mul, mul_assoc, h3,
    onBundles_mul_cableBraid, ← mul_assoc, mul_assoc]
  exact isConj_iff.2 ⟨onBundles _ (Pi.mulSingle (strandPerm w k) γ), by group⟩

/-- **Conjugate patterns give conjugate satellites.** -/
theorem isConj_satelliteWord {p p' : List (Fin (m - 1) × Bool)}
    (h : IsConj (BraidGroup.mk m (FreeGroup.mk p)) (BraidGroup.mk m (FreeGroup.mk p')))
    (k : Fin n) (w : List (Fin (n - 1) × Bool)) :
    IsConj
      (BraidGroup.mk _ (FreeGroup.mk (satelliteWord (fun _ => m) (update (fun _ => []) k p) w)))
      (BraidGroup.mk _ (FreeGroup.mk
        (satelliteWord (fun _ => m) (update (fun _ => []) k p') w))) := by
  have h1 : ∀ q : List (Fin (m - 1) × Bool),
      (fun i => BraidGroup.mk m (FreeGroup.mk (update (fun _ : Fin n => []) k q i))) =
        Pi.mulSingle k (BraidGroup.mk m (FreeGroup.mk q)) := fun q => by
    funext i
    obtain rfl | hi := eq_or_ne i k
    · simp
    · simp [hi, ← FreeGroup.one_eq_mk]
  obtain ⟨γ, hγ⟩ := isConj_iff.1 h
  have h2 : Commute (onBundles _ fun _ => γ) _ := onBundles_mul_cableBraid w fun _ => γ
  have h3 : (Pi.mulSingle k (BraidGroup.mk m (FreeGroup.mk p')) : Fin n → BraidGroup m) =
      (fun _ => γ) * Pi.mulSingle k (BraidGroup.mk m (FreeGroup.mk p)) * (fun _ => γ)⁻¹ := by
    funext i
    obtain rfl | hi := eq_or_ne i k
    · simp [hγ]
    · simp [hi]
  refine isConj_iff.2 ⟨onBundles _ fun _ => γ, ?_⟩
  rw [mk_satelliteWord, mk_satelliteWord, h1, h1, h3, map_mul, map_mul, map_inv]
  simp only [mul_assoc, h2.inv_left.eq]

end Published2.Braid
