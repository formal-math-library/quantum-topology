/-
The tower classes of the complexes `A⁺ₛ` of a knot complex and their two images.
-/
import Canon.Lemmas.KnotFloer.PlusCone.HighDegree
import Canon.Lemmas.KnotFloer.PlusCone.TowerHomology
import Canon.Lemmas.KnotFloer.SurgeryFormula.InfinityMap
import Mathlib.Data.Int.ConditionallyCompleteOrder

/-!
# The tower of `A⁺ₛ` and the numbers `Vₛ`

Over a column with the homology of the sphere each `A⁺ₛ` has a family of cycles `t k` of degree
`2 k`, carried one to the next by `U`, that `vₛ` sends to the classes `b k` of `B⁺`.  The map `hₛ`
then sends `t k` to the class of `b (k - s)`.  The least `k` with `t k` no boundary is `-Vₛ`, so
that on the towers `vₛ` is the multiplication by `U ^ Vₛ` and `hₛ` that by `U ^ (Vₛ + s)`.

## Main definitions

* `KnotFloer.PlusCone.aTower C s`: the tower on `A⁺ₛ`.
* `KnotFloer.PlusCone.vee C s`: the number `Vₛ`.

## Main results

* `KnotFloer.PlusCone.exists_towerLift`, `IsTowerLift.horizontal`: the family and its two images.
* `KnotFloer.PlusCone.vee_nonneg`, `vee_add_nonneg`, `vee_succ_le`, `le_vee_succ_add_one`:
  `Vₛ ≥ 0`, `Hₛ = Vₛ + s ≥ 0`, `Vₛ₊₁ ≤ Vₛ ≤ Vₛ₊₁ + 1`.
-/

noncomputable section

open Finsupp

namespace KnotFloer.PlusCone

open SurgeryFormula

variable {G : Type*}

/-- The tower on `A⁺ₛ`. -/
def aTower (C : KnotComplex G) (s : ℤ) : Tower (aComplex C s).basis :=
  regionTower C (isUpperSet_aRegion s) fun x => ⟨min (-1) (s - C.alexander x - 1), fun b hb h => by
    simp only [regionBasis, aRegion, Set.mem_ofPred_eq, le_max_iff] at h
    omega⟩

variable {C : KnotComplex G} {s : ℤ}

/-- The chain map `vₛ` is a map of towers. -/
theorem isChainMap_vertical : (aTower C s).IsChainMap (columnTower C) 0 (verticalMap C s).1 :=
  ⟨LinearMap.congr_fun (verticalMap C s).2.1, LinearMap.congr_fun (verticalMap C s).2.2.1,
    (verticalMap C s).2.2.2⟩

/-- The first step of `hₛ` is a map of towers. -/
theorem isChainMap_shift :
    (aTower C s).IsChainMap (rowTower C) (-(2 * s)) (projection (infinityShift G s) _ _) :=
  ⟨LinearMap.congr_fun (isGradedChainMap_projection_shift C s).1,
    LinearMap.congr_fun (isGradedChainMap_projection_shift C s).2.1,
    (isGradedChainMap_projection_shift C s).2.2⟩

/-- The chain map `hₛ` is a map of towers. -/
theorem isChainMap_horizontal (hC : HasFlipEquivalence C) :
    (aTower C s).IsChainMap (columnTower C) (-(2 * s)) (horizontalMap C s hC).1 :=
  ⟨LinearMap.congr_fun (horizontalMap C s hC).2.1, LinearMap.congr_fun (horizontalMap C s hC).2.2.1,
    (horizontalMap C s hC).2.2.2⟩

/-- The map `vₛ` as a translation by no step. -/
theorem verticalMap_eq_shift :
    (verticalMap C s).1 = projection (infinityShift G 0) _ _ := by
  rw [infinityShift_zero]
  rfl

/-- Every chain of `B⁺` is the image by `vₛ` of one of its degree. -/
theorem exists_vertical_preimage {e : ℤ} {w : (bComplex C).Chain}
    (hw : w ∈ (columnTower C).deg e) :
    ∃ v ∈ (aTower C s).deg e, (verticalMap C s).1 v = w := by
  rw [verticalMap_eq_shift]
  refine exists_preimage_shift C.maslov (k := 0) (e := e) (fun q hq _ => ?_) ?_
  · rw [add_zero]
    exact le_max_of_le_left (show (0 : ℤ) ≤ q.2 from hq)
  · rw [mul_zero, sub_zero]
    exact hw

/-- In high degrees `vₛ` is injective on chains. -/
theorem eq_zero_of_vertical {K e : ℤ} (hK : IsDegreeBound C K) (he : K + 2 * max 0 s ≤ e)
    {v : (aComplex C s).Chain} (hv : v ∈ (aTower C s).deg e)
    (h : (verticalMap C s).1 v = 0) : v = 0 := by
  rw [verticalMap_eq_shift] at h
  refine eq_zero_of_shift C.maslov (k := 0) (fun p _ hp => ?_) hv h
  rw [sub_zero]
  exact (hK.2 p s (hp ▸ he)).1

/-- The cycles `t k` of `A⁺ₛ` of degree `2 k` are carried one to the next by `U` and `vₛ` sends
them to the family `b` of `B⁺`. -/
structure IsTowerLift (C : KnotComplex G) (s : ℤ) (b : ℤ → (bComplex C).Chain)
    (t : ℤ → (aComplex C s).Chain) : Prop where
  /-- The cycle `t k` has degree `2 k`. -/
  mem_deg : ∀ k, t k ∈ (aTower C s).deg (2 * k)
  /-- They are cycles. -/
  d_eq : ∀ k, (aTower C s).d (t k) = 0
  /-- They are carried one to the next by `U`. -/
  U_eq : ∀ k, (aTower C s).U (t (k + 1)) = t k
  /-- The map `vₛ` sends them to the family `b`. -/
  map_v : ∀ k, (verticalMap C s).1 (t k) = b k

variable {b : ℤ → (bComplex C).Chain} {t : ℤ → (aComplex C s).Chain}

/-- A family of tower classes exists. -/
theorem exists_towerLift (hb : (columnTower C).IsSphereSeq b) (s : ℤ) :
    ∃ t, IsTowerLift C s b t := by
  obtain ⟨K, hK⟩ := exists_degreeBound C
  choose pre hpre hpv using fun k => exists_vertical_preimage (s := s) (hb.mem_deg k)
  set N := K + max 0 s + 1 with hN
  have h0 := hK.1
  have hd : ∀ k, N ≤ k → (aTower C s).d (pre k) = 0 := fun k hk =>
    eq_zero_of_vertical hK (by omega)
      (apply_mem_supported (aTower C s).d_hom (hpre k))
      (by rw [isChainMap_vertical.map_d, hpv, hb.d_eq])
  have hU : ∀ k, N ≤ k → (aTower C s).U (pre (k + 1)) = pre k := fun k hk => by
    refine sub_eq_zero.1 (eq_zero_of_vertical hK (e := 2 * k) (by omega) (sub_mem ?_ (hpre k)) ?_)
    · convert apply_mem_supported (aTower C s).U_hom (hpre (k + 1)) using 4
      ring
    · rw [map_sub, isChainMap_vertical.map_U, hpv, hpv, hb.U_eq, sub_self]
  refine ⟨fun k => ((aTower C s).U ^ (N - k).toNat) (pre (k + (N - k).toNat)),
    ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩⟩
  · convert apply_mem_supported ((aTower C s).pow_U_hom (N - k).toNat) (hpre _) using 4
    ring
  · rw [← Tower.pow_U_d, hd _ (by omega), map_zero]
  · rcases lt_or_ge k N with h | h
    · rw [← Module.End.mul_apply, ← pow_succ',
        show (N - (k + 1)).toNat + 1 = (N - k).toNat by omega,
        show k + 1 + ((N - (k + 1)).toNat : ℤ) = k + ((N - k).toNat : ℤ) by omega]
    · rw [show (N - (k + 1)).toNat = 0 by omega, show (N - k).toNat = 0 by omega]
      simpa using hU k h
  · have h : ∀ (n : ℕ) v, (verticalMap C s).1 (((aTower C s).U ^ n) v) =
        ((columnTower C).U ^ n) ((verticalMap C s).1 v) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        intro v
        rw [pow_succ, Module.End.mul_apply, ih, isChainMap_vertical.map_U, ← Module.End.mul_apply,
          ← pow_succ]
    rw [h, hpv, Tower.pow_U_seq hb.U_eq]

variable (ht : IsTowerLift C s b t)
include ht

/-- The tower classes with non-negative label are no boundaries. -/
theorem IsTowerLift.notMem_range_of_nonneg (hb : (columnTower C).IsSphereSeq b) {k : ℤ}
    (hk : 0 ≤ k) : t k ∉ LinearMap.range (aTower C s).d := by
  rintro ⟨w, hw⟩
  exact hb.notMem_range k hk ⟨(verticalMap C s).1 w, by
    rw [← isChainMap_vertical.map_d, hw, ht.map_v]⟩

/-- Being a boundary passes down the family. -/
theorem IsTowerLift.mem_range_of_le {j k : ℤ} (hjk : j ≤ k)
    (h : t k ∈ LinearMap.range (aTower C s).d) : t j ∈ LinearMap.range (aTower C s).d := by
  rw [← Tower.pow_U_seq ht.U_eq (k - j).toNat j, show j + ((k - j).toNat : ℤ) = k by omega]
  exact (aTower C s).pow_U_mem_range _ h

/-- In high degrees every homogeneous cycle of `A⁺ₛ` is a boundary or homologous to a class of
the family. -/
theorem IsTowerLift.span_high (hb : (columnTower C).IsSphereSeq b) {K e : ℤ}
    (hK : IsDegreeBound C K) (he : K + 2 * max 0 s ≤ e) {z : (aComplex C s).Chain}
    (hz : z ∈ (aTower C s).deg e) (hd : (aTower C s).d z = 0) :
    z ∈ LinearMap.range (aTower C s).d ∨
      ∃ k, e = 2 * k ∧ z - t k ∈ LinearMap.range (aTower C s).d := by
  have key : ∀ y : (aComplex C s).Chain, y ∈ (aTower C s).deg e →
      (verticalMap C s).1 y ∈ LinearMap.range (columnTower C).d →
      y ∈ LinearMap.range (aTower C s).d := by
    intro y hy h
    obtain ⟨w, hw, hwy⟩ := (columnTower C).exists_preimage_deg
      (by simpa using apply_mem_supported isChainMap_vertical.hom hy) h
    obtain ⟨w', hw', rfl⟩ := exists_vertical_preimage (s := s) hw
    refine ⟨w', sub_eq_zero.1 (eq_zero_of_vertical hK he (sub_mem ?_ hy) ?_)⟩
    · simpa using apply_mem_supported (aTower C s).d_hom hw'
    · rw [map_sub, isChainMap_vertical.map_d, hwy, sub_self]
  rcases hb.span e _ (by simpa using apply_mem_supported isChainMap_vertical.hom hz)
    (by rw [← isChainMap_vertical.map_d, hd, map_zero]) with h | ⟨k, rfl, h⟩
  · exact Or.inl (key z hz h)
  · exact Or.inr ⟨k, rfl, key _ (sub_mem hz (ht.mem_deg k)) (by rwa [map_sub, ht.map_v])⟩

/-- The map `hₛ` sends `t k` to the class of `b (k - s)`. -/
theorem IsTowerLift.horizontal (hb : (columnTower C).IsSphereSeq b) (hC : HasFlipEquivalence C)
    (k : ℤ) :
    (horizontalMap C s hC).1 (t k) - b (k - s) ∈ LinearMap.range (columnTower C).d := by
  obtain ⟨K, hK⟩ := exists_degreeBound C
  set n := (K + max 0 s + 1 - k).toNat with hn
  have hpow : ∀ v, (horizontalMap C s hC).1 (((aTower C s).U ^ n) v) =
      ((columnTower C).U ^ n) ((horizontalMap C s hC).1 v) := by
    clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      intro v
      rw [pow_succ, Module.End.mul_apply, ih, (isChainMap_horizontal hC).map_U,
        ← Module.End.mul_apply, ← pow_succ]
  rw [← Tower.pow_U_seq ht.U_eq n k, hpow, ← Tower.pow_U_seq hb.U_eq n (k - s), ← map_sub]
  refine (columnTower C).pow_U_mem_range n ?_
  rw [show k - s + (n : ℤ) = k + n - s by ring]
  have hkn : K + max 0 s + 1 ≤ k + n := by omega
  generalize k + (n : ℤ) = m at hkn ⊢
  have h0 := hK.1
  set x : (bComplex' C).Chain := projection (infinityShift G s) _ _ (t m) with hx
  have hxd : x ∈ (rowTower C).deg (2 * m - 2 * s) := by
    convert apply_mem_supported isChainMap_shift.hom (ht.mem_deg m) using 4
    ring
  have hxc : (rowTower C).d x = 0 := by
    rw [hx, ← isChainMap_shift.map_d, ht.d_eq, map_zero]
  have hxn : x ∉ LinearMap.range (rowTower C).d := fun h => by
    obtain ⟨y, hy, hyx⟩ := (rowTower C).exists_preimage_deg hxd h
    have hy2 : y ∈ supported (ZMod 2) (ZMod 2)
        {q : (bComplex' C).basis | infinityGrading C.maslov q.1 = 2 * m + 1 - 2 * s} := by
      rw [show (2 * m + 1 - 2 * s : ℤ) = 2 * m - 2 * s + 1 by ring]
      exact hy
    obtain ⟨y', hy', hy'y⟩ := exists_preimage_shift C.maslov
      (P := (aComplex C s).basis) (k := s) (fun q hq _ => by
        have : (0 : ℤ) ≤ q.2 + C.alexander q.1 := hq
        show (q.1, q.2 + s) ∈ regionBasis C.alexander (aRegion s)
        simp only [regionBasis, aRegion, Set.mem_ofPred_eq, le_max_iff]
        omega) hy2
    refine ht.notMem_range_of_nonneg hb (show 0 ≤ m by omega)
      ⟨y', sub_eq_zero.1 (eq_zero_of_shift C.maslov (k := s) (e := 2 * m) (Q := (bComplex' C).basis)
        (fun p _ hp => ?_) (sub_mem ?_ (ht.mem_deg m)) ?_)⟩
    · have := (hK.2 p s (by omega)).2
      show (0 : ℤ) ≤ p.2 - s + C.alexander p.1
      omega
    · have h := apply_mem_supported (aTower C s).d_hom hy'
      rwa [add_neg_cancel_right] at h
    · exact (map_sub (projection (infinityShift G s) (aComplex C s).basis (bComplex' C).basis)
        _ _).trans (sub_eq_zero.2 ((isChainMap_shift.map_d y').trans
          ((congrArg _ hy'y).trans hyx)))
  obtain ⟨he, e', he', -, hH⟩ := (flipEquivalence C hC).2.1
  obtain ⟨H, -, -, hH⟩ := hH
  have hne : (flipEquivalence C hC).1 x ∉ LinearMap.range (columnTower C).d := fun ⟨w, hw⟩ =>
      hxn ⟨e' w + H x, by
    have h1 := LinearMap.congr_fun hH x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1
    have h2 : (rowTower C).d (e' w) = e' ((flipEquivalence C hC).1 x) :=
      (LinearMap.congr_fun he'.1 w).symm.trans (congrArg e' hw)
    have h3 : H ((bComplex' C).differential x) = 0 := by
      rw [show (bComplex' C).differential x = 0 from hxc, map_zero]
    rw [h3, zero_add] at h1
    rw [map_add, h2,
      show (rowTower C).d (H x) = e' ((flipEquivalence C hC).1 x) + x from h1.symm, ← add_assoc,
      ZModModule.add_self, zero_add]⟩
  rcases hb.span (2 * m - 2 * s) ((horizontalMap C s hC).1 (t m))
      (by
        convert apply_mem_supported (isChainMap_horizontal hC).hom (ht.mem_deg m) using 4
        ring)
      (by rw [← (isChainMap_horizontal hC).map_d, ht.d_eq, map_zero]) with h | ⟨j, hj, h⟩
  · exact absurd h hne
  · rwa [show m - s = j by omega]

omit ht

/-- The labels of the tower of `A⁺ₛ`: the `k` such that for every `N` a class of degree
`2 (k + N)` stays non-zero under `U ^ N`. -/
def towerLevels (C : KnotComplex G) (s : ℤ) : Set ℤ :=
  {k | ∀ N : ℕ, ∃ z ∈ (aTower C s).deg (2 * (k + N)), (aTower C s).d z = 0 ∧
    ((aTower C s).U ^ N) z ∉ LinearMap.range (aTower C s).d}

/-- The number `Vₛ` of a knot complex: minus the least label of the tower of `A⁺ₛ`, so that
`vₛ` is the multiplication by `U ^ Vₛ` on the towers. -/
def vee (C : KnotComplex G) (s : ℤ) : ℤ :=
  -sInf (towerLevels C s)

include ht

/-- The labels of the tower are those of the classes of the family that are no boundaries. -/
theorem IsTowerLift.towerLevels_eq (hb : (columnTower C).IsSphereSeq b) :
    towerLevels C s = {k | t k ∉ LinearMap.range (aTower C s).d} := by
  ext k
  refine ⟨fun hk hmem => ?_, fun hk N => ⟨t (k + N), ?_, ht.d_eq _, ?_⟩⟩
  · obtain ⟨K, hK⟩ := exists_degreeBound C
    obtain ⟨z, hz, hd, hne⟩ := hk (K + max 0 s - k).toNat
    have h0 := hK.1
    rcases ht.span_high hb hK (by omega) hz hd with h | ⟨j, hj, h⟩
    · exact hne ((aTower C s).pow_U_mem_range _ h)
    · rw [show j = k + ((K + max 0 s - k).toNat : ℤ) by omega] at h
      have h' := (aTower C s).pow_U_mem_range (K + max 0 s - k).toNat h
      rw [map_sub, Tower.pow_U_seq ht.U_eq] at h'
      exact hne (by simpa using add_mem h' hmem)
  · exact ht.mem_deg _
  · rw [Tower.pow_U_seq ht.U_eq]
    exact hk

/-- `-Vₛ` is the least label with no boundary in the family. -/
theorem IsTowerLift.isLeast_vee (hb : (columnTower C).IsSphereSeq b) :
    IsLeast {k | t k ∉ LinearMap.range (aTower C s).d} (-vee C s) := by
  obtain ⟨L, hL⟩ := exists_degreeLowerBound C s
  have hbdd : BddBelow {k | t k ∉ LinearMap.range (aTower C s).d} := ⟨L / 2, fun k hk => by
    by_contra hlt
    refine hk ?_
    rw [(aTower C s).eq_zero_of_deg_lt (L := L) (fun p => hL p.1 p.2) (by omega) (ht.mem_deg k)]
    exact zero_mem _⟩
  have hne : {k | t k ∉ LinearMap.range (aTower C s).d}.Nonempty :=
    ⟨0, ht.notMem_range_of_nonneg hb le_rfl⟩
  rw [vee, neg_neg, ht.towerLevels_eq hb]
  exact ⟨Int.csInf_mem hne hbdd, fun k hk => csInf_le hbdd hk⟩

omit ht

/-- `Vₛ ≥ 0`. -/
theorem vee_nonneg (hcol : HasSphereColumn C) (s : ℤ) : 0 ≤ vee C s := by
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨b, hb, -⟩ := hc.exists_sphereSeq
  obtain ⟨t, ht⟩ := exists_towerLift hb s
  have := (ht.isLeast_vee hb).2 (ht.notMem_range_of_nonneg hb le_rfl)
  omega

/-- `Hₛ = Vₛ + s ≥ 0`. -/
theorem vee_add_nonneg (hcol : HasSphereColumn C) (hC : HasFlipEquivalence C) (s : ℤ) :
    0 ≤ vee C s + s := by
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨b, hb, -⟩ := hc.exists_sphereSeq
  obtain ⟨t, ht⟩ := exists_towerLift hb s
  have hs : t s ∉ LinearMap.range (aTower C s).d := fun ⟨w, hw⟩ => hb.notMem_range 0 le_rfl <| by
    have h := ht.horizontal hb hC s
    rw [← hw, (isChainMap_horizontal hC).map_d, sub_self] at h
    simpa using sub_mem (LinearMap.mem_range_self (columnTower C).d
      ((horizontalMap C s hC).1 w)) h
  have := (ht.isLeast_vee hb).2 hs
  omega

/-- A translation between two complexes `A⁺` lets nothing from outside the first into the
second, when it raises the labels by no more than its step. -/
theorem infinityShift_aRegion_closed {k s' : ℤ} (hk : 0 ≤ k) (hs : s' ≤ s + k) :
    ∀ q ∉ regionBasis C.alexander (aRegion s'), ∀ r ∈ regionBasis C.alexander (aRegion s),
      infinityShift G k (single q 1) r = 0 := fun q hq r hr => by
  simp only [infinityShift, lmapDomain_apply, mapDomain_single]
  refine single_eq_of_ne fun e => hq ?_
  subst e
  simp only [regionBasis, aRegion, Set.mem_ofPred_eq, le_max_iff] at hr ⊢
  omega

/-- A translation between two complexes `A⁺` is a map of towers. -/
theorem isChainMap_translate {k s' : ℤ} (hk : 0 ≤ k) (hs : s' ≤ s + k) :
    (aTower C s').IsChainMap (aTower C s) (-(2 * k)) (projection (infinityShift G k) _ _) := by
  have h : IsGradedChainMap (aComplex C s') (aComplex C s) (-(2 * k))
      (projection (infinityShift G k) _ _) := by
    refine C.isGradedChainMap_projection (isUpperSet_aRegion s') (isUpperSet_aRegion s)
      (infinityShift_aRegion_closed hk hs)
      (LinearMap.congr_fun (C.infinityShift_comp_infinityDifferential k)) ?_ fun p q hq => ?_
    · refine LinearMap.congr_fun (f := infinityShift G k ∘ₗ infinityShift G 1)
        (g := infinityShift G 1 ∘ₗ infinityShift G k) (Finsupp.lhom_ext fun p a => ?_)
      simp [infinityShift, sub_right_comm]
    · simp only [infinityShift, lmapDomain_apply, mapDomain_single] at hq
      rw [Finset.mem_singleton.1 (support_single_subset hq)]
      simp only [infinityGrading]
      ring
  exact ⟨LinearMap.congr_fun h.1, LinearMap.congr_fun h.2.1, h.2.2⟩

/-- After a translation `vₛ` is the translation to `B⁺`. -/
theorem vertical_translate {k s' : ℤ} (v : (aComplex C s').Chain) :
    (verticalMap C s).1 (projection (infinityShift G k) _ (aComplex C s).basis v) =
      projection (infinityShift G k) _ (bComplex C).basis v := by
  have h := LinearMap.congr_fun (projection_comp_of_closed (u := infinityShift G k)
    (w := LinearMap.id) (P := (aComplex C s').basis) (Q := (aComplex C s).basis)
    (R := (bComplex C).basis) fun q hq r hr =>
      single_eq_of_ne fun e => hq (by
        subst e
        exact le_max_of_le_left (show (0 : ℤ) ≤ _ from hr))) v
  rw [LinearMap.id_comp] at h
  exact h

/-- The variable after `vₛ` is the translation by one step to `B⁺`. -/
theorem U_vertical (v : (aComplex C s).Chain) :
    (columnTower C).U ((verticalMap C s).1 v) =
      projection (infinityShift G 1) _ (bComplex C).basis v := by
  have h := LinearMap.congr_fun (projection_comp_of_closed (u := LinearMap.id)
    (w := infinityShift G 1) (P := (aComplex C s).basis) (Q := (bComplex C).basis)
    (R := (bComplex C).basis) (infinityShift_closed isUpperSet_bRegion _)) v
  rw [LinearMap.comp_id] at h
  exact h

/-- `Vₛ₊₁ ≤ Vₛ`. -/
theorem vee_succ_le (hcol : HasSphereColumn C) (s : ℤ) : vee C (s + 1) ≤ vee C s := by
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨b, hb, -⟩ := hc.exists_sphereSeq
  obtain ⟨t, ht⟩ := exists_towerLift hb s
  have hπ := isChainMap_translate (C := C) (s := s + 1) (s' := s) (k := 0) le_rfl (by omega)
  have ht' : IsTowerLift C (s + 1) b fun k =>
      projection (infinityShift G 0) _ (aComplex C (s + 1)).basis (t k) :=
    ⟨fun k => by simpa using apply_mem_supported hπ.hom (ht.mem_deg k),
      fun k => by rw [← hπ.map_d, ht.d_eq, map_zero], fun k => by rw [← hπ.map_U, ht.U_eq],
      fun k => by rw [vertical_translate, ← ht.map_v k, verticalMap_eq_shift]⟩
  have := (ht.isLeast_vee hb).2 (show -vee C (s + 1) ∈ _ from fun ⟨w, hw⟩ =>
    (ht'.isLeast_vee hb).1 ⟨_, by rw [← hπ.map_d, hw]⟩)
  omega

/-- `Vₛ ≤ Vₛ₊₁ + 1`. -/
theorem le_vee_succ_add_one (hcol : HasSphereColumn C) (s : ℤ) :
    vee C s ≤ vee C (s + 1) + 1 := by
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨b, hb, -⟩ := hc.exists_sphereSeq
  obtain ⟨t, ht⟩ := exists_towerLift hb (s + 1)
  have hπ := isChainMap_translate (C := C) (s := s) (s' := s + 1) (k := 1) zero_le_one le_rfl
  have ht' : IsTowerLift C s b fun k =>
      projection (infinityShift G 1) _ (aComplex C s).basis (t (k + 1)) :=
    ⟨fun k => by
        convert apply_mem_supported hπ.hom (ht.mem_deg (k + 1)) using 4
        ring,
      fun k => by rw [← hπ.map_d, ht.d_eq, map_zero], fun k => by rw [← hπ.map_U, ht.U_eq],
      fun k => by rw [vertical_translate, ← U_vertical, ht.map_v, hb.U_eq]⟩
  have := (ht.isLeast_vee hb).2 (show -vee C s + 1 ∈ _ from fun ⟨w, hw⟩ =>
    (ht'.isLeast_vee hb).1 ⟨_, by rw [← hπ.map_d, hw]⟩)
  omega

end KnotFloer.PlusCone
