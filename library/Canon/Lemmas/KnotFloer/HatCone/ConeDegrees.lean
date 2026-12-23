/-
The killed degrees of the cones in which only `A₀` differs from a tower.
-/
import Canon.Lemmas.KnotFloer.HatCone.ConeKilled
import Canon.Lemmas.KnotFloer.HatCone.KilledDegrees
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConePlus

/-!
# The killed degrees of a cone with one exceptional hook

Suppose that `v̂ₜ` vanishes exactly for `t < 0`, `ĥₜ` exactly for `0 < t`, `v̂₀ = ĥ₀`, and that
the hook of every `t ≠ 0` has the homology of a point.  Then a cycle of a cone killed by `U` is,
away from one degree, carried by the labels zero, on which the shift is zero: when the labels grow
that degree is `0`, when they decrease it is one less than the shift of the label one.  In both
cases the other degrees are those of the kernel of `v̂₀`, and they all occur when zero is a label.

## Main definitions

* `KnotFloer.HatCone.zeroDegrees`: the degrees of the classes in the kernel of `v̂₀`.

## Main results

* `KnotFloer.HatCone.killedDegrees_increasing`, `killedDegrees_decreasing`: the upper bounds.
* `KnotFloer.HatCone.mem_killedDegrees_of_zeroDegrees`: the lower bound.
* `KnotFloer.HatCone.finite_zeroDegrees`, `nonempty_zeroDegrees`.
-/

noncomputable section

open Finsupp HeegaardFloer Module

namespace KnotFloer.HatCone

open SurgeryFormula PlusCone

variable {G : Type*} {C : KnotComplex G} (hcol : HasSphereColumn C) {hC : HasFlipEquivalence C}
  {s : ℤ → ℤ}

variable (hC s) in
/-- The chains of the cone that bound a chain killed by `U`. -/
abbrev killedBoundaries : Submodule (ZMod 2) (ConeBasis C s →₀ ZMod 2) :=
  (LinearMap.ker (coneU C s)).map (coneDifferential C hC s 1)

/-- **The killed degrees of a cone.** -/
theorem mem_killedDegrees_cone {x : ℤ} :
    x ∈ killedDegrees (coneHomologyDegree C hC s 1) ↔ ∃ z ∈ coneDeg C s x,
      coneU C s z = 0 ∧ coneDifferential C hC s 1 z = 0 ∧ z ∉ killedBoundaries hC s := by
  have hP : IsPlusComplex (coneU C s) (coneDifferential C hC s 1) (coneGrading C s 1) := by
    rw [← shiftGrading_coneShift C s 1 zero_le_one]
    exact isPlusComplex_cone hC fun n => coneShift_succ (s := s) (n := n)
  refine (mem_killedDegrees_iff hP).trans (exists_congr fun z => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_)
  simp [Submodule.mem_map]

/-- A killed cycle of `B⁺` of non-zero degree has value zero. -/
theorem columnValue_eq_zero_of_deg {w : (bComplex C).Chain} {e : ℤ}
    (hw : w ∈ (columnTower C).deg e) (hU : (columnTower C).U w = 0)
    (hd : (columnTower C).d w = 0) (he : e ≠ 0) : columnValue hcol w = 0 := by
  obtain ⟨u, -, -, hu⟩ := Tower.exists_boundary_of_ne_zero hcol.choose_spec he hw hU hd
  rw [← hu, columnValue_d]

/-- A killed cycle of `B⁺` in a copy is its value times the class, up to the boundary of a chain
killed by `U`. -/
theorem inclB_sub_mem {w : (bComplex C).Chain} (n : ℤ) (hU : (columnTower C).U w = 0)
    (hd : (columnTower C).d w = 0) :
    coneInclB C s n w - columnValue hcol w • coneInclB C s n hcol.choose ∈
      killedBoundaries hC s := by
  obtain ⟨u, hu, hw⟩ := exists_killed_eq hcol hU hd
  refine ⟨coneInclB C s n u, ?_, ?_⟩
  · show coneU C s _ = 0
    rw [coneU_inclB, show (bComplex C).U u = 0 from hu, map_zero]
  · rw [coneDifferential_inclB, ← map_smul, ← map_sub]
    congr 1
    show (columnTower C).d u = w - columnValue hcol w • hcol.choose
    exact eq_sub_of_add_eq' hw.symm

/-- The values of the two functionals on a class give a relation between the copies of the class
of the three-sphere. -/
theorem value_mem (n : ℤ) (a : hatSpace C (s n)) :
    vHat hcol (s n) a • coneInclB C s n hcol.choose +
        hHat hcol hC (s n) a • coneInclB C s (n + 1) hcol.choose ∈ killedBoundaries hC s := by
  obtain ⟨y, hU, hd, rfl⟩ := exists_hatClass_eq a
  have hd' : (aComplex C (s n)).differential y = 0 := hd
  have hmem : coneDifferential C hC s 1 (coneInclA C s n y) ∈ killedBoundaries hC s :=
    ⟨_, show coneU C s (coneInclA C s n y) = 0 by
      rw [coneU_inclA, show (aComplex C (s n)).U y = 0 from hU, map_zero], rfl⟩
  rw [coneDifferential_inclA, hd', map_zero, zero_add] at hmem
  have h1 := inclB_sub_mem hcol (hC := hC) (s := s) n (w := (verticalMap C (s n)).1 y)
    (by rw [← isChainMap_vertical.map_U, hU, map_zero])
    (by rw [← isChainMap_vertical.map_d, hd, map_zero])
  have h2 := inclB_sub_mem hcol (hC := hC) (s := s) (n + 1) (w := (horizontalMap C (s n) hC).1 y)
    (by rw [← (isChainMap_horizontal hC).map_U, hU, map_zero])
    (by rw [← (isChainMap_horizontal hC).map_d, hd, map_zero])
  convert sub_mem hmem (add_mem h1 h2) using 1
  rw [vHat_hatClass, hHat_hatClass]
  abel

/-- Where only `v̂` is non-zero the copy of the class at the label itself bounds. -/
theorem bottom_mem_of_hHat_eq_zero {n : ℤ} (hv : vHat hcol (s n) ≠ 0)
    (hh : hHat hcol hC (s n) = 0) : coneInclB C s n hcol.choose ∈ killedBoundaries hC s := by
  obtain ⟨x, hU, hd, hx⟩ := exists_hatClass_eq_one hv
  have h := value_mem hcol (hC := hC) n (hatClass x hU hd)
  rwa [hx, hh, LinearMap.zero_apply, one_smul, zero_smul, add_zero] at h

/-- Where only `ĥ` is non-zero the copy of the class at the next label bounds. -/
theorem bottom_mem_of_vHat_eq_zero {n : ℤ} (hh : hHat hcol hC (s n) ≠ 0)
    (hv : vHat hcol (s n) = 0) : coneInclB C s (n + 1) hcol.choose ∈ killedBoundaries hC s := by
  obtain ⟨x, hU, hd, hx⟩ := exists_hatClass_eq_one hh
  have h := value_mem hcol (hC := hC) n (hatClass x hU hd)
  rwa [hx, hv, LinearMap.zero_apply, one_smul, zero_smul, zero_add] at h

/-- Where the two agree the copies at the label and at the next bound together. -/
theorem bottom_succ_mem_of_eq {n : ℤ} (hv : vHat hcol (s n) ≠ 0)
    (h : vHat hcol (s n) = hHat hcol hC (s n))
    (hn : coneInclB C s n hcol.choose ∈ killedBoundaries hC s) :
    coneInclB C s (n + 1) hcol.choose ∈ killedBoundaries hC s := by
  obtain ⟨x, hU, hd, hx⟩ := exists_hatClass_eq_one hv
  have h' := value_mem hcol (hC := hC) n (hatClass x hU hd)
  rw [← h, hx, one_smul, one_smul] at h'
  simpa using sub_mem h' hn

section Cycle

variable {x : ℤ} {z : ConeBasis C s →₀ ZMod 2}

/-- The components of a killed cycle in the copies of `A⁺` are killed cycles. -/
theorem killed_readA (hU : coneU C s z = 0) (hd : coneDifferential C hC s 1 z = 0) (n : ℤ) :
    (aTower C (s n)).U (readA C s n z) = 0 ∧ (aTower C (s n)).d (readA C s n z) = 0 :=
  ⟨by rw [← readA_U, hU, map_zero], by rw [← readA_differential (hC := hC), hd, map_zero]⟩

/-- The two values on the components next to a copy of `B⁺` cancel. -/
theorem value_add_value (hd : coneDifferential C hC s 1 z = 0) (m : ℤ) :
    columnValue hcol ((verticalMap C (s (m + 1))).1 (readA C s (m + 1) z)) +
      columnValue hcol ((horizontalMap C (s m) hC).1 (readA C s m z)) = 0 := by
  have h := congrArg (columnValue hcol) (readB_differential hC m z)
  rw [hd, map_zero, map_zero, map_add (columnValue hcol), map_add (columnValue hcol),
    columnValue_d, zero_add] at h
  exact h.symm

/-- The value of `v̂` on a component is zero away from the shift of its label. -/
theorem vHat_value_eq_zero (hz : z ∈ coneDeg C s x) (hU : coneU C s z = 0)
    (hd : coneDifferential C hC s 1 z = 0) {n : ℤ} (hx : x ≠ coneShift s 1 n) :
    columnValue hcol ((verticalMap C (s n)).1 (readA C s n z)) = 0 := by
  obtain ⟨hUn, hdn⟩ := killed_readA hU hd n
  refine columnValue_eq_zero_of_deg hcol
    (by simpa using apply_mem_supported isChainMap_vertical.hom (readA_mem_deg n hz)) ?_ ?_
    (sub_ne_zero.2 hx)
  · rw [← isChainMap_vertical.map_U, hUn, map_zero]
  · rw [← isChainMap_vertical.map_d, hdn, map_zero]

/-- A killed cycle whose components in the copies of `A⁺` bound killed elements bounds one too,
when the copies of the class in its degree do. -/
theorem mem_killedBoundaries_of_readA (hz : z ∈ coneDeg C s x) (hU : coneU C s z = 0)
    (hd : coneDifferential C hC s 1 z = 0)
    (hA : ∀ n, ∃ y, (aTower C (s n)).U y = 0 ∧ (aTower C (s n)).d y = readA C s n z)
    (he : ∀ m, coneShift s 1 m = x + 1 → coneInclB C s m hcol.choose ∈ killedBoundaries hC s) :
    z ∈ killedBoundaries hC s := by
  classical
  choose y hyU hy using hA
  obtain ⟨S, hS, -⟩ := exists_labels z
  set y' := fun n => (y n).filter ((aTower C (s n)).gr · = x - coneShift s 1 n + 1) with hy'
  have hy'U : ∀ n, (aTower C (s n)).U (y' n) = 0 := fun n => by
    rw [hy', ← filter_apply (aTower C (s n)).U_hom, hyU, Finsupp.filter_zero]
  have hy'd : ∀ n, (aTower C (s n)).d (y' n) = readA C s n z := fun n => by
    rw [hy', ← filter_apply (aTower C (s n)).d_hom, hy, add_neg_cancel_right]
    exact filter_eq_of_mem_supported (readA_mem_deg n hz)
  set u := ∑ n ∈ S, coneInclA C s n (y' n)
  have huU : coneU C s u = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [coneU_inclA, show (aComplex C (s n)).U (y' n) = 0 from hy'U n, map_zero]
  have huz : u ∈ coneDeg C s (x + 1) := sum_mem fun n _ =>
    inclA_mem_deg n (filter_mem_degree (gr := (aTower C (s n)).gr) (y n) _) (by ring)
  set z' := z - coneDifferential C hC s 1 u with hz'
  have hz'deg : z' ∈ coneDeg C s x := by
    have h := apply_mem_supported (isHomogeneous_coneDifferential hC s) huz
    rw [add_neg_cancel_right] at h
    exact sub_mem hz h
  have hz'U : coneU C s z' = 0 := by
    rw [hz', map_sub, hU, ← Module.End.mul_apply, (commute_coneU_coneDifferential C hC s 1).eq,
      Module.End.mul_apply, huU, map_zero, sub_zero]
  have hz'd : coneDifferential C hC s 1 z' = 0 := by
    rw [hz', map_sub, hd, coneDifferential_coneDifferential, sub_zero]
  have hz'A : ∀ n, readA C s n z' = 0 := fun n => by
    have hr : readA C s n u = if n ∈ S then y' n else 0 := by
      simp only [u, map_sum]
      split_ifs with h
      · rw [Finset.sum_eq_single_of_mem n h fun m _ hm => readA_inclA_ne hm _, readA_inclA]
      · exact Finset.sum_eq_zero fun m hm => readA_inclA_ne (ne_of_mem_of_not_mem hm h) _
    rw [hz', map_sub, readA_differential, hr]
    split_ifs with h
    · rw [hy'd, sub_self]
    · rw [(hS n h).1, map_zero, sub_zero]
  obtain ⟨T, -, hT⟩ := exists_labels z'
  have hmem : z' ∈ killedBoundaries hC s := by
    rw [hT]
    refine sum_mem fun n _ => ?_
    rw [hz'A, map_zero, zero_add]
    have hwU : (columnTower C).U (readB C s n z') = 0 := by rw [← readB_U, hz'U, map_zero]
    have hwd : (columnTower C).d (readB C s n z') = 0 := by
      have h := readB_differential hC (n - 1) z'
      rw [hz'd, map_zero, hz'A, hz'A, map_zero, map_zero, add_zero, add_zero, sub_add_cancel] at h
      exact h.symm
    have h := inclB_sub_mem hcol (hC := hC) (s := s) n hwU hwd
    by_cases hv : columnValue hcol (readB C s n z') = 0
    · rwa [hv, zero_smul, sub_zero] at h
    · have hdeg : x + 1 - coneShift s 1 n = 0 := by_contra fun hne =>
        hv (columnValue_eq_zero_of_deg hcol (readB_mem_deg n hz'deg) hwU hwd hne)
      have h' := add_mem h
        (Submodule.smul_mem _ (columnValue hcol (readB C s n z')) (he n (by omega)))
      rwa [sub_add_cancel] at h'
  have := add_mem hmem (⟨u, huU, rfl⟩ : coneDifferential C hC s 1 u ∈ killedBoundaries hC s)
  rwa [hz', sub_add_cancel] at this

end Cycle

/-- The degrees of the classes of the hook of zero in the kernel of `v̂₀`. -/
def zeroDegrees : Set ℤ :=
  {k | ∃ y ∈ (aTower C 0).deg k, ∃ hU hd, hatClass y hU hd ≠ 0 ∧
    vHat hcol 0 (hatClass y hU hd) = 0}

/-- A class of that kind at a label that is zero. -/
theorem mem_zeroDegrees {t k : ℤ} (ht : t = 0) {y : (aComplex C t).Chain}
    (hy : y ∈ (aTower C t).deg k) {hU hd} (hne : hatClass y hU hd ≠ 0)
    (hv : vHat hcol t (hatClass y hU hd) = 0) : k ∈ zeroDegrees hcol := by
  subst ht
  exact ⟨y, hy, hU, hd, hne, hv⟩

/-- A functional that is not zero on a line is one-to-one there. -/
theorem eq_zero_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (h : finrank (ZMod 2) V = 1) {φ : V →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) {a : V} (ha : φ a = 0) :
    a = 0 := by
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨c, rfl⟩ := hv a
  rw [map_smul, smul_eq_mul, mul_eq_zero] at ha
  refine smul_eq_zero.2 (ha.imp_right fun h0 => (hφ (LinearMap.ext fun w => ?_)).elim)
  obtain ⟨d, rfl⟩ := hv w
  rw [map_smul, h0, smul_zero, LinearMap.zero_apply]

section Bounds

variable (hv : ∀ t, vHat hcol t = 0 ↔ t < 0) (hh : ∀ t, hHat hcol hC t = 0 ↔ 0 < t)
  (h0 : vHat hcol 0 = hHat hcol hC 0)
  (h1 : ∀ t : ℤ, t ≠ 0 → finrank (ZMod 2) (hatSpace C t) = 1) {x : ℤ}
include hv hh h0 h1

/-- **Labels that grow.**  Away from the degree zero the killed degrees are those of the kernel of
`v̂₀`, and there are none unless zero is a label. -/
theorem killedDegrees_increasing (hs : ∀ n, s n < 0 ↔ n < 0) (hmono : Monotone s)
    (hx : x ∈ killedDegrees (coneHomologyDegree C hC s 1)) :
    x = 0 ∨ (x ∈ zeroDegrees hcol ∧ s 0 = 0) := by
  obtain ⟨z, hz, hU, hd, hne⟩ := (mem_killedDegrees_cone (hC := hC)).1 hx
  by_contra hcon
  push Not at hcon
  obtain ⟨hx0, hK⟩ := hcon
  have hsh0 : coneShift s 1 0 = 0 := by simp [coneShift]
  have hsh : ∀ n, 0 ≤ n → s n ≤ 0 → coneShift s 1 n = 0 := fun n hn => by
    induction n, hn using Int.leInduction with
    | base => exact fun _ => hsh0
    | succ k hk ih =>
      intro hk1
      have h2 : s k ≤ s (k + 1) := hmono (by omega)
      have h3 : ¬ s k < 0 := fun h => absurd ((hs k).1 h) (by omega)
      rw [coneShift_succ, ih (by omega)]
      omega
  have hbottom : ∀ m, coneInclB C s m hcol.choose ∈ killedBoundaries hC s := by
    intro m
    have hneg : ∀ n, n < 0 → coneInclB C s (n + 1) hcol.choose ∈ killedBoundaries hC s :=
      fun n hn => bottom_mem_of_vHat_eq_zero hcol
        (fun h => absurd ((hh _).1 h) (by have := (hs n).2 hn; omega)) ((hv _).2 ((hs n).2 hn))
    rcases le_or_gt m 0 with hm | hm
    · simpa using hneg (m - 1) (by omega)
    have h0m : (0 : ℤ) ≤ m := hm.le
    clear hm
    induction m, h0m using Int.leInduction with
    | base => simpa using hneg (-1) (by norm_num)
    | succ k hk ih =>
      rcases lt_or_ge 0 (s (k + 1)) with h | h
      · exact bottom_mem_of_hHat_eq_zero hcol (fun e => absurd ((hv _).1 e) (by omega))
          ((hh _).2 h)
      · have h2 : s k ≤ s (k + 1) := hmono (by omega)
        have h3 : ¬ s k < 0 := fun h => absurd ((hs k).1 h) (by omega)
        refine bottom_succ_mem_of_eq hcol (fun e => h3 ((hv _).1 e)) ?_ ih
        rw [show s k = 0 by omega]
        exact h0
  refine hne (mem_killedBoundaries_of_readA hcol hz hU hd (fun n => ?_) fun m _ => hbottom m)
  obtain ⟨hUn, hdn⟩ := killed_readA hU hd n
  refine (hatClass_eq_zero (hU := hUn) (hd := hdn)).1 ?_
  rcases lt_trichotomy (s n) 0 with hsn | hsn | hsn
  · refine eq_zero_of_finrank_eq_one (h1 _ (by omega)) (φ := hHat hcol hC (s n))
      (fun e => absurd ((hh _).1 e) (by omega)) ?_
    rw [hHat_hatClass]
    have hval := value_add_value hcol hd n
    rcases lt_or_ge (n + 1) 0 with hn | hn
    · obtain ⟨hU', hd'⟩ := killed_readA hU hd (n + 1)
      rwa [← vHat_hatClass hcol _ hU' hd', (hv _).2 ((hs _).2 hn), LinearMap.zero_apply,
        zero_add] at hval
    · have hn0 : n + 1 = 0 := by have := (hs n).1 hsn; omega
      rwa [vHat_value_eq_zero hcol hz hU hd (by rwa [hn0, hsh0]), zero_add] at hval
  · by_contra hcl
    have hn : 0 ≤ n := by
      by_contra h
      have := (hs n).2 (by omega)
      omega
    have hsn0 : coneShift s 1 n = 0 := hsh n hn hsn.le
    refine hK (mem_zeroDegrees hcol hsn ?_ hcl ?_) ?_
    · have h := readA_mem_deg n hz
      rwa [hsn0, sub_zero] at h
    · rw [vHat_hatClass]
      exact vHat_value_eq_zero hcol hz hU hd (by rwa [hsn0])
    · have h2 : s 0 ≤ s n := hmono hn
      have h3 : ¬ s 0 < 0 := fun h => absurd ((hs 0).1 h) (by omega)
      omega
  · refine eq_zero_of_finrank_eq_one (h1 _ (by omega)) (φ := vHat hcol (s n))
      (fun e => absurd ((hv _).1 e) (by omega)) ?_
    rw [vHat_hatClass]
    rcases lt_or_ge 0 (s (n - 1)) with h | h
    · obtain ⟨hU', hd'⟩ := killed_readA hU hd (n - 1)
      have hval := value_add_value hcol hd (n - 1)
      rw [← hHat_hatClass hcol hC _ hU' hd', (hh _).2 h, LinearMap.zero_apply, add_zero] at hval
      rwa [sub_add_cancel] at hval
    · refine vHat_value_eq_zero hcol hz hU hd ?_
      have hn : 0 ≤ n := by
        by_contra hn
        have := (hs n).2 (by omega)
        omega
      rcases hn.eq_or_lt with rfl | hn'
      · rwa [hsh0]
      · have h3 : ¬ s (n - 1) < 0 := fun h => absurd ((hs _).1 h) (by omega)
        have h4 := coneShift_succ (s := s) (n := n - 1)
        rw [sub_add_cancel, hsh (n - 1) (by omega) h] at h4
        omega

/-- **Labels that decrease.**  Away from one less than the shift of the label one the killed
degrees are those of the kernel of `v̂₀`, and there are none unless zero is a label. -/
theorem killedDegrees_decreasing (hs : ∀ n, s n < 0 ↔ 1 ≤ n) (hanti : Antitone s)
    (hx : x ∈ killedDegrees (coneHomologyDegree C hC s 1)) :
    x = coneShift s 1 1 - 1 ∨ (x ∈ zeroDegrees hcol ∧ s 0 = 0) := by
  obtain ⟨z, hz, hU, hd, hne⟩ := (mem_killedDegrees_cone (hC := hC)).1 hx
  by_contra hcon
  push Not at hcon
  obtain ⟨hx1, hK⟩ := hcon
  have hsh0 : coneShift s 1 0 = 0 := by simp [coneShift]
  -- on the labels zero both the shift and the value of the functional vanish
  have hzero : ∀ k : ℕ, s (-(k : ℤ)) ≤ 0 → s 0 = 0 ∧ coneShift s 1 (-(k : ℤ)) = 0 ∧
      columnValue hcol ((verticalMap C (s (-(k : ℤ)))).1 (readA C s (-(k : ℤ)) z)) = 0 := by
    have hagree : ∀ n, s n = 0 →
        columnValue hcol ((horizontalMap C (s n) hC).1 (readA C s n z)) = 0 →
        columnValue hcol ((verticalMap C (s n)).1 (readA C s n z)) = 0 := fun n hn h => by
      obtain ⟨hU', hd'⟩ := killed_readA hU hd n
      have e : ∀ t, t = (0 : ℤ) → vHat hcol t = hHat hcol hC t := by rintro t rfl; exact h0
      rw [← vHat_hatClass hcol _ hU' hd', e _ hn, hHat_hatClass]
      exact h
    intro k
    induction k with
    | zero =>
      intro hk
      have h3 : ¬ s 0 < 0 := fun h => absurd ((hs 0).1 h) (by omega)
      have hs0 : s 0 = 0 := by simp at hk; omega
      simp only [Nat.cast_zero, neg_zero]
      refine ⟨hs0, hsh0, hagree 0 hs0 ?_⟩
      have hval := value_add_value hcol hd 0
      obtain ⟨hU', hd'⟩ := killed_readA hU hd (0 + 1)
      rwa [← vHat_hatClass hcol _ hU' hd', (hv _).2 ((hs _).2 (by omega)), LinearMap.zero_apply,
        zero_add] at hval
    | succ k ih =>
      intro hk
      have h3 : ¬ s (-((k + 1 : ℕ) : ℤ)) < 0 := fun h => absurd ((hs _).1 h) (by omega)
      have h2 : s (-(k : ℤ)) ≤ s (-((k + 1 : ℕ) : ℤ)) := hanti (by push_cast; omega)
      obtain ⟨hs0, hshk, hvk⟩ := ih (by omega)
      have hn : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
      refine ⟨hs0, ?_, hagree _ (by omega) ?_⟩
      · have h4 := coneShift_succ (s := s) (n := -((k + 1 : ℕ) : ℤ))
        rw [hn, hshk] at h4
        omega
      · have hval := value_add_value hcol hd (-((k + 1 : ℕ) : ℤ))
        rwa [hn, hvk, zero_add] at hval
  refine hne (mem_killedBoundaries_of_readA hcol hz hU hd (fun n => ?_) fun m hm => ?_)
  · obtain ⟨hUn, hdn⟩ := killed_readA hU hd n
    refine (hatClass_eq_zero (hU := hUn) (hd := hdn)).1 ?_
    rcases lt_trichotomy (s n) 0 with hsn | hsn | hsn
    · refine eq_zero_of_finrank_eq_one (h1 _ (by omega)) (φ := hHat hcol hC (s n))
        (fun e => absurd ((hh _).1 e) (by omega)) ?_
      rw [hHat_hatClass]
      have hval := value_add_value hcol hd n
      obtain ⟨hU', hd'⟩ := killed_readA hU hd (n + 1)
      rwa [← vHat_hatClass hcol _ hU' hd',
        (hv _).2 ((hs _).2 (by have := (hs n).1 hsn; omega)), LinearMap.zero_apply,
        zero_add] at hval
    · by_contra hcl
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by
        have : ¬ 1 ≤ n := fun h => absurd ((hs n).2 h) (by omega)
        omega⟩
      obtain ⟨hs0, hshk, hvk⟩ := hzero k hsn.le
      refine hK (mem_zeroDegrees hcol hsn ?_ hcl ?_) hs0
      · have h := readA_mem_deg (-(k : ℤ)) hz
        rwa [hshk, sub_zero] at h
      · rw [vHat_hatClass]
        exact hvk
    · refine eq_zero_of_finrank_eq_one (h1 _ (by omega)) (φ := vHat hcol (s n))
        (fun e => absurd ((hv _).1 e) (by omega)) ?_
      rw [vHat_hatClass]
      obtain ⟨hU', hd'⟩ := killed_readA hU hd (n - 1)
      have hval := value_add_value hcol hd (n - 1)
      have h2 : s n ≤ s (n - 1) := hanti (by omega)
      rw [← hHat_hatClass hcol hC _ hU' hd', (hh _).2 (by omega), LinearMap.zero_apply,
        add_zero] at hval
      rwa [sub_add_cancel] at hval
  · rcases lt_trichotomy m 1 with hm1 | rfl | hm1
    · rcases lt_or_ge 0 (s m) with h | h
      · exact bottom_mem_of_hHat_eq_zero hcol (fun e => absurd ((hv _).1 e) (by omega))
          ((hh _).2 h)
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
        obtain ⟨hs0, hshk, -⟩ := hzero k h
        have h4 := coneShift_succ (s := s) (n := 0)
        rw [zero_add, hsh0, hs0] at h4
        omega
    · omega
    · have hneg : s (m - 1) < 0 := (hs _).2 (by omega)
      simpa using bottom_mem_of_vHat_eq_zero hcol (n := m - 1)
        (fun e => absurd ((hh _).1 e) (by omega)) ((hv _).2 hneg)

end Bounds

/-- **The lower bound.**  When zero is the label of zero every degree of the kernel of `v̂₀` is
killed. -/
theorem mem_killedDegrees_of_zeroDegrees (h0 : vHat hcol 0 = hHat hcol hC 0) (hs : s 0 = 0)
    {k : ℤ} (hk : k ∈ zeroDegrees hcol) : k ∈ killedDegrees (coneHomologyDegree C hC s 1) := by
  classical
  obtain ⟨y, hy, hU, hd, hne, hval⟩ : ∃ y ∈ (aTower C (s 0)).deg k, ∃ hU hd,
      hatClass y hU hd ≠ 0 ∧ vHat hcol (s 0) (hatClass y hU hd) = 0 := by
    rw [hs]
    exact hk
  have hval' : hHat hcol hC (s 0) (hatClass y hU hd) = 0 := by
    have e : ∀ t, t = (0 : ℤ) → vHat hcol t = hHat hcol hC t := by rintro t rfl; exact h0
    rw [← e _ hs]
    exact hval
  have hw : ∀ f : (aComplex C (s 0)).Chain →ₗ[ZMod 2] (bComplex C).Chain,
      (aTower C (s 0)).IsChainMap (columnTower C) 0 f → columnValue hcol (f y) = 0 →
      ∃ w ∈ (columnTower C).deg (k + 1), (columnTower C).U w = 0 ∧
        (columnTower C).d w = f y := fun f hf h => by
    obtain ⟨u, hu, he⟩ := exists_killed_eq hcol (w := f y) (by rw [← hf.map_U, hU, map_zero])
      (by rw [← hf.map_d, hd, map_zero])
    rw [h, zero_smul, zero_add] at he
    refine ⟨u.filter ((columnTower C).gr · = k + 1),
      filter_mem_degree (gr := (columnTower C).gr) u _, ?_, ?_⟩
    · rw [← filter_apply (columnTower C).U_hom, hu, Finsupp.filter_zero]
    · rw [← filter_apply (columnTower C).d_hom, ← he, add_neg_cancel_right]
      exact filter_eq_of_mem_supported (by simpa using apply_mem_supported hf.hom hy)
  obtain ⟨w₁, hw₁, hw₁U, hw₁d⟩ := hw _ isChainMap_vertical (by rwa [← vHat_hatClass hcol _ hU hd])
  obtain ⟨w₂, hw₂, hw₂U, hw₂d⟩ := hw (horizontalMap C (s 0) hC).1
    (by simpa [hs] using (isChainMap_horizontal hC : (aTower C (s 0)).IsChainMap _ _ _))
    (by rwa [← hHat_hatClass hcol hC _ hU hd])
  have hsh1 : coneShift s 1 1 = 0 := by
    have h4 := coneShift_succ (s := s) (n := 0)
    simpa [coneShift, hs] using h4
  refine (mem_killedDegrees_cone (hC := hC)).2
    ⟨coneInclA C s 0 y - coneInclB C s 0 w₁ - coneInclB C s 1 w₂,
      sub_mem (sub_mem (inclA_mem_deg 0 hy (by simp [coneShift]))
        (inclB_mem_deg 0 hw₁ (by simp [coneShift]))) (inclB_mem_deg 1 hw₂ (by omega)),
      ?_, ?_, ?_⟩
  · rw [map_sub, map_sub, coneU_inclA, coneU_inclB, coneU_inclB,
      show (aComplex C (s 0)).U y = 0 from hU, show (bComplex C).U w₁ = 0 from hw₁U,
      show (bComplex C).U w₂ = 0 from hw₂U]
    simp
  · rw [map_sub, map_sub, coneDifferential_inclA, coneDifferential_inclB, coneDifferential_inclB,
      show (aComplex C (s 0)).differential y = 0 from hd,
      show (bComplex C).differential w₁ = _ from hw₁d,
      show (bComplex C).differential w₂ = _ from hw₂d, zero_add (1 : ℤ), map_zero, zero_add]
    abel
  · rintro ⟨u, huU, hu⟩
    refine hne (hatClass_eq_zero.2 ⟨readA C s 0 u, ?_, ?_⟩)
    · rw [← readA_U, show coneU C s u = 0 from huU, map_zero]
    · rw [← readA_differential (hC := hC), hu, map_sub, map_sub, readA_inclA, readA_inclB,
        readA_inclB, sub_zero, sub_zero]

/-- There are finitely many such degrees. -/
theorem finite_zeroDegrees : (zeroDegrees hcol).Finite := by
  have := C.finite_generator
  refine (Set.finite_range fun g => C.maslov g + 2 * -max 0 (C.alexander g - 0)).subset ?_
  rintro k ⟨y, hy, hU, hd, hne, -⟩
  obtain ⟨p, hp⟩ : ∃ p, y p ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (hatClass_eq_zero.2 ⟨0, map_zero _, by rw [map_zero]; exact (Finsupp.ext h).symm⟩)
  refine ⟨p.1.1, ?_⟩
  have h2 : infinityGrading C.maslov p.1 = k := hy (mem_support_iff.2 hp)
  simp only [infinityGrading, eq_neg_max_of_killed hU hp] at h2
  exact h2

/-- The class of a difference. -/
theorem hatClass_sub {t : ℤ} {y w : (aComplex C t).Chain} (hU : (aTower C t).U y = 0)
    (hd : (aTower C t).d y = 0) (hU' : (aTower C t).U w = 0) (hd' : (aTower C t).d w = 0) :
    hatClass (y - w) (by rw [map_sub, hU, hU', sub_zero]) (by rw [map_sub, hd, hd', sub_zero]) =
      hatClass y hU hd - hatClass w hU' hd' := by
  let K := LinearMap.ker (killedPart (aTower C t).commute)
  let a : K := ⟨⟨y, hU⟩, Subtype.ext hd⟩
  let b : K := ⟨⟨w, hU'⟩, Subtype.ext hd'⟩
  exact (congrArg (FloerAnalysis.homologyMk _) (Subtype.ext (Subtype.ext rfl))).trans
    ((FloerAnalysis.homologyMk (killedPart (aTower C t).commute)).map_sub a b)

/-- There is one when the hook of zero is not a line. -/
theorem nonempty_zeroDegrees (h : 1 < finrank (ZMod 2) (hatSpace C 0)) :
    (zeroDegrees hcol).Nonempty := by
  classical
  obtain ⟨a, ha, hne⟩ : ∃ a, vHat hcol 0 a = 0 ∧ a ≠ 0 := by
    by_contra hall
    push Not at hall
    have hle := LinearMap.finrank_le_finrank_of_injective
      ((injective_iff_map_eq_zero (vHat hcol 0)).2 hall)
    rw [finrank_self] at hle
    omega
  obtain ⟨y, hU, hd, rfl⟩ := exists_hatClass_eq a
  by_contra hempty
  set T := aTower C 0
  set part : ℤ → (aComplex C 0).Chain := fun k => y.filter (T.gr · = k)
  have hpU : ∀ k, T.U (part k) = 0 := fun k => by
    rw [← filter_apply T.U_hom, show T.U y = 0 from hU, Finsupp.filter_zero]
  have hpd : ∀ k, T.d (part k) = 0 := fun k => by
    rw [← filter_apply T.d_hom, show T.d y = 0 from hd, Finsupp.filter_zero]
  have hb : ∀ k, k ≠ 0 → ∃ u, T.U u = 0 ∧ T.d u = part k := fun k hk => by
    refine (hatClass_eq_zero (hU := hpU k) (hd := hpd k)).1 (by_contra fun hk' => hempty
      ⟨k, part k, filter_mem_degree (gr := T.gr) y k, hpU k, hpd k, hk', ?_⟩)
    rw [vHat_hatClass]
    exact columnValue_eq_zero_of_deg hcol (e := k)
      (by simpa using
        apply_mem_supported isChainMap_vertical.hom (filter_mem_degree (gr := T.gr) y k))
      (by rw [← isChainMap_vertical.map_U, hpU, map_zero])
      (by rw [← isChainMap_vertical.map_d, hpd, map_zero]) hk
  choose! u huU hud using hb
  have hU₀ : T.U (y - part 0) = 0 := by rw [map_sub, hpU, show T.U y = 0 from hU, sub_zero]
  have hd₀ : T.d (y - part 0) = 0 := by rw [map_sub, hpd, show T.d y = 0 from hd, sub_zero]
  have hdiff : hatClass (y - part 0) hU₀ hd₀ = 0 := by
    refine hatClass_eq_zero.2 ⟨∑ k ∈ (y.support.image T.gr).erase 0, u k, ?_, ?_⟩
    · show T.U _ = 0
      rw [map_sum, Finset.sum_eq_zero fun k hk => huU k (Finset.ne_of_mem_erase hk)]
    · show T.d _ = _
      rw [map_sum, Finset.sum_congr rfl fun k hk => hud k (Finset.ne_of_mem_erase hk)]
      refine eq_sub_of_add_eq' ?_
      conv_rhs => rw [← sum_filter_degree (gr := T.gr) y]
      by_cases h0 : (0 : ℤ) ∈ y.support.image T.gr
      · exact Finset.add_sum_erase _ _ h0
      · rw [Finset.erase_eq_of_notMem h0, show part 0 = 0 from Finsupp.ext fun p => ?_, zero_add]
        simp only [part, Finsupp.filter_apply, Finsupp.coe_zero, Pi.zero_apply, ite_eq_right_iff]
        exact fun hp => by_contra fun hne0 =>
          h0 (Finset.mem_image.2 ⟨p, mem_support_iff.2 hne0, hp⟩)
  have hclass : hatClass (part 0) (hpU 0) (hpd 0) = hatClass y hU hd :=
    (sub_eq_zero.1 ((hatClass_sub hU hd (hpU 0) (hpd 0)).symm.trans hdiff)).symm
  exact hempty ⟨0, part 0, filter_mem_degree (gr := T.gr) y 0, hpU 0, hpd 0,
    by rwa [hclass], by rwa [hclass]⟩

end KnotFloer.HatCone

end
