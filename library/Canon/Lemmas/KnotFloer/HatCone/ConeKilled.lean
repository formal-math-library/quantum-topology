/-
The hat mapping cone read from the homology of the plus cone.
-/
import Canon.Lemmas.KnotFloer.HatCone.Basic
import Canon.Lemmas.KnotFloer.HatCone.HatThresholds
import Canon.Lemmas.KnotFloer.PlusCone.ConeParts
import Canon.Lemmas.KnotFloer.PlusCone.WindowParts

/-!
# The hat cone as the killed part of the plus cone

The variable is onto on the chains of a cone, so the plus homology counts the homology of the part
killed by `U`.  That part is the cone of the hooks, whose homology is an extension of the kernel
by the cokernel of the map with the components `v̂ₛ` and `ĥₛ`.

## Main results

* `KnotFloer.HatCone.killedCard_coneHomology`
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis

namespace KnotFloer.HatCone

open SurgeryFormula PlusCone

variable {G : Type*} {C : KnotComplex G} (hcol : HasSphereColumn C) (hC : HasFlipEquivalence C)
  (s : ℤ → ℤ) (step : ℤ)

/-- The map of the hat cone with the labels `s` and the step `step`. -/
abbrev hatConeMap :
    (Π₀ n, (hatSpace C (s n) : Type _)) →ₗ[ZMod 2] (ℤ →₀ ZMod 2) :=
  coneMap step (fun n => vHat hcol (s n)) fun n => hHat hcol hC (s n)

variable {s step}

/-- A killed cycle of `B⁺` is its value times the class, up to a boundary of a killed element. -/
theorem exists_killed_eq {w : (bComplex C).Chain} (hU : (columnTower C).U w = 0)
    (hd : (columnTower C).d w = 0) :
    ∃ u, (columnTower C).U u = 0 ∧
      w = columnValue hcol w • hcol.choose + (columnTower C).d u := by
  obtain ⟨a, u, hu, hw⟩ := hcol.choose_spec.span w hU hd
  have ha : columnValue hcol w = a := by
    rw [hw, map_add, map_smul, columnValue_d, columnValue_choose, add_zero, smul_eq_mul, mul_one]
  exact ⟨u, hu, by rw [ha]; exact hw⟩

/-- The component in a copy of `B⁺` of `U` times a chain. -/
theorem readB_U (m : ℤ) (z : ConeBasis C s →₀ ZMod 2) :
    readB C s m (coneU C s z) = (columnTower C).U (readB C s m z) := by
  refine LinearMap.congr_fun (f := readB C s m ∘ₗ coneU C s)
    (g := (columnTower C).U ∘ₗ readB C s m) (cone_hom_ext C s (fun n v => ?_) fun n v => ?_) z
  · simp only [LinearMap.comp_apply, coneU_inclA, readB_inclA]
    exact ((congrArg (columnTower C).U (readB_inclA n m v)).trans (map_zero _)).symm
  · simp only [LinearMap.comp_apply, coneU_inclB]
    rcases eq_or_ne n m with rfl | h
    · rw [readB_inclB, readB_inclB]
      rfl
    · rw [readB_inclB_ne h, readB_inclB_ne h, map_zero]

/-- The component in a copy of `A⁺` of `U` times a chain. -/
theorem readA_U (m : ℤ) (z : ConeBasis C s →₀ ZMod 2) :
    readA C s m (coneU C s z) = (aTower C (s m)).U (readA C s m z) := by
  simpa using readA_pow_U m 1 z

/-- Chains of the cone with the same components agree. -/
theorem cone_read_ext {z w : ConeBasis C s →₀ ZMod 2}
    (hA : ∀ n, readA C s n z = readA C s n w) (hB : ∀ n, readB C s n z = readB C s n w) :
    z = w := by
  obtain ⟨S, -, hS⟩ := exists_labels (z - w)
  refine sub_eq_zero.1 (hS.trans (Finset.sum_eq_zero fun n _ => ?_))
  rw [show readA C s n (z - w) = 0 by rw [map_sub, hA, sub_self],
    show readB C s n (z - w) = 0 by rw [map_sub, hB, sub_self], map_zero, map_zero, add_zero]

/-- The variable of a cone is onto. -/
theorem surjective_coneU : Function.Surjective (coneU C s) := fun z => by
  obtain ⟨S, -, hS⟩ := exists_labels z
  refine ⟨∑ n ∈ S, (coneInclA C s n ((aTower C (s n)).S (readA C s n z)) +
    coneInclB C s n ((columnTower C).S (readB C s n z))), ?_⟩
  rw [hS, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← hS, map_add, coneU_inclA, coneU_inclB]
  exact congrArg₂ (· + ·) (congrArg _ ((aTower C (s n)).U_S _))
    (congrArg _ ((columnTower C).U_S _))

/-- The classes of the components of a chain killed by `U` whose components are cycles. -/
theorem exists_classes {u : ConeBasis C s →₀ ZMod 2} (hU : coneU C s u = 0)
    (hd : ∀ n, (aTower C (s n)).d (readA C s n u) = 0) :
    ∃ x : Π₀ n, (hatSpace C (s n) : Type _), ∀ n, ∃ h₁ h₂,
      x n = hatClass (readA C s n u) h₁ h₂ := by
  classical
  obtain ⟨S, hS, -⟩ := exists_labels u
  have hUn : ∀ n, (aTower C (s n)).U (readA C s n u) = 0 := fun n => by
    rw [← readA_U, hU, map_zero]
  refine ⟨DFinsupp.mk S fun n => hatClass (readA C s n u) (hUn n) (hd n), fun n =>
    ⟨hUn n, hd n, ?_⟩⟩
  by_cases hn : n ∈ S
  · rw [DFinsupp.mk_of_mem hn]
  · rw [DFinsupp.mk_of_notMem hn]
    exact (hatClass_eq_zero.2 ⟨0, map_zero _, by rw [map_zero, (hS n hn).1]⟩).symm

/-- The sum of the copies of the class in the `B⁺`. -/
def bottomChain : (ℤ →₀ ZMod 2) →ₗ[ZMod 2] (ConeBasis C s →₀ ZMod 2) :=
  linearCombination (ZMod 2) fun m => coneInclB C s m hcol.choose

/-- Its components. -/
theorem read_bottomChain (a : ℤ →₀ ZMod 2) (n : ℤ) :
    readA C s n (bottomChain hcol a) = 0 ∧
      readB C s n (bottomChain hcol a) = a n • hcol.choose := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, ha.1, hb.1, ha.2, hb.2, Finsupp.add_apply, add_smul, add_zero, and_self]
  | single m r =>
    simp only [bottomChain, linearCombination_single, map_smul, readA_inclB, smul_zero, true_and]
    rcases eq_or_ne m n with rfl | h
    · rw [readB_inclB, single_eq_same]
    · rw [readB_inclB_ne h, single_eq_of_ne' h, smul_zero, zero_smul]

/-- It is killed by `U`. -/
theorem coneU_bottomChain (a : ℤ →₀ ZMod 2) :
    coneU C s (bottomChain (s := s) hcol a) = 0 :=
  cone_read_ext (fun n => by rw [readA_U, (read_bottomChain hcol a n).1, map_zero, map_zero])
    fun n => by
      rw [readB_U, (read_bottomChain hcol a n).2, map_smul, hcol.choose_spec.U_eq, smul_zero,
        map_zero]

/-- It is a cycle. -/
theorem coneDifferential_bottomChain (a : ℤ →₀ ZMod 2) :
    coneDifferential C hC s step (bottomChain hcol a) = 0 :=
  cone_read_ext (fun n => by
      rw [readA_coneDifferential, (read_bottomChain hcol a n).1, map_zero, map_zero])
    fun n => by
      conv_lhs => rw [show n = n - step + step by omega, readB_coneDifferential,
        (read_bottomChain hcol a _).1, (read_bottomChain hcol a _).2,
        (read_bottomChain hcol a _).1, map_smul, hcol.choose_spec.d_eq, smul_zero, map_zero,
        map_zero, add_zero, add_zero]
      rw [map_zero]

/-- **The hat cone.**  The killed count of the homology of a cone is the number of elements of the
kernel times that of the cokernel of the map of the hat cone. -/
theorem killedCard_coneHomology :
    killedCard (ZMod 2) (coneHomology C hC s step) =
      Nat.card (LinearMap.ker (hatConeMap hcol hC s step)) *
        Nat.card ((ℤ →₀ ZMod 2) ⧸ LinearMap.range (hatConeMap hcol hC s step)) := by
  classical
  set D := hatConeMap hcol hC s step with hD
  have hcomm := commute_coneU_coneDifferential C hC s step
  refine (natCard_killedPart hcomm (coneDifferential_coneDifferential C hC s step)
    surjective_coneU).symm.trans ?_
  let K := LinearMap.ker (killedPart hcomm)
  have hzU : ∀ z : K, coneU C s z.1.1 = 0 := fun z => z.1.2
  have hzd : ∀ z : K, coneDifferential C hC s step z.1.1 = 0 := fun z => congrArg Subtype.val z.2
  have hzA : ∀ (z : K) n, (aTower C (s n)).d (readA C s n z.1.1) = 0 := fun z n => by
    rw [← readA_coneDifferential (hC := hC) (step := step), hzd, map_zero]
  choose cls hU₁ hd₁ hcls using fun z : K => exists_classes (hzU z) (hzA z)
  let ψ : K →ₗ[ZMod 2] Π₀ n, (hatSpace C (s n) : Type _) :=
    { toFun := cls
      map_add' := fun z w => DFinsupp.ext fun n => by
        rw [DFinsupp.add_apply, hcls, hcls, hcls]
        exact (congrArg (homologyMk _)
          (Subtype.ext (Subtype.ext (map_add (readA C s n) _ _)))).trans
          (map_add (homologyMk _) _ _)
      map_smul' := fun r z => DFinsupp.ext fun n => by
        rw [RingHom.id_apply, DFinsupp.smul_apply, hcls, hcls]
        exact (congrArg (homologyMk _) (Subtype.ext (Subtype.ext
          (map_smul (readA C s n) r _)))).trans (map_smul (homologyMk _) r _) }
  -- the value of the map on the classes of a chain
  have hval : ∀ (u : ConeBasis C s →₀ ZMod 2) (x : Π₀ n, (hatSpace C (s n) : Type _)),
      (∀ n, ∃ h₁ h₂, x n = hatClass (readA C s n u) h₁ h₂) → ∀ m, D x m =
        columnValue hcol (readB C s m (coneDifferential C hC s step u)) := fun u x hx m => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + step := ⟨m - step, by omega⟩
    obtain ⟨h₁, h₂, e₁⟩ := hx (m + step)
    obtain ⟨h₃, h₄, e₂⟩ := hx m
    rw [readB_coneDifferential, map_add (columnValue hcol), map_add (columnValue hcol),
      columnValue_d, zero_add, hD, hatConeMap,
      coneMap_apply, add_sub_cancel_right, e₁, e₂, vHat_hatClass, hHat_hatClass]
  have hψD : ∀ z : K, D (ψ z) = 0 := fun z => Finsupp.ext fun m => by
    rw [hval z.1.1 (ψ z) (fun n => ⟨hU₁ z n, hd₁ z n, hcls z n⟩), hzd, map_zero, map_zero]
    rfl
  let Ψ : differentialHomology (killedPart hcomm) →ₗ[ZMod 2] LinearMap.ker D :=
    Submodule.liftQ _ (ψ.codRestrict _ hψD) (by
      rintro z ⟨u, hu⟩
      refine LinearMap.mem_ker.2 (Subtype.ext (DFinsupp.ext fun n => ?_))
      show cls z n = 0
      rw [hcls, hatClass_eq_zero]
      refine ⟨readA C s n u.1, by rw [← readA_U, u.2, map_zero], ?_⟩
      rw [← readA_coneDifferential (hC := hC) (step := step)]
      exact congrArg (readA C s n) (congrArg Subtype.val hu))
  -- onto the kernel
  have hΨ : Function.Surjective Ψ := fun ⟨x, hx⟩ => by
    choose r hrU hrd hr using fun n => exists_hatClass_eq (x n)
    let u := ∑ n ∈ x.support, coneInclA C s n (r n)
    have hA : ∀ n, readA C s n u = if n ∈ x.support then r n else 0 := fun n => by
      simp only [u, map_sum]
      split_ifs with hn
      · rw [Finset.sum_eq_single_of_mem n hn fun m _ hm => readA_inclA_ne hm _, readA_inclA]
      · exact Finset.sum_eq_zero fun m hm => readA_inclA_ne (ne_of_mem_of_not_mem hm hn) _
    have hB0 : ∀ n, readB C s n u = 0 := fun n => by
      simp only [u, map_sum]
      exact Finset.sum_eq_zero fun m _ => readB_inclA m n _
    have hUu : coneU C s u = 0 := cone_read_ext (fun n => by
      rw [readA_U, hA, map_zero]; split_ifs <;> simp [hrU]) fun n => by
      rw [readB_U, hB0, map_zero, map_zero]
    have hdu : ∀ n, (aTower C (s n)).d (readA C s n u) = 0 := fun n => by
      rw [hA]; split_ifs <;> simp [hrd]
    have hxu : ∀ n, ∃ h₁ h₂, x n = hatClass (readA C s n u) h₁ h₂ := fun n => by
      refine ⟨by rw [← readA_U, hUu, map_zero], hdu n, ?_⟩
      by_cases hn : n ∈ x.support
      · rw [← hr n]
        congr 1
        rw [hA, if_pos hn]
      · rw [DFinsupp.notMem_support_iff.1 hn]
        exact (hatClass_eq_zero.2 ⟨0, map_zero _, by rw [map_zero, hA, if_neg hn]⟩).symm
    have hdB : ∀ m, ∃ w, (columnTower C).U w = 0 ∧
        readB C s m (coneDifferential C hC s step u) = (columnTower C).d w := fun m => by
      obtain ⟨w, hw, e⟩ := exists_killed_eq hcol
        (w := readB C s m (coneDifferential C hC s step u))
        (by rw [← readB_U, ← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply, hUu, map_zero,
          map_zero])
        (by
          have h := readB_coneDifferential (hC := hC) (step := step) (m - step)
            (coneDifferential C hC s step u)
          rw [coneDifferential_coneDifferential, map_zero, readA_coneDifferential,
            readA_coneDifferential, hdu, hdu, map_zero, map_zero, add_zero, add_zero,
            sub_add_cancel] at h
          exact h.symm)
      refine ⟨w, hw, ?_⟩
      rw [e, ← hval u x hxu, LinearMap.mem_ker.1 hx]
      simp
    choose w hwU hwd using hdB
    obtain ⟨S, hS, -⟩ := exists_labels (coneDifferential C hC s step u)
    let v := ∑ m ∈ S, coneInclB C s m (w m)
    have hvA : ∀ n, readA C s n v = 0 := fun n => by
      simp only [v, map_sum]
      exact Finset.sum_eq_zero fun m _ => readA_inclB m n _
    have hvB : ∀ n, readB C s n v = if n ∈ S then w n else 0 := fun n => by
      simp only [v, map_sum]
      split_ifs with hn
      · rw [Finset.sum_eq_single_of_mem n hn fun m _ hm => readB_inclB_ne hm _, readB_inclB]
      · exact Finset.sum_eq_zero fun m hm => readB_inclB_ne (ne_of_mem_of_not_mem hm hn) _
    have hUv : coneU C s v = 0 := cone_read_ext (fun n => by
      rw [readA_U, hvA, map_zero, map_zero]) fun n => by
      rw [readB_U, hvB, map_zero]; split_ifs <;> simp [hwU]
    have hdz : coneDifferential C hC s step (u - v) = 0 := cone_read_ext (fun n => by
      rw [readA_coneDifferential, map_sub, hvA, sub_zero, hdu, map_zero]) fun n => by
      have h := readB_coneDifferential (hC := hC) (step := step) (n - step) v
      rw [hvA, hvA, map_zero, map_zero, add_zero, add_zero, sub_add_cancel, hvB] at h
      rw [map_sub, map_sub, h, map_zero]
      split_ifs with hn
      · rw [hwd, sub_self]
      · rw [(hS n hn).2, map_zero, sub_zero]
    let z : K := ⟨⟨u - v, by rw [LinearMap.mem_ker, map_sub, hUu, hUv, sub_zero]⟩,
      Subtype.ext hdz⟩
    refine ⟨homologyMk _ z, Subtype.ext (DFinsupp.ext fun n => ?_)⟩
    show cls z n = x n
    obtain ⟨h₁, h₂, e⟩ := hxu n
    rw [hcls, e]
    congr 1
    show readA C s n (u - v) = readA C s n u
    rw [map_sub, hvA, sub_zero]
  -- the classes of the copies of the class
  let β : (ℤ →₀ ZMod 2) →ₗ[ZMod 2] differentialHomology (killedPart hcomm) :=
    homologyMk _ ∘ₗ ((bottomChain hcol).codRestrict (LinearMap.ker (coneU C s))
      (coneU_bottomChain hcol)).codRestrict (LinearMap.ker (killedPart hcomm))
        fun a => Subtype.ext (coneDifferential_bottomChain hcol hC a)
  have hker : LinearMap.ker Ψ = LinearMap.range β := by
    refine le_antisymm (fun c hc => ?_) ?_
    · obtain ⟨z, rfl⟩ := homologyMk_surjective _ c
      have hz : ∀ n, ∃ y, (aTower C (s n)).U y = 0 ∧
          (aTower C (s n)).d y = readA C s n z.1.1 := fun n => by
        refine hatClass_eq_zero.1 ((hcls z n).symm.trans ?_)
        exact DFunLike.congr_fun (congrArg Subtype.val (LinearMap.mem_ker.1 hc)) n
      choose y hyU hy using hz
      obtain ⟨S, hS, -⟩ := exists_labels z.1.1
      let u := ∑ n ∈ S, coneInclA C s n (y n)
      have huA : ∀ n, readA C s n u = if n ∈ S then y n else 0 := fun n => by
        simp only [u, map_sum]
        split_ifs with hn
        · rw [Finset.sum_eq_single_of_mem n hn fun m _ hm => readA_inclA_ne hm _, readA_inclA]
        · exact Finset.sum_eq_zero fun m hm => readA_inclA_ne (ne_of_mem_of_not_mem hm hn) _
      have hUu : coneU C s u = 0 := cone_read_ext (fun n => by
        rw [readA_U, huA, map_zero]; split_ifs <;> simp [hyU]) fun n => by
        rw [readB_U, map_sum, Finset.sum_eq_zero fun m _ => readB_inclA m n _, map_zero, map_zero]
      set z' := z.1.1 - coneDifferential C hC s step u with hz'
      have hz'A : ∀ n, readA C s n z' = 0 := fun n => by
        rw [hz', map_sub, readA_coneDifferential, huA]
        split_ifs with hn
        · rw [hy, sub_self]
        · rw [map_zero, sub_zero, (hS n hn).1]
      have hz'U : coneU C s z' = 0 := by
        rw [hz', map_sub, hzU, ← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply, hUu,
          map_zero, sub_zero]
      have hz'B : ∀ m, ∃ w, (columnTower C).U w = 0 ∧ readB C s m z' =
          columnValue hcol (readB C s m z') • hcol.choose + (columnTower C).d w := fun m => by
        refine exists_killed_eq hcol (by rw [← readB_U, hz'U, map_zero]) ?_
        have h := readB_coneDifferential (hC := hC) (step := step) (m - step) z'
        rw [hz'A, hz'A, map_zero, map_zero, add_zero, add_zero, sub_add_cancel] at h
        rw [← h, hz', map_sub, hzd, coneDifferential_coneDifferential, sub_zero, map_zero]
      choose w hwU hw using hz'B
      obtain ⟨T, hT, -⟩ := exists_labels z'
      let a : ℤ →₀ ZMod 2 := Finsupp.onFinset T (fun m => columnValue hcol (readB C s m z'))
        fun m hm => by_contra fun h => hm (by simp [(hT m h).2])
      let v := ∑ m ∈ T, coneInclB C s m (w m)
      have hvA : ∀ n, readA C s n v = 0 := fun n => by
        simp only [v, map_sum]
        exact Finset.sum_eq_zero fun m _ => readA_inclB m n _
      have hvB : ∀ n, readB C s n v = if n ∈ T then w n else 0 := fun n => by
        simp only [v, map_sum]
        split_ifs with hn
        · rw [Finset.sum_eq_single_of_mem n hn fun m _ hm => readB_inclB_ne hm _, readB_inclB]
        · exact Finset.sum_eq_zero fun m hm => readB_inclB_ne (ne_of_mem_of_not_mem hm hn) _
      have hUv : coneU C s v = 0 := cone_read_ext (fun n => by
        rw [readA_U, hvA, map_zero, map_zero]) fun n => by
        rw [readB_U, hvB, map_zero]; split_ifs <;> simp [hwU]
      refine ⟨a, homologyMk_eq_iff.2 ⟨-⟨u + v, by
        rw [LinearMap.mem_ker, map_add, hUu, hUv, add_zero]⟩, Subtype.ext ?_⟩⟩
      show coneDifferential C hC s step (-(u + v)) = bottomChain hcol a - z.1.1
      rw [show bottomChain hcol a - z.1.1 =
          bottomChain hcol a - z' - coneDifferential C hC s step u by rw [hz']; abel,
        map_neg, map_add, neg_add_rev, ← sub_eq_add_neg, sub_left_inj]
      refine cone_read_ext (fun n => ?_) fun n => ?_
      · rw [map_neg, readA_coneDifferential, hvA, map_zero, map_sub,
          (read_bottomChain hcol a n).1, hz'A]
        simp
      · have h := readB_coneDifferential (hC := hC) (step := step) (n - step) v
        rw [hvA, hvA, map_zero, map_zero, add_zero, add_zero, sub_add_cancel, hvB] at h
        rw [map_neg, h, map_sub, (read_bottomChain hcol a n).2, Finsupp.onFinset_apply]
        by_cases hn : n ∈ T
        · rw [if_pos hn]
          conv_rhs => arg 2; rw [hw n]
          abel
        · rw [if_neg hn, (hT n hn).2]
          simp
    · rintro _ ⟨a, rfl⟩
      refine LinearMap.mem_ker.2 (Subtype.ext (DFinsupp.ext fun n => ?_))
      show cls _ n = 0
      rw [hcls]
      exact hatClass_eq_zero.2 ⟨0, map_zero _, by
        rw [map_zero]; exact (read_bottomChain hcol a n).1.symm⟩
  have hβ : LinearMap.ker β = LinearMap.range D := by
    refine le_antisymm (fun a ha => ?_) ?_
    · obtain ⟨u, hu⟩ := homologyMk_eq_zero_iff.1 (LinearMap.mem_ker.1 ha)
      have hu' : coneDifferential C hC s step u.1 = bottomChain hcol a :=
        congrArg Subtype.val hu
      obtain ⟨x, hx⟩ := exists_classes u.2 fun n => by
        rw [← readA_coneDifferential (hC := hC) (step := step), hu',
          (read_bottomChain hcol a n).1]
      refine ⟨x, Finsupp.ext fun m => ?_⟩
      rw [hval u.1 x hx, hu', (read_bottomChain hcol a m).2, map_smul, columnValue_choose,
        smul_eq_mul, mul_one]
    · rintro _ ⟨x, rfl⟩
      induction x using DFinsupp.induction with
      | h0 => rw [map_zero]; exact zero_mem _
      | ha n y x _ _ ih =>
        rw [map_add]
        refine add_mem ?_ ih
        obtain ⟨r, hrU, hrd, rfl⟩ := exists_hatClass_eq y
        obtain ⟨w₁, hw₁U, hw₁⟩ := exists_killed_eq hcol (w := (verticalMap C (s n)).1 r)
          (by rw [← isChainMap_vertical.map_U, hrU, map_zero])
          (by rw [← isChainMap_vertical.map_d, hrd, map_zero])
        obtain ⟨w₂, hw₂U, hw₂⟩ := exists_killed_eq hcol (w := (horizontalMap C (s n) hC).1 r)
          (by rw [← (isChainMap_horizontal hC).map_U, hrU, map_zero])
          (by rw [← (isChainMap_horizontal hC).map_d, hrd, map_zero])
        refine LinearMap.mem_ker.2 (homologyMk_eq_zero_iff.2 ⟨⟨coneInclA C s n r -
          coneInclB C s n w₁ - coneInclB C s (n + step) w₂, ?_⟩, Subtype.ext ?_⟩)
        · rw [LinearMap.mem_ker, map_sub, map_sub, coneU_inclA, coneU_inclB, coneU_inclB,
            show (aComplex C (s n)).U r = 0 from hrU, show (bComplex C).U w₁ = 0 from hw₁U,
            show (bComplex C).U w₂ = 0 from hw₂U]
          simp
        · show coneDifferential C hC s step (coneInclA C s n r - coneInclB C s n w₁ -
            coneInclB C s (n + step) w₂) = bottomChain hcol (D (DFinsupp.single n _))
          rw [hD, hatConeMap, coneMap_single, vHat_hatClass, hHat_hatClass, map_add, map_sub,
            map_sub, coneDifferential_inclA, coneDifferential_inclB, coneDifferential_inclB,
            show (aComplex C (s n)).differential r = 0 from hrd, map_zero, zero_add]
          simp only [bottomChain, linearCombination_single]
          rw [← map_smul, ← map_smul]
          conv_lhs => rw [hw₁, hw₂, map_add, map_add]
          change _ + coneInclB C s n ((bComplex C).differential w₁) +
            (_ + coneInclB C s (n + step) ((bComplex C).differential w₂)) - _ - _ = _
          abel
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker Ψ),
    Nat.card_congr (Ψ.quotKerEquivOfSurjective hΨ).toEquiv, hker,
    ← Nat.card_congr β.quotKerEquivRange.toEquiv, hβ]
  exact mul_comm _ _

end KnotFloer.HatCone

end
