/-
The homology of the surgery cones over a knot complex whose complexes `A⁺ₛ` are bare towers.
-/
import Canon.Lemmas.FurtherTheory.KnotFloer.BasisModule
import Canon.Lemmas.KnotFloer.PlusCone.PositiveCone
import Canon.Lemmas.KnotFloer.PlusCone.TopLevel
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Nat.PSub

/-!
# Surgery cones over bare towers

For an L-space knot every `A⁺ₛ` has the homology of a tower, on which `vₛ` and `hₛ` are the
multiplications by `U ^ Vₛ` and `U ^ (Vₛ + s)`.  In a cone with consecutive labels, shifted by the
even numbers `2 σ n`, a class of even degree `2 R` is then a finite function on the labels `n` with
`σ n - V ≤ R` that is constant along the pairs `n - 1`, `n` with `σ n ≤ R`, and there is at most
one non-zero class in every odd degree.

## Main definitions

* `FurtherTheory.SurgeryCone.TowerCone C s`: the tower classes of the copies of the cone.
* `FurtherTheory.SurgeryCone.TowerCone.labels`: the labels whose tower reaches a degree.
* `FurtherTheory.SurgeryCone.TowerCone.balanced`: the functions that are classes of a degree.

## Main results

* `TowerCone.exists_family`: cycles for all balanced functions.
* `TowerCone.exists_balanced`: every cycle of even degree is one of these up to a boundary.
* `TowerCone.exists_odd`: the classes of odd degree.
* `TowerCone.exists_equiv_tower`: a cone that is one tower.
-/

noncomputable section

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology KnotFloer KnotFloer.SurgeryFormula
  KnotFloer.PlusCone
open scoped Polynomial

namespace FurtherTheory.SurgeryCone

variable {G : Type*}

/-- The tower classes of a cone with consecutive labels over a knot complex whose complexes
`A⁺_{s n}` are bare towers: the family `b` of `B⁺`, its lifts `t n` to the `A⁺_{s n}`, which span
the homology there, and the halves `σ n` of the shifts of the copies. -/
structure TowerCone (C : KnotComplex G) (s : ℤ → ℤ) where
  /-- The classes of `B⁺`. -/
  b : ℤ → (bComplex C).Chain
  /-- The classes of the complexes `A⁺_{s n}`. -/
  t : ∀ n, ℤ → (aComplex C (s n)).Chain
  /-- The halves of the shifts. -/
  σ : ℤ → ℤ
  /-- The family `b` represents the homology of `B⁺`. -/
  isSphereSeq : (columnTower C).IsSphereSeq b
  /-- The families `t n` are lifts of `b`. -/
  isTowerLift : ∀ n, IsTowerLift C (s n) b (t n)
  /-- The families `t n` span the homology. -/
  span : ∀ n e, ∀ z ∈ (aTower C (s n)).deg e, (aTower C (s n)).d z = 0 →
    z ∈ LinearMap.range (aTower C (s n)).d ∨
      ∃ k, e = 2 * k ∧ z - t n k ∈ LinearMap.range (aTower C (s n)).d
  /-- The copy with the label `n` is shifted by `2 σ n`. -/
  coneShift_eq : ∀ n, coneShift s 1 n = 2 * σ n
  /-- The shifts grow by the labels. -/
  σ_succ : ∀ n, σ (n + 1) = σ n + s n

/-- The variable lowers the degree of a cone by two. -/
theorem isHomogeneous_coneU (C : KnotComplex G) (s : ℤ → ℤ) {step : ℤ} :
    IsHomogeneous (coneGrading C s step) (coneGrading C s step) (-2) (coneU C s) := by
  classical
  rintro (⟨n, p⟩ | ⟨n, p⟩) r hr
  · rw [show single (Sum.inl ⟨n, p⟩ : ConeBasis C s) (1 : ZMod 2) =
      coneInclA C s n (single p 1) by simp [coneInclA], coneU_inclA] at hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support hr)
    have h1 := (aComplex C (s n)).U_homogeneous p q hq
    simp only [coneGrading, Sum.elim_inl] at h1 ⊢
    omega
  · rw [show single (Sum.inr (n, p) : ConeBasis C s) (1 : ZMod 2) =
      coneInclB C s n (single p 1) by simp [coneInclB], coneU_inclB] at hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support hr)
    have h1 := (bComplex C).U_homogeneous p q hq
    simp only [coneGrading, Sum.elim_inr] at h1 ⊢
    omega

/-- A class of the sphere of a tower whose grading is lowered by nothing is one of the tower. -/
theorem isSphereClass_of_shift_zero {B : Type*} {T : Tower B} {c : B →₀ ZMod 2}
    (h : (T.shift 0).IsSphereClass c) : T.IsSphereClass c :=
  ⟨by simpa [Tower.shift_deg] using h.mem_deg, h.U_eq, h.d_eq, h.not_boundary, h.span⟩

/-- The class at the bottom of a bare tower `A⁺ₛ` has degree `-2 Vₛ`. -/
theorem two_mul_vee_eq {C : KnotComplex G} (hcol : HasSphereColumn C) {s m : ℤ}
    {c : (aComplex C s).Chain} (hc : ((aTower C s).shift m).IsSphereClass c) :
    2 * vee C s = -m := by
  obtain ⟨c₀, hc₀⟩ := hcol
  obtain ⟨b, hb, -⟩ := hc₀.exists_sphereSeq
  obtain ⟨t, ht⟩ := exists_towerLift hb s
  obtain ⟨b', hb', -⟩ := hc.exists_sphereSeq
  have hv := ht.isLeast_vee hb
  have hcdeg : c ∈ (aTower C s).deg m := by
    have := hc.mem_deg
    rwa [Tower.shift_deg, zero_add] at this
  obtain ⟨k, hk, h⟩ := (ht.span_of_isSphereClass hb hc hcdeg hc.d_eq).resolve_left
    fun ⟨w, hw⟩ => hc.ne_boundary w hw
  have h₁ : -vee C s ≤ k := hv.2 fun hmem => by
    obtain ⟨w, hw⟩ := add_mem h hmem
    exact hc.ne_boundary w (hw.trans (sub_add_cancel _ _))
  obtain ⟨j, hj, h'⟩ := (hb'.span (2 * -vee C s - m) (t (-vee C s))
    (by rw [Tower.shift_deg, sub_add_cancel]; exact ht.mem_deg _) (ht.d_eq _)).resolve_left hv.1
  have h₂ : 0 ≤ j := by
    by_contra hneg
    rw [hb'.eq_zero j (not_le.1 hneg), sub_zero] at h'
    exact hv.1 h'
  omega

namespace TowerCone

variable {C : KnotComplex G} {s : ℤ → ℤ} (P : TowerCone C s) (hC : HasFlipEquivalence C)

omit P in
/-- When every `A⁺_{s n}` is a bare tower the tower classes exist. -/
theorem exists_of_isSphereClass (hcol : HasSphereColumn C) {m : ℤ → ℤ}
    (h : ∀ n, ∃ c, ((aTower C (s n)).shift (m n)).IsSphereClass c) :
    ∃ P : TowerCone C s, P.σ 0 = 0 := by
  obtain ⟨c₀, hc₀⟩ := hcol
  obtain ⟨b, hb, -⟩ := hc₀.exists_sphereSeq
  choose t ht using fun n => exists_towerLift hb (s n)
  choose c hc using h
  obtain ⟨σ, hσ, hσs, hσ0⟩ := exists_halfShift s
  exact ⟨⟨b, t, σ, hb, ht, fun n e z hz hd => (ht n).span_of_isSphereClass hb (hc n) hz hd, hσ,
    hσs⟩, hσ0⟩

/-- The labels `n` for which the tower of `A⁺_{s n}` reaches down to the degree `2 R` of the
cone. -/
def labels (R : ℤ) : Set ℤ :=
  {n | -vee C (s n) ≤ R - P.σ n}

/-- The finite functions on these labels that have the same value at `n` and `n + 1` whenever the
tower of the copy of `B⁺` with the label `n + 1`, which lies between them, reaches down to the
degree `2 R - 1`. -/
def balanced (R : ℤ) : Submodule (ZMod 2) (ℤ →₀ ZMod 2) where
  carrier := {c | (∀ n ∉ P.labels R, c n = 0) ∧ ∀ n, P.σ (n + 1) ≤ R → c n = c (n + 1)}
  add_mem' {c c'} h h' :=
    ⟨fun n hn => by rw [Finsupp.add_apply, h.1 n hn, h'.1 n hn, add_zero],
      fun n hn => by rw [Finsupp.add_apply, Finsupp.add_apply, h.2 n hn, h'.2 n hn]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  smul_mem' a c h :=
    ⟨fun n hn => by rw [Finsupp.smul_apply, h.1 n hn, smul_zero],
      fun n hn => by rw [Finsupp.smul_apply, Finsupp.smul_apply, h.2 n hn]⟩

/-- A class of the tower of `A⁺_{s n}` is no boundary exactly at the labels that reach its
degree. -/
theorem notMem_range_iff (n R : ℤ) :
    P.t n (R - P.σ n) ∉ LinearMap.range (aTower C (s n)).d ↔ n ∈ P.labels R := by
  have h := (P.isTowerLift n).isLeast_vee P.isSphereSeq
  refine ⟨fun hn => h.2 hn, fun hn hmem => h.1 ?_⟩
  exact (P.isTowerLift n).mem_range_of_le (show -vee C (s n) ≤ R - P.σ n from hn) hmem

/-- The chains that carry the tower class of one copy of `A⁺`: their boundary is the sum of the
tower classes of the two copies of `B⁺` next to it. -/
theorem exists_family :
    ∃ g : ℤ → ℤ → (ConeBasis C s →₀ ZMod 2),
      (∀ R n, g R n ∈ coneDeg C s (2 * R)) ∧
      (∀ R n, coneDifferential C hC s 1 (g R n) =
        coneInclB C s n (P.b (R - P.σ n)) + coneInclB C s (n + 1) (P.b (R - P.σ (n + 1)))) ∧
      (∀ R n, readA C s n (g R n) = P.t n (R - P.σ n)) ∧
      ∀ R n m, n ≠ m → readA C s m (g R n) = 0 := by
  have hw : ∀ R n, ∃ w ∈ (columnTower C).deg (2 * (R - P.σ (n + 1)) + 1), (columnTower C).d w =
      (horizontalMap C (s n) hC).1 (P.t n (R - P.σ n)) - P.b (R - P.σ (n + 1)) := fun R n => by
    have h := (P.isTowerLift n).horizontal P.isSphereSeq hC (R - P.σ n)
    rw [show R - P.σ n - s n = R - P.σ (n + 1) by rw [P.σ_succ]; ring] at h
    refine (columnTower C).exists_preimage_deg (sub_mem ?_ (P.isSphereSeq.mem_deg _)) h
    convert apply_mem_supported (isChainMap_horizontal hC).hom
      ((P.isTowerLift n).mem_deg (R - P.σ n)) using 4
    rw [P.σ_succ]
    ring
  choose w hwdeg hwd using hw
  refine ⟨fun R n => coneInclA C s n (P.t n (R - P.σ n)) + coneInclB C s (n + 1) (w R n),
    fun R n => add_mem (inclA_mem_deg n ((P.isTowerLift n).mem_deg _) ?_)
      (inclB_mem_deg (n + 1) (hwdeg R n) ?_), fun R n => ?_, fun R n => ?_, fun R n m h => ?_⟩
  · rw [P.coneShift_eq]
    ring
  · rw [P.coneShift_eq]
    ring
  · simp only [map_add, coneDifferential_inclA, coneDifferential_inclB]
    rw [show (aComplex C (s n)).differential (P.t n (R - P.σ n)) = 0 from (P.isTowerLift n).d_eq _,
      map_zero, zero_add, (P.isTowerLift n).map_v, add_assoc, ← map_add]
    refine congrArg (fun u => coneInclB C s n (P.b (R - P.σ n)) + coneInclB C s (n + 1) u) ?_
    have key : ∀ x y : (bComplex C).Chain, x + (x - y) = y := fun x y => by
      rw [ZModModule.sub_eq_add, ← add_assoc, ZModModule.add_self, zero_add]
    rw [show (bComplex C).differential (w R n) = _ from hwd R n, key]
  · rw [map_add, readA_inclA, readA_inclB, add_zero]
  · rw [map_add, readA_inclA_ne h, readA_inclB, add_zero]

include P in
/-- A cycle of even degree is a boundary as soon as its components in the copies of `A⁺` are. -/
theorem mem_range_of_readA {R : ℤ} {z : ConeBasis C s →₀ ZMod 2} (hz : z ∈ coneDeg C s (2 * R))
    (hd : coneDifferential C hC s 1 z = 0)
    (hA : ∀ n, readA C s n z ∈ LinearMap.range (aTower C (s n)).d) :
    z ∈ LinearMap.range (coneDifferential C hC s 1) := by
  obtain ⟨y, hy, hzy, hyA⟩ := exists_homologous_readA_eq_zero hC hz hA
  have hyd : coneDifferential C hC s 1 y = 0 := by
    obtain ⟨u, hu⟩ := hzy
    have := congrArg (coneDifferential C hC s 1) hu
    rw [coneDifferential_coneDifferential, map_sub, hd, zero_sub] at this
    exact neg_eq_zero.1 this.symm
  obtain ⟨S, -, hS⟩ := exists_labels y
  have hyr : y ∈ LinearMap.range (coneDifferential C hC s 1) := by
    rw [hS]
    refine sum_mem fun n _ => ?_
    rw [hyA, map_zero, zero_add]
    refine inclB_mem_range hC n ?_
    have h := readB_differential hC (n - 1) y
    rw [sub_add_cancel, hyd, hyA, hyA, map_zero, map_zero, map_zero, add_zero, add_zero] at h
    refine (P.isSphereSeq.span _ _ (readB_mem_deg n hy) h.symm).resolve_right ?_
    rintro ⟨k, hk, -⟩
    rw [P.coneShift_eq] at hk
    omega
  simpa using add_mem hzy hyr

/-- A chain of a family combined with coefficients: its component in a copy of `A⁺`. -/
theorem readA_linearCombination {g : ℤ → ℤ → (ConeBasis C s →₀ ZMod 2)}
    (hg : ∀ R n, readA C s n (g R n) = P.t n (R - P.σ n))
    (hg' : ∀ R n m, n ≠ m → readA C s m (g R n) = 0) (R n : ℤ) (c : ℤ →₀ ZMod 2) :
    readA C s n (linearCombination (ZMod 2) (g R) c) = c n • P.t n (R - P.σ n) := by
  rw [linearCombination_apply, Finsupp.sum, map_sum]
  rw [Finset.sum_eq_single n (fun m _ hm => by rw [map_smul, hg' R m n hm, smul_zero])
    fun hn => by rw [notMem_support_iff.1 hn, zero_smul, map_zero], map_smul, hg]

/-- The boundary of a combination of a family is that of the neighbouring tower classes. -/
theorem coneDifferential_linearCombination {g : ℤ → ℤ → (ConeBasis C s →₀ ZMod 2)}
    (hg : ∀ R n, coneDifferential C hC s 1 (g R n) =
      coneInclB C s n (P.b (R - P.σ n)) + coneInclB C s (n + 1) (P.b (R - P.σ (n + 1))))
    (R : ℤ) {c : ℤ →₀ ZMod 2} (hc : ∀ n, P.σ (n + 1) ≤ R → c n = c (n + 1)) :
    coneDifferential C hC s 1 (linearCombination (ZMod 2) (g R) c) = 0 := by
  classical
  set F : ℤ → (ConeBasis C s →₀ ZMod 2) := fun n => coneInclB C s n (P.b (R - P.σ n)) with hF
  have e : ∀ a : ℤ →₀ ZMod 2, coneDifferential C hC s 1 (linearCombination (ZMod 2) (g R) a) =
      linearCombination (ZMod 2) F (a + a.mapDomain (· + 1)) := fun a => by
    rw [map_add, linearCombination_mapDomain]
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]; abel
    | single n a => simp [hg, hF]
  rw [e, linearCombination_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  have hn : (c.mapDomain (· + 1)) n = c (n - 1) := by
    have := mapDomain_apply (add_left_injective (1 : ℤ)) c (n - 1)
    simpa using this
  rw [Finsupp.add_apply, hn]
  by_cases h : P.σ n ≤ R
  · have := hc (n - 1) (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at this
    rw [this, CharTwo.add_self_eq_zero, zero_smul]
  · rw [hF]
    simp only
    rw [P.isSphereSeq.eq_zero _ (by omega), map_zero, smul_zero]

/-- In a chain of degree `2 R` whose boundary has no components in the copies of `A⁺`, each
component there is, up to a boundary, a multiple of the tower class, which is then no boundary; the
components of the boundary are the sums of two neighbouring multiples. -/
theorem exists_coefficients {R : ℤ} {z : ConeBasis C s →₀ ZMod 2} (hz : z ∈ coneDeg C s (2 * R))
    (hd : ∀ n, readA C s n (coneDifferential C hC s 1 z) = 0) :
    ∃ c : ℤ →₀ ZMod 2, (∀ n ∉ P.labels R, c n = 0) ∧
      (∀ n, readA C s n z - c n • P.t n (R - P.σ n) ∈ LinearMap.range (aTower C (s n)).d) ∧
      ∀ n, readB C s (n + 1) (coneDifferential C hC s 1 z) -
        (c n + c (n + 1)) • P.b (R - P.σ (n + 1)) ∈ LinearMap.range (columnTower C).d := by
  classical
  obtain ⟨S, hS, -⟩ := exists_labels z
  have hex : ∀ n, ∃ a : ZMod 2, (n ∉ P.labels R → a = 0) ∧ (n ∉ S → a = 0) ∧
      readA C s n z - a • P.t n (R - P.σ n) ∈ LinearMap.range (aTower C (s n)).d := fun n => by
    have hzn := readA_mem_deg n hz
    rw [P.coneShift_eq] at hzn
    have hdn : (aTower C (s n)).d (readA C s n z) = 0 := by rw [← readA_differential hC, hd]
    by_cases hr : readA C s n z ∈ LinearMap.range (aTower C (s n)).d
    · exact ⟨0, fun _ => rfl, fun _ => rfl, by rwa [zero_smul, sub_zero]⟩
    · obtain ⟨k, hk, h⟩ := (P.span n _ _ hzn hdn).resolve_left hr
      obtain rfl : k = R - P.σ n := by omega
      refine ⟨1, fun hn => absurd ?_ hr, fun hn => absurd ?_ hr, by rwa [one_smul]⟩
      · have := not_not.1 (mt (P.notMem_range_iff n R).1 hn)
        simpa using add_mem h this
      · rw [(hS n hn).1]
        exact zero_mem _
  choose a ha haS hza using hex
  refine ⟨Finsupp.onFinset S a fun n hn => by_contra fun h => hn (haS n h), ha, hza, fun n => ?_⟩
  rw [readB_differential]
  obtain ⟨u, hu⟩ := hza n
  obtain ⟨u', hu'⟩ := hza (n + 1)
  have h₀ := (P.isTowerLift n).horizontal P.isSphereSeq hC (R - P.σ n)
  rw [show R - P.σ n - s n = R - P.σ (n + 1) by rw [P.σ_succ]; ring] at h₀
  have hv : (verticalMap C (s (n + 1))).1 (readA C s (n + 1) z) =
      (columnTower C).d ((verticalMap C (s (n + 1))).1 u') + a (n + 1) • P.b (R - P.σ (n + 1)) := by
    rw [← isChainMap_vertical.map_d, hu', map_sub, map_smul, (P.isTowerLift (n + 1)).map_v,
      sub_add_cancel]
  have hh : (horizontalMap C (s n) hC).1 (readA C s n z) =
      (columnTower C).d ((horizontalMap C (s n) hC).1 u) +
        a n • (horizontalMap C (s n) hC).1 (P.t n (R - P.σ n)) := by
    rw [← (isChainMap_horizontal hC).map_d, hu, map_sub, map_smul, sub_add_cancel]
  rw [hv, hh]
  have := add_mem (add_mem (add_mem
    (LinearMap.mem_range_self (columnTower C).d (readB C s (n + 1) z))
    (LinearMap.mem_range_self (columnTower C).d ((verticalMap C (s (n + 1))).1 u')))
    (LinearMap.mem_range_self (columnTower C).d ((horizontalMap C (s n) hC).1 u)))
    (Submodule.smul_mem _ (a n) h₀)
  convert this using 1
  simp only [Finsupp.onFinset_apply, add_smul, smul_sub]
  abel

/-- **The classes of even degree.**  Every cycle of degree `2 R` is, up to a boundary, the
combination of the family with a balanced function. -/
theorem exists_balanced {g : ℤ → ℤ → (ConeBasis C s →₀ ZMod 2)}
    (hgdeg : ∀ R n, g R n ∈ coneDeg C s (2 * R))
    (hgd : ∀ R n, coneDifferential C hC s 1 (g R n) =
      coneInclB C s n (P.b (R - P.σ n)) + coneInclB C s (n + 1) (P.b (R - P.σ (n + 1))))
    (hg : ∀ R n, readA C s n (g R n) = P.t n (R - P.σ n))
    (hg' : ∀ R n m, n ≠ m → readA C s m (g R n) = 0)
    {R : ℤ} {z : ConeBasis C s →₀ ZMod 2} (hz : z ∈ coneDeg C s (2 * R))
    (hd : coneDifferential C hC s 1 z = 0) :
    ∃ c ∈ P.balanced R,
      z - linearCombination (ZMod 2) (g R) c ∈ LinearMap.range (coneDifferential C hC s 1) := by
  obtain ⟨c, hc, hcz, hcB⟩ := P.exists_coefficients hC hz fun n => by rw [hd, map_zero]
  have hcb : ∀ n, P.σ (n + 1) ≤ R → c n = c (n + 1) := fun n hn => by
    have h := hcB n
    rw [hd, map_zero, zero_sub, neg_mem_iff] at h
    by_contra hne
    rw [(by decide : ∀ a b : ZMod 2, a ≠ b → a + b = 1) _ _ hne, one_smul] at h
    exact P.isSphereSeq.notMem_range _ (by omega) h
  refine ⟨c, ⟨hc, hcb⟩, P.mem_range_of_readA hC (sub_mem hz ?_) ?_ fun n => ?_⟩
  · rw [linearCombination_apply, Finsupp.sum]
    exact sum_mem fun n _ => Submodule.smul_mem _ _ (hgdeg R n)
  · rw [map_sub, hd, P.coneDifferential_linearCombination hC hgd R hcb, sub_zero]
  · rw [map_sub, P.readA_linearCombination hg hg']
    exact hcz n

/-- A balanced function whose combination is a boundary is zero. -/
theorem eq_zero_of_mem_range {g : ℤ → ℤ → (ConeBasis C s →₀ ZMod 2)}
    (hg : ∀ R n, readA C s n (g R n) = P.t n (R - P.σ n))
    (hg' : ∀ R n m, n ≠ m → readA C s m (g R n) = 0) {R : ℤ} {c : ℤ →₀ ZMod 2}
    (hc : ∀ n ∉ P.labels R, c n = 0)
    (h : linearCombination (ZMod 2) (g R) c ∈ LinearMap.range (coneDifferential C hC s 1)) :
    c = 0 := by
  obtain ⟨u, hu⟩ := h
  refine Finsupp.ext fun n => ?_
  by_contra hn
  have h1 : c n = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hn
  have := congrArg (readA C s n) hu
  rw [readA_differential, P.readA_linearCombination hg hg', h1, one_smul] at this
  exact (P.notMem_range_iff n R).2 (by_contra fun h => hn (hc n h)) ⟨_, this⟩

include hC in
/-- Where the tower of a copy of `B⁺` reaches a degree, so do those of the two copies of `A⁺` next
to it. -/
theorem mem_labels_of_le {n R : ℤ} (h : P.σ (n + 1) ≤ R) :
    n ∈ P.labels R ∧ n + 1 ∈ P.labels R := by
  refine ⟨(P.notMem_range_iff n R).1 fun ⟨u, hu⟩ => ?_, (P.notMem_range_iff _ R).1
    ((P.isTowerLift _).notMem_range_of_nonneg P.isSphereSeq (by omega))⟩
  have h₀ := (P.isTowerLift n).horizontal P.isSphereSeq hC (R - P.σ n)
  rw [← hu, (isChainMap_horizontal hC).map_d,
    show R - P.σ n - s n = R - P.σ (n + 1) by rw [P.σ_succ]; ring] at h₀
  refine P.isSphereSeq.notMem_range (R - P.σ (n + 1)) (by omega) ?_
  simpa using sub_mem (LinearMap.mem_range_self (columnTower C).d
    ((horizontalMap C (s n) hC).1 u)) h₀

include hC in
open Classical in
/-- A balanced function restricted to the labels of the next lower degree is balanced there. -/
theorem filter_mem_balanced {R : ℤ} {c : ℤ →₀ ZMod 2} (hc : c ∈ P.balanced R) :
    c.filter (· ∈ P.labels (R - 1)) ∈ P.balanced (R - 1) := by
  refine ⟨fun n hn => filter_apply_neg _ _ hn, fun n hn => ?_⟩
  obtain ⟨h₁, h₂⟩ := P.mem_labels_of_le hC hn
  rw [filter_apply_pos _ _ h₁, filter_apply_pos _ _ h₂]
  exact hc.2 n (by omega)

open Classical in
/-- **The action of `U`**: it restricts a balanced function to the labels whose tower reaches the
next lower degree. -/
theorem coneU_linearCombination {g : ℤ → ℤ → (ConeBasis C s →₀ ZMod 2)}
    (hgdeg : ∀ R n, g R n ∈ coneDeg C s (2 * R))
    (hgd : ∀ R n, coneDifferential C hC s 1 (g R n) =
      coneInclB C s n (P.b (R - P.σ n)) + coneInclB C s (n + 1) (P.b (R - P.σ (n + 1))))
    (hg : ∀ R n, readA C s n (g R n) = P.t n (R - P.σ n))
    (hg' : ∀ R n m, n ≠ m → readA C s m (g R n) = 0) {R : ℤ} {c : ℤ →₀ ZMod 2}
    (hc : c ∈ P.balanced R) :
    coneU C s (linearCombination (ZMod 2) (g R) c) -
      linearCombination (ZMod 2) (g (R - 1)) (c.filter (· ∈ P.labels (R - 1))) ∈
        LinearMap.range (coneDifferential C hC s 1) := by
  have hdeg : ∀ R a, linearCombination (ZMod 2) (g R) a ∈ coneDeg C s (2 * R) := fun R a => by
    rw [linearCombination_apply, Finsupp.sum]
    exact sum_mem fun n _ => Submodule.smul_mem _ _ (hgdeg R n)
  have hcomm : ∀ v, coneDifferential C hC s 1 (coneU C s v) =
      coneU C s (coneDifferential C hC s 1 v) := fun v =>
    (LinearMap.congr_fun (commute_coneU_coneDifferential C hC s 1).eq v).symm
  refine P.mem_range_of_readA hC (R := R - 1) (sub_mem ?_ (hdeg _ _)) ?_ fun n => ?_
  · convert apply_mem_supported (isHomogeneous_coneU C s) (hdeg R c) using 4
    ring
  · rw [map_sub, hcomm, P.coneDifferential_linearCombination hC hgd R hc.2,
      P.coneDifferential_linearCombination hC hgd _ (P.filter_mem_balanced hC hc).2, map_zero,
      sub_zero]
  · have hU := readA_pow_U (C := C) (s := s) n 1 (linearCombination (ZMod 2) (g R) c)
    rw [pow_one, pow_one] at hU
    rw [map_sub, hU, P.readA_linearCombination hg hg', P.readA_linearCombination hg hg', map_smul,
      show R - P.σ n = R - 1 - P.σ n + 1 by ring, (P.isTowerLift n).U_eq]
    by_cases hn : n ∈ P.labels (R - 1)
    · rw [filter_apply_pos _ _ hn, sub_self]
      exact zero_mem _
    · rw [filter_apply_neg _ _ hn, zero_smul, sub_zero]
      exact Submodule.smul_mem _ _ (not_not.1 (mt (P.notMem_range_iff n _).1 hn))

/-- The tower classes of degree `2 R - 1` of all copies of `B⁺` are homologous in the cone. -/
theorem inclB_sub_mem_range (R m n : ℤ) :
    coneInclB C s m (P.b (R - P.σ m)) - coneInclB C s n (P.b (R - P.σ n)) ∈
      LinearMap.range (coneDifferential C hC s 1) := by
  obtain ⟨g, -, hgd, -, -⟩ := P.exists_family hC
  have step : ∀ n, coneInclB C s (n + 1) (P.b (R - P.σ (n + 1))) -
      coneInclB C s n (P.b (R - P.σ n)) ∈ LinearMap.range (coneDifferential C hC s 1) := fun n =>
    ⟨g R n, by rw [hgd, ZModModule.sub_eq_add (coneInclB C s (n + 1) _), add_comm]⟩
  have key : ∀ n, coneInclB C s n (P.b (R - P.σ n)) - coneInclB C s 0 (P.b (R - P.σ 0)) ∈
      LinearMap.range (coneDifferential C hC s 1) := fun n => by
    induction n using Int.induction_on with
    | zero => rw [sub_self]; exact zero_mem _
    | succ i ih => simpa using add_mem (step i) ih
    | pred i ih =>
      have := step (-(i : ℤ) - 1)
      rw [sub_add_cancel] at this
      simpa using sub_mem ih this
  simpa using sub_mem (key m) (key n)

/-- **The classes of odd degree.**  Every cycle of degree `2 R - 1` is, up to a boundary, a multiple
of the tower class of any copy of `B⁺`. -/
theorem exists_odd (n₀ : ℤ) {R : ℤ} {z : ConeBasis C s →₀ ZMod 2} (hz : z ∈ coneDeg C s (2 * R - 1))
    (hd : coneDifferential C hC s 1 z = 0) :
    ∃ a : ZMod 2, z - a • coneInclB C s n₀ (P.b (R - P.σ n₀)) ∈
      LinearMap.range (coneDifferential C hC s 1) := by
  obtain ⟨y, hy, hzy, hyA⟩ := exists_homologous_readA_eq_zero hC hz fun n => by
    refine (P.span n _ _ (readA_mem_deg n hz) (by rw [← readA_differential hC, hd, map_zero]))
      |>.resolve_right ?_
    rintro ⟨k, hk, -⟩
    rw [P.coneShift_eq] at hk
    omega
  have hyd : coneDifferential C hC s 1 y = 0 := by
    obtain ⟨u, hu⟩ := hzy
    have := congrArg (coneDifferential C hC s 1) hu
    rw [coneDifferential_coneDifferential, map_sub, hd, zero_sub] at this
    exact neg_eq_zero.1 this.symm
  have hex : ∀ n, ∃ a : ZMod 2, coneInclB C s n (readB C s n y) -
      a • coneInclB C s n₀ (P.b (R - P.σ n₀)) ∈
        LinearMap.range (coneDifferential C hC s 1) := fun n => by
    have hyn := readB_mem_deg n hy
    have h := readB_differential hC (n - 1) y
    rw [sub_add_cancel, hyd, hyA, hyA, map_zero, map_zero, map_zero, add_zero, add_zero] at h
    rcases P.isSphereSeq.span _ _ hyn h.symm with h' | ⟨k, hk, h'⟩
    · exact ⟨0, by simpa using inclB_mem_range hC n h'⟩
    · rw [P.coneShift_eq] at hk
      obtain rfl : k = R - P.σ n := by omega
      refine ⟨1, ?_⟩
      have := add_mem (inclB_mem_range hC n h') (P.inclB_sub_mem_range hC R n n₀)
      simpa using this
  choose a ha using hex
  obtain ⟨S, -, hS⟩ := exists_labels y
  refine ⟨∑ n ∈ S, a n, ?_⟩
  have := add_mem hzy (sum_mem (t := S) fun n _ => ha n)
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul] at this
  convert this using 1
  conv_lhs => rw [← sub_add_cancel z y]
  rw [add_sub_assoc]
  congr 2
  conv_lhs => rw [hS]
  exact Finset.sum_congr rfl fun n _ => by rw [hyA, map_zero, zero_add]

/-- Where the towers of all copies of `B⁺` reach down to the degree `2 R - 1` their class is no
boundary. -/
theorem inclB_notMem_range {R : ℤ} (h : ∀ n, P.σ n ≤ R) (n₀ : ℤ) :
    coneInclB C s n₀ (P.b (R - P.σ n₀)) ∉ LinearMap.range (coneDifferential C hC s 1) := by
  intro hmem
  have hdeg : coneInclB C s n₀ (P.b (R - P.σ n₀)) ∈ coneDeg C s (2 * R - 1) :=
    inclB_mem_deg n₀ (P.isSphereSeq.mem_deg _) (by rw [P.coneShift_eq]; ring)
  obtain ⟨w, hw⟩ := hmem
  obtain ⟨u, hu, hud⟩ : ∃ u ∈ coneDeg C s (2 * R),
      coneDifferential C hC s 1 u = coneInclB C s n₀ (P.b (R - P.σ n₀)) := by
    refine ⟨w.filter (coneGrading C s 1 · = 2 * R), filter_mem_degree w _, ?_⟩
    rw [← filter_apply (isHomogeneous_coneDifferential hC s), hw]
    exact filter_eq_of_mem_supported hdeg
  obtain ⟨c, -, -, hc⟩ := P.exists_coefficients hC hu fun n => by rw [hud, readA_inclB]
  have hne : ∀ n, n + 1 ≠ n₀ → c n = c (n + 1) := fun n hn => by
    have h' := hc n
    rw [hud, readB_inclB_ne (Ne.symm hn), zero_sub, neg_mem_iff] at h'
    by_contra hne
    rw [(by decide : ∀ a b : ZMod 2, a ≠ b → a + b = 1) _ _ hne, one_smul] at h'
    exact P.isSphereSeq.notMem_range _ (by have := h (n + 1); omega) h'
  have hup : ∀ k : ℕ, c (n₀ + k) = c n₀ := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [← ih, Nat.cast_succ, ← add_assoc, ← hne _ (by omega)]
  have hdown : ∀ k : ℕ, c (n₀ - 1 - k) = c (n₀ - 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih, Nat.cast_succ, hne _ (by omega)]
      congr 1
      ring
  have hfin : ∀ f : ℕ → ℤ, Function.Injective f → ∃ k, c (f k) = 0 := fun f hf => by
    by_contra hall
    push Not at hall
    exact Set.infinite_range_of_injective hf (c.support.finite_toSet.subset (by
      rintro _ ⟨k, rfl⟩
      exact mem_support_iff.2 (hall k)))
  obtain ⟨k, hk⟩ := hfin (fun k => n₀ + k) fun i j hij => by simpa using hij
  obtain ⟨l, hl⟩ := hfin (fun k => n₀ - 1 - k) fun i j hij => by simpa using hij
  have h' := hc (n₀ - 1)
  rw [sub_add_cancel, hud, readB_inclB, ← hup k, ← hdown l, hk, hl, add_zero, zero_smul,
    sub_zero] at h'
  exact P.isSphereSeq.notMem_range _ (by have := h n₀; omega) h'

include hC in
/-- Where the labels of a level are joined to one label `n₀`, balanced functions of this level are
constant on them. -/
theorem eq_of_mem_balanced {R n₀ : ℤ} (hup : ∀ n, n₀ ≤ n → n + 1 ∈ P.labels R → P.σ (n + 1) ≤ R)
    (hdown : ∀ n, n < n₀ → n ∈ P.labels R → P.σ (n + 1) ≤ R) {c : ℤ →₀ ZMod 2}
    (hc : c ∈ P.balanced R) {n : ℤ} (hn : n ∈ P.labels R) : c n = c n₀ := by
  rcases le_total n₀ n with h | h
  · induction n, h using Int.leInduction with
    | base => rfl
    | succ n h ih =>
      have := hup n h hn
      rw [← hc.2 n this]
      exact ih (P.mem_labels_of_le hC this).1
  · induction n, h using Int.leInductionDown with
    | base => rfl
    | pred n h ih =>
      have h1 := hdown (n - 1) (by omega) hn
      have h2 := hc.2 (n - 1) h1
      rw [sub_add_cancel] at h1 h2
      rw [h2]
      refine ih ?_
      have := (P.mem_labels_of_le hC (n := n - 1) (R := R) (by rwa [sub_add_cancel])).2
      rwa [sub_add_cancel] at this

/-- A balanced function vanishes at a label from which all labels above are joined. -/
theorem eq_zero_of_up {R n : ℤ} {c : ℤ →₀ ZMod 2} (hc : c ∈ P.balanced R)
    (h : ∀ m, n ≤ m → P.σ (m + 1) ≤ R) : c n = 0 := by
  have hk : ∀ k : ℕ, c (n + k) = c n := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [← ih, hc.2 (n + k) (h _ (by omega)), Nat.cast_succ, add_assoc]
  by_contra hne
  exact Set.infinite_range_of_injective (f := fun k : ℕ => n + (k : ℤ))
    (fun i j hij => by simpa using hij) (c.support.finite_toSet.subset (by
      rintro _ ⟨k, rfl⟩
      exact mem_support_iff.2 (by rwa [hk])))

/-- A balanced function vanishes at a label from which all labels below are joined. -/
theorem eq_zero_of_down {R n : ℤ} {c : ℤ →₀ ZMod 2} (hc : c ∈ P.balanced R)
    (h : ∀ m, m ≤ n → P.σ m ≤ R) : c n = 0 := by
  have hk : ∀ k : ℕ, c (n - k) = c n := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := hc.2 (n - k - 1) (by rw [sub_add_cancel]; exact h _ (by omega))
      rw [← ih, Nat.cast_succ, ← sub_sub, this, sub_add_cancel]
  by_contra hne
  exact Set.infinite_range_of_injective (f := fun k : ℕ => n - (k : ℤ))
    (fun i j hij => by simpa using hij) (c.support.finite_toSet.subset (by
      rintro _ ⟨k, rfl⟩
      exact mem_support_iff.2 (by rwa [hk])))

variable {I : Type*} (down : I → Option I) (level : I → ℤ) (c : I → ℤ →₀ ZMod 2)

/-- The functions `c i` are a basis of the balanced ones of each level, and the restriction to the
labels of the next lower level carries `c i` to `c (down i)`, or to zero. -/
structure IsLevelBasis : Prop where
  /-- The function `c i` is balanced of level `level i`. -/
  mem_balanced : ∀ i, c i ∈ P.balanced (level i)
  /-- The restriction to the labels of the next lower level. -/
  restrict : ∀ i, (∀ n ∈ P.labels (level i - 1), c i n = (down i).elim 0 c n) ∧
    ∀ j, down i = some j → level j = level i - 1
  /-- The functions of one level are independent. -/
  independent : ∀ R, ∀ a ∈ supported (ZMod 2) (ZMod 2) {i | level i = R},
    linearCombination (ZMod 2) c a = 0 → a = 0
  /-- The functions of one level span the balanced ones. -/
  span : ∀ R, ∀ f ∈ P.balanced R, ∃ a ∈ supported (ZMod 2) (ZMod 2) {i | level i = R},
    f = linearCombination (ZMod 2) c a

variable {down level c}

/-- Cycles for a basis of the balanced functions represent a basis of the homology in every even
degree, and `U` acts on them by restriction. -/
theorem exists_evenFamily (h : P.IsLevelBasis down level c) :
    ∃ z : I → (ConeBasis C s →₀ ZMod 2), (∀ i, coneDifferential C hC s 1 (z i) = 0) ∧
      (∀ i, z i ∈ coneDeg C s (2 * level i)) ∧
      (∀ i, coneU C s (z i) - (down i).elim 0 z ∈ LinearMap.range (coneDifferential C hC s 1)) ∧
      (∀ R, ∀ a ∈ supported (ZMod 2) (ZMod 2) {i | level i = R},
        linearCombination (ZMod 2) z a ∈ LinearMap.range (coneDifferential C hC s 1) → a = 0) ∧
      ∀ R, ∀ v ∈ coneDeg C s (2 * R), coneDifferential C hC s 1 v = 0 →
        ∃ a ∈ supported (ZMod 2) (ZMod 2) {i | level i = R},
          v - linearCombination (ZMod 2) z a ∈ LinearMap.range (coneDifferential C hC s 1) := by
  classical
  obtain ⟨g, hgdeg, hgd, hg, hg'⟩ := P.exists_family hC
  have hdeg : ∀ R a, linearCombination (ZMod 2) (g R) a ∈ coneDeg C s (2 * R) := fun R a => by
    rw [linearCombination_apply, Finsupp.sum]
    exact sum_mem fun n _ => Submodule.smul_mem _ _ (hgdeg R n)
  have hlc : ∀ R, ∀ a ∈ supported (ZMod 2) (ZMod 2) {i | level i = R},
      linearCombination (ZMod 2) (fun i => linearCombination (ZMod 2) (g (level i)) (c i)) a =
        linearCombination (ZMod 2) (g R) (linearCombination (ZMod 2) c a) := fun R a ha => by
    rw [linearCombination_apply, linearCombination_apply (ZMod 2) a, Finsupp.sum, Finsupp.sum,
      map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, show level i = R from ha hi]
  have hbal : ∀ R, ∀ a ∈ supported (ZMod 2) (ZMod 2) {i | level i = R},
      linearCombination (ZMod 2) c a ∈ P.balanced R := fun R a ha => by
    rw [linearCombination_apply, Finsupp.sum]
    refine sum_mem fun i hi => Submodule.smul_mem _ _ ?_
    have := h.mem_balanced i
    rwa [show level i = R from ha hi] at this
  refine ⟨fun i => linearCombination (ZMod 2) (g (level i)) (c i),
    fun i => P.coneDifferential_linearCombination hC hgd _ (h.mem_balanced i).2,
    fun i => hdeg _ _, fun i => ?_, fun R a ha ha0 => ?_, fun R v hv hd => ?_⟩
  · have key := P.coneU_linearCombination hC hgdeg hgd hg hg' (h.mem_balanced i)
    have hr := h.restrict i
    cases hi : down i with
    | none =>
      rw [hi] at hr
      have h0 : (c i).filter (· ∈ P.labels (level i - 1)) = 0 :=
        (filter_eq_zero_iff _ _).2 fun n hn => hr.1 n hn
      rw [h0, map_zero] at key
      exact key
    | some j =>
      rw [hi] at hr
      have hj := hr.2 j rfl
      have h0 : (c i).filter (· ∈ P.labels (level i - 1)) = c j := Finsupp.ext fun n => by
        by_cases hn : n ∈ P.labels (level i - 1)
        · rw [filter_apply_pos _ _ hn]
          exact hr.1 n hn
        · rw [filter_apply_neg _ _ hn, (h.mem_balanced j).1 n (by rwa [hj])]
      rw [h0, ← hj] at key
      exact key
  · rw [hlc R a ha] at ha0
    exact h.independent R a ha (P.eq_zero_of_mem_range hC hg hg' (hbal R a ha).1 ha0)
  · obtain ⟨f, hf, hvf⟩ := P.exists_balanced hC hgdeg hgd hg hg' hv hd
    obtain ⟨a, ha, rfl⟩ := h.span R f hf
    exact ⟨a, ha, by rwa [hlc R a ha]⟩

/-- **The homology of a cone over bare towers with a positive step.**  If the shifts are unbounded
above, the homology has a basis of classes of even degree, one for each element of a basis of the
balanced functions, and `U` acts by restricting these. -/
theorem exists_equiv_of_unbounded (hσ : ∀ R, ∃ n, R < P.σ n) (h : P.IsLevelBasis down level c) :
    ∃ Φ : coneHomology C hC s 1 ≃ₗ[(ZMod 2)[X]] Module.AEval' (lowering down),
      ∀ k x, x ∈ coneHomologyDegree C hC s 1 k ↔
        (Module.AEval'.of (lowering down)).symm (Φ x) ∈
          supported (ZMod 2) (ZMod 2) {i | 2 * level i = k} := by
  obtain ⟨z, hz, hzdeg, hzU, hind, hspan⟩ := P.exists_evenFamily hC h
  refine (exists_equiv_lowering (commute_coneU_coneDifferential C hC s 1)
    (isHomogeneous_coneDifferential hC s) down (fun i => 2 * level i) z hz hzdeg hzU
    (fun k a ha ha0 => ?_) fun k v hv hd => ?_).imp fun Φ hΦ => hΦ.2
  · obtain ⟨R, rfl⟩ | hk := em (∃ R, k = 2 * R)
    · exact hind R a (fun i hi => by
        have : 2 * level i = 2 * R := ha hi
        show level i = R
        omega) ha0
    · exact support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun i hi => hk
        ⟨level i, (show 2 * level i = k from ha hi).symm⟩)
  · rcases Int.even_or_odd' k with ⟨R, rfl | rfl⟩
    · obtain ⟨a, ha, hav⟩ := hspan R v hv hd
      exact ⟨a, fun i hi => congrArg (2 * ·) (show level i = R from ha hi), hav⟩
    · obtain ⟨n, hn⟩ := hσ (R + 1)
      obtain ⟨a, ha⟩ := P.exists_odd hC n (R := R + 1)
        (by rwa [show 2 * (R + 1) - 1 = 2 * R + 1 by ring]) hd
      refine ⟨0, zero_mem _, ?_⟩
      rwa [P.isSphereSeq.eq_zero _ (by omega), map_zero, smul_zero, sub_zero, ← sub_zero v,
        ← map_zero (linearCombination (ZMod 2) _)] at ha

/-- **The homology of a cone over bare towers with a negative step.**  If `m` is the greatest half
shift, the homology is the sum of a tower of odd degrees with its bottom in degree `2 m - 1` and of
the classes of even degree, one for each element of a basis of the balanced functions. -/
theorem exists_equiv_of_isGreatest {m : ℤ} (hm : IsGreatest (Set.range P.σ) m)
    (h : P.IsLevelBasis down level c) :
    ∃ Φ : coneHomology C hC s 1 ≃ₗ[(ZMod 2)[X]]
        Module.AEval' (lowering (Sum.elim (fun k : ℕ => k.ppred.map Sum.inl)
          fun i => (down i).map Sum.inr)),
      ∀ k x, x ∈ coneHomologyDegree C hC s 1 k ↔
        (Module.AEval'.of (lowering (Sum.elim (fun k : ℕ => k.ppred.map Sum.inl)
          fun i => (down i).map Sum.inr))).symm (Φ x) ∈ supported (ZMod 2) (ZMod 2)
            {i | Sum.elim (fun n : ℕ => 2 * (m + n) - 1) (fun i => 2 * level i) i = k} := by
  obtain ⟨z, hz, hzdeg, hzU, hind, hspan⟩ := P.exists_evenFamily hC h
  obtain ⟨⟨n₀, hn₀⟩, hmax⟩ := hm
  have hle : ∀ n, P.σ n ≤ m := fun n => hmax ⟨n, rfl⟩
  set y : ℤ → (ConeBasis C s →₀ ZMod 2) := fun R => coneInclB C s n₀ (P.b (R - m)) with hy
  have hyU : ∀ R, coneU C s (y (R + 1)) = y R := fun R => by
    rw [hy]
    simp only [coneU_inclB]
    rw [show R + 1 - m = R - m + 1 by ring]
    exact congrArg _ (P.isSphereSeq.U_eq _)
  refine (exists_equiv_lowering (commute_coneU_coneDifferential C hC s 1)
    (isHomogeneous_coneDifferential hC s) _
    (Sum.elim (fun n : ℕ => 2 * (m + n) - 1) fun i => 2 * level i)
    (Sum.elim (fun n : ℕ => y (m + n)) z) ?_ ?_ ?_
    (fun k a ha ha0 => ?_) fun k v hv hd => ?_).imp fun Φ hΦ => hΦ.2
  · rintro (n | i)
    · exact (coneDifferential_inclB C hC s 1 n₀ _).trans
        ((congrArg _ (P.isSphereSeq.d_eq _)).trans (map_zero _))
    · exact hz i
  · rintro (n | i)
    · exact inclB_mem_deg n₀ (P.isSphereSeq.mem_deg _)
        (by rw [P.coneShift_eq, hn₀, Sum.elim_inl]; ring)
    · exact hzdeg i
  · rintro (n | i)
    · cases n with
      | zero =>
        have h0 : coneU C s (y (m + (0 : ℕ))) = 0 := by
          rw [Nat.cast_zero, add_zero, ← sub_add_cancel m 1, hyU, hy]
          simp only
          rw [P.isSphereSeq.eq_zero _ (by omega), map_zero]
        show coneU C s (y (m + (0 : ℕ))) - 0 ∈ _
        rw [h0, sub_zero]
        exact zero_mem _
      | succ n =>
        show coneU C s (y (m + (n + 1 : ℕ))) - y (m + n) ∈ _
        rw [Nat.cast_succ, ← add_assoc, hyU, sub_self]
        exact zero_mem _
    · have := hzU i
      cases hi : down i <;> simpa [hi] using this
  · rcases Int.even_or_odd' k with ⟨R, rfl | rfl⟩
    · have hsub : (a.support : Set (ℕ ⊕ I)) ⊆ Set.range Sum.inr := by
        rintro (n | i) hi
        · have : 2 * (m + n) - 1 = 2 * R := ha hi
          omega
        · exact ⟨i, rfl⟩
      rw [← mapDomain_comapDomain _ Sum.inr_injective a hsub] at ha0 ⊢
      rw [linearCombination_mapDomain] at ha0
      rw [hind R _ (fun i hi => ?_) ha0, mapDomain_zero]
      have h1 : Sum.inr i ∈ a.support := by
        rw [Finset.mem_coe, mem_support_iff, comapDomain_apply] at hi
        exact mem_support_iff.2 hi
      have : 2 * level i = 2 * R := ha h1
      show level i = R
      omega
    · by_contra hne
      obtain ⟨i, hi⟩ := support_nonempty_iff.2 hne
      rcases i with n | i
      swap
      · have : 2 * level i = 2 * R + 1 := ha hi
        omega
      have hn : 2 * (m + n) - 1 = 2 * R + 1 := ha hi
      have ha1 : a = single (Sum.inl n) 1 := by
        refine Finsupp.ext fun j => ?_
        rcases eq_or_ne j (Sum.inl n) with rfl | hj
        · rw [single_eq_same]
          exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (mem_support_iff.1 hi)
        · rw [single_eq_of_ne hj]
          by_contra hj0
          have hj1 := ha (mem_support_iff.2 hj0)
          rcases j with n' | i
          · have : 2 * (m + n') - 1 = 2 * R + 1 := hj1
            exact hj (congrArg Sum.inl (by omega))
          · have : 2 * level i = 2 * R + 1 := hj1
            omega
      rw [ha1, linearCombination_single, one_smul] at ha0
      refine P.inclB_notMem_range hC (R := m + n) (fun l => (hle l).trans (by omega)) n₀ ?_
      rw [hn₀]
      exact ha0
  · rcases Int.even_or_odd' k with ⟨R, rfl | rfl⟩
    · obtain ⟨a, ha, hav⟩ := hspan R v hv hd
      refine ⟨a.mapDomain Sum.inr, fun i hi => ?_, ?_⟩
      · classical
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (mapDomain_support hi)
        exact congrArg (2 * ·) (show level j = R from ha hj)
      · rw [linearCombination_mapDomain]
        exact hav
    · obtain ⟨a, ha⟩ := P.exists_odd hC n₀ (R := R + 1)
        (by rwa [show 2 * (R + 1) - 1 = 2 * R + 1 by ring]) hd
      rw [hn₀] at ha
      rcases lt_or_ge (R + 1) m with hlt | hge
      · refine ⟨0, zero_mem _, ?_⟩
        rwa [P.isSphereSeq.eq_zero _ (by omega), map_zero, smul_zero, sub_zero, ← sub_zero v,
          ← map_zero (linearCombination (ZMod 2) _)] at ha
      · refine ⟨single (Sum.inl (R + 1 - m).toNat) a, single_mem_supported _ _ ?_, ?_⟩
        · show 2 * (m + ((R + 1 - m).toNat : ℤ)) - 1 = 2 * R + 1
          omega
        · rw [linearCombination_single]
          convert ha using 4
          rw [Sum.elim_inl, hy]
          simp only
          rw [show m + ((R + 1 - m).toNat : ℤ) = R + 1 by omega]

include hC in
/-- **A cone that is one tower.**  If the shifts are unbounded above and the labels of every level,
of which there are finitely many, from the level `r` on, are all joined to one label `n₀`, the
homology is the tower `T⁺` with its bottom in degree `2 r`. -/
theorem exists_equiv_tower (hσ : ∀ R, ∃ n, R < P.σ n) (hfin : ∀ R, (P.labels R).Finite) {r n₀ : ℤ}
    (hr : ∀ R, ∀ n ∈ P.labels R, r ≤ R) (hmem : n₀ ∈ P.labels r)
    (hup : ∀ R n, n₀ ≤ n → n + 1 ∈ P.labels R → P.σ (n + 1) ≤ R)
    (hdown : ∀ R n, n < n₀ → n ∈ P.labels R → P.σ (n + 1) ≤ R) :
    ∃ Φ : coneHomology C hC s 1 ≃ₗ[(ZMod 2)[X]] Module.AEval' (lowering Nat.ppred),
      ∀ k x, x ∈ coneHomologyDegree C hC s 1 k ↔ (Module.AEval'.of _).symm (Φ x) ∈
        supported (ZMod 2) (ZMod 2) {n : ℕ | 2 * (r + n) = k} := by
  classical
  have hmono : ∀ {R R'}, R ≤ R' → P.labels R ⊆ P.labels R' := fun h n hn =>
    (show _ ≤ _ from hn).trans (sub_le_sub_right h _)
  have hind : ∀ (k : ℕ) (n : ℤ), indicator (hfin (r + k)).toFinset (fun _ _ => (1 : ZMod 2)) n =
      if n ∈ P.labels (r + k) then 1 else 0 := fun k n => by
    simp [indicator_apply]
  refine P.exists_equiv_of_unbounded hC hσ (down := Nat.ppred) (level := fun k => r + k)
    (c := fun k => indicator (hfin (r + k)).toFinset fun _ _ => 1)
    ⟨fun k => ⟨fun n hn => ?_, fun n hn => ?_⟩, fun k => ?_, fun R a ha h0 => ?_, fun R f hf => ?_⟩
  · rw [hind, if_neg hn]
  · obtain ⟨h1, h2⟩ := P.mem_labels_of_le hC hn
    rw [hind, hind, if_pos h1, if_pos h2]
  · cases k with
    | zero =>
      refine ⟨fun n hn => ?_, fun j hj => by simp at hj⟩
      have := hr _ n hn
      push_cast at this
      omega
    | succ k =>
      have e : r + (k + 1 : ℕ) - 1 = r + k := by push_cast; ring
      refine ⟨fun n hn => ?_, fun j hj => ?_⟩
      · simp only [Nat.ppred_succ, Option.elim_some]
        rw [hind, hind, if_pos (hmono (by omega) hn), if_pos (e ▸ hn)]
      · obtain rfl := Option.some.inj hj
        exact e.symm
  · refine Finsupp.ext fun k => ?_
    by_contra hk
    obtain rfl : r + (k : ℤ) = R := ha (mem_support_iff.2 hk)
    have hsupp : a = single k (a k) := Finsupp.ext fun j => by
      rcases eq_or_ne j k with rfl | hj
      · rw [single_eq_same]
      · rw [single_eq_of_ne hj]
        by_contra hj'
        have : r + (j : ℤ) = r + k := ha (mem_support_iff.2 hj')
        omega
    rw [hsupp, linearCombination_single] at h0
    have := DFunLike.congr_fun h0 n₀
    rw [Finsupp.smul_apply, hind, if_pos (hmono (by omega) hmem), smul_eq_mul, mul_one] at this
    exact hk this
  · by_cases hR : r ≤ R
    · obtain ⟨k, rfl⟩ := Int.le.dest hR
      refine ⟨single k (f n₀), single_mem_supported _ _ rfl, Finsupp.ext fun n => ?_⟩
      rw [linearCombination_single, Finsupp.smul_apply, hind]
      split_ifs with hn
      · rw [smul_eq_mul, mul_one]
        exact P.eq_of_mem_balanced hC (hup _) (hdown _) hf hn
      · rw [smul_zero, hf.1 n hn]
    · refine ⟨0, zero_mem _, Finsupp.ext fun n => ?_⟩
      rw [map_zero, Finsupp.zero_apply]
      exact hf.1 n fun hn => hR (hr R n hn)

end TowerCone

end FurtherTheory.SurgeryCone
