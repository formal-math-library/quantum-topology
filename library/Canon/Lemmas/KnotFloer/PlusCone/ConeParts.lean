/-
The components of the chains of a surgery cone with consecutive labels.
-/
import Canon.Lemmas.KnotFloer.PlusCone.TowerLift
import Canon.Lemmas.KnotFloer.SurgeryFormula.FlipChange
import Canon.Lemmas.FloerAnalysis.Flavours.HomologyExact

/-!
# The components of a cone

A chain of the cone `⊕ₙ A⁺_{s n} → ⊕ₙ B⁺` is the sum of its components in the copies.  The
component of a boundary in a copy of `A⁺` is a boundary there, and a cycle all of whose components
in the `A⁺` are boundaries is homologous to one with none.

## Main definitions

* `KnotFloer.PlusCone.readA`, `readB`: the components.
* `KnotFloer.PlusCone.towerDegrees`: the degrees in which a graded module over `R[U]` has classes
  that are images of arbitrarily high powers of `U`.

## Main results

* `KnotFloer.PlusCone.exists_homologous_readA_eq_zero`: clearing the components in the `A⁺`.
* `KnotFloer.PlusCone.towerDegrees_equiv`: they move with the degree of an equivalence.
* `KnotFloer.PlusCone.mem_towerDegrees_cone`: the degrees in terms of cycles.
-/

noncomputable section

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology
open scoped Polynomial

namespace KnotFloer.PlusCone

open SurgeryFormula

variable {G : Type*} (C : KnotComplex G) (s : ℤ → ℤ)

/-- The component in the copy of `A⁺` with the label `n`. -/
def readA (n : ℤ) : (ConeBasis C s →₀ ZMod 2) →ₗ[ZMod 2] (aComplex C (s n)).Chain :=
  lcomapDomain (fun p => Sum.inl ⟨n, p⟩) fun p q h => by simpa using h

/-- The component in the copy of `B⁺` with the label `n`. -/
def readB (n : ℤ) : (ConeBasis C s →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain :=
  lcomapDomain (fun p => Sum.inr (n, p)) fun p q h => by simpa using h

/-- The part of degree `k` of the chains of the cone with consecutive labels. -/
abbrev coneDeg (k : ℤ) : Submodule (ZMod 2) (ConeBasis C s →₀ ZMod 2) :=
  supported (ZMod 2) (ZMod 2) {x | coneGrading C s 1 x = k}

variable {C s}

/-- The coefficients of a component in a copy of `A⁺`. -/
theorem readA_apply (n : ℤ) (z : ConeBasis C s →₀ ZMod 2) (p : (aComplex C (s n)).basis) :
    readA C s n z p = z (Sum.inl ⟨n, p⟩) :=
  rfl

/-- The coefficients of a component in a copy of `B⁺`. -/
theorem readB_apply (n : ℤ) (z : ConeBasis C s →₀ ZMod 2) (p : (bComplex C).basis) :
    readB C s n z p = z (Sum.inr (n, p)) :=
  rfl

/-- The component of an included chain in its own copy of `A⁺`. -/
theorem readA_inclA (n : ℤ) (v : (aComplex C (s n)).Chain) :
    readA C s n (coneInclA C s n v) = v :=
  Finsupp.ext fun p => mapDomain_apply (fun p q h => by simpa using h) v p

/-- The component of an included chain in another copy of `A⁺`. -/
theorem readA_inclA_ne {n m : ℤ} (h : n ≠ m) (v : (aComplex C (s n)).Chain) :
    readA C s m (coneInclA C s n v) = 0 :=
  Finsupp.ext fun p => mapDomain_of_notMem_range v _ (by
    rintro ⟨q, hq⟩
    simp only [Sum.inl.injEq, Sigma.mk.injEq] at hq
    exact h hq.1)

/-- An included chain of `B⁺` has no component in the copies of `A⁺`. -/
theorem readA_inclB (n m : ℤ) (v : (bComplex C).Chain) :
    readA C s m (coneInclB C s n v) = 0 :=
  Finsupp.ext fun p => mapDomain_of_notMem_range v _ (by
    rintro ⟨q, hq⟩
    simp at hq)

/-- An included chain of `A⁺` has no component in the copies of `B⁺`. -/
theorem readB_inclA (n m : ℤ) (v : (aComplex C (s n)).Chain) :
    readB C s m (coneInclA C s n v) = 0 :=
  Finsupp.ext fun p => mapDomain_of_notMem_range v _ (by
    rintro ⟨q, hq⟩
    simp at hq)

/-- The component of an included chain in its own copy of `B⁺`. -/
theorem readB_inclB (n : ℤ) (v : (bComplex C).Chain) :
    readB C s n (coneInclB C s n v) = v :=
  Finsupp.ext fun p => mapDomain_apply (fun p q h => by simpa using h) v p

/-- The component of an included chain in another copy of `B⁺`. -/
theorem readB_inclB_ne {n m : ℤ} (h : n ≠ m) (v : (bComplex C).Chain) :
    readB C s m (coneInclB C s n v) = 0 :=
  Finsupp.ext fun p => mapDomain_of_notMem_range v _ (by
    rintro ⟨q, hq⟩
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hq
    exact h hq.1)

variable (hC : HasFlipEquivalence C)

/-- The component of a boundary in a copy of `A⁺`. -/
theorem readA_differential (m : ℤ) (z : ConeBasis C s →₀ ZMod 2) :
    readA C s m (coneDifferential C hC s 1 z) = (aTower C (s m)).d (readA C s m z) := by
  refine LinearMap.congr_fun (f := readA C s m ∘ₗ coneDifferential C hC s 1)
    (g := (aTower C (s m)).d ∘ₗ readA C s m) (cone_hom_ext C s (fun n v => ?_) fun n v => ?_) z
  · simp only [LinearMap.comp_apply, coneDifferential_inclA, map_add, readA_inclB, add_zero]
    rcases eq_or_ne n m with rfl | h
    · rw [readA_inclA, readA_inclA]
      rfl
    · rw [readA_inclA_ne h, readA_inclA_ne h, map_zero]
  · simp only [LinearMap.comp_apply, coneDifferential_inclB, readA_inclB]
    exact ((congrArg (aTower C (s m)).d (readA_inclB n m v)).trans (map_zero _)).symm

/-- The component of a boundary in a copy of `B⁺`. -/
theorem readB_differential (m : ℤ) (z : ConeBasis C s →₀ ZMod 2) :
    readB C s (m + 1) (coneDifferential C hC s 1 z) = (columnTower C).d (readB C s (m + 1) z) +
      (verticalMap C (s (m + 1))).1 (readA C s (m + 1) z) +
      (horizontalMap C (s m) hC).1 (readA C s m z) := by
  refine LinearMap.congr_fun (f := readB C s (m + 1) ∘ₗ coneDifferential C hC s 1)
    (g := (columnTower C).d ∘ₗ readB C s (m + 1) +
      (verticalMap C (s (m + 1))).1 ∘ₗ readA C s (m + 1) +
      (horizontalMap C (s m) hC).1 ∘ₗ readA C s m) (cone_hom_ext C s (fun n v => ?_) fun n v => ?_) z
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, coneDifferential_inclA, map_add,
      readB_inclA, zero_add]
    rw [show (columnTower C).d (readB C s (m + 1) (coneInclA C s n v)) = (0 : (bComplex C).Chain)
      from (congrArg (columnTower C).d (readB_inclA n (m + 1) v)).trans (map_zero _), zero_add]
    rcases eq_or_ne n (m + 1) with rfl | h
    · rw [readB_inclB, readB_inclB_ne (by omega), readA_inclA, readA_inclA_ne (by omega), map_zero]
    rcases eq_or_ne n m with rfl | h'
    · rw [readB_inclB_ne h, readB_inclB, readA_inclA, readA_inclA_ne h, map_zero]
    · rw [readB_inclB_ne h, readB_inclB_ne (by omega), readA_inclA_ne h, readA_inclA_ne h',
        map_zero, map_zero]
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, coneDifferential_inclB, readA_inclB,
      map_zero, add_zero]
    rcases eq_or_ne n (m + 1) with rfl | h
    · rw [readB_inclB, readB_inclB]
      rfl
    · rw [readB_inclB_ne h, readB_inclB_ne h, map_zero]

/-- The component of `U ^ N` of a chain in a copy of `A⁺`. -/
theorem readA_pow_U (m : ℤ) (N : ℕ) (z : ConeBasis C s →₀ ZMod 2) :
    readA C s m ((coneU C s ^ N) z) = ((aTower C (s m)).U ^ N) (readA C s m z) := by
  have h : ∀ z, readA C s m (coneU C s z) = (aTower C (s m)).U (readA C s m z) :=
    LinearMap.congr_fun (f := readA C s m ∘ₗ coneU C s) (g := (aTower C (s m)).U ∘ₗ readA C s m)
      (cone_hom_ext C s (fun n v => by
        simp only [LinearMap.comp_apply, coneU_inclA]
        rcases eq_or_ne n m with rfl | h
        · rw [readA_inclA, readA_inclA]
          rfl
        · rw [readA_inclA_ne h, readA_inclA_ne h, map_zero])
        fun n v => by
          simp only [LinearMap.comp_apply, coneU_inclB, readA_inclB]
          exact ((congrArg (aTower C (s m)).U (readA_inclB n m v)).trans (map_zero _)).symm)
  induction N generalizing z with
  | zero => simp
  | succ N ih => rw [pow_succ, Module.End.mul_apply, ih, h, ← Module.End.mul_apply, ← pow_succ]

/-- A power of `U` of an included chain of `B⁺`. -/
theorem pow_U_inclB (m : ℤ) (N : ℕ) (v : (bComplex C).Chain) :
    (coneU C s ^ N) (coneInclB C s m v) = coneInclB C s m (((columnTower C).U ^ N) v) := by
  induction N generalizing v with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, Module.End.mul_apply, coneU_inclB, ih, pow_succ, Module.End.mul_apply]
    rfl

/-- A boundary of `B⁺` is a boundary of the cone in every copy. -/
theorem inclB_mem_range (n : ℤ) {v : (bComplex C).Chain}
    (hv : v ∈ LinearMap.range (columnTower C).d) :
    coneInclB C s n v ∈ LinearMap.range (coneDifferential C hC s 1) := by
  obtain ⟨w, rfl⟩ := hv
  exact ⟨coneInclB C s n w, coneDifferential_inclB C hC s 1 n w⟩

/-- The component in a copy of `A⁺` of a chain of one degree. -/
theorem readA_mem_deg {k : ℤ} (n : ℤ) {z : ConeBasis C s →₀ ZMod 2} (hz : z ∈ coneDeg C s k) :
    readA C s n z ∈ (aTower C (s n)).deg (k - coneShift s 1 n) := by
  intro p hp
  have h₀ : coneGrading C s 1 (Sum.inl ⟨n, p⟩) = k :=
    hz (mem_support_iff.2 (show z (Sum.inl ⟨n, p⟩) ≠ 0 from (mem_support_iff (f := readA C s n z)).1 hp))
  rw [coneGrading_one_inl] at h₀
  have h : (aComplex C (s n)).grading p + coneShift s 1 n = k := h₀
  exact eq_sub_of_add_eq h

/-- The component in a copy of `B⁺` of a chain of one degree. -/
theorem readB_mem_deg {k : ℤ} (n : ℤ) {z : ConeBasis C s →₀ ZMod 2} (hz : z ∈ coneDeg C s k) :
    readB C s n z ∈ (columnTower C).deg (k + 1 - coneShift s 1 n) := by
  intro p hp
  have h₀ : coneGrading C s 1 (Sum.inr (n, p)) = k :=
    hz (mem_support_iff.2 (show z (Sum.inr (n, p)) ≠ 0 from (mem_support_iff (f := readB C s n z)).1 hp))
  rw [coneGrading_one_inr] at h₀
  have h : (bComplex C).grading p + coneShift s 1 n - 1 = k := h₀
  show (bComplex C).grading p = k + 1 - coneShift s 1 n
  omega

/-- An included chain of `A⁺` of one degree. -/
theorem inclA_mem_deg {j k : ℤ} (n : ℤ) {v : (aComplex C (s n)).Chain}
    (hv : v ∈ (aTower C (s n)).deg j) (h : j + coneShift s 1 n = k) :
    coneInclA C s n v ∈ coneDeg C s k := by
  classical
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
  have : (aComplex C (s n)).grading p = j := hv hp
  show coneGrading C s 1 (Sum.inl ⟨n, p⟩) = k
  rw [coneGrading_one_inl]
  show (aComplex C (s n)).grading p + coneShift s 1 n = k
  omega

/-- An included chain of `B⁺` of one degree. -/
theorem inclB_mem_deg {j k : ℤ} (n : ℤ) {v : (bComplex C).Chain}
    (hv : v ∈ (columnTower C).deg j) (h : j + coneShift s 1 n - 1 = k) :
    coneInclB C s n v ∈ coneDeg C s k := by
  classical
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
  have : (bComplex C).grading p = j := hv hp
  show coneGrading C s 1 (Sum.inr (n, p)) = k
  rw [coneGrading_one_inr]
  show (bComplex C).grading p + coneShift s 1 n - 1 = k
  omega

/-- A chain lives over finitely many labels and is the sum of its components there. -/
theorem exists_labels (z : ConeBasis C s →₀ ZMod 2) :
    ∃ S : Finset ℤ, (∀ n ∉ S, readA C s n z = 0 ∧ readB C s n z = 0) ∧
      z = ∑ n ∈ S, (coneInclA C s n (readA C s n z) + coneInclB C s n (readB C s n z)) := by
  classical
  refine ⟨z.support.image (Sum.elim (·.1) (·.1)), fun n hn => ⟨Finsupp.ext fun p => ?_,
    Finsupp.ext fun p => ?_⟩, Finsupp.ext fun x => ?_⟩
  · rw [readA_apply, Finsupp.coe_zero, Pi.zero_apply]
    exact notMem_support_iff.1 fun h => hn (Finset.mem_image.2 ⟨_, h, rfl⟩)
  · rw [readB_apply, Finsupp.coe_zero, Pi.zero_apply]
    exact notMem_support_iff.1 fun h => hn (Finset.mem_image.2 ⟨_, h, rfl⟩)
  rw [Finsupp.finsetSum_apply]
  rcases x with ⟨n, p⟩ | ⟨n, p⟩
  · refine Eq.symm ((Finset.sum_eq_single n (fun m _ hm => ?_) fun hn => ?_).trans ?_)
    · rw [Finsupp.add_apply, ← readA_apply, ← readA_apply, readA_inclA_ne hm, readA_inclB]
      simp
    · rw [Finsupp.add_apply, ← readA_apply, ← readA_apply, readA_inclA, readA_inclB]
      simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero]
      exact notMem_support_iff.1 fun h => hn (Finset.mem_image.2
        ⟨Sum.inl ⟨n, p⟩, mem_support_iff.2 (show z (Sum.inl ⟨n, p⟩) ≠ 0 from (mem_support_iff (f := readA C s n z)).1 h), rfl⟩)
    · rw [Finsupp.add_apply, ← readA_apply, ← readA_apply, readA_inclA, readA_inclB]
      simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero]
      rfl
  · refine Eq.symm ((Finset.sum_eq_single n (fun m _ hm => ?_) fun hn => ?_).trans ?_)
    · rw [Finsupp.add_apply, ← readB_apply, ← readB_apply, readB_inclB_ne hm, readB_inclA]
      simp
    · rw [Finsupp.add_apply, ← readB_apply, ← readB_apply, readB_inclB, readB_inclA]
      simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add]
      exact notMem_support_iff.1 fun h => hn (Finset.mem_image.2
        ⟨Sum.inr (n, p), mem_support_iff.2 (show z (Sum.inr (n, p)) ≠ 0 from (mem_support_iff (f := readB C s n z)).1 h), rfl⟩)
    · rw [Finsupp.add_apply, ← readB_apply, ← readB_apply, readB_inclB, readB_inclA]
      simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add]
      rfl

/-- A chain of degree `k` whose components in the copies of `A⁺` are boundaries differs by a
boundary from one of degree `k` without such components. -/
theorem exists_homologous_readA_eq_zero {k : ℤ} {z : ConeBasis C s →₀ ZMod 2}
    (hz : z ∈ coneDeg C s k)
    (hA : ∀ n, readA C s n z ∈ LinearMap.range (aTower C (s n)).d) :
    ∃ z' ∈ coneDeg C s k, z - z' ∈ LinearMap.range (coneDifferential C hC s 1) ∧
      ∀ n, readA C s n z' = 0 := by
  classical
  obtain ⟨S, hS, -⟩ := exists_labels z
  choose y hy hyz using fun n => (aTower C (s n)).exists_preimage_deg (readA_mem_deg n hz) (hA n)
  set w := ∑ n ∈ S, coneInclA C s n (y n)
  have hw : w ∈ coneDeg C s (k + 1) :=
    sum_mem fun n _ => inclA_mem_deg n (hy n) (by ring)
  refine ⟨z - coneDifferential C hC s 1 w, sub_mem hz ?_, ⟨w, by rw [sub_sub_cancel]⟩, fun m => ?_⟩
  · have h := apply_mem_supported (isHomogeneous_coneDifferential hC s) hw
    rwa [add_neg_cancel_right] at h
  · have hr : readA C s m w = if m ∈ S then y m else 0 := by
      simp only [w, map_sum]
      split_ifs with h
      · rw [Finset.sum_eq_single_of_mem m h fun n _ hn => readA_inclA_ne hn _, readA_inclA]
      · exact Finset.sum_eq_zero fun n hn => readA_inclA_ne (fun he : n = m => h (he ▸ hn)) _
    rw [map_sub, readA_differential, hr]
    split_ifs with h
    · rw [hyz, sub_self]
    · rw [(hS m h).1, map_zero, sub_zero]

variable {H : Type*} [AddCommGroup H] {R : Type*} [CommRing R] [Module R[X] H]

/-- The degrees `k` in which a graded module over `R[U]` has, for every `N`, a non-zero class that
is `U ^ N` times a class of degree `k + 2 N`. -/
def towerDegrees (R : Type*) [CommRing R] [Module R[X] H] (pieces : ℤ → AddSubgroup H) : Set ℤ :=
  {k | ∀ N : ℕ, ∃ g ∈ pieces (k + 2 * N), (Polynomial.X ^ N : R[X]) • g ≠ 0}

/-- An equivalence of graded modules of degree `t` moves the tower degrees by `t`. -/
theorem towerDegrees_equiv {V W : Type*} [AddCommGroup V] [Module R[X] V] [AddCommGroup W]
    [Module R[X] W] {P : ℤ → AddSubgroup V} {Q : ℤ → AddSubgroup W} (φ : V ≃ₗ[R[X]] W) (t : ℤ)
    (h : ∀ k v, v ∈ P k ↔ φ v ∈ Q (k + t)) (k : ℤ) :
    k + t ∈ towerDegrees R Q ↔ k ∈ towerDegrees R P := by
  refine ⟨fun hk N => ?_, fun hk N => ?_⟩
  · obtain ⟨g, hg, hne⟩ := hk N
    refine ⟨φ.symm g, (h _ _).2 ?_, fun h0 => hne ?_⟩
    · rwa [φ.apply_symm_apply, show k + 2 * (N : ℤ) + t = k + t + 2 * N by ring]
    · rw [← φ.apply_symm_apply g, ← map_smul, h0, map_zero]
  · obtain ⟨g, hg, hne⟩ := hk N
    refine ⟨φ g, ?_, fun h0 => hne (φ.injective (by rw [map_smul, h0, map_zero]))⟩
    rw [show k + t + 2 * (N : ℤ) = k + 2 * N + t by ring]
    exact (h _ _).1 hg

/-- The tower degrees of the homology of a cone, in terms of cycles. -/
theorem mem_towerDegrees_cone {k : ℤ} :
    k ∈ towerDegrees (ZMod 2) (coneHomologyDegree C hC s 1) ↔ ∀ N : ℕ, ∃ f ∈ coneDeg C s (k + 2 * N),
      coneDifferential C hC s 1 f = 0 ∧
      (coneU C s ^ N) f ∉ LinearMap.range (coneDifferential C hC s 1) := by
  have hc := commute_coneU_coneDifferential C hC s 1
  refine ⟨fun h N => ?_, fun h N => ?_⟩
  · obtain ⟨g, hg, hne⟩ := h N
    obtain ⟨f, hf, hfs, rfl⟩ := exists_of_mem_piece hc hg
    exact ⟨f, hfs, hf, fun hr => hne ((pow_smul_cycleClass hc f hf N).trans
      ((cycleClass_eq_zero hc).2 hr))⟩
  · obtain ⟨f, hfs, hf, hne⟩ := h N
    exact ⟨cycleClass hc f hf, cycleClass_mem_piece hc hfs, fun hz => hne
      ((cycleClass_eq_zero hc).1 ((pow_smul_cycleClass hc f hf N).symm.trans hz))⟩

end KnotFloer.PlusCone
