/-
Lemmas for the first Klein–Maskit combination theorem.
-/
import Mathlib.GroupTheory.PushoutI
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Connected.Clopen

/-!
# Combining two groups along a pair of closed sets

Let a topological group act on a preconnected space, let two closed proper subsets `B 0`,
`B 1` cover the space, and let subgroups `A 0`, `A 1` contain a subgroup `H` that
preserves both sets, such that every element of `A i` outside `H` moves `B i` off itself.
Then the canonical map from the amalgam of the `A i` over `H` is injective, and the group they
generate meets a neighbourhood of the identity in `H` alone.  In particular it is discrete if
`H` is.
-/

open Monoid Monoid.PushoutI Function Set Topology

namespace KleinMaskitCombination

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
  {H : Subgroup G} {A : Fin 2 → Subgroup G} {B : Fin 2 → Set X}

/-- The hypotheses of the combination theorem, for abstract closed sets. -/
structure IsCombinationPair (H : Subgroup G) (A : Fin 2 → Subgroup G) (B : Fin 2 → Set X) :
    Prop where
  le : ∀ i, H ≤ A i
  isClosed : ∀ i, IsClosed (B i)
  mem_or_mem : ∀ x, x ∈ B 0 ∨ x ∈ B 1
  ne_univ : ∀ i, B i ≠ univ
  smul_mem : ∀ i, ∀ h ∈ H, ∀ x ∈ B i, h • x ∈ B i
  smul_notMem : ∀ i, ∀ g ∈ A i, g ∉ H → ∀ x ∈ B i, g • x ∉ B i

/-- An element maps one of the sets into a translate of `B j` by a letter of `A j` outside
`H`. -/
def Moves (H : Subgroup G) (A : Fin 2 → Subgroup G) (B : Fin 2 → Set X) (j : Fin 2) (g : G) : Prop :=
  ∃ i, ∃ a ∈ A j, a ∉ H ∧ ∀ x ∈ B i, a⁻¹ • g • x ∈ B j

/-- Of two distinct indices in `Fin 2` each is the other's reverse. -/
theorem eq_rev_of_ne {i j : Fin 2} (h : i ≠ j) : i = j.rev := by
  rw [Fin.ext_iff, Fin.val_rev]; omega

namespace IsCombinationPair

variable (hP : IsCombinationPair H A B)
include hP

/-- A point outside one of the sets lies in the other. -/
theorem mem_not (j : Fin 2) {x : X} (hx : x ∉ B j) : x ∈ B j.rev := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals rcases hP.mem_or_mem x with h | h <;> simp_all

/-- Both sets are nonempty. -/
theorem nonempty (j : Fin 2) : (B j).Nonempty := by
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).mp (hP.ne_univ j.rev)
  exact ⟨x, by simpa using hP.mem_not _ hx⟩

/-- A letter of `A j` outside `H` maps `B j` into the complement of `B j`. -/
theorem notMem_of_inv_smul_mem {j : Fin 2} {a : G} (ha : a ∈ A j) (haH : a ∉ H) {y : X}
    (hy : a⁻¹ • y ∈ B j) : y ∉ B j := by
  simpa using hP.smul_notMem j a ha haH _ hy

/-- Two translates of `B j` by letters of `A j` that meet are equal. -/
theorem inv_smul_mem_congr {j : Fin 2} {a b : G} (ha : a ∈ A j) (hb : b ∈ A j) {y z : X}
    (hay : a⁻¹ • y ∈ B j) (hby : b⁻¹ • y ∈ B j) (hz : a⁻¹ • z ∈ B j) : b⁻¹ • z ∈ B j := by
  have hc : b⁻¹ * a ∈ A j := mul_mem (inv_mem hb) ha
  by_cases hH : b⁻¹ * a ∈ H
  · simpa [mul_smul] using hP.smul_mem j _ hH _ hz
  · exact absurd hby (by simpa [mul_smul] using hP.smul_notMem j _ hc hH _ hay)

/-- Left multiplication by an element of `H` does not change which set is moved. -/
theorem moves_base_mul {j : Fin 2} {g h : G} (hh : h ∈ H) (hg : Moves H A B j g) :
    Moves H A B j (h * g) := by
  obtain ⟨i, a, ha, haH, hmaps⟩ := hg
  refine ⟨i, h * a, mul_mem (hP.le j hh) ha,
    fun hc => haH (by simpa using mul_mem (inv_mem hh) hc), fun x hx => ?_⟩
  simpa [mul_smul] using hmaps x hx

/-- Multiplying by a letter from the other group gives an element moving into that side. -/
theorem moves_letter_mul {j : Fin 2} {g b : G} (hb : b ∈ A j.rev) (hbH : b ∉ H)
    (hg : Moves H A B j g) : Moves H A B j.rev (b * g) := by
  obtain ⟨i, a, ha, haH, hmaps⟩ := hg
  refine ⟨i, b, hb, hbH, fun x hx => ?_⟩
  simpa [mul_smul] using hP.mem_not j (hP.notMem_of_inv_smul_mem ha haH (hmaps x hx))

section

variable [ContinuousConstSMul G X] [PreconnectedSpace X]

/-- A translate of `B j` by a letter of `A j` is not the whole complement of `B j`. -/
theorem exists_notMem {j : Fin 2} {a : G} (ha : a ∈ A j) (haH : a ∉ H) :
    ∃ q, q ∉ B j ∧ a⁻¹ • q ∉ B j := by
  by_contra hcon
  push Not at hcon
  have hEq : (B j)ᶜ = (fun y => a⁻¹ • y) ⁻¹' B j :=
    Set.ext fun y => ⟨hcon y, hP.notMem_of_inv_smul_mem ha haH⟩
  have hopen : IsOpen (B j) := by
    rw [← isClosed_compl_iff, hEq]
    exact (hP.isClosed j).preimage (continuous_const_smul a⁻¹)
  rcases isClopen_iff.mp ⟨hP.isClosed j, hopen⟩ with h | h
  · exact (hP.nonempty j).ne_empty h
  · exact hP.ne_univ j h

/-- An element that moves one of the sets is not in `H`. -/
theorem notMem_of_moves {j : Fin 2} {g : G} (hg : Moves H A B j g) : g ∉ H := by
  intro hgH
  obtain ⟨i, a, ha, haH, hmaps⟩ := hg
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨x, hx⟩ := hP.nonempty i
    exact hP.notMem_of_inv_smul_mem ha haH (hmaps x hx) (hP.smul_mem i g hgH x hx)
  · obtain ⟨q, hq, hq'⟩ := hP.exists_notMem ha haH
    obtain rfl : i = j.rev := eq_rev_of_ne hij
    exact hq' (by
      simpa using hmaps _ (hP.smul_mem _ g⁻¹ (inv_mem hgH) _ (hP.mem_not j hq)))

end

omit hP in
/-- The canonical map from the amalgam of the groups `A i` over `H` to the ambient group. -/
noncomputable def amalgamMap (hle : ∀ i, H ≤ A i) :
    PushoutI (fun i => Subgroup.inclusion (hle i)) →* G :=
  PushoutI.lift (fun i => (A i).subtype) H.subtype fun _ => rfl

omit hP in
/-- The amalgam map is the inclusion on each of the groups. -/
@[simp]
theorem amalgamMap_of (hle : ∀ i, H ≤ A i) (i : Fin 2) (g : A i) :
    amalgamMap hle (PushoutI.of i g) = g := by
  unfold amalgamMap
  erw [PushoutI.lift_of (φ := fun i => Subgroup.inclusion (hle i))]
  rfl

omit hP in
/-- The amalgam map is the inclusion on `H`. -/
@[simp]
theorem amalgamMap_base (hle : ∀ i, H ≤ A i) (h : H) :
    amalgamMap hle (PushoutI.base _ h) = h := by
  unfold amalgamMap
  erw [PushoutI.lift_base (φ := fun i => Subgroup.inclusion (hle i))]
  rfl

/-- A nonempty normal word maps to an element moving one of the sets; the empty one maps to
an element of `H`. -/
theorem prod_cases {d : NormalWord.Transversal fun i => Subgroup.inclusion (hP.le i)}
    (w : NormalWord d) :
    (w.toList = [] ∧ amalgamMap hP.le w.prod = w.head) ∨
      ∃ j, w.fstIdx = some j ∧ Moves H A B j (amalgamMap hP.le w.prod) := by
  classical
  induction w using NormalWord.consRecOn with
  | empty => exact Or.inl ⟨rfl, by simp⟩
  | cons i g w hmw hgn hgr hw ih =>
    right
    have hgH : (g : G) ∉ H := fun h => hgr ⟨⟨g, h⟩, Subtype.ext rfl⟩
    refine ⟨i, by simp [CoprodI.Word.fstIdx], ?_⟩
    rw [NormalWord.prod_cons, map_mul]
    rw [amalgamMap_of]
    rcases ih with ⟨-, hwp⟩ | ⟨j, hj, hmv⟩
    · refine ⟨i, g, g.2, hgH, fun x hx => ?_⟩
      simpa [hwp, hw] using hx
    · obtain rfl : i = j.rev := eq_rev_of_ne fun h => hmw (h ▸ hj)
      exact hP.moves_letter_mul g.2 hgH hmv
  | base h w hw ih =>
    rw [NormalWord.prod_smul, map_mul, amalgamMap_base, NormalWord.base_smul_eq_smul]
    rcases ih with ⟨hl, hwp⟩ | ⟨j, hj, hmv⟩
    · exact Or.inl ⟨hl, by simp [hwp, hw, NormalWord.base_smul_def']⟩
    · exact Or.inr ⟨j, hj, hP.moves_base_mul h.2 hmv⟩

/-- Every element of the generated group lies in `H` or moves one of the sets. -/
theorem mem_or_moves {g : G} (hg : g ∈ (amalgamMap hP.le).range) :
    g ∈ H ∨ ∃ j, Moves H A B j g := by
  classical
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨d⟩ := NormalWord.transversal_nonempty
    (fun i => Subgroup.inclusion (hP.le i)) fun i => Subgroup.inclusion_injective _
  obtain ⟨w, rfl⟩ := (NormalWord.equiv (d := d)).symm.surjective x
  rcases hP.prod_cases w with ⟨-, h⟩ | ⟨j, -, h⟩
  · exact Or.inl (h ▸ w.head.2)
  · exact Or.inr ⟨j, h⟩

/-- The image of the amalgam is the group generated by the `A i`. -/
theorem range_amalgamMap : (amalgamMap hP.le).range = ⨆ i, A i := by
  have hA : ∀ i, A i ≤ ⨆ i, A i := le_iSup A
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using PushoutI.induction_on with
    | of i g => simpa using hA i g.2
    | base h => simpa using hA 0 (hP.le 0 h.2)
    | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy
  · exact iSup_le fun i g hg => ⟨PushoutI.of _ ⟨g, hg⟩, amalgamMap_of _ _ _⟩

variable [ContinuousConstSMul G X] [PreconnectedSpace X]

/-- The map from the amalgam is injective. -/
theorem amalgamMap_injective : Injective (amalgamMap hP.le) := by
  classical
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨d⟩ := NormalWord.transversal_nonempty
    (fun i => Subgroup.inclusion (hP.le i)) fun i => Subgroup.inclusion_injective _
  obtain ⟨w, rfl⟩ := (NormalWord.equiv (d := d)).symm.surjective x
  change amalgamMap hP.le w.prod = 1 at hx
  rcases hP.prod_cases w with ⟨hl, hp⟩ | ⟨j, -, h⟩
  · have hh : w.head = 1 := Subtype.ext (by rw [← hp, hx]; simp)
    obtain rfl : w = NormalWord.empty := NormalWord.ext hh hl
    simp [NormalWord.equiv]
  · exact absurd (hx ▸ one_mem H) (hP.notMem_of_moves h)

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Near the identity the generated group consists of elements of `H` alone. -/
theorem exists_nhd_one (horbit : ∀ x : X, Continuous fun g : G => g • x) :
    ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ∀ g ∈ ⨆ i, A i, g ∈ U → g ∈ H := by
  choose p hp using fun j => (ne_univ_iff_exists_notMem _).mp (hP.ne_univ j)
  have hq : ∀ j, ∃ q, q ∉ B j ∧ ∀ a ∈ A j, a ∉ H → a⁻¹ • p j ∈ B j → a⁻¹ • q ∉ B j := by
    intro j
    by_cases hex : ∃ a ∈ A j, a ∉ H ∧ a⁻¹ • p j ∈ B j
    · obtain ⟨a, ha, haH, hap⟩ := hex
      obtain ⟨q, hq, hq'⟩ := hP.exists_notMem ha haH
      exact ⟨q, hq, fun b hb _ hbp hbq => hq' (hP.inv_smul_mem_congr hb ha hbp hap hbq)⟩
    · exact ⟨p j, hp j, fun a ha haH hap => absurd ⟨a, ha, haH, hap⟩ hex⟩
  choose q hq hq' using hq
  refine ⟨⋂ j, ((fun g : G => g • p j) ⁻¹' (B j)ᶜ) ∩
    (((fun g : G => g⁻¹ • p j) ⁻¹' (B j)ᶜ) ∩ ((fun g : G => g⁻¹ • q j) ⁻¹' (B j)ᶜ)),
    isOpen_iInter_of_finite fun j => ?_, by simp [hp, hq], ?_⟩
  · exact ((hP.isClosed j).isOpen_compl.preimage (horbit _)).inter
      (((hP.isClosed j).isOpen_compl.preimage ((horbit _).comp continuous_inv)).inter
        ((hP.isClosed j).isOpen_compl.preimage ((horbit _).comp continuous_inv)))
  · intro g hg hgU
    simp only [mem_iInter, mem_inter_iff, mem_preimage, mem_compl_iff] at hgU
    rw [← hP.range_amalgamMap] at hg
    rcases hP.mem_or_moves hg with h | ⟨j, i, a, ha, haH, hmaps⟩
    · exact h
    rcases eq_or_ne i j with rfl | hij
    · have hx : p i.rev ∈ B i := by simpa using hP.mem_not _ (hp i.rev)
      have hgx : g • p i.rev ∈ B i := by simpa using hP.mem_not _ (hgU i.rev).1
      exact absurd hgx (hP.notMem_of_inv_smul_mem ha haH (hmaps _ hx))
    · obtain rfl : i = j.rev := eq_rev_of_ne hij
      have h1 := hmaps _ (hP.mem_not _ (hgU j).2.1)
      have h2 := hmaps _ (hP.mem_not _ (hgU j).2.2)
      rw [smul_inv_smul] at h1 h2
      exact absurd h2 (hq' j a ha haH h1)

/-- The generated group is discrete when `H` is. -/
theorem discreteTopology_iSup [DiscreteTopology H]
    (horbit : ∀ x : X, Continuous fun g : G => g • x) :
    DiscreteTopology ↥(⨆ i, A i) := by
  obtain ⟨U, hU, hU1, hUH⟩ := hP.exists_nhd_one horbit
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({1} : Set H))
  have hV1 : (1 : G) ∈ V := by
    have : (1 : H) ∈ Subtype.val ⁻¹' V := hVeq ▸ mem_singleton _
    simpa using this
  refine discreteTopology_iff_isOpen_singleton_one.mpr
    (isOpen_induced_iff.mpr ⟨U ∩ V, hU.inter hV, Set.ext fun g => ⟨fun hg => ?_, ?_⟩⟩)
  · have hgH := hUH _ g.2 hg.1
    have hg1 : (⟨g, hgH⟩ : H) ∈ ({1} : Set H) := hVeq ▸ hg.2
    exact Subtype.ext (by simpa using congrArg Subtype.val (mem_singleton_iff.mp hg1) : (g : G) = 1)
  · rintro rfl
    exact ⟨hU1, hV1⟩

end IsCombinationPair

end KleinMaskitCombination
