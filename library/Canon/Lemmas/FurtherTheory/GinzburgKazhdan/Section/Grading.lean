/-
Homogeneous components and unipotent automorphisms of a Lie algebra graded by an inner derivation.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.WeylGroup
import Mathlib.Algebra.Lie.Derivation.Killing

/-!
# Gradings by an inner derivation

Let the bracket with `d` be diagonalisable with integral eigenvalues.  The parts of degree at most
`n` are a filtration, and an automorphism of the Lie algebra that lowers degrees, up to the
identity, is the identity as soon as it does not change the top of the grading too much: its
first nonzero part is an inner derivation.

## Main definitions

* `FurtherTheory.KostantSection.lowerPart d n`: the part of degree at most `n`.
* `FurtherTheory.KostantSection.component`: the homogeneous components.

## Main results

* `FurtherTheory.KostantSection.exists_lie_eq_of_isShiftUnipotent`: the first nonzero part of a
  unipotent automorphism is the bracket with a homogeneous element.
-/

noncomputable section

open HopfAlgebra

namespace FurtherTheory.KostantSection

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] (d : L)

/-- The part of degree at most `n`. -/
abbrev lowerPart (n : ℤ) : Submodule k L := weightPart (k := k) d (Set.Iic n)

omit [CharZero k] in
/-- The parts of bounded degree increase. -/
theorem lowerPart_mono {m n : ℤ} (h : m ≤ n) : lowerPart (k := k) d m ≤ lowerPart d n :=
  weightPart_mono d (Set.Iic_subset_Iic.2 h)

omit [CharZero k] in
/-- A homogeneous element in a part of bounded degree. -/
theorem weightPiece_le_lowerPart {m n : ℤ} (h : m ≤ n) :
    weightPiece (k := k) d m ≤ lowerPart d n :=
  weightPiece_le_weightPart d h

omit [CharZero k] in
/-- Induction over the parts with weights in a set. -/
theorem weightPart_induction {S : Set ℤ} {p : L → Prop}
    (hmem : ∀ n ∈ S, ∀ x ∈ weightPiece (k := k) d n, p x) (hzero : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) {x : L} (hx : x ∈ weightPart (k := k) d S) : p x := by
  rw [weightPart, iSup_subtype'] at hx
  induction hx using Submodule.iSup_induction' with
  | mem n x hx => exact hmem n n.2 x hx
  | zero => exact hzero
  | add x y _ _ hx hy => exact hadd x y hx hy

omit [CharZero k] in
/-- The bracket adds bounds of degrees. -/
theorem lie_mem_lowerPart {m n : ℤ} {x y : L} (hx : x ∈ lowerPart (k := k) d m)
    (hy : y ∈ lowerPart (k := k) d n) : ⁅x, y⁆ ∈ lowerPart (k := k) d (m + n) := by
  refine weightPart_induction d (p := fun x ↦ ⁅x, y⁆ ∈ lowerPart (k := k) d (m + n))
    (fun i hi x hx ↦ ?_) (by simp) (fun x x' h h' ↦ by rw [add_lie]; exact add_mem h h') hx
  refine weightPart_induction d (p := fun y ↦ ⁅x, y⁆ ∈ lowerPart (k := k) d (m + n))
    (fun j hj y hy ↦ ?_) (by simp) (fun y y' h h' ↦ by rw [lie_add]; exact add_mem h h') hy
  exact weightPiece_le_lowerPart d (add_le_add hi hj) (lie_mem_weightPiece d hx hy)

variable (htop : ⨆ n, weightPiece (k := k) d n = ⊤)

include htop in
omit [CharZero k] in
/-- Everything has some degree. -/
theorem weightPart_univ : weightPart (k := k) d Set.univ = ⊤ := by
  rw [weightPart, ← htop]
  simp

include htop in
/-- A homogeneous part and the sum of the others are complementary. -/
theorem isCompl_weightPiece (n : ℤ) :
    IsCompl (weightPiece (k := k) d n) (weightPart (k := k) d {n}ᶜ) := by
  have h1 : weightPiece (k := k) d n = weightPart d {n} := by simp [weightPart]
  refine ⟨h1 ▸ disjoint_weightPart d disjoint_compl_right, codisjoint_iff_le_sup.2 ?_⟩
  rw [← htop]
  refine iSup_le fun m ↦ ?_
  rcases eq_or_ne m n with rfl | h
  · exact le_sup_left
  · exact le_sup_of_le_right (weightPiece_le_weightPart d h)

/-- The homogeneous component of degree `n`. -/
def component (n : ℤ) : L →ₗ[k] L :=
  (weightPiece (k := k) d n).projection _ (isCompl_weightPiece d htop n)

/-- The components are homogeneous. -/
theorem component_mem (n : ℤ) (x : L) : component d htop n x ∈ weightPiece (k := k) d n :=
  Submodule.projection_apply_mem _ _

/-- A homogeneous element is its own component. -/
theorem component_of_mem {n : ℤ} {x : L} (hx : x ∈ weightPiece (k := k) d n) :
    component d htop n x = x :=
  Submodule.projection_apply_of_mem_left _ hx

/-- The components in other degrees vanish. -/
theorem component_of_notMem {S : Set ℤ} {n : ℤ} (hn : n ∉ S) {x : L}
    (hx : x ∈ weightPart (k := k) d S) : component d htop n x = 0 := by
  have hS : S ⊆ {n}ᶜ := fun m hm ↦ Set.mem_compl_singleton_iff.2 fun h ↦ hn (h ▸ hm)
  exact (Submodule.projection_apply_eq_zero_iff _).2 (weightPart_mono d hS hx)

/-- A homogeneous element has no component in another degree. -/
theorem component_of_mem_of_ne {m n : ℤ} (hmn : m ≠ n) {x : L}
    (hx : x ∈ weightPiece (k := k) d m) : component d htop n x = 0 :=
  component_of_notMem d htop (S := {m}) (fun h ↦ hmn (Set.mem_singleton_iff.1 h).symm)
    (weightPiece_le_weightPart d (Set.mem_singleton m) hx)

/-- The components above a bound of the degree vanish. -/
theorem component_of_lt {m n : ℤ} (hmn : m < n) {x : L} (hx : x ∈ lowerPart (k := k) d m) :
    component d htop n x = 0 :=
  component_of_notMem d htop (S := Set.Iic m) (fun h ↦ hmn.not_ge h) hx

/-- Removing the top component lowers the degree. -/
theorem sub_component_mem {n : ℤ} {x : L} (hx : x ∈ lowerPart (k := k) d n) :
    x - component d htop n x ∈ lowerPart (k := k) d (n - 1) := by
  refine weightPart_induction d (k := k)
    (p := fun x ↦ x - component d htop n x ∈ lowerPart (k := k) d (n - 1))
    (fun m hm y hy ↦ ?_) (by simp)
    (fun x y h h' ↦ by rw [map_add, add_sub_add_comm]; exact add_mem h h') hx
  by_cases h : m = n
  · rw [component_of_mem d htop (h ▸ hy), sub_self]
    exact zero_mem _
  · rw [component_of_mem_of_ne d htop h hy, sub_zero]
    exact weightPiece_le_lowerPart d (Int.le_sub_one_of_lt (lt_of_le_of_ne hm h)) hy

/-- The components of a bracket with a homogeneous element. -/
theorem component_lie {m : ℤ} {x : L} (hx : x ∈ weightPiece (k := k) d m) (n : ℤ) (y : L) :
    component d htop (m + n) ⁅x, y⁆ = ⁅x, component d htop n y⁆ := by
  refine weightPart_induction d (k := k) (S := Set.univ)
    (p := fun y ↦ component d htop (m + n) ⁅x, y⁆ = ⁅x, component d htop n y⁆)
    (fun i _ y hy ↦ ?_) (by simp) (fun y y' h h' ↦ by simp only [lie_add, map_add, h, h'])
    (weightPart_univ d htop ▸ Submodule.mem_top)
  have hxy := lie_mem_weightPiece d hx hy
  rcases eq_or_ne i n with rfl | h
  · rw [component_of_mem d htop hxy, component_of_mem d htop hy]
  · rw [component_of_mem_of_ne d htop (fun h' ↦ h (add_left_cancel h')) hxy,
      component_of_mem_of_ne d htop h hy, lie_zero]

/-- Elements with equal components are equal. -/
theorem eq_of_forall_component_eq {x y : L}
    (h : ∀ n, component d htop n x = component d htop n y) : x = y := by
  have key : ∀ z : L, (∀ n, component d htop n z = 0) → z = 0 := fun z hz ↦ by
    have hmem : ∀ n, z ∈ weightPart (k := k) d {n}ᶜ := fun n ↦
      (Submodule.projection_apply_eq_zero_iff _).1 (hz n)
    have hsum : ∃ s : Finset ℤ, z ∈ ⨆ n ∈ s, weightPiece (k := k) d n := by
      have hz' : z ∈ ⨆ n, weightPiece (k := k) d n := htop ▸ Submodule.mem_top
      exact Submodule.mem_iSup_iff_exists_finset.1 hz'
    obtain ⟨s, hs⟩ := hsum
    induction s using Finset.induction_on with
    | empty => simpa using hs
    | insert a s ha ih =>
      refine ih ?_
      rw [Finset.iSup_insert] at hs
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hs
      have hv' : v ∈ weightPart (k := k) d (s : Set ℤ) := hv
      have h0 := hz a
      rw [map_add, component_of_mem d htop hu,
        component_of_notMem d htop (fun h ↦ ha (by simpa using h)) hv', add_zero] at h0
      rw [h0, zero_add]
      exact hv
  exact sub_eq_zero.1 (key _ fun n ↦ by rw [map_sub, h, sub_self])

omit [CharZero k] in
/-- Maps that lower degrees by at least `j`, up to the identity. -/
theorem isShiftUnipotent_Iic_iff {j : ℤ} {u : L →ₗ[k] L} :
    IsShiftUnipotent d (Set.Iic (-j)) u ↔
      ∀ n, ∀ x ∈ weightPiece (k := k) d n, u x - x ∈ lowerPart (k := k) d (n - j) := by
  refine forall₃_congr fun n x _ ↦ ?_
  rw [show {m | m - n ∈ Set.Iic (-j)} = Set.Iic (n - j) from Set.ext fun m ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]; omega]

/-- A component of a bracket with a homogeneous element on the right. -/
theorem component_lie_right {m : ℤ} {y : L} (hy : y ∈ weightPiece (k := k) d m) (n : ℤ) (x : L) :
    component d htop (n + m) ⁅x, y⁆ = ⁅component d htop n x, y⁆ := by
  rw [← lie_skew, map_neg, add_comm, component_lie d htop hy, lie_skew]

variable [FiniteDimensional k L]

/-- Finitely many components suffice. -/
theorem exists_finset_sum_component :
    ∃ s : Finset ℤ, (∀ n ∉ s, weightPiece (k := k) d n = ⊥) ∧
      ∀ x, ∑ n ∈ s, component d htop n x = x := by
  have hfin : {n : ℤ | weightPiece (k := k) d n ≠ ⊥}.Finite :=
    Submodule.finite_ne_bot_of_iSupIndep (iSupIndep_weightPiece d)
  refine ⟨hfin.toFinset, fun n hn ↦ by simpa using hn, fun x ↦ ?_⟩
  refine eq_of_forall_component_eq d htop fun m ↦ ?_
  rw [map_sum, Finset.sum_eq_single m (fun n _ hn ↦
    component_of_mem_of_ne d htop hn (component_mem d htop n x)) fun hm ↦ ?_]
  · exact component_of_mem d htop (component_mem d htop m x)
  · have h0 : weightPiece (k := k) d m = ⊥ := by simpa using hm
    have h1 := component_mem d htop m x
    rw [h0, Submodule.mem_bot] at h1
    rw [h1, map_zero]

include htop in
/-- The parts of very low degree vanish. -/
theorem exists_lowerPart_eq_bot : ∃ N : ℤ, ∀ n ≤ N, lowerPart (k := k) d n = ⊥ := by
  obtain ⟨s, hs, -⟩ := exists_finset_sum_component d htop
  obtain ⟨N, hN⟩ := s.finite_toSet.bddBelow
  refine ⟨N - 1, fun n hn ↦ ?_⟩
  rw [lowerPart, weightPart, iSup_eq_bot]
  refine fun m ↦ iSup_eq_bot.2 fun hm ↦ hs m fun hms ↦ ?_
  have h1 : N ≤ m := hN hms
  have h2 : m ≤ n := hm
  omega

include htop in
/-- A map that keeps degrees and is injective in negative degrees has a linear right inverse there
that keeps degrees. -/
theorem exists_graded_inverse {P : L →ₗ[k] L}
    (hP : ∀ n, ∀ x ∈ weightPiece (k := k) d n, P x ∈ weightPiece (k := k) d n)
    (hinj : ∀ n < 0, ∀ x ∈ weightPiece (k := k) d n, P x = 0 → x = 0) :
    ∃ Q : L →ₗ[k] L, ∀ n < 0, ∀ w ∈ weightPiece (k := k) d n,
      Q w ∈ weightPiece (k := k) d n ∧ P (Q w) = w := by
  have hcomp : ∀ n x, component d htop n (P x) = P (component d htop n x) := fun n x ↦ by
    refine weightPart_induction d (k := k) (S := Set.univ)
      (p := fun x ↦ component d htop n (P x) = P (component d htop n x)) (fun m _ y hy ↦ ?_)
      (by simp) (fun x y h h' ↦ by simp only [map_add, h, h'])
      (weightPart_univ d htop ▸ Submodule.mem_top)
    by_cases h : m = n
    · subst h
      rw [component_of_mem d htop hy, component_of_mem d htop (hP _ y hy)]
    · rw [component_of_mem_of_ne d htop h hy, component_of_mem_of_ne d htop h (hP _ y hy), map_zero]
  have hinj' : ∀ x ∈ lowerPart (k := k) d (-1), P x = 0 → x = 0 := fun x hx h0 ↦ by
    refine eq_of_forall_component_eq d htop fun n ↦ ?_
    rw [map_zero]
    by_cases hn : n < 0
    · exact hinj n hn _ (component_mem d htop n x) (by rw [← hcomp, h0, map_zero])
    · exact component_of_lt d htop (by omega) hx
  have hPl : ∀ x ∈ lowerPart (k := k) d (-1), P x ∈ lowerPart (k := k) d (-1) := fun x hx ↦
    weightPart_induction d (k := k) (p := fun x ↦ P x ∈ lowerPart (k := k) d (-1))
      (fun n hn x hx ↦ weightPiece_le_lowerPart d hn (hP n x hx)) (by simp)
      (fun x y h h' ↦ by rw [map_add]; exact add_mem h h') hx
  let E : lowerPart (k := k) d (-1) ≃ₗ[k] lowerPart (k := k) d (-1) :=
    LinearEquiv.ofInjectiveEndo (P.restrict hPl) ((injective_iff_map_eq_zero _).2
      fun x hx ↦ Subtype.ext (hinj' x x.2 (congrArg Subtype.val hx)))
  obtain ⟨Q, hQ⟩ := LinearMap.exists_extend
    ((lowerPart (k := k) d (-1)).subtype ∘ₗ E.symm.toLinearMap)
  refine ⟨Q, fun n hn w hw ↦ ?_⟩
  have hwl : w ∈ lowerPart (k := k) d (-1) := weightPiece_le_lowerPart d (by omega) hw
  have hQw : Q w = E.symm ⟨w, hwl⟩ := LinearMap.congr_fun hQ ⟨w, hwl⟩
  have hPQ : P (Q w) = w := by
    rw [hQw]
    exact congrArg Subtype.val (E.apply_symm_apply ⟨w, hwl⟩)
  refine ⟨?_, hPQ⟩
  have h1 : Q w = component d htop n (Q w) := by
    refine sub_eq_zero.1 (hinj' _ (sub_mem ?_ ?_) ?_)
    · rw [hQw]
      exact (E.symm ⟨w, hwl⟩).2
    · exact weightPiece_le_lowerPart d (by omega) (component_mem d htop n _)
    · rw [map_sub, ← hcomp, hPQ, component_of_mem d htop hw, sub_self]
  rw [h1]
  exact component_mem d htop n _

/-- **The first part of a unipotent automorphism is inner.** -/
theorem exists_lie_eq_of_isShiftUnipotent [LieAlgebra.IsKilling k L] {j : ℤ} (hj : 1 ≤ j)
    {u : L →ₗ[k] L} (hu : IsShiftUnipotent d (Set.Iic (-j)) u)
    (hlie : ∀ x y, u ⁅x, y⁆ = ⁅u x, u y⁆) :
    ∃ z ∈ weightPiece (k := k) d (-j), ∀ n, ∀ x ∈ weightPiece (k := k) d n,
      component d htop (n - j) (u x - x) = ⁅z, x⁆ := by
  rw [isShiftUnipotent_Iic_iff] at hu
  obtain ⟨s, hs, hsum⟩ := exists_finset_sum_component d htop
  let D : L →ₗ[k] L := ∑ n ∈ s, component d htop (n - j) ∘ₗ (u - LinearMap.id) ∘ₗ
    component d htop n
  have hD : ∀ n, ∀ x ∈ weightPiece (k := k) d n, D x = component d htop (n - j) (u x - x) := by
    intro n x hx
    have hterm : ∀ m, (component d htop (m - j) ∘ₗ (u - LinearMap.id) ∘ₗ component d htop m) x =
        component d htop (m - j) (u (component d htop m x) - component d htop m x) := fun m ↦ rfl
    simp only [D, LinearMap.sum_apply, hterm]
    rw [Finset.sum_eq_single n (fun m _ hm ↦ by
      rw [component_of_mem_of_ne d htop hm.symm hx, map_zero, sub_zero, map_zero]) fun hn ↦ ?_]
    · rw [component_of_mem d htop hx]
    · have h0 : x = 0 := by rw [hs n hn, Submodule.mem_bot] at hx; exact hx
      simp [h0]
  have hder : ∀ y z : L, D ⁅y, z⁆ = ⁅y, D z⁆ - ⁅z, D y⁆ := by
    have hmem : ∀ z : L, z ∈ weightPart (k := k) d Set.univ := fun z ↦
      weightPart_univ d htop ▸ Submodule.mem_top
    intro y z
    refine weightPart_induction d (k := k) (S := Set.univ)
      (p := fun y ↦ D ⁅y, z⁆ = ⁅y, D z⁆ - ⁅z, D y⁆) (fun m _ y hy ↦ ?_) (by simp)
      (fun y y' h h' ↦ by simp only [add_lie, map_add, lie_add, h, h']; abel) (hmem y)
    refine weightPart_induction d (k := k) (S := Set.univ)
      (p := fun z ↦ D ⁅y, z⁆ = ⁅y, D z⁆ - ⁅z, D y⁆) (fun n _ z hz ↦ ?_) (by simp)
      (fun z z' h h' ↦ by simp only [add_lie, map_add, lie_add, h, h']; abel) (hmem z)
    rw [hD _ _ (lie_mem_weightPiece d hy hz), hD _ _ hy, hD _ _ hz, hlie,
      show ⁅u y, u z⁆ - ⁅y, z⁆ = ⁅u y - y, u z - z⁆ + ⁅y, u z - z⁆ - ⁅z, u y - y⁆ by
        simp only [lie_sub, sub_lie, ← lie_skew z]; abel, map_sub, map_add,
      component_of_lt d htop (m := m - j + (n - j)) (by omega)
        (lie_mem_lowerPart d (hu m y hy) (hu n z hz)), zero_add,
      show m + n - j = m + (n - j) by ring, component_lie d htop hy,
      show m + (n - j) = n + (m - j) by ring, component_lie d htop hz]
  obtain ⟨z, hz⟩ := LieDerivation.IsKilling.exists_eq_ad (⟨D, hder⟩ : LieDerivation k L L)
  have hz' : ∀ x, ⁅z, x⁆ = D x := fun x ↦ by
    rw [← LieAlgebra.ad_apply k, ← LieDerivation.coe_ad_apply_eq_ad_apply z, hz]
  refine ⟨component d htop (-j) z, component_mem d htop _ _, fun n x hx ↦ ?_⟩
  rw [← component_lie_right d htop hx, hz', hD n x hx, show -j + n = n - j by ring,
    component_of_mem d htop (component_mem d htop _ _)]

include htop in
/-- **Rigidity.** Let `e` have degree one and let `C` be a graded subspace that contains no bracket
`⁅z, e⁆ ≠ 0` with `z` of negative degree.  An automorphism that lowers degrees, up to the identity,
and carries an element of `e + C` of degree at most one to another is the identity. -/
theorem eq_self_of_isShiftUnipotent [LieAlgebra.IsKilling k L] {u : L →ₗ[k] L}
    (hu : IsShiftUnipotent d (Set.Iic (-1)) u) (hlie : ∀ x y, u ⁅x, y⁆ = ⁅u x, u y⁆)
    {C : Submodule k L} (hC : ∀ n, ∀ x ∈ C, component d htop n x ∈ C) {e : L}
    (he : e ∈ weightPiece (k := k) d 1)
    (hinj : ∀ j : ℤ, 1 ≤ j → ∀ z ∈ weightPiece (k := k) d (-j), ⁅z, e⁆ ∈ C → z = 0)
    {v : L} (hv : v ∈ lowerPart (k := k) d 0) (hus : u (e + v) - (e + v) ∈ C) (x : L) :
    u x = x := by
  have key : ∀ j : ℕ, IsShiftUnipotent d (Set.Iic (-((j + 1 : ℕ) : ℤ))) u := by
    intro j
    induction j with
    | zero => simpa using hu
    | succ j ih =>
      obtain ⟨z, hz, hzx⟩ := exists_lie_eq_of_isShiftUnipotent d htop (by omega) ih hlie
      rw [isShiftUnipotent_Iic_iff] at ih
      have hzC : ⁅z, e⁆ ∈ C := by
        have h1 := hC (1 - ((j + 1 : ℕ) : ℤ)) _ hus
        have h2 : u v - v ∈ lowerPart (k := k) d (0 - ((j + 1 : ℕ) : ℤ)) := by
          refine weightPart_induction d (k := k)
            (p := fun v ↦ u v - v ∈ lowerPart (k := k) d (0 - ((j + 1 : ℕ) : ℤ)))
            (fun n hn y hy ↦ lowerPart_mono d (sub_le_sub_right hn _) (ih n y hy)) (by simp)
            (fun y y' h h' ↦ by rw [map_add, add_sub_add_comm]; exact add_mem h h') hv
        rw [map_add, add_sub_add_comm, map_add, hzx 1 e he,
          component_of_lt d htop (by omega) h2, add_zero] at h1
        exact h1
      have hz0 : z = 0 := hinj _ (by omega) z hz hzC
      rw [isShiftUnipotent_Iic_iff]
      intro n x hx
      have h3 := sub_component_mem d htop (ih n x hx)
      rw [hzx n x hx, hz0, zero_lie, sub_zero] at h3
      push_cast at h3 ⊢
      rw [show n - ((j : ℤ) + 1 + 1) = n - ((j : ℤ) + 1) - 1 by ring]
      exact h3
  obtain ⟨N, hN⟩ := exists_lowerPart_eq_bot d htop
  refine weightPart_induction d (k := k) (S := Set.univ) (p := fun x ↦ u x = x)
    (fun n _ x hx ↦ ?_) (map_zero u) (fun x y h h' ↦ by rw [map_add, h, h'])
    (weightPart_univ d htop ▸ Submodule.mem_top)
  have h1 := (isShiftUnipotent_Iic_iff d).1 (key (n - N).toNat) n x hx
  rw [hN _ (by have := Int.self_le_toNat (n - N); push_cast; omega), Submodule.mem_bot] at h1
  exact sub_eq_zero.1 h1

end FurtherTheory.KostantSection
