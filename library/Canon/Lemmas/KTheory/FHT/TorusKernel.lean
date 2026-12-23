/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.TorusCover
import Mathlib.Data.Fintype.EquivFin

/-!
# The classes of the open cell that die on a torus

For a twisting on the target of a lattice quotient and a map to it from a twisting on the
coordinate space that is invariant under translations by the unit vectors, the groups of each
cell are those of its coordinate subspace, and the boundary from a face is the shift of degree
followed by `1 - tᵢ`.  So, when `1 - tᵢ` is injective modulo the other translations on the whole
coordinate space, the classes of the open cell that die on the target are the sums of the images
of `1 - tᵢ`.

## Main definitions

* `KTheory.CompactOperatorBundle.toSubspace`: from a cell to its subspace.
* `KTheory.CompactOperatorBundle.unitShift`: the translations of the subspaces.
* `KTheory.CompactOperatorBundle.shiftDown`: the shift of degree between subspaces.

## Main results

* `KTheory.CompactOperatorBundle.toSubspace_boundary`: the boundary from a face.
* `KTheory.CompactOperatorBundle.pushK_cell_eq_zero_iff`: the kernel of the open cell.
-/

open Topology Function Set

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G ι H Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction G Q] [Finite ι] [DecidableEq ι]
  {σ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) H Q}

theorem bijective_boxPush_update_univ (hσ : σ.HalfBoxesVanish) {s s' : ι → Set ℝ}
    (hs : ∀ i, IsCellCoord (s i)) {k : ι} (hk : s k = Ioo 0 1) (hs' : s' = update s k univ)
    (h : ∀ i, s i ⊆ s' i) (ho : ∀ i, ∃ U, IsOpen U ∧ s i = s' i ∩ U) (j : ℕ) :
    Bijective (σ.boxPush h ho j) := by
  have hs₀ : s = update s k (Ioo 0 1) := by rw [← hk, update_eq_self]
  have hb := ((σ.bijective_boxCast hs'.symm j).comp
    (σ.bijective_boxPush_update_Ioo (s := s) (k := k) (fun i _ => hs i) hσ zero_lt_one j)).comp
      (σ.bijective_boxCast hs₀ j)
  convert hb using 1
  refine funext fun x => ?_
  have e := σ.boxPush_boxPush (fun i => (congrFun hs₀ i).subset)
    (fun i => ⟨univ, isOpen_univ, by rw [congrFun hs₀ i, inter_univ]⟩)
    (update_subset_update (s := s) (k := k) (subset_univ (Ioo (0 : ℝ) 1)))
    (exists_isOpen_update ⟨Ioo 0 1, isOpen_Ioo, by simp⟩)
    (s := s) (fun i => hs' ▸ h i) (fun i => hs' ▸ ho i) j x
  refine Eq.trans ?_ (congrArg (σ.boxCast hs'.symm j) e.symm)
  exact (σ.boxPush_boxPush (fun i => hs' ▸ h i) (fun i => hs' ▸ ho i) _ _ h ho j x).symm

/-- Cells are as good as coordinate subspaces. -/
theorem bijective_boxPush_axisBox (hσ : σ.HalfBoxesVanish) (Z : Finset ι)
    (h : ∀ i, axisBox Z (Ioo 0 1) i ⊆ axisBox Z univ i)
    (ho : ∀ i, ∃ U, IsOpen U ∧ axisBox Z (Ioo 0 1) i = axisBox Z univ i ∩ U) (j : ℕ) :
    Bijective (σ.boxPush h ho j) := by
  have : Fintype ι := Fintype.ofFinite ι
  let m : Finset ι → ι → Set ℝ := fun F i =>
    if i ∈ Z then {0} else if i ∈ F then univ else Ioo 0 1
  suffices key : ∀ (F : Finset ι) (h : ∀ i, axisBox Z (Ioo 0 1) i ⊆ m F i)
      (ho : ∀ i, ∃ U, IsOpen U ∧ axisBox Z (Ioo 0 1) i = m F i ∩ U),
      Bijective (σ.boxPush h ho j) by
    have hm : m Finset.univ = axisBox Z univ := by
      funext i; simp [m, axisBox]
    have := (σ.bijective_boxCast hm j).comp (key Finset.univ (fun i => (congrFun hm i).symm ▸ h i)
      (fun i => (congrFun hm i).symm ▸ ho i))
    convert this using 1
    exact funext fun x => (σ.boxPush_boxPush _ _ _ _ h ho j x).symm
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro h ho
    have hm : axisBox Z (Ioo 0 1) = m ∅ := by funext i; simp [m, axisBox]
    exact σ.bijective_boxCast hm j
  | @insert k F hk ih =>
    intro h ho
    have hF : ∀ i, axisBox Z (Ioo 0 1) i ⊆ m F i := fun i => by
      by_cases hi : i ∈ Z <;> by_cases hiF : i ∈ F <;> simp [m, axisBox, hi, hiF]
    have hFo : ∀ i, ∃ U, IsOpen U ∧ axisBox Z (Ioo 0 1) i = m F i ∩ U := fun i => by
      by_cases hi : i ∈ Z
      · exact ⟨univ, isOpen_univ, by simp [m, axisBox, hi]⟩
      · refine ⟨Ioo 0 1, isOpen_Ioo, ?_⟩
        simp only [m, axisBox, hi, if_false]
        split_ifs <;> simp
    have hstep : ∀ i, m F i ⊆ m (insert k F) i := fun i => by
      simp only [m, Finset.mem_insert]
      split_ifs <;> simp_all
    have hstepo : ∀ i, ∃ U, IsOpen U ∧ m F i = m (insert k F) i ∩ U := fun i => by
      by_cases hik : i = k
      · subst hik
        by_cases hi : i ∈ Z
        · exact ⟨univ, isOpen_univ, by simp [m, hi]⟩
        · exact ⟨Ioo 0 1, isOpen_Ioo, by simp [m, hi, hk]⟩
      · exact ⟨univ, isOpen_univ, by simp [m, hik]⟩
    have hb : Bijective (σ.boxPush hstep hstepo j) := by
      by_cases hkZ : k ∈ Z
      · exact σ.bijective_boxCast (funext fun i => by
          rcases eq_or_ne i k with rfl | hik <;> simp [m, *]) j
      · refine bijective_boxPush_update_univ hσ (fun i => ?_) (k := k) (by simp [m, hkZ, hk])
          (funext fun i => ?_) hstep hstepo j
        · show IsCellCoord (if i ∈ Z then {0} else if i ∈ F then univ else Ioo 0 1)
          split_ifs
          exacts [Or.inl ⟨0, rfl⟩, Or.inr ⟨isOpen_univ, ordConnected_univ⟩,
            Or.inr ⟨isOpen_Ioo, ordConnected_Ioo⟩]
        · rcases eq_or_ne i k with rfl | hik <;> simp [m, *]
    have := hb.comp (ih hF hFo)
    convert this using 1
    exact funext fun x => (σ.boxPush_boxPush hF hFo hstep hstepo h ho j x).symm

variable {X P : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
  {p : WithTrivialAction G (ι → ℝ) → X} {K : ι → SubMulAction G X} {Fπ : Q → P}

omit [DecidableEq ι] in
theorem pullK_coordBox_congr (hb : IsBundleMap σ τ p Fπ) {s s' : ι → Set ℝ} (hss : s = s')
    {S : SubMulAction G X}
    (h : MapsTo p (coordBox (G := G) s : Set (WithTrivialAction G (ι → ℝ))) (S : Set X))
    (hp : IsProperMap (h.restrict p _ (S : Set X)))
    (h' : MapsTo p (coordBox (G := G) s' : Set (WithTrivialAction G (ι → ℝ))) (S : Set X))
    (hp' : IsProperMap (h'.restrict p _ (S : Set X))) (j : ℕ) (x : τ.PartK S j) :
    hb.pullK h' hp' j x = σ.boxCast hss j (hb.pullK h hp j x) := by
  subst hss
  exact (pushK_id IsOpenEmbedding.id j _).symm

variable (hπ : IsBundleMap σ τ p Fπ) (hp : IsLatticeQuotient p K) [T2Space X]
  {T : ι → WithTrivialAction G (ι → ℝ) → WithTrivialAction G (ι → ℝ)} {Ft : ι → Q → Q}
  (hT : ∀ c, IsBundleMap σ σ (T c) (Ft c))
  (hTc : ∀ c x i, (T c x).out i = x.out i + (Pi.single c (1 : ℝ) : ι → ℝ) i)
  (hTπ : ∀ c, Fπ ∘ Ft c = Fπ)

omit [Finite ι] in
theorem axisBox_subset (Z : Finset ι) (i : ι) : axisBox Z (Ioo 0 1) i ⊆ axisBox Z univ i := by
  by_cases hi : i ∈ Z <;> simp [axisBox, hi]

omit [Finite ι] in
theorem exists_isOpen_axisBox (Z : Finset ι) (i : ι) :
    ∃ U, IsOpen U ∧ axisBox Z (Ioo 0 1) i = axisBox Z univ i ∩ U := by
  by_cases hi : i ∈ Z
  · exact ⟨univ, isOpen_univ, by simp [axisBox, hi]⟩
  · exact ⟨Ioo 0 1, isOpen_Ioo, by simp [axisBox, hi]⟩

/-- From the groups of the piece of a cell to those of its coordinate subspace. -/
def toSubspace (Z : Finset ι) (j : ℕ) :
    τ.PartK (piece K ∅ Z) j →+ σ.PartK (coordBox (axisBox Z univ)) j :=
  (σ.boxPush (axisBox_subset Z) (exists_isOpen_axisBox Z) j).comp
    (hπ.pullK (hp.mapsTo_cell Z) (hp.isProperMap_cell Z) j)

theorem bijective_toSubspace (hσ : σ.HalfBoxesVanish) (Z : Finset ι) (j : ℕ) :
    Bijective (toSubspace hπ hp Z j) :=
  (bijective_boxPush_axisBox hσ Z (axisBox_subset Z) (exists_isOpen_axisBox Z) j).comp
    (hπ.bijective_pullK (hp.mapsTo_cell Z)
    (hp.isOpenEmbedding_cell Z) (hp.bijective_cell Z).2 (hp.isProperMap_cell Z) j)

omit [Finite ι] in
theorem unit_translation_axisBox {c : ι} {Z : Finset ι} (hc : c ∉ Z) (i : ι) (r : ℝ) :
    r + (Pi.single c (1 : ℝ) : ι → ℝ) i ∈ axisBox Z univ i ↔ r ∈ axisBox Z univ i := by
  rcases eq_or_ne i c with rfl | hi
  · simp [axisBox, hc]
  · simp [hi]

/-- The translation of a subspace by a unit vector in it, and zero for the other ones. -/
def unitShift (Z : Finset ι) (j : ℕ) (c : ι) :
    σ.PartK (coordBox (axisBox Z univ)) j →+ σ.PartK (coordBox (axisBox Z univ)) j :=
  if h : c ∉ Z then σ.translateK (hTc c) (hT c) (unit_translation_axisBox h) j else 0

/-- The shift of degree from a subspace to the one with one more free coordinate. -/
def shiftDown {Z : Finset ι} {i : ι} (h : i ∉ Z) (j : ℕ) :
    σ.PartK (coordBox (axisBox (insert i Z) univ)) (j + 1) →+
      σ.PartK (coordBox (axisBox Z univ)) j :=
  (σ.boxCast (update_axisBox_self h univ) j).comp
    ((σ.upperBoundary (fun k _ => isCellCoord_axisBox_univ Z k) 0 j).comp
      (σ.boxCast (update_axisBox_singleton Z i univ).symm (j + 1)))

omit [Finite ι] in
theorem unitShift_of_notMem {Z : Finset ι} {c : ι} (hc : c ∉ Z) (j : ℕ) :
    unitShift hT hTc Z j c = σ.translateK (hTc c) (hT c) (unit_translation_axisBox hc) j :=
  dif_pos hc

theorem bijective_shiftDown (hσ : σ.HalfBoxesVanish) {Z : Finset ι} {i : ι} (hi : i ∉ Z) (j : ℕ) :
    Bijective (shiftDown (σ := σ) hi j) := by
  rw [shiftDown, AddMonoidHom.coe_comp, AddMonoidHom.coe_comp]
  exact (σ.bijective_boxCast _ j).comp ((σ.bijective_upperBoundary _ hσ 0 j).comp
    (σ.bijective_boxCast _ (j + 1)))

include hTc in
theorem shiftDown_unitShift {Z : Finset ι} {i c : ι} (hi : i ∉ Z) (hc : c ∉ Z) (hci : c ≠ i)
    (j : ℕ) (x : σ.PartK (coordBox (axisBox (insert i Z) univ)) (j + 1)) :
    shiftDown hi j (unitShift hT hTc (insert i Z) (j + 1) c x) =
      unitShift hT hTc Z j c (shiftDown hi j x) := by
  have hc' : c ∉ insert i Z := by simp [hci, hc]
  rw [unitShift_of_notMem hT hTc hc' (j + 1), unitShift_of_notMem hT hTc hc j]
  simp only [shiftDown, AddMonoidHom.comp_apply]
  have h1 : ∀ k r, r + (Pi.single c (1 : ℝ) : ι → ℝ) k ∈ update (axisBox Z univ) i {0} k ↔
      r ∈ update (axisBox Z univ) i {0} k := by
    rw [update_axisBox_singleton]; exact unit_translation_axisBox hc'
  have h2 : ∀ k r, r + (Pi.single c (1 : ℝ) : ι → ℝ) k ∈ update (axisBox Z univ) i univ k ↔
      r ∈ update (axisBox Z univ) i univ k := by
    rw [update_axisBox_self hi]; exact unit_translation_axisBox hc
  have ha : (0 : ℝ) + (Pi.single c (1 : ℝ) : ι → ℝ) i = 0 := by simp [hci.symm]
  refine Eq.trans ?_ (σ.translateK_boxPush (hTc c) (hT c) _ _
    (fun k => (congrFun (update_axisBox_self hi univ) k).subset)
    (fun k => ⟨univ, isOpen_univ, by rw [congrFun (update_axisBox_self hi univ) k, inter_univ]⟩)
    h2 _ j _).symm
  refine congrArg (σ.boxCast (update_axisBox_self hi univ) j) ?_
  refine Eq.trans (congrArg _ ?_) (σ.upperBoundary_translateK (hTc c) (hT c)
    (fun k _ => isCellCoord_axisBox_univ Z k) (fun k _ => isCellCoord_axisBox_univ Z k)
    (fun k _ => unit_translation_axisBox hc k) ha j h1 h2 _).symm
  exact (σ.translateK_boxPush (hTc c) (hT c) _ _
    (fun k => (congrFun (update_axisBox_singleton Z i univ).symm k).subset)
    (fun k => ⟨univ, isOpen_univ, by rw [congrFun (update_axisBox_singleton Z i univ) k, inter_univ]⟩)
    (unit_translation_axisBox hc') h1 (j + 1) x).symm

omit [Finite ι] in
theorem update_cell_subset (Z : Finset ι) (i : ι) (A : Set ℝ) (k : ι) :
    update (axisBox Z (Ioo 0 1)) i A k ⊆ update (axisBox Z univ) i A k := by
  rcases eq_or_ne k i with rfl | hk
  · simp
  · simpa [hk] using axisBox_subset Z k

omit [Finite ι] in
theorem exists_isOpen_update_cell (Z : Finset ι) (i : ι) (A : Set ℝ) (k : ι) :
    ∃ U, IsOpen U ∧
      update (axisBox Z (Ioo 0 1)) i A k = update (axisBox Z univ) i A k ∩ U := by
  rcases eq_or_ne k i with rfl | hk
  · exact ⟨univ, isOpen_univ, by simp⟩
  · simpa [hk] using exists_isOpen_axisBox Z k

/-- From a cell with one side widened to the whole subspace. -/
def widenToSubspace {Z : Finset ι} {i : ι} (hi : i ∉ Z) (j : ℕ) :
    σ.PartK (coordBox (update (axisBox Z (Ioo 0 1)) i univ)) j →+
      σ.PartK (coordBox (axisBox Z univ)) j :=
  (σ.boxCast (update_axisBox_self hi univ) j).comp
    (σ.boxPush (update_cell_subset Z i univ) (exists_isOpen_update_cell Z i univ) j)

theorem boxPush_boxCast_cell {Z : Finset ι} {i : ι} (hi : i ∉ Z) (j : ℕ)
    (y : σ.PartK (coordBox (update (axisBox Z (Ioo 0 1)) i (Ioo 0 1))) j) :
    σ.boxPush (axisBox_subset Z) (exists_isOpen_axisBox Z) j
        (σ.boxCast (update_axisBox_self hi _) j y) =
      widenToSubspace hi j (σ.boxPush (update_subset_update (subset_univ (Ioo (0 : ℝ) 1)))
        (exists_isOpen_update ⟨Ioo 0 1, isOpen_Ioo, by simp⟩) j y) := by
  have hu := update_axisBox_self hi (Ioo (0 : ℝ) 1)
  have hsub : ∀ k, update (axisBox Z (Ioo 0 1)) i (Ioo 0 1) k ⊆ axisBox Z univ k := fun k =>
    (congrFun hu k).subset.trans (axisBox_subset Z k)
  have hopen : ∀ k, ∃ U, IsOpen U ∧
      update (axisBox Z (Ioo 0 1)) i (Ioo 0 1) k = axisBox Z univ k ∩ U := fun k => by
    rw [congrFun hu k]; exact exists_isOpen_axisBox Z k
  have hsub' : ∀ k, update (axisBox Z (Ioo 0 1)) i (Ioo 0 1) k ⊆
      update (axisBox Z univ) i univ k := fun k => by
    rw [congrFun (update_axisBox_self hi univ) k]; exact hsub k
  have hopen' : ∀ k, ∃ U, IsOpen U ∧ update (axisBox Z (Ioo 0 1)) i (Ioo 0 1) k =
      update (axisBox Z univ) i univ k ∩ U := fun k => by
    rw [congrFun (update_axisBox_self hi univ) k]; exact hopen k
  rw [boxCast, σ.boxPush_boxPush _ _ _ _ hsub hopen, widenToSubspace, AddMonoidHom.comp_apply,
    σ.boxPush_boxPush _ _ _ _ hsub' hopen', boxCast, σ.boxPush_boxPush hsub' hopen' _ _ hsub hopen]

include hπ hp in
theorem widenToSubspace_upperBoundary {Z : Finset ι} {i : ι} (hi : i ∉ Z) (j : ℕ)
    (m : MapsTo p (coordBox (G := G) (update (axisBox Z (Ioo 0 1)) i {0}) :
      Set (WithTrivialAction G (ι → ℝ))) (piece K ∅ (insert i Z) : Set X))
    (hm : IsProperMap (m.restrict p _ (piece K ∅ (insert i Z) : Set X)))
    (z : τ.PartK (piece K ∅ (insert i Z)) (j + 1)) :
    widenToSubspace hi j (σ.upperBoundary (fun k _ => isCellCoord_axisBox_Ioo Z k) 0 j
        (hπ.pullK m hm (j + 1) z)) =
      shiftDown hi j (toSubspace hπ hp (insert i Z) (j + 1) z) := by
  have hu0 : axisBox (insert i Z) (Ioo 0 1) = update (axisBox Z (Ioo 0 1)) i {0} :=
    (update_axisBox_singleton Z i _).symm
  have hsub : ∀ k, axisBox (insert i Z) (Ioo 0 1) k ⊆ update (axisBox Z univ) i {0} k := fun k =>
    (congrFun hu0 k).subset.trans (update_cell_subset Z i {0} k)
  have hopen : ∀ k, ∃ U, IsOpen U ∧
      axisBox (insert i Z) (Ioo 0 1) k = update (axisBox Z univ) i {0} k ∩ U := fun k => by
    rw [congrFun hu0 k]; exact exists_isOpen_update_cell Z i {0} k
  rw [widenToSubspace, AddMonoidHom.comp_apply, shiftDown, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply]
  refine congrArg (σ.boxCast (update_axisBox_self hi univ) j) ?_
  refine (σ.upperBoundary_boxPush _ (fun k _ => isCellCoord_axisBox_univ Z k)
    (fun k _ => axisBox_subset Z k) (fun k _ => exists_isOpen_axisBox Z k) 0 j
    (update_cell_subset Z i {0}) (exists_isOpen_update_cell Z i {0})
    (update_cell_subset Z i univ) (exists_isOpen_update_cell Z i univ) _).trans (congrArg _ ?_)
  rw [pullK_coordBox_congr hπ hu0 (hp.mapsTo_cell (insert i Z))
    (hp.isProperMap_cell (insert i Z)) m hm, toSubspace, AddMonoidHom.comp_apply, boxCast, boxCast,
    σ.boxPush_boxPush _ _ _ _ hsub hopen, σ.boxPush_boxPush _ _ _ _ hsub hopen]

include hTc in
theorem widenToSubspace_translateK {Z : Finset ι} {i : ι} (hi : i ∉ Z) (j : ℕ)
    (h : ∀ k r, r + (Pi.single i (1 : ℝ) : ι → ℝ) k ∈ update (axisBox Z (Ioo 0 1)) i univ k ↔
      r ∈ update (axisBox Z (Ioo 0 1)) i univ k)
    (y : σ.PartK (coordBox (update (axisBox Z (Ioo 0 1)) i univ)) j) :
    widenToSubspace hi j (σ.translateK (hTc i) (hT i) h j y) =
      unitShift hT hTc Z j i (widenToSubspace hi j y) := by
  have hL : ∀ k r, r + (Pi.single i (1 : ℝ) : ι → ℝ) k ∈ update (axisBox Z univ) i univ k ↔
      r ∈ update (axisBox Z univ) i univ k :=
    update_translation (fun k hk r => by simp [hk]) fun r => by simp
  rw [unitShift_of_notMem hT hTc hi, widenToSubspace, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, boxCast,
    σ.translateK_boxPush (hTc i) (hT i)
      (fun k => (congrFun (update_axisBox_self hi univ) k).subset)
      (fun k => ⟨univ, isOpen_univ, by rw [congrFun (update_axisBox_self hi univ) k, inter_univ]⟩)
      (fun k => (congrFun (update_axisBox_self hi univ) k).subset)
      (fun k => ⟨univ, isOpen_univ, by rw [congrFun (update_axisBox_self hi univ) k, inter_univ]⟩)
      hL (unit_translation_axisBox hi),
    σ.translateK_boxPush (hTc i) (hT i) (update_cell_subset Z i univ)
      (exists_isOpen_update_cell Z i univ) (update_cell_subset Z i univ)
      (exists_isOpen_update_cell Z i univ) h hL]

omit [Finite ι] [T2Space X] in
include hπ hp hTc hTπ in
/-- The pull-back to the upper end of a segment is the translate of that to the lower end. -/
theorem pullK_translateK {S : SubMulAction G X} {s₀ s₁ : ι → Set ℝ} {i : ι}
    (t : ∀ k r, r + (Pi.single i (1 : ℝ) : ι → ℝ) k ∈ s₁ k ↔ r ∈ s₀ k)
    (m₀ : MapsTo p (coordBox (G := G) s₀ : Set (WithTrivialAction G (ι → ℝ))) (S : Set X))
    (p₀ : IsProperMap (m₀.restrict p _ (S : Set X)))
    (m₁ : MapsTo p (coordBox (G := G) s₁ : Set (WithTrivialAction G (ι → ℝ))) (S : Set X))
    (p₁ : IsProperMap (m₁.restrict p _ (S : Set X))) (j : ℕ) (z : τ.PartK S j) :
    hπ.pullK m₁ p₁ j z = σ.translateK (hTc i) (hT i) t j (hπ.pullK m₀ p₀ j z) := by
  have hsurj : Surjective ((mapsTo_translation (hTc i) t).restrict (T i)
      (coordBox (G := G) s₀ : Set (WithTrivialAction G (ι → ℝ)))
      (coordBox (G := G) s₁ : Set (WithTrivialAction G (ι → ℝ)))) := fun y =>
    ⟨⟨fun k => y.1.out k - (Pi.single i (1 : ℝ) : ι → ℝ) k, fun k => (t k _).1 (by
      show y.1.out k - _ + _ ∈ s₁ k
      rw [sub_add_cancel]; exact y.2 k)⟩,
      Subtype.ext (funext fun k => (hTc i _ k).trans (sub_add_cancel _ _))⟩
  have pT := IsClosedEmbedding.isProperMap
    (f := (mapsTo_translation (hTc i) t).restrict (T i)
      (coordBox (G := G) s₀ : Set (WithTrivialAction G (ι → ℝ)))
      (coordBox (G := G) s₁ : Set (WithTrivialAction G (ι → ℝ))))
    ⟨(isOpenEmbedding_translation (hTc i) t).isEmbedding,
      by rw [hsurj.range_eq]; exact isClosed_univ⟩
  have hpT : p ∘ T i = p := funext fun x => (hp.eq_iff _ _).2 fun k => by
    rcases eq_or_ne k i with rfl | hk
    · exact ⟨1, by rw [hTc]; simp⟩
    · exact ⟨0, by rw [hTc]; simp [hk]⟩
  refine ((hT i).pushK_pullK (mapsTo_translation (hTc i) t)
    (isOpenEmbedding_translation (hTc i) t) hsurj pT j _).symm.trans ?_
  exact congrArg _ ((hπ.pullK_pullK (hT i) m₁ p₁ _ pT (p₁.comp pT) j z).trans
    ((hπ.comp (hT i)).pullK_congr hπ hpT (hTπ i) _ _ m₀ p₀ j z))

include hTπ in
/-- **The boundary from a face is the shift of degree followed by `1 - tᵢ`.** -/
theorem toSubspace_boundary {Z : Finset ι} {i : ι} (hi : i ∉ Z) (j : ℕ)
    [LocallyCompactSpace (piece K (insert i ∅) Z)]
    (hcut : IsCut (piece K ∅ Z) (piece K (insert i ∅) Z) (piece K ∅ (insert i Z)))
    (z : τ.PartK (piece K ∅ (insert i Z)) (j + 1)) :
    toSubspace hπ hp Z j (hcut.boundary j z) =
      shiftDown hi j (toSubspace hπ hp (insert i Z) (j + 1) z) -
        unitShift hT hTc Z j i (shiftDown hi j (toSubspace hπ hp (insert i Z) (j + 1) z)) := by
  have hs : ∀ k, k ≠ i → IsCellCoord (axisBox Z (Ioo (0 : ℝ) 1) k) := fun k _ =>
    isCellCoord_axisBox_Ioo Z k
  have hlc := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs (B := Icc 0 1) isClosed_Icc.isLocallyClosed)
  have hpair : ({0, 1} : Set ℝ) = {0} ∪ {1} := (singleton_union).symm
  have ha : IsCut (coordBox (G := G) (update (axisBox Z (Ioo 0 1)) i {0}))
      (coordBox (update (axisBox Z (Ioo 0 1)) i {0, 1}))
      (coordBox (update (axisBox Z (Ioo 0 1)) i {1})) :=
    coordBox_isCut _ i hpair (by simp) ⟨Iio 1, isOpen_Iio, by
      ext r; simp only [mem_singleton_iff, mem_inter_iff, mem_insert_iff, mem_Iio]
      exact ⟨fun h => ⟨Or.inl h, h ▸ one_pos⟩, fun h => h.1.resolve_right h.2.ne⟩⟩
  have hb : IsCut (coordBox (G := G) (update (axisBox Z (Ioo 0 1)) i {1}))
      (coordBox (update (axisBox Z (Ioo 0 1)) i {0, 1}))
      (coordBox (update (axisBox Z (Ioo 0 1)) i {0})) :=
    coordBox_isCut _ i (hpair.trans (union_comm _ _)) (by simp) ⟨Ioi 0, isOpen_Ioi, by
      ext r; simp only [mem_singleton_iff, mem_inter_iff, mem_insert_iff, mem_Ioi]
      exact ⟨fun h => ⟨Or.inr h, h ▸ one_pos⟩, fun h => h.1.resolve_left h.2.ne'⟩⟩
  have hseg := isCut_segment (G := G) (s := axisBox Z (Ioo 0 1)) (k := i)
    (zero_lt_one : (0 : ℝ) < 1)
  have hu := update_axisBox_self hi (Ioo (0 : ℝ) 1)
  have hO : MapsTo p (coordBox (G := G) (update (axisBox Z (Ioo 0 1)) i (Ioo 0 1)) :
      Set (WithTrivialAction G (ι → ℝ))) (piece K ∅ Z : Set X) := by
    rw [hu]; exact hp.mapsTo_cell Z
  have hOp : IsProperMap (hO.restrict p _ (piece K ∅ Z : Set X)) := by
    have h := hp.isProperMap_cell Z
    revert hO; rw [hu]; exact fun _ => h
  have m₀ : MapsTo p (coordBox (G := G) (update (axisBox Z (Ioo 0 1)) i {0}) :
      Set (WithTrivialAction G (ι → ℝ))) (piece K ∅ (insert i Z) : Set X) :=
    hp.mapsTo_ends.comp ha.left_subset
  have p₀ : IsProperMap (m₀.restrict p _ (piece K ∅ (insert i Z) : Set X)) :=
    hp.isProperMap_ends.comp hb.isClosedEmbedding.isProperMap
  have m₁ : MapsTo p (coordBox (G := G) (update (axisBox Z (Ioo 0 1)) i {1}) :
      Set (WithTrivialAction G (ι → ℝ))) (piece K ∅ (insert i Z) : Set X) :=
    hp.mapsTo_ends.comp hb.left_subset
  have p₁ : IsProperMap (m₁.restrict p _ (piece K ∅ (insert i Z) : Set X)) :=
    hp.isProperMap_ends.comp ha.isClosedEmbedding.isProperMap
  have t₁ : ∀ k r, r + (Pi.single i (1 : ℝ) : ι → ℝ) k ∈ update (axisBox Z (Ioo 0 1)) i {1} k ↔
      r ∈ update (axisBox Z (Ioo 0 1)) i {0} k :=
    update_translation (fun k hk r => by simp [hk]) (fun r => by simp)
  have t₂ : ∀ k r, r + (Pi.single i (1 : ℝ) : ι → ℝ) k ∈ update (axisBox Z (Ioo 0 1)) i univ k ↔
      r ∈ update (axisBox Z (Ioo 0 1)) i univ k :=
    update_translation (fun k hk r => by simp [hk]) (fun r => by simp)
  rw [toSubspace, AddMonoidHom.comp_apply,
    pullK_coordBox_congr hπ hu hO hOp (hp.mapsTo_cell Z) (hp.isProperMap_cell Z),
    hcut.boundary_pullK hseg hπ (hp.mapsTo_segment hi) hO hp.mapsTo_ends
      (hp.isProperMap_segment hi) hOp hp.isProperMap_ends j z,
    boxPush_boxCast_cell hi, σ.boxPush_boundary_segment hs zero_lt_one j hlc ha hb, map_sub]
  have u₀ : hb.pull (j + 1) (hπ.pullK hp.mapsTo_ends hp.isProperMap_ends (j + 1) z) =
      hπ.pullK m₀ p₀ (j + 1) z :=
    hπ.pullK_pullK σ.isBundleMap_id _ _ _ _ p₀ _ z
  have u₁ : ha.pull (j + 1) (hπ.pullK hp.mapsTo_ends hp.isProperMap_ends (j + 1) z) =
      hπ.pullK m₁ p₁ (j + 1) z :=
    hπ.pullK_pullK σ.isBundleMap_id _ _ _ _ p₁ _ z
  rw [u₀, u₁, pullK_translateK hπ hp hT hTc hTπ t₁ m₀ p₀ m₁ p₁,
    ← σ.upperBoundary_translateK (hTc i) (hT i) hs hs (fun k hk r => by simp [hk])
      (show (0 : ℝ) + (Pi.single i (1 : ℝ) : ι → ℝ) i = 1 by simp) j t₁ t₂,
    widenToSubspace_translateK hT hTc hi, widenToSubspace_upperBoundary hπ hp hi j m₀ p₀,
    toSubspace, AddMonoidHom.comp_apply]

variable [LocallyCompactSpace X]

include hπ hp hT hTc hTπ in
/-- **The classes of the open cell that die on the torus are the relations of the translations.** -/
theorem pushK_cell_eq_zero_iff (hσ : σ.HalfBoxesVanish)
    (hinj : ∀ (C : Finset ι) (i : ι) (j : ℕ), i ∉ C → ∀ x,
      x - unitShift hT hTc ∅ j i x ∈ shiftRelations (unitShift hT hTc ∅ j) C →
        x ∈ shiftRelations (unitShift hT hTc ∅ j) C)
    (C : Finset ι) {j : ℕ} (hj : C.card ≤ j) (x : τ.PartK (piece K ∅ ∅) j) :
    τ.isBundleMap_id.pushK (piece_subset (K := K) C.empty_subset ∅)
        (isOpenEmbedding_piece hp.isClosed C.empty_subset ∅) j x = 0 ↔
      toSubspace hπ hp ∅ j x ∈ shiftRelations (unitShift hT hTc ∅ j) C := by
  classical
  let Φ : ∀ Z j, τ.PartK (piece K ∅ Z) j ≃+ σ.PartK (coordBox (axisBox Z univ)) j := fun Z j =>
    AddEquiv.ofBijective (toSubspace hπ hp Z j) (bijective_toSubspace hπ hp hσ Z j)
  let D : ∀ Z i j, τ.PartK (piece K ∅ (insert i Z)) (j + 1) →+ τ.PartK (piece K ∅ Z) j :=
    fun Z i j => if h : i ∉ Z then ((Φ Z j).symm.toAddMonoidHom.comp (shiftDown h j)).comp
      (Φ (insert i Z) (j + 1)).toAddMonoidHom else 0
  let t : ∀ Z j, ι → τ.PartK (piece K ∅ Z) j →+ τ.PartK (piece K ∅ Z) j := fun Z j c =>
    ((Φ Z j).symm.toAddMonoidHom.comp (unitShift hT hTc Z j c)).comp (Φ Z j).toAddMonoidHom
  have hΦt : ∀ Z j c y, Φ Z j (t Z j c y) = unitShift hT hTc Z j c (Φ Z j y) := fun Z j c y =>
    (Φ Z j).apply_symm_apply _
  have hΦD : ∀ Z i j (h : i ∉ Z) y, Φ Z j (D Z i j y) = shiftDown h j (Φ (insert i Z) (j + 1) y) :=
    fun Z i j h y => by
      simp only [D, dif_pos h]
      exact (Φ Z j).apply_symm_apply _
  -- injectivity on every subspace of small codimension
  have hinj' : ∀ (Z : Finset ι) (C : Finset ι) (i : ι) (j : ℕ), i ∉ C → i ∉ Z → Disjoint C Z →
      Z.card ≤ j → ∀ y, y - unitShift hT hTc Z j i y ∈ shiftRelations (unitShift hT hTc Z j) C →
        y ∈ shiftRelations (unitShift hT hTc Z j) C := by
    intro Z
    induction Z using Finset.induction_on with
    | empty => exact fun C i j hC _ _ _ => hinj C i j hC
    | @insert k Z hk ih =>
      intro C i j hC hiZ hdisj hcard y hy
      rw [Finset.card_insert_of_notMem hk] at hcard
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨hkC, hdisj'⟩ := Finset.disjoint_insert_right.1 hdisj
      have hik : i ≠ k := fun h => hiZ (h ▸ Finset.mem_insert_self k Z)
      have hiZ' : i ∉ Z := fun h => hiZ (Finset.mem_insert_of_mem h)
      refine sub_mem_shiftRelations_of_bijective (shiftDown hk j)
        (bijective_shiftDown hσ hk j) (fun c y hc => shiftDown_unitShift hT hTc hk ?_ ?_ j y)
        (ih C i j hC hiZ' hdisj' (by omega)) hy
      · rcases hc with rfl | hc
        exacts [hiZ', fun h => Finset.disjoint_left.1 hdisj' hc h]
      · rcases hc with rfl | hc
        exacts [hik, fun h => hkC (h ▸ hc)]
  refine (τ.pushK_piece_eq_zero_iff hp.isClosed (D := D) (t := t) ?_ ?_ ?_ ?_
    (Finset.disjoint_empty_right C) (by simpa using hj) x).trans
      (map_mem_shiftRelations_iff (Φ ∅ j).toAddMonoidHom (Φ ∅ j).bijective
        fun c _ y => hΦt ∅ j c y).symm
  · intro Z i j hi
    simp only [D, dif_pos hi]
    exact ((Φ Z j).symm.bijective.comp (bijective_shiftDown hσ hi j)).comp
      (Φ (insert i Z) (j + 1)).bijective
  · intro Z i j c hi hc hci y
    apply (Φ Z j).injective
    rw [hΦD Z i j hi, hΦt, hΦt, hΦD Z i j hi, shiftDown_unitShift hT hTc hi hc hci]
  · intro Z i j hi _ z hcut
    apply (Φ Z j).injective
    rw [map_sub, hΦt, hΦD Z i j hi]
    exact toSubspace_boundary hπ hp hT hTc hTπ hi j hcut z
  · intro C Z i j hC hZ hd hlt y hy
    refine (map_mem_shiftRelations_iff (Φ Z j).toAddMonoidHom (Φ Z j).bijective
      fun c _ y => hΦt Z j c y).1 (hinj' Z C i j hC hZ hd (by omega) _ ?_)
    have := map_mem_shiftRelations (Φ Z j).toAddMonoidHom (t' := unitShift hT hTc Z j)
      (fun c _ y => hΦt Z j c y) hy
    rw [map_sub] at this
    exact (congrArg (fun u => (Φ Z j).toAddMonoidHom y - u) (hΦt Z j i y)) ▸ this

end KTheory.CompactOperatorBundle
