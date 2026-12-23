import Canon.Lemmas.LanglandsSpectral.HK.Family.ExtendsFixing
import Mathlib.Data.Finset.Max
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Outer horns from spines and a universal triangle

Let simplicial subsets of `C` be indexed by sets of levels in `{0, …, N}`, compatibly with
intersections.  If marked sections extend from the spine of every set of levels to all of it and,
with the part over `{0, 1}` prescribed, from the levels `{0, 1}` and `{0, b}` to `{0, 1, b}`, then
with that part prescribed they extend from the faces opposite to the vertices in any set that
contains `1` and not `0`.  This is the combinatorial step by which a universal edge of a family
with the Segal property fills all horns at its source.

## Main results

* `LanglandsSpectral.LevelParts.extendsFixing_faces`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace LanglandsSpectral

variable {X S C : SSet.{u}} {p : X ⟶ S} {v : C ⟶ S} {M : Set (C _⦋1⦌)} {N : ℕ}

/-- Simplicial subsets indexed by sets of levels, compatibly with intersections. -/
structure LevelParts (C : SSet.{u}) (N : ℕ) where
  /-- The simplices all of whose levels lie in the set. -/
  part : Finset (Fin (N + 1)) → C.Subcomplex
  /-- The levels of a common simplex lie in the intersection. -/
  part_inter : ∀ A B, part (A ∩ B) = part A ⊓ part B
  /-- Every simplex has a level. -/
  part_empty : part ∅ = ⊥

namespace LevelParts

variable (L : LevelParts C N)

/-- More levels give more simplices. -/
theorem part_mono {A B : Finset (Fin (N + 1))} (h : A ⊆ B) : L.part A ≤ L.part B := by
  rw [← Finset.inter_eq_left.2 h, L.part_inter]
  exact inf_le_right

/-- The parts over the pairs of neighbouring levels of a set. -/
def spine (A : Finset (Fin (N + 1))) : C.Subcomplex :=
  ⨆ (a ∈ A) (b ∈ A) (_ : a < b) (_ : ∀ c ∈ A, ¬ (a < c ∧ c < b)), L.part {a, b}

/-- Neighbours give a part of the spine. -/
theorem part_le_spine {A : Finset (Fin (N + 1))} {a b : Fin (N + 1)} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a < b) (h : ∀ c ∈ A, ¬ (a < c ∧ c < b)) : L.part {a, b} ≤ L.spine A :=
  le_iSup₂_of_le a ha (le_iSup₂_of_le b hb (le_iSup₂_of_le hab h le_rfl))

/-- A bound on the parts over neighbours bounds the spine. -/
theorem spine_le {A : Finset (Fin (N + 1))} {R : C.Subcomplex}
    (h : ∀ a ∈ A, ∀ b ∈ A, a < b → (∀ c ∈ A, ¬ (a < c ∧ c < b)) → L.part {a, b} ≤ R) :
    L.spine A ≤ R :=
  iSup₂_le fun a ha => iSup₂_le fun b hb => iSup₂_le fun hab h' => h a ha b hb hab h'

/-- The spine lies in the part of its set. -/
theorem spine_le_part (A : Finset (Fin (N + 1))) : L.spine A ≤ L.part A :=
  L.spine_le fun a ha b hb _ _ => L.part_mono (by simp [Finset.insert_subset_iff, ha, hb])

/-- In a set with two levels each level is on the spine. -/
theorem part_singleton_le_spine {A : Finset (Fin (N + 1))} (hA : 2 ≤ A.card) {c : Fin (N + 1)}
    (hc : c ∈ A) : L.part {c} ≤ L.spine A := by
  by_cases h : (A.filter (c < ·)).Nonempty
  · obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image _ id h
    rw [Finset.mem_filter] at hb
    refine (L.part_mono (B := {c, b}) (by simp)).trans
      (L.part_le_spine hc hb.1 hb.2 fun d hd hd' => ?_)
    exact (hmin d (Finset.mem_filter.2 ⟨hd, hd'.1⟩)).not_gt hd'.2
  · obtain ⟨b₀, hb₀, hne⟩ := Finset.exists_mem_ne (s := A) (by omega) c
    have hlt : b₀ < c := lt_of_le_of_ne
      (not_lt.1 fun hlt => h ⟨b₀, Finset.mem_filter.2 ⟨hb₀, hlt⟩⟩) hne
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (A.filter (· < c)) id
      ⟨b₀, Finset.mem_filter.2 ⟨hb₀, hlt⟩⟩
    rw [Finset.mem_filter] at ha
    refine (L.part_mono (B := {a, c}) (by simp)).trans
      (L.part_le_spine ha.1 hc ha.2 fun d hd hd' => ?_)
    exact (hmax d (Finset.mem_filter.2 ⟨hd, hd'.2⟩)).not_gt hd'.1

/-- A part over at most two levels, neighbours if both occur, lies in the spine. -/
theorem part_inter_pair_le_spine {A : Finset (Fin (N + 1))} (hA : 2 ≤ A.card) {a b : Fin (N + 1)}
    (hab : a < b) (h : a ∈ A → b ∈ A → ∀ c ∈ A, ¬ (a < c ∧ c < b)) :
    L.part ({a, b} ∩ A) ≤ L.spine A := by
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
  · exact (L.part_mono Finset.inter_subset_left).trans (L.part_le_spine ha hb hab (h ha hb))
  · rw [show ({a, b} : Finset (Fin (N + 1))) ∩ A = {a} by grind]
    exact L.part_singleton_le_spine hA ha
  · rw [show ({a, b} : Finset (Fin (N + 1))) ∩ A = {b} by grind]
    exact L.part_singleton_le_spine hA hb
  · rw [show ({a, b} : Finset (Fin (N + 1))) ∩ A = ∅ by grind, L.part_empty]
    exact bot_le

/-- The meet of a spine with a part is bounded by those of the parts over neighbours. -/
theorem spine_inf_le {A : Finset (Fin (N + 1))} {Q R : C.Subcomplex}
    (h : ∀ a ∈ A, ∀ b ∈ A, a < b → (∀ c ∈ A, ¬ (a < c ∧ c < b)) → L.part {a, b} ⊓ Q ≤ R) :
    L.spine A ⊓ Q ≤ R := by
  intro Δ x ⟨hx, hQ⟩
  simp only [spine, Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  obtain ⟨a, ha, b, hb, hab, h', hx⟩ := hx
  exact h a ha b hb hab h' _ ⟨hx, hQ⟩

/-- Unions of simplicial subsets distribute over meets. -/
theorem sup_inf_eq (P Q R : C.Subcomplex) : (P ⊔ Q) ⊓ R = P ⊓ R ⊔ Q ⊓ R :=
  Subfunctor.ext (funext fun _ => Set.union_inter_distrib_right _ _ _)

end LevelParts

/-- A pair that extends with nothing prescribed extends with any prescribed part. -/
theorem ExtendsFixing.of_bot {d₀ : ((⊥ : C.Subcomplex) : SSet.{u}) ⟶ X} {P₀ P Q : C.Subcomplex}
    {d : (P₀ : SSet.{u}) ⟶ X} (h : ExtendsFixing p v M d₀ P Q) (h₀ : P₀ ≤ P) :
    ExtendsFixing p v M d P Q :=
  ⟨h₀, h.le, fun T T' f hf _ => h.extend T T' f hf fun _ _ h => h.elim⟩

namespace LevelParts

variable {n : ℕ} (L : LevelParts C (n + 2)) [Quasicategory S] (hp : IsCoCartesianFibration p)
  {d₀ : ((⊥ : C.Subcomplex) : SSet.{u}) ⟶ X}
  {d : (L.part {0, 1} : SSet.{u}) ⟶ X}
  (hspine : ∀ A, 2 ≤ A.card → ExtendsFixing p v M d₀ (L.spine A) (L.part A))
  (htri : ∀ b, 1 < b →
    ExtendsFixing p v M d (L.part {0, 1} ⊔ L.part {0, b}) (L.part {0, 1, b}))

include hp hspine htri in
/-- The step: from the levels `{0, 1}` and the face opposite to `1` to everything. -/
theorem extendsFixing_face_one {A : Finset (Fin (n + 3))} (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    {b : Fin (n + 3)} (hb : b ∈ A) (hb1 : 1 < b) (hmin : ∀ c ∈ A, 1 < c → b ≤ c) :
    ExtendsFixing p v M d (L.part {0, 1} ⊔ L.part (A.erase 1)) (L.part A) := by
  let T : Finset (Fin (n + 3)) := {0, 1, b}
  let R := A.erase 1
  have h01 : (0 : Fin (n + 3)) < 1 := Fin.zero_lt_one
  have hTA : T ⊆ A := by grind
  have hT : 2 ≤ T.card := le_trans (by rw [Finset.card_pair h01.ne])
    (Finset.card_le_card (s := {0, 1}) (by grind))
  have hR : 2 ≤ R.card := le_trans (by rw [Finset.card_pair (h01.trans hb1).ne])
    (Finset.card_le_card (s := {0, b}) (by grind))
  have v0 : ((0 : Fin (n + 3)) : ℕ) = 0 := rfl
  have v1 : ((1 : Fin (n + 3)) : ℕ) = 1 := rfl
  have hbet : ∀ c : Fin (n + 3), ¬ (0 < c ∧ c < 1) := fun c hc => by omega
  have hA : 2 ≤ A.card := hR.trans (Finset.card_le_card (Finset.erase_subset _ _))
  have h01A : L.part {0, 1} ≤ L.spine A := L.part_le_spine h0 h1 h01 fun c _ hc => hbet c hc
  have e₁ : (L.part {0, 1} ⊔ L.part R) ⊓ L.part T = L.part {0, 1} ⊔ L.part {0, b} := by
    rw [sup_inf_eq, ← L.part_inter, ← L.part_inter]
    congr 1 <;> exact congrArg L.part (by grind)
  -- the face opposite to `1` and the triangle
  have hVW : ExtendsFixing p v M d (L.part {0, 1} ⊔ L.part R)
      (L.part {0, 1} ⊔ L.part R ⊔ L.part T) :=
    ExtendsFixing.sup (e₁ ▸ htri b hb1)
  have e₂ : L.spine A ⊓ L.part T = L.spine T := by
    refine le_antisymm (L.spine_inf_le fun x hx y hy hxy h => ?_) (L.spine_le fun x hx y hy hxy h =>
      le_inf ?_ (L.part_mono (by simp [Finset.insert_subset_iff, hx, hy])))
    · rw [← L.part_inter]
      exact L.part_inter_pair_le_spine hT hxy fun _ _ c hc => h c (hTA hc)
    · refine L.part_le_spine (hTA hx) (hTA hy) hxy fun c hc hc' => ?_
      have h₀ := h 1 (by grind)
      have h₁ := hmin c hc
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> omega
  have hAT : ExtendsFixing p v M d₀ (L.spine A) (L.spine A ⊔ L.part T) :=
    ExtendsFixing.sup (e₂ ▸ hspine T hT)
  have e₃ : (L.spine A ⊔ L.part T) ⊓ L.part R = L.spine R := by
    rw [sup_inf_eq]
    refine le_antisymm (sup_le (L.spine_inf_le fun x hx y hy hxy h => ?_) ?_)
      (L.spine_le fun x hx y hy hxy h => ?_)
    · rw [← L.part_inter]
      exact L.part_inter_pair_le_spine hR hxy fun _ _ c hc => h c (Finset.mem_of_mem_erase hc)
    · rw [← L.part_inter, show T ∩ R = {0, b} by grind]
      refine L.part_le_spine (by grind) (by grind) (h01.trans hb1) fun c hc hc' => ?_
      have hc1 : c ≠ 1 := Finset.ne_of_mem_erase hc
      exact (hmin c (Finset.mem_of_mem_erase hc) (by omega)).not_gt hc'.2
    · by_cases h' : x < 1 ∧ 1 < y
      · obtain rfl : x = 0 := by omega
        have hyb : y ≤ b := not_lt.1 fun hlt =>
          h b (Finset.mem_erase.2 ⟨hb1.ne', hb⟩) ⟨h01.trans hb1, hlt⟩
        obtain rfl : y = b := le_antisymm hyb (hmin y (Finset.mem_of_mem_erase hy) h'.2)
        exact le_sup_of_le_right (le_inf (L.part_mono (by grind)) (L.part_mono (by grind)))
      · refine le_sup_of_le_left (le_inf ?_
          (L.part_mono (by simp [Finset.insert_subset_iff, hx, hy])))
        refine L.part_le_spine (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
          fun c hc hc' => ?_
        by_cases hc1 : c = 1
        · exact h' (hc1 ▸ hc')
        · exact h c (Finset.mem_erase.2 ⟨hc1, hc⟩) hc'
  have hAW : ExtendsFixing p v M d₀ (L.spine A) (L.spine A ⊔ L.part T ⊔ L.part R) :=
    hAT.trans (ExtendsFixing.sup (e₃ ▸ hspine R hR))
  refine hVW.trans ((ExtendsFixing.cancel hp ?_ (hspine A hA)
    (sup_le (sup_le (L.part_mono (by grind)) (L.part_mono (Finset.erase_subset _ _)))
      (L.part_mono hTA))).of_bot (le_sup_left.trans le_sup_left))
  have hle : L.spine A ⊔ L.part T ⊔ L.part R = L.part {0, 1} ⊔ L.part R ⊔ L.part T := by
    refine le_antisymm (sup_le (sup_le (L.spine_le fun x hx y hy hxy h => ?_) le_sup_right)
        (le_sup_right.trans le_sup_left)) (sup_le (sup_le ?_ le_sup_right) ?_)
    · by_cases h' : x = 1 ∨ y = 1
      · refine le_sup_of_le_right (L.part_mono ?_)
        rcases h' with rfl | rfl
        · obtain rfl : y = b := le_antisymm
            (not_lt.1 fun hlt => h b hb ⟨hb1, hlt⟩) (hmin y hy hxy)
          grind
        · obtain rfl : x = 0 := by omega
          grind
      · push Not at h'
        exact le_sup_of_le_left (le_sup_of_le_right
          (L.part_mono (by simp [R, Finset.insert_subset_iff, hx, hy, h'.1, h'.2])))
    · exact (h01A.trans le_sup_left).trans le_sup_left
    · exact le_sup_right.trans le_sup_left
  exact hle ▸ hAW

include hp hspine htri in
/-- **Outer horns**: with the part over `{0, 1}` prescribed, marked sections extend to the levels
of a set from the faces opposite to any of its levels that include `1` and not `0`. -/
theorem extendsFixing_faces (A : Finset (Fin (n + 3))) (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    (hlast : ∃ b ∈ A, 1 < b) (J : Finset (Fin (n + 3))) (hJ : J ⊆ A.erase 0) (hJ1 : 1 ∈ J) :
    ExtendsFixing p v M d (L.part {0, 1} ⊔ J.sup fun i => L.part (A.erase i)) (L.part A) := by
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image (A.filter (1 < ·)) id
    (by obtain ⟨b, hb, hb1⟩ := hlast; exact ⟨b, Finset.mem_filter.2 ⟨hb, hb1⟩⟩)
  rw [Finset.mem_filter] at hb
  have hbase := L.extendsFixing_face_one hp hspine htri h0 h1 hb.1 hb.2
    fun c hc hc1 => hmin c (Finset.mem_filter.2 ⟨hc, hc1⟩)
  have h01A : ({0, 1} : Finset (Fin (n + 3))) ⊆ A := by simp [Finset.insert_subset_iff, h0, h1]
  have hle : ∀ K : Finset (Fin (n + 3)),
      L.part {0, 1} ⊔ K.sup (fun i => L.part (A.erase i)) ≤ L.part A :=
    fun K => sup_le (L.part_mono h01A) (Finset.sup_le fun i _ => L.part_mono (A.erase_subset i))
  suffices h : ∀ K ⊆ J.erase 1, ExtendsFixing p v M d (L.part {0, 1} ⊔ L.part (A.erase 1))
      (L.part {0, 1} ⊔ (insert 1 K).sup fun i => L.part (A.erase i)) by
    refine ExtendsFixing.cancel hp ?_ hbase (hle J)
    exact Finset.insert_erase hJ1 ▸ h _ subset_rfl
  intro K
  induction K using Finset.induction with
  | empty =>
    intro _
    simp only [insert_empty_eq, Finset.sup_singleton]
    exact ⟨le_sup_left, le_rfl, fun T T' f hf hfd =>
      ⟨Subcomplex.homOfLE (fun _ _ hx => MarkedPair.mem_rim.2 ⟨hx, Or.inr hx⟩) ≫ f,
        hf.of_le _, fun _ _ _ => rfl⟩⟩
  | insert j K hjK ih =>
    intro hK
    rw [Finset.insert_subset_iff] at hK
    obtain ⟨hj1, hjJ⟩ := Finset.mem_erase.1 hK.1
    obtain ⟨hj0, hjA⟩ := Finset.mem_erase.1 (hJ hjJ)
    refine (ih hK.2).trans ?_
    have e : L.part {0, 1} ⊔ (insert 1 (insert j K)).sup (fun i => L.part (A.erase i)) =
        L.part {0, 1} ⊔ (insert 1 K).sup (fun i => L.part (A.erase i)) ⊔ L.part (A.erase j) := by
      rw [Finset.insert_comm, Finset.sup_insert, sup_assoc]
      exact congrArg _ (sup_comm _ _)
    rw [e]
    refine ExtendsFixing.sup ?_
    have hmeet : (L.part {0, 1} ⊔ (insert 1 K).sup fun i => L.part (A.erase i)) ⊓
        L.part (A.erase j) =
        L.part {0, 1} ⊔ (insert 1 K).sup fun i => L.part ((A.erase j).erase i) := by
      rw [sup_inf_eq, ← L.part_inter, show ({0, 1} : Finset (Fin (n + 3))) ∩ A.erase j = {0, 1} by
        refine Finset.inter_eq_left.2 ?_
        simp [Finset.insert_subset_iff, h0, h1, hj0.symm, Ne.symm hj1]]
      congr 1
      induction (insert 1 K : Finset (Fin (n + 3))) using Finset.induction with
      | empty => exact le_antisymm inf_le_left bot_le
      | insert i I hiI hI =>
        rw [Finset.sup_insert, Finset.sup_insert, sup_inf_eq, hI, ← L.part_inter]
        congr 2
        ext c
        simp only [Finset.mem_inter, Finset.mem_erase]
        tauto
    rw [hmeet]
    by_cases hlast' : ∃ b ∈ A.erase j, 1 < b
    · refine extendsFixing_faces (A.erase j) (by simp [h0, hj0.symm]) (by simp [h1, Ne.symm hj1])
        hlast' _ ?_ (Finset.mem_insert_self _ _)
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · simp [h1, Ne.symm hj1]
      · obtain ⟨hi1, hiJ⟩ := Finset.mem_erase.1 (hK.2 hi)
        obtain ⟨hi0, hiA⟩ := Finset.mem_erase.1 (hJ hiJ)
        simp [hi0, hiA, show i ≠ j from fun h => hjK (h ▸ hi)]
    · -- only the levels `0` and `1` are left
      push Not at hlast'
      have v0 : ((0 : Fin (n + 3)) : ℕ) = 0 := rfl
      have v1 : ((1 : Fin (n + 3)) : ℕ) = 1 := rfl
      have h2 : A.erase j ⊆ {0, 1} := fun c hc => by
        have := hlast' c hc
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      refine ⟨le_sup_left, sup_le (L.part_mono (by simp [Finset.insert_subset_iff, h0, h1,
          hj0.symm, Ne.symm hj1]))
        (Finset.sup_le fun i _ => L.part_mono (Finset.erase_subset _ _)), fun T T' f hf _ =>
        ⟨Subcomplex.homOfLE (fun _ _ hx => MarkedPair.mem_rim.2
          ⟨hx, Or.inr (le_sup_of_le_left (L.part_mono h2) _ hx)⟩) ≫ f,
          hf.of_le _, fun _ _ _ => rfl⟩⟩
termination_by A.card
decreasing_by exact Finset.card_erase_lt_of_mem hjA

end LevelParts

end LanglandsSpectral
