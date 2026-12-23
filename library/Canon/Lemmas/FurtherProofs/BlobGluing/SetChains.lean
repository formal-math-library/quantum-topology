/-
Chains on finite sets with coefficients in a module.
-/
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Tactic.Abel

/-!
# Chains on finite sets

The finitely supported functions on the finite subsets of an ordered type, with coefficients in a
module, form a chain complex by the alternating sum of forgetting an element.  Adding an element
`c` is a contraction of it; two added elements anticommute.  A map of the elements induces a map of
the chains.

## Main definitions

* `FurtherProofs.BlobGluing.setDiff`: the alternating sum of forgetting an element.
* `FurtherProofs.BlobGluing.addPoint`: adding an element.
* `FurtherProofs.BlobGluing.mapSets`: the map induced by a map of the elements.
* `FurtherProofs.BlobGluing.chainsOn`: the chains with coefficients in given submodules.
-/

noncomputable section

namespace FurtherProofs.BlobGluing

variable {R : Type*} [CommRing R] {γ : Type*} [LinearOrder γ] {L : Type*} [AddCommGroup L]
  [Module R L]

/-- The sign of the place of `c` among the elements of `B`. -/
def placeSign (c : γ) (B : Finset γ) : ℤ := (-1) ^ (B.filter (· < c)).card

variable (R L) in
/-- The alternating sum of forgetting an element. -/
def setDiff : (Finset γ →₀ L) →ₗ[R] (Finset γ →₀ L) :=
  Finsupp.lsum R fun B => ∑ c ∈ B, placeSign c B • Finsupp.lsingle (B.erase c)

variable (R L) in
/-- Adding the element `c`, with the sign of its place; zero on the sets that contain it. -/
def addPoint (c : γ) : (Finset γ →₀ L) →ₗ[R] (Finset γ →₀ L) :=
  Finsupp.lsum R fun B =>
    if c ∈ B then 0 else placeSign c B • Finsupp.lsingle (insert c B)

theorem placeSign_mul_self (c : γ) (B : Finset γ) : placeSign c B * placeSign c B = 1 := by
  rw [placeSign, ← mul_pow]; simp

theorem placeSign_insert_of_lt {a c : γ} {B : Finset γ} (h : a < c) (ha : a ∉ B) :
    placeSign c (insert a B) = -placeSign c B := by
  rw [placeSign, placeSign, Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem
    (fun h' => ha (Finset.mem_filter.1 h').1), pow_succ, mul_neg_one]

theorem placeSign_insert_of_le {a c : γ} {B : Finset γ} (h : c ≤ a) :
    placeSign c (insert a B) = placeSign c B := by
  rw [placeSign, placeSign, Finset.filter_insert, if_neg h.not_gt]

theorem setDiff_single (B : Finset γ) (x : L) :
    setDiff R L (Finsupp.single B x) =
      ∑ c ∈ B, placeSign c B • Finsupp.single (B.erase c) x := by
  rw [setDiff, Finsupp.lsum_single, LinearMap.sum_apply]
  rfl

theorem addPoint_single_of_mem {c : γ} {B : Finset γ} (h : c ∈ B) (x : L) :
    addPoint R L c (Finsupp.single B x) = 0 := by
  rw [addPoint, Finsupp.lsum_single, if_pos h, LinearMap.zero_apply]

theorem addPoint_single_of_notMem {c : γ} {B : Finset γ} (h : c ∉ B) (x : L) :
    addPoint R L c (Finsupp.single B x) = placeSign c B • Finsupp.single (insert c B) x := by
  rw [addPoint, Finsupp.lsum_single, if_neg h]
  rfl

/-- Adding an element below all others needs no sign. -/
theorem addPoint_single_of_lt {c : γ} {B : Finset γ} (h : ∀ b ∈ B, c < b) (x : L) :
    addPoint R L c (Finsupp.single B x) = Finsupp.single (insert c B) x := by
  rw [addPoint_single_of_notMem fun hc => lt_irrefl c (h c hc), placeSign,
    Finset.filter_false_of_mem fun b hb => (h b hb).not_gt]
  simp

/-- Adding an element is a contraction. -/
theorem setDiff_addPoint (c : γ) (z : Finset γ →₀ L) :
    setDiff R L (addPoint R L c z) = z - addPoint R L c (setDiff R L z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' h h' => simp only [map_add, h, h']; abel
  | single B x =>
    by_cases hc : c ∈ B
    · have hs : placeSign c (B.erase c) = placeSign c B := by
        conv_rhs => rw [← Finset.insert_erase hc]
        exact (placeSign_insert_of_le le_rfl).symm
      rw [addPoint_single_of_mem hc, map_zero, setDiff_single, map_sum,
        Finset.sum_eq_single_of_mem c hc fun b _ hbc => ?_, map_zsmul,
        addPoint_single_of_notMem (Finset.notMem_erase c B), Finset.insert_erase hc, smul_smul, hs,
        placeSign_mul_self, one_smul, sub_self]
      rw [map_zsmul, addPoint_single_of_mem (Finset.mem_erase.2 ⟨hbc.symm, hc⟩), smul_zero]
    · rw [addPoint_single_of_notMem hc, map_zsmul, setDiff_single, Finset.sum_insert hc,
        placeSign_insert_of_le le_rfl, Finset.erase_insert hc, smul_add, smul_smul,
        placeSign_mul_self, one_smul, sub_eq_add_neg, setDiff_single, map_sum, Finset.smul_sum,
        ← Finset.sum_neg_distrib]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun b hb => ?_)
      have hbc : b ≠ c := fun e => hc (e ▸ hb)
      rw [map_zsmul, addPoint_single_of_notMem fun h => hc (Finset.mem_of_mem_erase h),
        Finset.erase_insert_of_ne hbc.symm, smul_smul, smul_smul, ← neg_smul]
      congr 1
      rcases hbc.lt_or_gt with h | h
      · rw [placeSign_insert_of_le h.le]
        conv_lhs => rw [← Finset.insert_erase hb]
        rw [placeSign_insert_of_lt h (Finset.notMem_erase b B), Finset.insert_erase hb]
        ring
      · rw [placeSign_insert_of_lt h hc]
        conv_lhs => rw [← Finset.insert_erase hb]
        rw [placeSign_insert_of_le h.le, Finset.insert_erase hb]
        ring

/-- Two added elements anticommute. -/
theorem addPoint_addPoint (a b : γ) (z : Finset γ →₀ L) :
    addPoint R L a (addPoint R L b z) = -addPoint R L b (addPoint R L a z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' h h' => simp only [map_add, h, h']; abel
  | single B x =>
    by_cases ha : a ∈ B
    · rw [addPoint_single_of_mem ha, map_zero, neg_zero]
      by_cases hb : b ∈ B
      · rw [addPoint_single_of_mem hb, map_zero]
      · rw [addPoint_single_of_notMem hb, map_zsmul,
          addPoint_single_of_mem (Finset.mem_insert_of_mem ha), smul_zero]
    by_cases hb : b ∈ B
    · rw [addPoint_single_of_mem hb, map_zero, addPoint_single_of_notMem ha, map_zsmul,
        addPoint_single_of_mem (Finset.mem_insert_of_mem hb), smul_zero, neg_zero]
    rcases eq_or_ne a b with rfl | hab
    · rw [addPoint_single_of_notMem ha, map_zsmul,
        addPoint_single_of_mem (Finset.mem_insert_self a B), smul_zero, neg_zero]
    rw [addPoint_single_of_notMem ha, addPoint_single_of_notMem hb, map_zsmul, map_zsmul,
      addPoint_single_of_notMem (by simp [ha, hab]),
      addPoint_single_of_notMem (by simp [hb, hab.symm]),
      Finset.insert_comm, smul_smul, smul_smul, ← neg_smul]
    congr 1
    rcases hab.lt_or_gt with h | h
    · rw [placeSign_insert_of_le h.le, placeSign_insert_of_lt h ha]
      ring
    · rw [placeSign_insert_of_lt h hb, placeSign_insert_of_le h.le]
      ring

/-- An element cannot be added twice. -/
theorem addPoint_self (a : γ) (z : Finset γ →₀ L) : addPoint R L a (addPoint R L a z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' h h' => simp only [map_add, h, h', add_zero]
  | single B x =>
    by_cases ha : a ∈ B
    · rw [addPoint_single_of_mem ha, map_zero]
    · rw [addPoint_single_of_notMem ha, map_zsmul,
        addPoint_single_of_mem (Finset.mem_insert_self a B), smul_zero]

omit [Module R L] in
/-- Every chain is built from the empty set by inserting elements below all others. -/
theorem chain_induction {p : (Finset γ →₀ L) → Prop} (zero : p 0)
    (add : ∀ z z', p z → p z' → p (z + z')) (empty : ∀ x, p (Finsupp.single ∅ x))
    (insert : ∀ a B x, (∀ b ∈ B, a < b) → p (Finsupp.single B x) →
      p (Finsupp.single (insert a B) x)) (z : Finset γ →₀ L) : p z := by
  induction z using Finsupp.induction_linear with
  | zero => exact zero
  | add z z' h h' => exact add z z' h h'
  | single B x =>
    induction B using Finset.induction_on_min with
    | empty => exact empty x
    | insert a B ha h => exact insert a B x ha h

/-- The differential squares to zero. -/
theorem setDiff_setDiff (z : Finset γ →₀ L) : setDiff R L (setDiff R L z) = 0 := by
  induction z using chain_induction with
  | zero => simp
  | add z z' h h' => simp only [map_add, h, h', add_zero]
  | empty x => simp [setDiff_single]
  | insert a B x ha h =>
    rw [← addPoint_single_of_lt (R := R) ha, setDiff_addPoint, map_sub, setDiff_addPoint, h,
      map_zero, sub_zero, sub_self]

section Map

variable {γ' : Type*} [LinearOrder γ'] {L' : Type*} [AddCommGroup L'] [Module R L'] (f : γ → γ')
  (s : L →ₗ[R] L')

/-- The map induced by a map of the elements and a map of the coefficients. -/
def mapSets : (Finset γ →₀ L) →ₗ[R] (Finset γ' →₀ L') :=
  Finsupp.lsum R fun B =>
    B.sort.foldr (fun a g => addPoint R L' (f a) ∘ₗ g) (Finsupp.lsingle ∅ ∘ₗ s)

theorem mapSets_single_empty (x : L) :
    mapSets f s (Finsupp.single ∅ x) = Finsupp.single ∅ (s x) := by
  rw [mapSets, Finsupp.lsum_single, Finset.sort_empty]
  rfl

theorem mapSets_single_insert {a : γ} {B : Finset γ} (h : ∀ b ∈ B, a < b) (x : L) :
    mapSets f s (Finsupp.single (insert a B) x) =
      addPoint R L' (f a) (mapSets f s (Finsupp.single B x)) := by
  rw [mapSets, Finsupp.lsum_single, Finsupp.lsum_single,
    Finset.sort_insert _ (fun b hb => (h b hb).le) fun ha => lt_irrefl a (h a ha)]
  rfl

/-- Adding an element and mapping the elements. -/
theorem mapSets_addPoint (a : γ) (z : Finset γ →₀ L) :
    mapSets f s (addPoint R L a z) = addPoint R L' (f a) (mapSets f s z) := by
  induction z using chain_induction generalizing a with
  | zero => simp
  | add z z' h h' => simp only [map_add, h, h']
  | empty x =>
    rw [addPoint_single_of_lt (by simp), mapSets_single_insert _ _ (by simp)]
  | insert b B x hb h =>
    rw [mapSets_single_insert _ _ hb]
    rcases lt_trichotomy a b with hab | rfl | hab
    · have ha : ∀ c ∈ insert b B, a < c := fun c hc =>
        (Finset.mem_insert.1 hc).elim (fun e => e ▸ hab) fun hc => hab.trans (hb c hc)
      rw [addPoint_single_of_lt ha, mapSets_single_insert _ _ ha, mapSets_single_insert _ _ hb]
    · rw [addPoint_single_of_mem (Finset.mem_insert_self a B), map_zero, addPoint_self]
    · rw [← addPoint_single_of_lt (R := R) hb, addPoint_addPoint, map_neg, addPoint_addPoint (f a),
        ← h]
      by_cases ha : a ∈ B
      · rw [addPoint_single_of_mem ha, map_zero, map_zero, map_zero]
      · have hb' : ∀ c ∈ insert a B, b < c := fun c hc =>
          (Finset.mem_insert.1 hc).elim (fun e => e ▸ hab) (hb c)
        rw [addPoint_single_of_notMem ha, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
          addPoint_single_of_lt hb', mapSets_single_insert _ _ hb']

/-- Mapping the elements commutes with the differential. -/
theorem setDiff_mapSets (z : Finset γ →₀ L) :
    setDiff R L' (mapSets f s z) = mapSets f s (setDiff R L z) := by
  induction z using chain_induction with
  | zero => simp
  | add z z' h h' => simp only [map_add, h, h']
  | empty x => simp [setDiff_single, mapSets_single_empty]
  | insert a B x ha h =>
    rw [mapSets_single_insert _ _ ha, setDiff_addPoint, h, ← addPoint_single_of_lt (R := R) ha,
      setDiff_addPoint, map_sub, mapSets_addPoint]

/-- Mapping the elements twice. -/
theorem mapSets_mapSets {γ'' : Type*} [LinearOrder γ''] {L'' : Type*} [AddCommGroup L'']
    [Module R L''] (f' : γ' → γ'') (s' : L' →ₗ[R] L'') (z : Finset γ →₀ L) :
    mapSets f' s' (mapSets f s z) = mapSets (f' ∘ f) (s' ∘ₗ s) z := by
  induction z using chain_induction with
  | zero => simp
  | add z z' h h' => simp only [map_add, h, h']
  | empty x => simp [mapSets_single_empty]
  | insert a B x ha h =>
    rw [mapSets_single_insert _ _ ha, mapSets_addPoint, h, mapSets_single_insert _ _ ha]
    rfl

/-- Mapping the coefficients only. -/
theorem mapSets_id_single (B : Finset γ) (x : L) :
    mapSets id s (Finsupp.single B x) = Finsupp.single B (s x) := by
  induction B using Finset.induction_on_min with
  | empty => exact mapSets_single_empty _ _ x
  | insert a B ha h => rw [mapSets_single_insert _ _ ha, h, id, addPoint_single_of_lt ha]

/-- The image of a set depends only on the image of its coefficient. -/
theorem mapSets_single_eq (B : Finset γ) (x : L) :
    mapSets f s (Finsupp.single B x) =
      mapSets f (LinearMap.id : L' →ₗ[R] L') (Finsupp.single B (s x)) := by
  rw [← mapSets_id_single, mapSets_mapSets]
  rfl

/-- A set goes to its image up to sign, or to zero. -/
theorem mapSets_single (B : Finset γ) (x : L) :
    ∃ n : ℤ, (n ≠ 0 → (B.image f).card = B.card) ∧
      mapSets f s (Finsupp.single B x) = n • Finsupp.single (B.image f) (s x) := by
  induction B using Finset.induction_on_min with
  | empty => exact ⟨1, by simp, by simp [mapSets_single_empty]⟩
  | insert a B ha h =>
    obtain ⟨n, hn, h⟩ := h
    rw [mapSets_single_insert _ _ ha, h, map_zsmul, Finset.image_insert]
    by_cases hfa : f a ∈ B.image f
    · exact ⟨0, by simp, by rw [addPoint_single_of_mem hfa, smul_zero, zero_smul]⟩
    · refine ⟨n * placeSign (f a) (B.image f), fun h0 => ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hfa, Finset.card_insert_of_notMem fun h' =>
          lt_irrefl a (ha a h'), hn (left_ne_zero_of_mul h0)]
      · rw [addPoint_single_of_notMem hfa, smul_smul]

end Map

section Labels

variable (Q Q' : Set (Finset γ)) (V V' : Finset γ → Submodule R L)

/-- The chains on the sets of the family `Q` with coefficients in the submodules `V B`. -/
def chainsOn : Submodule R (Finset γ →₀ L) where
  carrier := {z | ∀ B, z B ≠ 0 → B ∈ Q ∧ z B ∈ V B}
  zero_mem' B h := absurd rfl h
  add_mem' {z z'} hz hz' B h := by
    rw [Finsupp.add_apply] at h ⊢
    by_cases h0 : z B = 0
    · rw [h0, zero_add] at h ⊢
      exact hz' B h
    · refine ⟨(hz B h0).1, add_mem (hz B h0).2 ?_⟩
      by_cases h0' : z' B = 0
      · exact h0' ▸ zero_mem _
      · exact (hz' B h0').2
  smul_mem' r z hz B h := by
    rw [Finsupp.smul_apply] at h ⊢
    have h0 : z B ≠ 0 := fun h0 => h (by rw [h0, smul_zero])
    exact ⟨(hz B h0).1, Submodule.smul_mem _ r (hz B h0).2⟩

variable {Q Q' V V'}

omit [LinearOrder γ] in
theorem mem_chainsOn {z : Finset γ →₀ L} :
    z ∈ chainsOn Q V ↔ ∀ B, z B ≠ 0 → B ∈ Q ∧ z B ∈ V B :=
  Iff.rfl

omit [LinearOrder γ] in
theorem single_mem_chainsOn {B : Finset γ} {x : L} (hB : B ∈ Q) (hx : x ∈ V B) :
    Finsupp.single B x ∈ chainsOn Q V := fun B' h => by
  rcases eq_or_ne B B' with rfl | hne
  · exact ⟨hB, by rwa [Finsupp.single_eq_same]⟩
  · exact absurd (Finsupp.single_eq_of_ne hne.symm) h

omit [LinearOrder γ] in
/-- A linear map sends chains to a submodule if it does so for a single set. -/
theorem map_mem_of_mem_chainsOn {N : Type*} [AddCommGroup N] [Module R N]
    {f : (Finset γ →₀ L) →ₗ[R] N} {S : Submodule R N}
    (h : ∀ B ∈ Q, ∀ x ∈ V B, f (Finsupp.single B x) ∈ S) {z : Finset γ →₀ L}
    (hz : z ∈ chainsOn Q V) : f z ∈ S := by
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
  exact Submodule.sum_mem _ fun B hB =>
    h B (hz B (Finsupp.mem_support_iff.1 hB)).1 _ (hz B (Finsupp.mem_support_iff.1 hB)).2

omit [LinearOrder γ] in
/-- Linear maps agree on chains if they do so for a single set. -/
theorem map_eq_of_mem_chainsOn {N : Type*} [AddCommGroup N] [Module R N]
    {f g : (Finset γ →₀ L) →ₗ[R] N}
    (h : ∀ B ∈ Q, ∀ x ∈ V B, f (Finsupp.single B x) = g (Finsupp.single B x)) {z : Finset γ →₀ L}
    (hz : z ∈ chainsOn Q V) : f z = g z :=
  sub_eq_zero.1 ((Submodule.mem_bot R).1 (map_mem_of_mem_chainsOn (f := f - g) (S := ⊥)
    (fun B hB x hx => (Submodule.mem_bot R).2 (sub_eq_zero.2 (h B hB x hx))) hz))

/-- The differential keeps coefficients that are allowed on smaller sets. -/
theorem setDiff_mem_chainsOn
    (h : ∀ B ∈ Q, ∀ c ∈ B, V B ≠ ⊥ → B.erase c ∈ Q' ∧ V B ≤ V' (B.erase c)) {z : Finset γ →₀ L}
    (hz : z ∈ chainsOn Q V) : setDiff R L z ∈ chainsOn Q' V' := by
  refine map_mem_of_mem_chainsOn (fun B hB x hx => ?_) hz
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  have hV : V B ≠ ⊥ := fun e => h0 ((Submodule.mem_bot R).1 (e ▸ hx))
  rw [setDiff_single]
  exact Submodule.sum_mem _ fun c hc => zsmul_mem
    (single_mem_chainsOn (h B hB c hc hV).1 ((h B hB c hc hV).2 hx)) _

/-- Adding an element keeps coefficients that are allowed on the larger sets. -/
theorem addPoint_mem_chainsOn {c : γ}
    (h : ∀ B ∈ Q, c ∉ B → V B ≠ ⊥ → insert c B ∈ Q' ∧ V B ≤ V' (insert c B)) {z : Finset γ →₀ L}
    (hz : z ∈ chainsOn Q V) : addPoint R L c z ∈ chainsOn Q' V' := by
  refine map_mem_of_mem_chainsOn (fun B hB x hx => ?_) hz
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  have hV : V B ≠ ⊥ := fun e => h0 ((Submodule.mem_bot R).1 (e ▸ hx))
  by_cases hc : c ∈ B
  · rw [addPoint_single_of_mem hc]
    exact zero_mem _
  · rw [addPoint_single_of_notMem hc]
    exact zsmul_mem (single_mem_chainsOn (h B hB hc hV).1 ((h B hB hc hV).2 hx)) _

/-- A map of the elements and of the coefficients that respects labels respects chains. -/
theorem mapSets_mem_chainsOn {γ' : Type*} [LinearOrder γ'] {L' : Type*} [AddCommGroup L']
    [Module R L'] {f : γ → γ'} {s : L →ₗ[R] L'} {W : Finset γ' → Submodule R L'} {q : ℕ}
    (h : ∀ B, ∀ x ∈ V B, s x ∈ W (B.image f)) {z : Finset γ →₀ L}
    (hz : z ∈ chainsOn {B | B.card = q} V) :
    mapSets f s z ∈ chainsOn (R := R) {B | B.card = q} W := by
  refine map_mem_of_mem_chainsOn (fun B hB x hx => ?_) hz
  obtain ⟨n, hn, he⟩ := mapSets_single (R := R) f s B x
  rw [he]
  rcases eq_or_ne n 0 with rfl | hn'
  · rw [zero_smul]
    exact zero_mem _
  · exact zsmul_mem (single_mem_chainsOn ((hn hn').trans hB) (h B x hx)) n

/-- A nonzero value of the differential comes from a set with one more element. -/
theorem exists_erase_of_setDiff_ne_zero {z : Finset γ →₀ L} {B : Finset γ}
    (h : setDiff R L z B ≠ 0) : ∃ B' c, c ∈ B' ∧ z B' ≠ 0 ∧ B'.erase c = B := by
  by_contra hcon
  push Not at hcon
  refine h ?_
  have hz : setDiff R L z ∈ chainsOn (R := R) {B' | B' ≠ B} fun _ => ⊤ :=
    setDiff_mem_chainsOn (Q := {B' | z B' ≠ 0}) (V := fun _ => ⊤)
      (fun B' hB' c hc _ => ⟨hcon B' c hc hB', le_top⟩) fun B' hB' => ⟨hB', trivial⟩
  by_contra h0
  exact (hz B h0).1 rfl

/-- A nonzero value after adding `c` comes from a set without `c`. -/
theorem exists_insert_of_addPoint_ne_zero {c : γ} {z : Finset γ →₀ L} {B : Finset γ}
    (h : addPoint R L c z B ≠ 0) : ∃ B', c ∉ B' ∧ z B' ≠ 0 ∧ insert c B' = B := by
  by_contra hcon
  push Not at hcon
  have hz : addPoint R L c z ∈ chainsOn (R := R) {B' | B' ≠ B} fun _ => ⊤ :=
    addPoint_mem_chainsOn (Q := {B' | z B' ≠ 0}) (V := fun _ => ⊤)
      (fun B' hB' hc _ => ⟨hcon B' hc hB', le_top⟩) fun B' hB' => ⟨hB', trivial⟩
  exact (hz B h).1 rfl

end Labels

end FurtherProofs.BlobGluing

end
