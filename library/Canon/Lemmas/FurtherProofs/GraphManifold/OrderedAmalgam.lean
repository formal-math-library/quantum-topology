/-
Left orders of amalgamated products of groups.
-/
import Canon.GroupTheory.OrderableGroup
import Mathlib.GroupTheory.PushoutI

/-!
# Left orders of amalgams with prescribed signs

Let groups `G i` be amalgamated along a common subgroup `C`.  If every left order of `C` extends to
all the `G i`, then every left order of one of them extends to the amalgam.  The theorem here is the
version with peripheral structures: on each group there is a family of subsets, closed under
conjugation, and only those left orders are looked at for which each of these subsets consists of
positive elements or of negative elements.  The example is the family of the conjugates of the open
half planes, given by a slope, of some subgroups `ℤ²`.

The proof orders the normal words of the amalgam.  An order on a part of the words that is invariant
under `C`, and under `G i` where that makes sense, extends to one more orbit of some `G i`: the part
below one point of the orbit gives an order of `G i`, and the new orbit is put together with the old
part along what they have in common.  A maximal such order is an order on all words.

## Main definitions

* `GraphManifold.HasSign`: all elements of a set are positive, or all are negative.
* `GraphManifold.IsPeripheral`: peripheral structures.
* `GraphManifold.ConesExtend`: the extension of left orders along a homomorphism.
* `GraphManifold.amalgamPeripheral`: the peripheral structure of an amalgam.

## Main results

* `GraphManifold.exists_isPositiveCone_pushoutI`: left orders extend to the amalgam.
* `GraphManifold.ConesExtend.pushoutI`: the extension of left orders from other subgroups of the
  factors is inherited by the amalgam.
-/

namespace FurtherProofs.GraphManifold

open Group

/-- The elements of `K` have one sign for the positive cone `P`: all of them are positive, or all
of them are negative. -/
def HasSign {A : Type*} [Group A] (P K : Set A) : Prop :=
  K ⊆ P ∨ ∀ k ∈ K, k⁻¹ ∈ P

/-- A peripheral structure on a group: a family of subsets that is invariant under conjugation
and such that a power of each element of one of them exceeds each other element of it.  The
example is the family of the conjugates of the open half planes of some subgroups `ℤ²`. -/
structure IsPeripheral {A : Type*} [Group A] (𝒩 : Set (Set A)) : Prop where
  /-- The family is invariant under conjugation. -/
  conj_mem : ∀ K ∈ 𝒩, ∀ g : A, (fun x => g * x * g⁻¹) '' K ∈ 𝒩
  /-- A power of each element of a member exceeds each other element of it. -/
  exists_pow : ∀ K ∈ 𝒩, ∀ k ∈ K, ∀ l ∈ K, ∃ n : ℕ, k⁻¹ * l ^ n ∈ K

/-- Along `φ : C →* A`: every positive cone of `C` for which `H` has one sign is the trace of a
positive cone of `A` for which every member of `𝒩` has one sign. -/
def ConesExtend {C A : Type*} [Group C] [Group A] (φ : C →* A) (H : Set C) (𝒩 : Set (Set A)) :
    Prop :=
  ∀ P : Set C, IsPositiveCone P → HasSign P H →
    ∃ Q : Set A, IsPositiveCone Q ∧ (∀ K ∈ 𝒩, HasSign Q K) ∧ φ ⁻¹' Q = P

/-- Fewer sets may be asked to have one sign. -/
theorem ConesExtend.mono {C A : Type*} [Group C] [Group A] {φ : C →* A} {H : Set C}
    {𝒩 𝒩' : Set (Set A)} (h : ConesExtend φ H 𝒩) (h' : 𝒩' ⊆ 𝒩) : ConesExtend φ H 𝒩' :=
  fun P hP hPH => (h P hP hPH).imp fun _ hQ => ⟨hQ.1, fun K hK => hQ.2.1 K (h' hK), hQ.2.2⟩

/-- The extension of left orders is carried over by an isomorphism of the larger group. -/
theorem ConesExtend.mulEquiv {C A B : Type*} [Group C] [Group A] [Group B] {φ : C →* A} {H : Set C}
    {𝒩 : Set (Set A)} (h : ConesExtend φ H 𝒩) (e : A ≃* B) :
    ConesExtend (e.toMonoidHom.comp φ) H {K | e ⁻¹' K ∈ 𝒩} := by
  intro P hP hPH
  obtain ⟨Q, ⟨h1, h2, h3, h4⟩, hQ𝒩, hQP⟩ := h P hP hPH
  refine ⟨e.symm ⁻¹' Q, ⟨fun a ha b hb => ?_, ?_, fun a ha ha' => ?_, fun a => ?_⟩, fun K hK => ?_,
    ?_⟩
  · rw [Set.mem_preimage, map_mul]
    exact h1 _ ha _ hb
  · rwa [Set.mem_preimage, map_one]
  · rw [Set.mem_preimage, map_inv] at ha'
    exact h3 _ ha ha'
  · rw [Set.mem_preimage, Set.mem_preimage, map_inv]
    exact (h4 (e.symm a)).imp_left fun h => e.symm.injective (h.trans (map_one _).symm)
  · rcases hQ𝒩 _ hK with h5 | h5
    · exact .inl fun k hk => h5 (by rwa [Set.mem_preimage, e.apply_symm_apply])
    · refine .inr fun k hk => ?_
      rw [Set.mem_preimage, map_inv]
      exact h5 _ (by rwa [Set.mem_preimage, e.apply_symm_apply])
  · rw [← hQP]
    ext c
    simp

/-! ### Total orders on sets and their unions -/

/-- The relation `r` is a strict total order on the set `X`, and it relates members of `X` only. -/
structure IsStrictTotalOn {α : Type*} (X : Set α) (r : α → α → Prop) : Prop where
  /-- Related elements lie in the set. -/
  supp : ∀ u v, r u v → u ∈ X ∧ v ∈ X
  /-- No element is below itself. -/
  irrefl : ∀ u, ¬ r u u
  /-- The relation is transitive. -/
  trans : ∀ u v w, r u v → r v w → r u w
  /-- Any two members of the set are comparable. -/
  total : ∀ u ∈ X, ∀ v ∈ X, r u v ∨ u = v ∨ r v u

/-- The union of two orders over a common part: two elements that belong to different sides are
compared through the common part, and those of the second side come first when no common element
separates them. -/
def amalgamOrder {α : Type*} (X Y : Set α) (r s : α → α → Prop) (u v : α) : Prop :=
  r u v ∨ s u v ∨ (u ∈ X \ Y ∧ v ∈ Y \ X ∧ ∃ w ∈ X ∩ Y, r u w ∧ s w v) ∨
    (u ∈ Y \ X ∧ v ∈ X \ Y ∧ ¬ ∃ w ∈ X ∩ Y, r v w ∧ s w u)

/-- Two total orders that agree on the common part of their sets have a common extension. -/
theorem isStrictTotalOn_amalgamOrder {α : Type*} {X Y : Set α} {r s : α → α → Prop}
    (hr : IsStrictTotalOn X r) (hs : IsStrictTotalOn Y s)
    (h : ∀ u ∈ X ∩ Y, ∀ v ∈ X ∩ Y, (r u v ↔ s u v)) :
    IsStrictTotalOn (X ∪ Y) (amalgamOrder X Y r s) := by
  obtain ⟨r1, r2, r3, r4⟩ := hr
  obtain ⟨s1, s2, s3, s4⟩ := hs
  constructor
  · rintro u v (h | h | h | h)
    · exact ⟨.inl (r1 u v h).1, .inl (r1 u v h).2⟩
    · exact ⟨.inr (s1 u v h).1, .inr (s1 u v h).2⟩
    · exact ⟨.inl h.1.1, .inr h.2.1.1⟩
    · exact ⟨.inr h.1.1, .inl h.2.1.1⟩
  · rintro u (h | h | h | h)
    · exact r2 u h
    · exact s2 u h
    · exact h.1.2 h.2.1.1
    · exact h.1.2 h.2.1.1
  · intro u v w huv hvw
    unfold amalgamOrder at *
    simp only [Set.mem_inter_iff, Set.mem_sdiff] at *
    grind
  · intro u hu v hv
    unfold amalgamOrder
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union] at *
    grind

/-- On the first set the common extension is the first order. -/
theorem amalgamOrder_iff_left {α : Type*} {X Y : Set α} {r s : α → α → Prop}
    (hs : IsStrictTotalOn Y s) (h : ∀ u ∈ X ∩ Y, ∀ v ∈ X ∩ Y, (r u v ↔ s u v)) {u v : α}
    (hu : u ∈ X) (hv : v ∈ X) : amalgamOrder X Y r s u v ↔ r u v := by
  refine ⟨?_, .inl⟩
  rintro (h' | h' | h' | h')
  · exact h'
  · exact (h u ⟨hu, (hs.supp _ _ h').1⟩ v ⟨hv, (hs.supp _ _ h').2⟩).2 h'
  · exact absurd hv h'.2.1.2
  · exact absurd hu h'.1.2

/-- On the second set the common extension is the second order. -/
theorem amalgamOrder_iff_right {α : Type*} {X Y : Set α} {r s : α → α → Prop}
    (hr : IsStrictTotalOn X r) (h : ∀ u ∈ X ∩ Y, ∀ v ∈ X ∩ Y, (r u v ↔ s u v)) {u v : α}
    (hu : u ∈ Y) (hv : v ∈ Y) : amalgamOrder X Y r s u v ↔ s u v := by
  refine ⟨?_, fun h => .inr (.inl h)⟩
  rintro (h' | h' | h' | h')
  · exact (h u ⟨(hr.supp _ _ h').1, hu⟩ v ⟨(hr.supp _ _ h').2, hv⟩).1 h'
  · exact h'
  · exact absurd hu h'.1.2
  · exact absurd hv h'.2.1.2

/-- A permutation that preserves two sets and two orders preserves the common extension. -/
theorem amalgamOrder_map {α : Type*} {X Y : Set α} {r s : α → α → Prop} (e : Equiv.Perm α)
    (hX : ∀ u, e u ∈ X ↔ u ∈ X) (hY : ∀ u, e u ∈ Y ↔ u ∈ Y) (hr : ∀ u v, r (e u) (e v) ↔ r u v)
    (hs : ∀ u v, s (e u) (e v) ↔ s u v) (u v : α) :
    amalgamOrder X Y r s (e u) (e v) ↔ amalgamOrder X Y r s u v := by
  have h (a b : α) : (∃ w ∈ X ∩ Y, r (e a) w ∧ s w (e b)) ↔ ∃ w ∈ X ∩ Y, r a w ∧ s w b :=
    (e.exists_congr fun w => by rw [Set.mem_inter_iff, Set.mem_inter_iff, hX, hY, hr, hs]).symm
  simp only [amalgamOrder, Set.mem_sdiff, hX, hY, hr, hs, h]

/-! ### Adding a free orbit to an ordered set -/

section Orbit

variable {Ω A : Type*} [Group A] [MulAction A Ω] {X Z : Set Ω} {r : Ω → Ω → Prop} {y : Ω}
  {Q P : Set A}

/-- The positive cone that a cut of an ordered set defines on the group: first come the elements
that enlarge the part below `y`, and those that keep it follow a given cone `Q`. -/
def cutCone (Z : Set Ω) (r : Ω → Ω → Prop) (y : Ω) (Q : Set A) : Set A :=
  {a | (∃ z ∈ Z, r (a⁻¹ • z) y ∧ ¬ r z y) ∨ (a ∈ Q ∧ ∀ z ∈ Z, r z y → r (a⁻¹ • z) y)}

/-- The elements of the cone of a cut do not shrink the part below the cut. -/
theorem lt_of_mem_cutCone (hr : IsStrictTotalOn X r) (hZX : Z ⊆ X)
    (hlt : ∀ a : A, ∀ u ∈ Z, ∀ v ∈ Z, r u v → r (a • u) (a • v))
    {a : A} (ha : a ∈ cutCone Z r y Q) {z : Ω} (hz : z ∈ Z) (h : r z y) : r (a⁻¹ • z) y := by
  rcases ha with ⟨w, hw, h1, h2⟩ | ⟨-, h1⟩
  · rcases hr.total z (hZX hz) w (hZX hw) with h3 | rfl | h3
    · exact hr.trans _ _ _ (hlt _ z hz w hw h3) h1
    · exact h1
    · exact absurd (hr.trans _ _ _ h3 h) h2
  · exact h1 z hz h

/-- The cone of a cut is a positive cone. -/
theorem isPositiveCone_cutCone (hr : IsStrictTotalOn X r) (hZX : Z ⊆ X)
    (hZ : ∀ a : A, ∀ z ∈ Z, a • z ∈ Z) (hlt : ∀ a : A, ∀ u ∈ Z, ∀ v ∈ Z, r u v → r (a • u) (a • v))
    (hQ : IsPositiveCone Q) : IsPositiveCone (cutCone Z r y Q) := by
  have hmul : ∀ a ∈ cutCone Z r y Q, ∀ b ∈ cutCone Z r y Q, a * b ∈ cutCone Z r y Q := by
    intro a ha b hb
    have ha' := fun z (hz : z ∈ Z) => lt_of_mem_cutCone hr hZX hlt ha hz
    have hb' := fun z (hz : z ∈ Z) => lt_of_mem_cutCone hr hZX hlt hb hz
    rcases ha with ⟨w, hw, h1, h2⟩ | ⟨ha, -⟩
    · exact .inl ⟨w, hw, by rw [mul_inv_rev, mul_smul]; exact hb' _ (hZ _ _ hw) h1, h2⟩
    · rcases hb with ⟨w, hw, h1, h2⟩ | ⟨hb, -⟩
      · refine .inl ⟨a • w, hZ _ _ hw, by rw [mul_inv_rev, mul_smul, inv_smul_smul]; exact h1,
          fun h => h2 ?_⟩
        simpa using ha' _ (hZ _ _ hw) h
      · exact .inr ⟨hQ.1 a ha b hb, fun z hz h => by
          rw [mul_inv_rev, mul_smul]; exact hb' _ (hZ _ _ hz) (ha' z hz h)⟩
  have hone : (1 : A) ∉ cutCone Z r y Q := by
    rintro (⟨w, -, h1, h2⟩ | ⟨h, -⟩)
    · exact h2 (by simpa using h1)
    · exact hQ.2.1 h
  refine ⟨hmul, hone, fun a ha ha' => hone (by simpa using hmul _ ha _ ha'), fun a => ?_⟩
  by_cases h1 : ∃ z ∈ Z, r (a⁻¹ • z) y ∧ ¬ r z y
  · exact .inr (.inl (.inl h1))
  by_cases h2 : ∃ z ∈ Z, r (a • z) y ∧ ¬ r z y
  · exact .inr (.inr (.inl (by simpa using h2)))
  push Not at h1 h2
  rcases hQ.2.2.2 a with rfl | h | h
  · exact .inl rfl
  · exact .inr (.inl (.inr ⟨h, fun z hz hzy => h2 _ (hZ _ _ hz) (by simpa using hzy)⟩))
  · exact .inr (.inr (.inr ⟨h, fun z hz hzy => h1 _ (hZ _ _ hz) (by simpa using hzy)⟩))

/-- A set that has one sign for `Q` and moves each point in one direction has one sign for the cone
of a cut. -/
theorem hasSign_cutCone (hr : IsStrictTotalOn X r)
    (hZ : ∀ a : A, ∀ z ∈ Z, a • z ∈ Z) (hlt : ∀ a : A, ∀ u ∈ Z, ∀ v ∈ Z, r u v → r (a • u) (a • v))
    {K : Set A} (hQ : HasSign Q K) (hpow : ∀ k ∈ K, ∀ l ∈ K, ∃ n : ℕ, k⁻¹ * l ^ n ∈ K)
    (hK : ∀ z ∈ Z, (∀ k ∈ K, r z (k • z)) ∨ ∀ k ∈ K, r (k • z) z) :
    HasSign (cutCone Z r y Q) K := by
  by_cases h1 : ∃ k ∈ K, ∃ z ∈ Z, r (k⁻¹ • z) y ∧ ¬ r z y
  · obtain ⟨k, hk, z, hz, h2, h3⟩ := h1
    have hw := hZ k⁻¹ z hz
    have hup : ∀ l ∈ K, r (k⁻¹ • z) (l • k⁻¹ • z) := by
      refine (hK _ hw).resolve_right fun h => h3 ?_
      have := h k hk
      rw [smul_inv_smul] at this
      exact hr.trans _ _ _ this h2
    refine .inl fun l hl => .inl ?_
    by_contra h4
    push Not at h4
    have h5 : ∀ n : ℕ, r (l ^ n • k⁻¹ • z) y := by
      intro n
      induction n with
      | zero => simpa using h2
      | succ n ih =>
        rw [pow_succ', mul_smul]
        exact h4 _ (hZ _ _ (hZ _ _ hw)) (by simpa using ih)
    obtain ⟨n, hn⟩ := hpow k hk l hl
    have h6 := hlt k _ hw _ (hZ _ _ hw) (hup _ hn)
    rw [mul_smul, smul_inv_smul, smul_inv_smul] at h6
    exact h3 (hr.trans _ _ _ h6 (h5 n))
  by_cases h1' : ∃ k ∈ K, ∃ z ∈ Z, r (k • z) y ∧ ¬ r z y
  · obtain ⟨k, hk, z, hz, h2, h3⟩ := h1'
    have hdown : ∀ l ∈ K, r (l • z) z := by
      refine (hK _ hz).resolve_left fun h => h3 (hr.trans _ _ _ (h k hk) h2)
    refine .inr fun l hl => .inl ?_
    by_contra h4
    push Not at h4
    have h5 : ∀ n : ℕ, ¬ r (l ^ n • z) y := by
      intro n
      induction n with
      | zero => simpa using h3
      | succ n ih =>
        rw [pow_succ', mul_smul]
        exact fun h => ih (h4 _ (hZ _ _ hz) (by simpa using h))
    obtain ⟨n, hn⟩ := hpow k hk l hl
    have h6 := hlt k _ (hZ _ _ hz) _ hz (hdown _ hn)
    rw [mul_smul, smul_inv_smul] at h6
    exact h5 n (hr.trans _ _ _ h6 h2)
  push Not at h1 h1'
  refine hQ.imp (fun h k hk => .inr ⟨h hk, fun z hz hzy => ?_⟩)
    fun h k hk => .inr ⟨h k hk, fun z hz hzy => ?_⟩
  · exact h1' k hk _ (hZ _ _ hz) (by simpa using hzy)
  · exact h1 k hk _ (hZ _ _ hz) (by simpa using hzy)

/-- The order on the union of an ordered set with an action and a free orbit: the part below `y`
and a positive cone of the group are given. -/
def orbitOrder (Z : Set Ω) (r : Ω → Ω → Prop) (y : Ω) (P : Set A) (u v : Ω) : Prop :=
  (u ∈ Z ∧ v ∈ Z ∧ r u v) ∨ (u ∈ Z ∧ ∃ b : A, v = b • y ∧ r (b⁻¹ • u) y) ∨
    (v ∈ Z ∧ ∃ a : A, u = a • y ∧ ¬ r (a⁻¹ • v) y) ∨
      ∃ a b : A, u = a • y ∧ v = b • y ∧ a⁻¹ * b ∈ P

/-- The order on the union of an ordered set and a free orbit is a total order. -/
theorem isStrictTotalOn_orbitOrder (hr : IsStrictTotalOn X r) (hZX : Z ⊆ X) (hy : y ∈ X)
    (hyZ : y ∉ Z) (hfree : ∀ a : A, a • y = y → a = 1)
    (hZ : ∀ a : A, ∀ z ∈ Z, a • z ∈ Z) (hlt : ∀ a : A, ∀ u ∈ Z, ∀ v ∈ Z, r u v → r (a • u) (a • v))
    (hP : IsPositiveCone P) (hPy : ∀ a ∈ P, ∀ z ∈ Z, r z y → r (a⁻¹ • z) y) :
    IsStrictTotalOn (Z ∪ MulAction.orbit A y) (orbitOrder Z r y P) := by
  have hinj : ∀ a b : A, a • y = b • y → a = b := by
    intro a b h
    have := hfree (b⁻¹ * a) (by rw [mul_smul, h, inv_smul_smul])
    rwa [inv_mul_eq_one, eq_comm] at this
  have hdis : ∀ a : A, a • y ∉ Z := fun a h => hyZ (by simpa using hZ a⁻¹ _ h)
  constructor
  · rintro u v (⟨hu, hv, -⟩ | ⟨hu, b, rfl, -⟩ | ⟨hv, a, rfl, -⟩ | ⟨a, b, rfl, rfl, -⟩)
    · exact ⟨.inl hu, .inl hv⟩
    · exact ⟨.inl hu, .inr ⟨b, rfl⟩⟩
    · exact ⟨.inr ⟨a, rfl⟩, .inl hv⟩
    · exact ⟨.inr ⟨a, rfl⟩, .inr ⟨b, rfl⟩⟩
  · rintro u (⟨hu, hv, h⟩ | ⟨hu, b, rfl, -⟩ | ⟨hv, a, rfl, -⟩ | ⟨a, b, rfl, h, h'⟩)
    · exact hr.irrefl _ h
    · exact hdis _ hu
    · exact hdis _ hv
    · obtain rfl := hinj _ _ h
      exact hP.2.1 (by simpa using h')
  · rintro u v w (⟨hu, hv, h⟩ | ⟨hu, b, rfl, h⟩ | ⟨hv, a, rfl, h⟩ | ⟨a, b, rfl, rfl, h⟩)
      (⟨hv', hw, h'⟩ | ⟨hv', c, rfl, h'⟩ | ⟨hw, c, hc, h'⟩ | ⟨c, d, hc, rfl, h'⟩)
    · exact .inl ⟨hu, hw, hr.trans _ _ _ h h'⟩
    · exact .inr (.inl ⟨hu, c, rfl, hr.trans _ _ _ (hlt _ _ hu _ hv h) h'⟩)
    · exact absurd hv (hc ▸ hdis c)
    · exact absurd hv (hc ▸ hdis c)
    · exact absurd hv' (hdis b)
    · exact absurd hv' (hdis b)
    · obtain rfl := hinj _ _ hc
      refine .inl ⟨hu, hw, ?_⟩
      rcases hr.total (b⁻¹ • w) (hZX (hZ _ _ hw)) y hy with h1 | h1 | h1
      · exact absurd h1 h'
      · exact absurd (h1 ▸ hZ b⁻¹ _ hw) hyZ
      · simpa using hlt b _ (hZ _ _ hu) _ (hZ _ _ hw) (hr.trans _ _ _ h h1)
    · obtain rfl := hinj _ _ hc
      refine .inr (.inl ⟨hu, d, rfl, ?_⟩)
      simpa [mul_smul] using hPy _ h' _ (hZ b⁻¹ _ hu) h
    · exact .inr (.inr (.inl ⟨hw, a, rfl, fun h1 => h (hr.trans _ _ _ (hlt _ _ hv _ hw h') h1)⟩))
    · refine .inr (.inr (.inr ⟨a, c, rfl, rfl, ?_⟩))
      rcases hP.2.2.2 (a⁻¹ * c) with h1 | h1 | h1
      · rw [inv_mul_eq_one] at h1
        exact absurd (h1 ▸ h') h
      · exact h1
      · exact absurd (by simpa [mul_smul] using hPy _ h1 _ (hZ c⁻¹ _ hv) h') h
    · exact absurd hv (hc ▸ hdis c)
    · exact absurd hv (hc ▸ hdis c)
    · exact absurd hv' (hdis b)
    · exact absurd hv' (hdis b)
    · obtain rfl := hinj _ _ hc
      refine .inr (.inr (.inl ⟨hw, a, rfl, fun h1 => h' ?_⟩))
      simpa [mul_smul] using hPy _ h _ (hZ a⁻¹ _ hw) h1
    · obtain rfl := hinj _ _ hc
      refine .inr (.inr (.inr ⟨a, d, rfl, rfl, ?_⟩))
      simpa [mul_assoc] using hP.1 _ h _ h'
  · rintro u (hu | ⟨a, rfl⟩) v (hv | ⟨b, rfl⟩)
    · rcases hr.total u (hZX hu) v (hZX hv) with h | h | h
      · exact .inl (.inl ⟨hu, hv, h⟩)
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl ⟨hv, hu, h⟩))
    · by_cases h : r (b⁻¹ • u) y
      · exact .inl (.inr (.inl ⟨hu, b, rfl, h⟩))
      · exact .inr (.inr (.inr (.inr (.inl ⟨hu, b, rfl, h⟩))))
    · by_cases h : r (a⁻¹ • v) y
      · exact .inr (.inr (.inr (.inl ⟨hv, a, rfl, h⟩)))
      · exact .inl (.inr (.inr (.inl ⟨hv, a, rfl, h⟩)))
    · rcases hP.2.2.2 (a⁻¹ * b) with h | h | h
      · rw [inv_mul_eq_one] at h
        exact .inr (.inl (congrArg (· • y) h))
      · exact .inl (.inr (.inr (.inr ⟨a, b, rfl, rfl, h⟩)))
      · rw [mul_inv_rev, inv_inv] at h
        exact .inr (.inr (.inr (.inr (.inr ⟨b, a, rfl, rfl, h⟩))))

/-- The group preserves the order on the union of the ordered set and the free orbit. -/
theorem orbitOrder_smul (hZ : ∀ a : A, ∀ z ∈ Z, a • z ∈ Z)
    (hlt : ∀ a : A, ∀ u ∈ Z, ∀ v ∈ Z, r u v → r (a • u) (a • v)) (a : A) {u v : Ω}
    (h : orbitOrder Z r y P u v) : orbitOrder Z r y P (a • u) (a • v) := by
  rcases h with ⟨hu, hv, h⟩ | ⟨hu, b, rfl, h⟩ | ⟨hv, b, rfl, h⟩ | ⟨b, c, rfl, rfl, h⟩
  · exact .inl ⟨hZ _ _ hu, hZ _ _ hv, hlt _ _ hu _ hv h⟩
  · exact .inr (.inl ⟨hZ _ _ hu, a * b, (mul_smul _ _ _).symm, by
      rwa [mul_inv_rev, mul_smul, inv_smul_smul]⟩)
  · exact .inr (.inr (.inl ⟨hZ _ _ hv, a * b, (mul_smul _ _ _).symm, by
      rwa [mul_inv_rev, mul_smul, inv_smul_smul]⟩))
  · exact .inr (.inr (.inr ⟨a * b, a * c, (mul_smul _ _ _).symm, (mul_smul _ _ _).symm, by
      rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]⟩))

/-- If every conjugate of `K` has one sign, then `K` moves each element of the union of the ordered
set and the free orbit in one direction. -/
theorem orbitOrder_sign {K : Set A} (hZ : ∀ a : A, ∀ z ∈ Z, a • z ∈ Z)
    (hKZ : ∀ z ∈ Z, (∀ k ∈ K, r z (k • z)) ∨ ∀ k ∈ K, r (k • z) z)
    (hK : ∀ a : A, HasSign P ((fun x => a * x * a⁻¹) '' K)) {u : Ω}
    (hu : u ∈ Z ∪ MulAction.orbit A y) :
    (∀ k ∈ K, orbitOrder Z r y P u (k • u)) ∨ ∀ k ∈ K, orbitOrder Z r y P (k • u) u := by
  rcases hu with hu | ⟨a, rfl⟩
  · exact (hKZ u hu).imp (fun h k hk => .inl ⟨hu, hZ _ _ hu, h k hk⟩)
      fun h k hk => .inl ⟨hZ _ _ hu, hu, h k hk⟩
  · refine (hK a⁻¹).imp (fun h k hk => ?_) fun h k hk => ?_
    · refine .inr (.inr (.inr ⟨a, k * a, rfl, (mul_smul _ _ _).symm, ?_⟩))
      simpa [mul_assoc] using h ⟨k, hk, rfl⟩
    · refine .inr (.inr (.inr ⟨k * a, a, (mul_smul _ _ _).symm, rfl, ?_⟩))
      simpa [mul_assoc] using h _ ⟨k, hk, rfl⟩

/-- On the part of the orbit that was ordered before, the new order is the old one. -/
theorem orbitOrder_iff (hr : IsStrictTotalOn X r) (hyZ : y ∉ Z)
    (hfree : ∀ a : A, a • y = y → a = 1) (hZ : ∀ a : A, ∀ z ∈ Z, a • z ∈ Z) {D : Subgroup A}
    (hD : ∀ a : A, a • y ∈ X → a ∈ D) (hDr : ∀ a ∈ D, ∀ u v, r u v → r (a • u) (a • v))
    (hDP : ∀ a ∈ D, (r y (a • y) ↔ a ∈ P)) {u v : Ω} (hu : u ∈ X) (hv : v ∈ X)
    (huY : u ∈ Z ∪ MulAction.orbit A y) (hvY : v ∈ Z ∪ MulAction.orbit A y) :
    r u v ↔ orbitOrder Z r y P u v := by
  have hinj : ∀ a b : A, a • y = b • y → a = b := by
    intro a b h
    have := hfree (b⁻¹ * a) (by rw [mul_smul, h, inv_smul_smul])
    rwa [inv_mul_eq_one, eq_comm] at this
  have hdis : ∀ a : A, a • y ∉ Z := fun a h => hyZ (by simpa using hZ a⁻¹ _ h)
  have hDr' : ∀ a ∈ D, ∀ u v, r (a⁻¹ • u) v ↔ r u (a • v) := fun a ha u v =>
    ⟨fun h => by simpa using hDr a ha _ _ h, fun h => by simpa using hDr a⁻¹ (inv_mem ha) _ _ h⟩
  constructor
  · intro h
    rcases huY with huZ | ⟨a, rfl⟩ <;> rcases hvY with hvZ | ⟨b, rfl⟩
    · exact .inl ⟨huZ, hvZ, h⟩
    · exact .inr (.inl ⟨huZ, b, rfl, (hDr' b (hD b hv) _ _).2 h⟩)
    · exact .inr (.inr (.inl ⟨hvZ, a, rfl, fun h' => hr.irrefl _
        (hr.trans _ _ _ h ((hDr' a (hD a hu) _ _).1 h'))⟩))
    · refine .inr (.inr (.inr ⟨a, b, rfl, rfl,
        (hDP _ (mul_mem (inv_mem (hD a hu)) (hD b hv))).1 ?_⟩))
      rw [mul_smul]
      simpa using hDr a⁻¹ (inv_mem (hD a hu)) _ _ h
  · rintro (⟨-, -, h⟩ | ⟨huZ, b, rfl, h⟩ | ⟨hvZ, a, rfl, h⟩ | ⟨a, b, rfl, rfl, h⟩)
    · exact h
    · exact (hDr' b (hD b hv) _ _).1 h
    · rcases hr.total _ hu _ hv with h' | h' | h'
      · exact h'
      · exact absurd (h' ▸ hvZ) (hdis a)
      · exact absurd ((hDr' a (hD a hu) _ _).2 h') h
    · have h1 := (hDP _ (mul_mem (inv_mem (hD a hu)) (hD b hv))).2 h
      have h2 := hDr a (hD a hu) _ _ h1
      rwa [mul_smul, smul_inv_smul] at h2

end Orbit

/-! ### Orders on parts of a set with actions of several groups -/

section Tree

variable {ι : Type*} {C : Type*} [Group C] {G : ι → Type*} [∀ i, Group (G i)] {φ : ∀ i, C →* G i}
  {H : Set C} {𝒩 : ∀ i, Set (Set (G i))} {Ω : Type*} [MulAction C Ω] [∀ i, MulAction (G i) Ω]
  {F : ι → Set Ω} {X : Set Ω} {S : ι → Set Ω} {r : Ω → Ω → Prop}

/-- An order on a part `X` of a set with actions of several groups: it is invariant under the common
subgroup `C`, on the part `S i` also under `G i`, and the prescribed sets move each element in one
direction.  The part `X` contains with an element outside `F i` its whole orbit under `G i`. -/
structure IsTreeOrder (H : Set C) (𝒩 : ∀ i, Set (Set (G i))) (F : ι → Set Ω) (X : Set Ω)
    (S : ι → Set Ω) (r : Ω → Ω → Prop) : Prop where
  /-- The relation is a total order on the part. -/
  order : IsStrictTotalOn X r
  /-- The part is invariant under the common subgroup. -/
  base_mem : ∀ c : C, ∀ u ∈ X, c • u ∈ X
  /-- The order is invariant under the common subgroup. -/
  base_lt : ∀ c : C, ∀ u v, r u v → r (c • u) (c • v)
  /-- The invariant parts lie in the ordered part. -/
  subset : ∀ i, S i ⊆ X
  /-- The part `S i` is invariant under `G i`. -/
  mem : ∀ i, ∀ a : G i, ∀ u ∈ S i, a • u ∈ S i
  /-- On `S i` the order is invariant under `G i`. -/
  lt : ∀ i, ∀ a : G i, ∀ u ∈ S i, ∀ v ∈ S i, r u v → r (a • u) (a • v)
  /-- An element outside `F i` lies in `S i`. -/
  star : ∀ i, ∀ u ∈ X, u ∉ F i → u ∈ S i
  /-- The set `H` moves each element in one direction. -/
  base_sign : ∀ u ∈ X, (∀ k ∈ H, r u (k • u)) ∨ ∀ k ∈ H, r (k • u) u
  /-- The members of `𝒩 i` move each element of `S i` in one direction. -/
  sign : ∀ i, ∀ K ∈ 𝒩 i, ∀ u ∈ S i, (∀ k ∈ K, r u (k • u)) ∨ ∀ k ∈ K, r (k • u) u

/-- An order on a part extends to one more orbit. -/
theorem IsTreeOrder.exists_extension (h : IsTreeOrder H 𝒩 F X S r)
    (h𝒩 : ∀ i, IsPeripheral (𝒩 i)) (hH : ∀ i, φ i '' H ∈ 𝒩 i)
    (hext : ∀ i, ConesExtend (φ i) H (𝒩 i)) (hφ : ∀ i, ∀ c : C, ∀ u : Ω, φ i c • u = c • u)
    (hfree : ∀ i, ∀ a : G i, ∀ u : Ω, a • u = u → a = 1)
    (hinj : ∀ i, Function.Injective (φ i))
    (hF : ∀ i, ∀ u ∈ F i, ∀ a : G i, a • u ∈ F i → a ∈ (φ i).range)
    (hFF : ∀ i j u, u ∉ F i → u ∉ F j → i = j) {i : ι} {y : Ω} (hy : y ∈ X) (hyF : y ∈ F i)
    (hyS : y ∉ S i) :
    ∃ (X' : Set Ω) (S' : ι → Set Ω) (r' : Ω → Ω → Prop), IsTreeOrder H 𝒩 F X' S' r' ∧ X ⊆ X' ∧
      (∀ j, S j ⊆ S' j) ∧ (∀ u v, r u v → r' u v) ∧ y ∈ S' i := by
  have hbase (c : C) (u v : Ω) : r (c • u) (c • v) ↔ r u v :=
    ⟨fun h' => by simpa using h.base_lt c⁻¹ _ _ h', h.base_lt c u v⟩
  -- the order of `C` at the point `y`
  have hP₀ : IsPositiveCone {c : C | r y (c • y)} := by
    refine ⟨fun a ha b hb => ?_, fun h1 => h.order.irrefl y (by simpa using h1), fun a ha ha' => ?_,
      fun a => ?_⟩
    · have := (hbase a _ _).2 hb
      rw [Set.mem_ofPred_eq, mul_smul]
      exact h.order.trans _ _ _ ha this
    · have := (hbase a _ _).2 ha'
      rw [smul_inv_smul] at this
      exact h.order.irrefl _ (h.order.trans _ _ _ ha this)
    · rcases h.order.total y hy (a • y) (h.base_mem a y hy) with h1 | h1 | h1
      · exact .inr (.inl h1)
      · refine .inl (hinj i ?_)
        rw [map_one]
        exact hfree i _ y (by rw [hφ, ← h1])
      · refine .inr (.inr ?_)
        have := (hbase a⁻¹ _ _).2 h1
        rwa [inv_smul_smul] at this
  have hP₀H : HasSign {c : C | r y (c • y)} H :=
    (h.base_sign y hy).imp (fun h1 k hk => h1 k hk) fun h1 k hk => by
      have := (hbase k⁻¹ _ _).2 (h1 k hk)
      rwa [inv_smul_smul] at this
  obtain ⟨Q, hQ, hQN, hQP⟩ := hext i _ hP₀ hP₀H
  have hQP' (c : C) : φ i c ∈ Q ↔ r y (c • y) := by
    rw [← Set.mem_preimage, hQP, Set.mem_ofPred_eq]
  -- the cone of the cut at `y`
  have hP := isPositiveCone_cutCone (y := y) h.order (h.subset i) (h.mem i) (h.lt i) hQ
  have hPN (K) (hK : K ∈ 𝒩 i) := hasSign_cutCone (y := y) h.order (h.mem i) (h.lt i) (hQN K hK)
    ((h𝒩 i).exists_pow K hK) (h.sign i K hK)
  have hPy (a : G i) (ha : a ∈ cutCone (S i) r y Q) (z : Ω) (hz : z ∈ S i) :=
    lt_of_mem_cutCone h.order (h.subset i) (h.lt i) ha hz
  have hD (a : G i) (ha : a • y ∈ X) : a ∈ (φ i).range := by
    by_contra h1
    exact hyS (by simpa using h.mem i a⁻¹ _ (h.star i _ ha fun h2 => h1 (hF i y hyF a h2)))
  have hDr (a : G i) (ha : a ∈ (φ i).range) (u v : Ω) (huv : r u v) : r (a • u) (a • v) := by
    obtain ⟨c, rfl⟩ := ha
    rw [hφ, hφ]
    exact h.base_lt c u v huv
  have hDP (a : G i) (ha : a ∈ (φ i).range) : r y (a • y) ↔ a ∈ cutCone (S i) r y Q := by
    constructor
    · intro h1
      refine .inr ⟨?_, fun z hz hzy => ?_⟩
      · obtain ⟨c, rfl⟩ := ha
        rwa [hQP', ← hφ i]
      · have := hDr a⁻¹ (inv_mem ha) _ _ (h.order.trans _ _ _ hzy h1)
        rwa [inv_smul_smul] at this
    · rintro (⟨z, hz, h1, h2⟩ | ⟨h1, -⟩)
      · have h3 := hDr a ha _ _ h1
        rw [smul_inv_smul] at h3
        rcases h.order.total y hy z (h.subset i hz) with h4 | rfl | h4
        · exact h.order.trans _ _ _ h4 h3
        · exact absurd hz hyS
        · exact absurd h4 h2
      · obtain ⟨c, rfl⟩ := ha
        rwa [hφ, ← hQP']
  -- the order on the union of `S i` and the new orbit, and its union with the old order
  have hs := isStrictTotalOn_orbitOrder h.order (h.subset i) hy hyS (fun a => hfree i a y) (h.mem i)
    (h.lt i) hP hPy
  have hrs : ∀ u ∈ X ∩ (S i ∪ MulAction.orbit (G i) y), ∀ v ∈ X ∩ (S i ∪ MulAction.orbit (G i) y),
      (r u v ↔ orbitOrder (S i) r y (cutCone (S i) r y Q) u v) := fun u hu v hv =>
    orbitOrder_iff h.order hyS (fun a => hfree i a y) (h.mem i) hD hDr hDP hu.1 hv.1 hu.2 hv.2
  have hsign (K) (hK : K ∈ 𝒩 i) (u : Ω) (hu : u ∈ S i ∪ MulAction.orbit (G i) y) :=
    orbitOrder_sign (h.mem i) (h.sign i K hK) (fun a => hPN _ ((h𝒩 i).conj_mem K hK a)) hu
  have hY (a : G i) (u : Ω) (hu : u ∈ S i ∪ MulAction.orbit (G i) y) :
      a • u ∈ S i ∪ MulAction.orbit (G i) y :=
    hu.imp (h.mem i a u) fun h1 => MulAction.mem_orbit_of_mem_orbit a h1
  refine ⟨X ∪ (S i ∪ MulAction.orbit (G i) y),
    fun j => {u | u ∈ S j ∨ j = i ∧ u ∈ MulAction.orbit (G i) y},
    amalgamOrder X (S i ∪ MulAction.orbit (G i) y) r
      (orbitOrder (S i) r y (cutCone (S i) r y Q)), ?_, Set.subset_union_left,
    fun j u hu => .inl hu, fun u v huv => .inl huv, .inr ⟨rfl, MulAction.mem_orbit_self y⟩⟩
  refine ⟨isStrictTotalOn_amalgamOrder h.order hs hrs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro c u (hu | hu)
    · exact .inl (h.base_mem c u hu)
    · rw [← hφ i]
      exact .inr (hY _ _ hu)
  · intro c u v huv
    refine (amalgamOrder_map (MulAction.toPerm c) (fun u => ?_) (fun u => ?_) (hbase c)
      (fun u v => ?_) u v).2 huv
    · exact ⟨fun h1 => by simpa using h.base_mem c⁻¹ _ h1, h.base_mem c u⟩
    · rw [MulAction.toPerm_apply, ← hφ i]
      exact ⟨fun h1 => by simpa using hY (φ i c)⁻¹ _ h1, hY _ u⟩
    · rw [MulAction.toPerm_apply, MulAction.toPerm_apply, ← hφ i, ← hφ i]
      exact ⟨fun h1 => by simpa using orbitOrder_smul (h.mem i) (h.lt i) (φ i c)⁻¹ h1,
        orbitOrder_smul (h.mem i) (h.lt i) _⟩
  · rintro j u (hu | ⟨rfl, hu⟩)
    · exact .inl (h.subset j hu)
    · exact .inr (.inr hu)
  · rintro j a u (hu | ⟨rfl, hu⟩)
    · exact .inl (h.mem j a u hu)
    · exact .inr ⟨rfl, MulAction.mem_orbit_of_mem_orbit a hu⟩
  · intro j a u hu v hv huv
    by_cases hj : j = i
    · subst hj
      have hu' : u ∈ S j ∪ MulAction.orbit (G j) y := hu.imp id And.right
      have hv' : v ∈ S j ∪ MulAction.orbit (G j) y := hv.imp id And.right
      rw [amalgamOrder_iff_right h.order hrs hu' hv'] at huv
      exact .inr (.inl (orbitOrder_smul (h.mem j) (h.lt j) a huv))
    · have hu' : u ∈ S j := hu.resolve_right fun h => hj h.1
      have hv' : v ∈ S j := hv.resolve_right fun h => hj h.1
      rw [amalgamOrder_iff_left hs hrs (h.subset j hu') (h.subset j hv')] at huv
      exact .inl (h.lt j a u hu' v hv' huv)
  · intro j u hu huF
    by_cases huX : u ∈ X
    · exact .inl (h.star j u huX huF)
    · rcases hu with hu | hu | ⟨a, rfl⟩
      · exact absurd hu huX
      · exact absurd (h.subset i hu) huX
      · refine .inr ⟨hFF _ _ _ huF fun h1 => huX ?_, a, rfl⟩
        obtain ⟨c, rfl⟩ := hF i y hyF a h1
        simpa only [hφ] using h.base_mem c y hy
  · rintro u (hu | hu)
    · exact (h.base_sign u hu).imp (fun h1 k hk => .inl (h1 k hk)) fun h1 k hk => .inl (h1 k hk)
    · refine (hsign _ (hH i) u hu).imp (fun h1 k hk => .inr (.inl ?_))
        fun h1 k hk => .inr (.inl ?_)
      · rw [← hφ i]
        exact h1 _ ⟨k, hk, rfl⟩
      · rw [← hφ i]
        exact h1 _ ⟨k, hk, rfl⟩
  · rintro j K hK u (hu | ⟨rfl, hu⟩)
    · exact (h.sign j K hK u hu).imp (fun h1 k hk => .inl (h1 k hk)) fun h1 k hk => .inl (h1 k hk)
    · exact (hsign K hK u (.inr hu)).imp (fun h1 k hk => .inr (.inl (h1 k hk)))
        fun h1 k hk => .inr (.inl (h1 k hk))

/-- The union of a chain of orders on parts is an order on a part. -/
theorem isTreeOrder_sUnion {c : Set (Set Ω × (ι → Set Ω) × (Ω → Ω → Prop))}
    (hc : ∀ p ∈ c, IsTreeOrder H 𝒩 F p.1 p.2.1 p.2.2) (hchain : IsChain (· ≤ ·) c) :
    IsTreeOrder H 𝒩 F {u | ∃ p ∈ c, u ∈ p.1} (fun i => {u | ∃ p ∈ c, u ∈ p.2.1 i})
      fun u v => ∃ p ∈ c, p.2.2 u v := by
  have hdir (p) (hp : p ∈ c) (q) (hq : q ∈ c) : ∃ o ∈ c, p ≤ o ∧ q ≤ o := by
    rcases hchain.total hp hq with h | h
    · exact ⟨q, hq, h, le_rfl⟩
    · exact ⟨p, hp, le_rfl, h⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro u v ⟨p, hp, h⟩
    exact ⟨⟨p, hp, ((hc p hp).order.supp _ _ h).1⟩, p, hp, ((hc p hp).order.supp _ _ h).2⟩
  · rintro u ⟨p, hp, h⟩
    exact (hc p hp).order.irrefl _ h
  · rintro u v w ⟨p, hp, h⟩ ⟨q, hq, h'⟩
    obtain ⟨o, ho, hpo, hqo⟩ := hdir p hp q hq
    exact ⟨o, ho, (hc o ho).order.trans _ _ _ (hpo.2.2 _ _ h) (hqo.2.2 _ _ h')⟩
  · rintro u ⟨p, hp, hu⟩ v ⟨q, hq, hv⟩
    obtain ⟨o, ho, hpo, hqo⟩ := hdir p hp q hq
    exact ((hc o ho).order.total u (hpo.1 hu) v (hqo.1 hv)).imp (fun h => ⟨o, ho, h⟩)
      (Or.imp id fun h => ⟨o, ho, h⟩)
  · rintro a u ⟨p, hp, hu⟩
    exact ⟨p, hp, (hc p hp).base_mem a u hu⟩
  · rintro a u v ⟨p, hp, h⟩
    exact ⟨p, hp, (hc p hp).base_lt a u v h⟩
  · rintro i u ⟨p, hp, hu⟩
    exact ⟨p, hp, (hc p hp).subset i hu⟩
  · rintro i a u ⟨p, hp, hu⟩
    exact ⟨p, hp, (hc p hp).mem i a u hu⟩
  · rintro i a u ⟨p, hp, hu⟩ v ⟨q, hq, hv⟩ ⟨o, ho, h⟩
    obtain ⟨o₁, ho₁, h1, h2⟩ := hdir p hp q hq
    obtain ⟨o₂, ho₂, h3, h4⟩ := hdir o ho o₁ ho₁
    exact ⟨o₂, ho₂, (hc o₂ ho₂).lt i a u (h4.2.1 i (h1.2.1 i hu)) v (h4.2.1 i (h2.2.1 i hv))
      (h3.2.2 _ _ h)⟩
  · rintro i u ⟨p, hp, hu⟩ huF
    exact ⟨p, hp, (hc p hp).star i u hu huF⟩
  · rintro u ⟨p, hp, hu⟩
    exact ((hc p hp).base_sign u hu).imp (fun h k hk => ⟨p, hp, h k hk⟩)
      fun h k hk => ⟨p, hp, h k hk⟩
  · rintro i K hK u ⟨p, hp, hu⟩
    exact ((hc p hp).sign i K hK u hu).imp (fun h k hk => ⟨p, hp, h k hk⟩)
      fun h k hk => ⟨p, hp, h k hk⟩

/-- An order on a part extends to the whole set, when the groups have only one orbit together. -/
theorem IsTreeOrder.exists_univ (h : IsTreeOrder H 𝒩 F X S r)
    (h𝒩 : ∀ i, IsPeripheral (𝒩 i)) (hH : ∀ i, φ i '' H ∈ 𝒩 i)
    (hext : ∀ i, ConesExtend (φ i) H (𝒩 i)) (hφ : ∀ i, ∀ c : C, ∀ u : Ω, φ i c • u = c • u)
    (hfree : ∀ i, ∀ a : G i, ∀ u : Ω, a • u = u → a = 1)
    (hinj : ∀ i, Function.Injective (φ i))
    (hF : ∀ i, ∀ u ∈ F i, ∀ a : G i, a • u ∈ F i → a ∈ (φ i).range)
    (hFF : ∀ i j u, u ∉ F i → u ∉ F j → i = j) (hne : X.Nonempty)
    (huniv : ∀ Y : Set Ω, Y.Nonempty → (∀ i, ∀ a : G i, ∀ u ∈ Y, a • u ∈ Y) → Y = Set.univ) :
    ∃ r' : Ω → Ω → Prop, IsTreeOrder H 𝒩 F Set.univ (fun _ => Set.univ) r' ∧
      ∀ u v, r u v → r' u v := by
  obtain ⟨⟨X', S', r'⟩, hle, hmax⟩ := zorn_le_nonempty₀
    {p : Set Ω × (ι → Set Ω) × (Ω → Ω → Prop) | IsTreeOrder H 𝒩 F p.1 p.2.1 p.2.2}
    (fun c hc hchain _ _ => ⟨({u | ∃ p ∈ c, u ∈ p.1}, fun i => {u | ∃ p ∈ c, u ∈ p.2.1 i},
      fun u v => ∃ p ∈ c, p.2.2 u v), isTreeOrder_sUnion (fun p hp => hc hp) hchain, fun p hp =>
      ⟨fun u hu => ⟨p, hp, hu⟩, fun i u hu => ⟨p, hp, hu⟩, fun u v h => ⟨p, hp, h⟩⟩⟩) (X, S, r) h
  · have hX' : ∀ i, S' i = X' := by
      intro i
      refine Set.Subset.antisymm (hmax.1.subset i) fun y hy => ?_
      by_contra hyS
      by_cases hyF : y ∈ F i
      · obtain ⟨X₁, S₁, r₁, h1, h2, h3, h4, h5⟩ := hmax.1.exists_extension h𝒩 hH hext hφ hfree hinj
          hF hFF hy hyF hyS
        have h6 := hmax.2 (y := (X₁, S₁, r₁)) h1 ⟨h2, h3, h4⟩
        exact hyS (h6.2.1 i h5)
      · exact hyS (hmax.1.star i y hy hyF)
    have hXu : X' = Set.univ := by
      refine huniv X' (hne.mono hle.1) fun i a u hu => ?_
      rw [← hX' i] at hu ⊢
      exact hmax.1.mem i a u hu
    refine ⟨r', ?_, hle.2.2⟩
    have h7 : S' = fun _ => Set.univ := funext fun i => (hX' i).trans hXu
    have h8 : IsTreeOrder H 𝒩 F X' S' r' := hmax.1
    rwa [h7, hXu] at h8

/-- A positive cone of one of the groups gives an order on its orbit of a point that lies in all the
sets `F j`. -/
theorem isTreeOrder_orbit (h𝒩 : ∀ i, IsPeripheral (𝒩 i)) (hH : ∀ i, φ i '' H ∈ 𝒩 i)
    (hφ : ∀ i, ∀ c : C, ∀ u : Ω, φ i c • u = c • u)
    (hfree : ∀ i, ∀ a : G i, ∀ u : Ω, a • u = u → a = 1)
    (hF : ∀ i, ∀ u ∈ F i, ∀ a : G i, a • u ∈ F i → a ∈ (φ i).range)
    (hFF : ∀ i j u, u ∉ F i → u ∉ F j → i = j) (hFC : ∀ i, ∀ c : C, ∀ u ∈ F i, c • u ∈ F i)
    {e : Ω} (he : ∀ i, e ∈ F i) {i : ι} {P : Set (G i)} (hP : IsPositiveCone P)
    (hPN : ∀ K ∈ 𝒩 i, HasSign P K) :
    IsTreeOrder H 𝒩 F (MulAction.orbit (G i) e) (fun j => {u | j = i ∧ u ∈ MulAction.orbit (G i) e})
      (orbitOrder ∅ (fun _ _ => False) e P) := by
  have h0 : IsStrictTotalOn {e} fun _ _ : Ω => False :=
    ⟨fun _ _ h => h.elim, fun _ h => h, fun _ _ _ h => h.elim, fun u hu v hv =>
      .inr (.inl (hu.trans hv.symm))⟩
  have hs := isStrictTotalOn_orbitOrder h0 (Set.empty_subset _) rfl (Set.notMem_empty e)
    (fun a => hfree i a e) (fun _ _ h => h.elim) (fun _ _ h => h.elim) hP fun _ _ _ h => h.elim
  rw [Set.empty_union] at hs
  have hsmul (a : G i) {u v : Ω} (h : orbitOrder ∅ (fun _ _ => False) e P u v) :
      orbitOrder ∅ (fun _ _ => False) e P (a • u) (a • v) :=
    orbitOrder_smul (fun _ _ h => h.elim) (fun _ _ h => h.elim) a h
  have hsign (K) (hK : K ∈ 𝒩 i) (u : Ω) (hu : u ∈ MulAction.orbit (G i) e) :=
    orbitOrder_sign (Z := ∅) (r := fun _ _ => False) (fun _ _ h => h.elim) (fun _ h => h.elim)
      (fun a => hPN _ ((h𝒩 i).conj_mem K hK a)) (.inr hu)
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c u hu
    rw [← hφ i]
    exact MulAction.mem_orbit_of_mem_orbit _ hu
  · intro c u v h
    rw [← hφ i, ← hφ i]
    exact hsmul _ h
  · exact fun j u hu => hu.2
  · rintro j a u ⟨rfl, hu⟩
    exact ⟨rfl, MulAction.mem_orbit_of_mem_orbit a hu⟩
  · rintro j a u ⟨rfl, hu⟩ v - h
    exact hsmul a h
  · rintro j _ ⟨a, rfl⟩ h
    refine ⟨hFF _ _ _ h fun h1 => h ?_, a, rfl⟩
    obtain ⟨c, rfl⟩ := hF i e (he i) a h1
    simpa only [hφ] using hFC j c e (he j)
  · intro u hu
    refine (hsign _ (hH i) u hu).imp (fun h1 k hk => ?_) fun h1 k hk => ?_
    · rw [← hφ i]
      exact h1 _ ⟨k, hk, rfl⟩
    · rw [← hφ i]
      exact h1 _ ⟨k, hk, rfl⟩
  · rintro j K hK u ⟨rfl, hu⟩
    exact hsign K hK u hu

end Tree

/-! ### Amalgams -/

section Amalgam

open Monoid

variable {ι : Type*} {C : Type*} [Group C] {G : ι → Type*} [∀ i, Group (G i)] {φ : ∀ i, C →* G i}
  {H : Set C} {𝒩 : ∀ i, Set (Set (G i))}

/-- The peripheral structure of an amalgam: all conjugates of the members of those of the
factors. -/
def amalgamPeripheral (φ : ∀ i, C →* G i) (𝒩 : ∀ i, Set (Set (G i))) : Set (Set (PushoutI φ)) :=
  {K | ∃ i, ∃ L ∈ 𝒩 i, ∃ g : PushoutI φ, K = (fun x => g * PushoutI.of i x * g⁻¹) '' L}

/-- A factor moves a normal word that does not begin in this factor to one that does, unless the
element lies in the common subgroup. -/
theorem mem_range_of_fstIdx_smul_ne [DecidableEq ι] [∀ i, DecidableEq (G i)]
    {d : PushoutI.NormalWord.Transversal φ} {i : ι} {w : PushoutI.NormalWord d}
    (hw : w.fstIdx ≠ some i) {a : G i} (h : (a • w).fstIdx ≠ some i) : a ∈ (φ i).range := by
  by_contra ha
  rw [← PushoutI.NormalWord.of_smul_eq_smul, ← PushoutI.NormalWord.cons_eq_smul a w hw ha] at h
  exact h rfl

/-- The peripheral structure of an amalgam is a peripheral structure. -/
theorem isPeripheral_amalgamPeripheral (h𝒩 : ∀ i, IsPeripheral (𝒩 i)) :
    IsPeripheral (amalgamPeripheral φ 𝒩) where
  conj_mem := by
    rintro _ ⟨i, L, hL, g, rfl⟩ g'
    refine ⟨i, L, hL, g' * g, ?_⟩
    rw [Set.image_image]
    simp only [mul_inv_rev, mul_assoc]
  exists_pow := by
    rintro _ ⟨i, L, hL, g, rfl⟩ _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩
    obtain ⟨n, hn⟩ := (h𝒩 i).exists_pow L hL k hk l hl
    refine ⟨n, k⁻¹ * l ^ n, hn, ?_⟩
    simp only [map_mul, map_inv, map_pow, conj_pow, mul_inv_rev, inv_inv]
    simp only [mul_assoc, inv_mul_cancel_left]

/-- **Left orders of an amalgam.**  Let the groups `G i` be amalgamated along `C`, with peripheral
structures `𝒩 i` that contain the image of `H ⊆ C`.  If every left order of `C` for which `H` has
one sign extends to each `G i` so that the members of `𝒩 i` have one sign, then every such left
order of one of the factors extends to the amalgam so that all conjugates of all members of the
`𝒩 j` have one sign. -/
theorem exists_isPositiveCone_pushoutI (hφ : ∀ i, Function.Injective (φ i))
    (h𝒩 : ∀ i, IsPeripheral (𝒩 i)) (hH : ∀ i, φ i '' H ∈ 𝒩 i)
    (hext : ∀ i, ConesExtend (φ i) H (𝒩 i)) (i : ι) {P : Set (G i)} (hP : IsPositiveCone P)
    (hPN : ∀ K ∈ 𝒩 i, HasSign P K) :
    ∃ Q : Set (PushoutI φ), IsPositiveCone Q ∧ (∀ K ∈ amalgamPeripheral φ 𝒩, HasSign Q K) ∧
      PushoutI.of i ⁻¹' Q = P := by
  classical
  obtain ⟨d⟩ := PushoutI.NormalWord.transversal_nonempty φ hφ
  have hcompat (i : ι) (c : C) (w : PushoutI.NormalWord d) : φ i c • w = c • w := by
    rw [← PushoutI.NormalWord.of_smul_eq_smul, PushoutI.of_apply_eq_base,
      PushoutI.NormalWord.base_smul_eq_smul]
  have hfree' (g : PushoutI φ) (w : PushoutI.NormalWord d) (h : g • w = w) : g = 1 := by
    simpa using congrArg PushoutI.NormalWord.prod h
  have hfree (i : ι) (a : G i) (w : PushoutI.NormalWord d) (h : a • w = w) : a = 1 := by
    refine PushoutI.of_injective hφ i ?_
    rw [map_one]
    exact hfree' _ w (by rw [PushoutI.NormalWord.of_smul_eq_smul, h])
  let F (i : ι) : Set (PushoutI.NormalWord d) := {w | w.fstIdx ≠ some i}
  have hF (i : ι) (w) (hw : w ∈ F i) (a : G i) (h : a • w ∈ F i) : a ∈ (φ i).range :=
    mem_range_of_fstIdx_smul_ne hw h
  have hFF (i j : ι) (w : PushoutI.NormalWord d) (h : w ∉ F i) (h' : w ∉ F j) : i = j := by
    simp only [F, Set.mem_ofPred_eq, ne_eq, not_not] at h h'
    exact Option.some_injective _ (h.symm.trans h')
  have h0 := isTreeOrder_orbit (F := F) h𝒩 hH hcompat hfree hF hFF (fun _ _ _ h => h)
    (e := PushoutI.NormalWord.empty) (fun _ h => by cases h) hP hPN
  have huniv (Y : Set (PushoutI.NormalWord d)) (hY : Y.Nonempty)
      (hmem : ∀ i, ∀ a : G i, ∀ u ∈ Y, a • u ∈ Y) : Y = Set.univ := by
    have h1 (g : PushoutI φ) : ∀ u ∈ Y, g • u ∈ Y := by
      induction g using PushoutI.induction_on with
      | of j a => simpa only [PushoutI.NormalWord.of_smul_eq_smul] using hmem j a
      | base c =>
        simpa only [← PushoutI.of_apply_eq_base φ i, PushoutI.NormalWord.of_smul_eq_smul] using
          hmem i (φ i c)
      | mul x y hx hy => exact fun u hu => by rw [mul_smul]; exact hx _ (hy u hu)
    obtain ⟨u, hu⟩ := hY
    refine Set.eq_univ_of_forall fun w => ?_
    have h2 := h1 (w.prod * u.prod⁻¹) u hu
    have h3 : (w.prod * u.prod⁻¹) • u = w :=
      PushoutI.NormalWord.prod_injective (by
        rw [PushoutI.NormalWord.prod_smul, inv_mul_cancel_right])
    rwa [h3] at h2
  obtain ⟨r, hr, hr0⟩ := h0.exists_univ h𝒩 hH hext hcompat hfree hφ hF hFF
    ⟨_, MulAction.mem_orbit_self _⟩ huniv
  have hsmul (g : PushoutI φ) : ∀ u v, r u v → r (g • u) (g • v) := by
    induction g using PushoutI.induction_on with
    | of j a =>
      simpa only [PushoutI.NormalWord.of_smul_eq_smul] using fun u v =>
        hr.lt j a u (Set.mem_univ u) v (Set.mem_univ v)
    | base c => simpa only [PushoutI.NormalWord.base_smul_eq_smul] using hr.base_lt c
    | mul x y hx hy => exact fun u v h => by rw [mul_smul, mul_smul]; exact hx _ _ (hy _ _ h)
  have hone : ¬ r PushoutI.NormalWord.empty ((1 : PushoutI φ) • PushoutI.NormalWord.empty) := by
    rw [one_smul]
    exact hr.order.irrefl _
  have hmul (g : PushoutI φ) (hg : r PushoutI.NormalWord.empty (g • PushoutI.NormalWord.empty))
      (g' : PushoutI φ) (hg' : r PushoutI.NormalWord.empty (g' • PushoutI.NormalWord.empty)) :
      r PushoutI.NormalWord.empty ((g * g') • PushoutI.NormalWord.empty) := by
    rw [mul_smul]
    exact hr.order.trans _ _ _ hg (hsmul g _ _ hg')
  refine ⟨{g | r PushoutI.NormalWord.empty (g • PushoutI.NormalWord.empty)},
    ⟨hmul, hone, fun g hg hg' => hone (by simpa using hmul _ hg _ hg'), fun g => ?_⟩, ?_, ?_⟩
  · rcases hr.order.total PushoutI.NormalWord.empty (Set.mem_univ _)
      (g • PushoutI.NormalWord.empty) (Set.mem_univ _) with h | h | h
    · exact .inr (.inl h)
    · exact .inl (hfree' g _ h.symm)
    · exact .inr (.inr (by simpa using hsmul g⁻¹ _ _ h))
  · rintro _ ⟨j, L, hL, g, rfl⟩
    refine (hr.sign j L hL (g⁻¹ • PushoutI.NormalWord.empty) (Set.mem_univ _)).imp ?_ ?_
    · rintro h _ ⟨k, hk, rfl⟩
      have := hsmul g _ _ (h k hk)
      rwa [smul_inv_smul, ← PushoutI.NormalWord.of_smul_eq_smul, ← mul_smul, ← mul_smul] at this
    · rintro h _ ⟨k, hk, rfl⟩
      have := hsmul (g * (PushoutI.of j k)⁻¹) _ _ (h k hk)
      rw [← PushoutI.NormalWord.of_smul_eq_smul, mul_smul, inv_smul_smul, smul_inv_smul,
        ← mul_smul] at this
      simpa [mul_assoc] using this
  · ext a
    have h1 : a ∈ P → r PushoutI.NormalWord.empty (a • PushoutI.NormalWord.empty) := fun h =>
      hr0 _ _ (.inr (.inr (.inr ⟨1, a, (one_smul _ _).symm, rfl, by simpa using h⟩)))
    rw [Set.mem_preimage, Set.mem_ofPred_eq, PushoutI.NormalWord.of_smul_eq_smul]
    refine ⟨fun h => ?_, h1⟩
    rcases hP.2.2.2 a with rfl | h2 | h2
    · exact absurd h (by rw [one_smul]; exact hr.order.irrefl _)
    · exact h2
    · have h3 := hr0 (a • PushoutI.NormalWord.empty) PushoutI.NormalWord.empty
        (.inr (.inr (.inr ⟨a, 1, rfl, (one_smul _ _).symm, by simpa using h2⟩)))
      exact absurd (hr.order.trans _ _ _ h h3) (hr.order.irrefl _)

/-- The extension of left orders from a further peripheral subgroup is inherited. -/
theorem ConesExtend.pushoutI (hφ : ∀ i, Function.Injective (φ i))
    (h𝒩 : ∀ i, IsPeripheral (𝒩 i)) (hH : ∀ i, φ i '' H ∈ 𝒩 i)
    (hext : ∀ i, ConesExtend (φ i) H (𝒩 i)) {D : Type*} [Group D] {i : ι} {ψ : D →* G i}
    {K : Set D} (h : ConesExtend ψ K (𝒩 i)) :
    ConesExtend ((PushoutI.of (φ := φ) i).comp ψ) K (amalgamPeripheral φ 𝒩) := by
  intro P hP hKP
  obtain ⟨Q, hQ, hNQ, hQP⟩ := h P hP hKP
  obtain ⟨R, hR, hconj, hRQ⟩ := exists_isPositiveCone_pushoutI hφ h𝒩 hH hext i hQ hNQ
  refine ⟨R, hR, hconj, ?_⟩
  rw [MonoidHom.coe_comp, Set.preimage_comp, hRQ, hQP]

end Amalgam

end FurtherProofs.GraphManifold
