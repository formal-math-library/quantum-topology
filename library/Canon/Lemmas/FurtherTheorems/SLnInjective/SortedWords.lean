/-
Values of framed tangles on top of a sorted word with two sides and vertices.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.ArcPeeling
import Canon.Lemmas.FurtherTheorems.SLnInjective.ArcWords

/-!
# Values of the tangles on top of a sorted word

A function of the framed tangles on top of a word satisfies the skein relations. The word consists
of letters `z`, which belong to two sides, and of letters `!z`, of which the last ones are pairs of
strands of vertices. Crossings inside a side, crossings of the strands of a vertex and exchanges of
vertices act as units, and a vertex in front of the other strands with both strands at neighbours in
one side is zero. Then all values are multiples of one.

## Main definitions

* `FurtherTheorems.SLnInjective.IsSorted`: the relations.
* `FurtherTheorems.SLnInjective.sortedTangle`: the tangle with the one value.

## Main results

* `FurtherTheorems.SLnInjective.IsSorted.mem_span_sortedTangle`: the values are multiples of one.
* `FurtherTheorems.SLnInjective.IsSorted.eq_zero`: they vanish if a side has too few letters.
-/

open CategoryTheory MonoidalCategory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {s t w : List Bool} {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]
  {n m : ℕ} {z : Bool}

attribute [local instance] FT.strandPairing FT.strandPairing'

/-- The relations for the strands of both directions. -/
def IsSkein (p : Rˣ) (ζ κ δ : R) (l : (FT.of s ⟶ FT.of []) → Q) : Prop :=
  ∀ x, IsSkeinFunctional (FT.of [x]) (FT.of [!x]) p ζ κ δ l

/-- The relations hold on top of a tangle. -/
theorem IsSkein.comp {p : Rˣ} {ζ κ δ : R} {l : (FT.of s ⟶ FT.of []) → Q} (h : IsSkein p ζ κ δ l)
    (g : FT.of s ⟶ FT.of t) : IsSkein p ζ κ δ fun f => l (g ≫ f) := fun x => by
  simpa using (h x).comp g (𝟙 _)

/-- **The last strand may be taken in front of the others.** -/
theorem IsSkein.mem_span_arc {p : Rˣ} {ζ κ δ : R} {l : (FT.of s ⟶ FT.of []) → Q}
    (h : IsSkein p ζ κ δ l) (hs : s = w ++ [!z]) (f : FT.of s ⟶ FT.of []) :
    l f ∈ Submodule.span R {x | ∃ (b₁ b₂ : List Bool) (h : s = b₁ ++ [z] ++ b₂ ++ [!z])
      (g : FT.of (b₁ ++ b₂) ⟶ FT.of []), x = l (arc (capOf z) b₁ b₂ h rfl ≫ g)} := by
  subst hs
  refine Submodule.span_mono ?_ (SLnInjective.mem_span_arc z l h f)
  rintro _ ⟨b₁, b₂, h, g, rfl⟩
  exact ⟨b₁, b₂, by rw [h], g, rfl⟩

/-- The last strand of a sorted word may be taken in front of the others. -/
theorem IsSkein.mem_span_joinAt {p : Rˣ} {ζ κ δ : R}
    {l : (FT.of (zWord z (n + 1) (m + 1)) ⟶ FT.of []) → Q} (hl : IsSkein p ζ κ δ l)
    (f : FT.of (zWord z (n + 1) (m + 1)) ⟶ FT.of []) :
    l f ∈ Submodule.span R {x | ∃ (i : ℕ) (hi : i ≤ n) (g : FT.of (zWord z n m) ⟶ FT.of []),
        x = l (joinAt z i hi ≫ g)} := by
  refine Submodule.span_mono ?_
    (hl.mem_span_arc ((zWord_add z (n + 1) m 1).trans (List.append_nil _)) f)
  rintro _ ⟨b₁, b₂, h, g, rfl⟩
  obtain ⟨h₁, h₂, h₃⟩ := eq_zWord_of_eq h
  have ht : zWord z n m = b₁ ++ b₂ := by
    rw [h₂, h₃]
    exact zWord_eq' z (by omega)
  have hg : ∀ {t : List Bool} (ht : t = b₁ ++ b₂), ∃ g' : FT.of t ⟶ FT.of [],
      arc (capOf z) b₁ b₂ h rfl ≫ g = arc (capOf z) b₁ b₂ h ht ≫ g' := by
    rintro _ rfl
    exact ⟨g, rfl⟩
  obtain ⟨g', hg'⟩ := hg ht
  have h₄ : arc (capOf z) b₁ b₂ h ht = joinAt z b₁.length (by omega) :=
    arc_congr (d := [z]) (e := [!z]) (capOf z) h₂ h₃
  exact ⟨b₁.length, by omega, g', by rw [hg', h₄]⟩

/-- A sorted word with different numbers of letters. -/
theorem IsSkein.eq_zero {p : Rˣ} {ζ κ δ : R} {l : (FT.of (zWord z n m) ⟶ FT.of []) → Q}
    (hl : IsSkein p ζ κ δ l) (h : n ≠ m) (f : FT.of (zWord z n m) ⟶ FT.of []) : l f = 0 := by
  induction m generalizing n with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    have hs : zWord z (n + 1) 0 = List.replicate n z ++ [!!z] := by
      simp [zWord, List.replicate_succ']
    have h₁ := hl.mem_span_arc hs f
    rw [Set.eq_empty_of_forall_notMem (s := {x | _})] at h₁
    · simpa using h₁
    · rintro _ ⟨b₁, b₂, h₂, -⟩
      have h₃ : (!z) ∈ zWord z (n + 1) 0 := by
        rw [h₂]
        simp
      simp [zWord] at h₃
  | succ m ih =>
    cases n with
    | zero =>
      have h₁ := hl.mem_span_arc ((zWord_add z 0 m 1).trans (List.append_nil _)) f
      rw [Set.eq_empty_of_forall_notMem (s := {x | _})] at h₁
      · simpa using h₁
      · rintro _ ⟨b₁, b₂, h₂, -⟩
        exact absurd (eq_zWord_of_eq h₂).1 (by omega)
    | succ n =>
      have h₁ := hl.mem_span_joinAt f
      refine (Submodule.mem_bot R).1 (Submodule.span_le.2 ?_ h₁)
      rintro _ ⟨i, hi, g, rfl⟩
      exact (Submodule.mem_bot R).2 (ih (hl.comp _) (by omega) g)

/-! ### One side -/

/-- The nested arcs of a sorted word. -/
def nestedArcs (z : Bool) : (n : ℕ) → (FT.of (zWord z n n) ⟶ FT.of [])
  | 0 => 𝟙 _
  | n + 1 => joinAt z 0 (Nat.zero_le n) ≫ nestedArcs z n

/-- **One side.** If crossings of the last strands act as units, the values are multiples of one. -/
theorem IsSkein.mem_span_nestedArcs {p : Rˣ} {ζ κ δ : R}
    {l : (FT.of (zWord z n n) ⟶ FT.of []) → Q} (hl : IsSkein p ζ κ δ l)
    (h : ∀ i, n ≤ i → i + 2 ≤ n + n → IsEigen l (front [!z] [!z]) i (p : R))
    (f : FT.of (zWord z n n) ⟶ FT.of []) : l f ∈ Submodule.span R {l (nestedArcs z n)} := by
  induction n with
  | zero => exact mem_span_closed l hl f
  | succ n ih =>
    have h₁ (i : ℕ) (hi : i ≤ n) (g : FT.of (zWord z n n) ⟶ FT.of []) :
        l (joinAt z i hi ≫ g) ∈ Submodule.span R {l (joinAt z i hi ≫ nestedArcs z n)} := by
      refine ih (hl.comp _) (fun j hj hj' => ?_) g
      exact (h (j + 1) (by omega) (by omega)).arc_right (d := [z]) (e := [!z]) (capOf z) _ _
        (by simp; omega)
    refine Submodule.span_le.2 ?_ (hl.mem_span_joinAt f)
    rintro _ ⟨i, hi, g, rfl⟩
    refine Submodule.span_le.2 ?_ (h₁ i hi g)
    rw [Set.singleton_subset_iff]
    cases i with
    | zero => exact Submodule.mem_span_singleton_self _
    | succ i =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
      have h₂ := joinAt_comp_joinAt_of_le z (n := n) (m := n) (i := i) (j := 0) (by omega)
        (Nat.zero_le i)
      have h₃ : joinAt z (i + 1) hi ≫ nestedArcs z (n + 1) =
          put (back [!z] [!z]) (zWord z (n + 2) n) [] (zWord_add z (n + 2) n 2)
            (zWord_add z (n + 2) n 2) ≫ joinAt z 0 (by omega) ≫ joinAt z i (by omega) ≫
              nestedArcs z n := by
        rw [nestedArcs, ← Category.assoc, h₂]
        simp only [Category.assoc]
      rw [h₃]
      have h₄ := (h (n + 2 + n) (by omega) (by omega)).back (zWord z (n + 2) n) []
        (zWord_add z (n + 2) n 2) (by simp [zWord]) (joinAt z 0 (by omega) ≫
            joinAt z i (by omega) ≫ nestedArcs z n)
      rw [h₄]
      exact Submodule.smul_mem _ _ (h₁ 0 (by omega) _)

/-! ### Two sides and vertices -/

/-- The letters `z` of a sorted word belong to two sides, the first `a` letters to the first one.
The last `2 k` letters are the strands of `k` vertices. -/
structure IsSorted (p μ : Rˣ) (ζ κ δ : R) (a k : ℕ)
    (l : (FT.of (zWord z n m) ⟶ FT.of []) → Q) : Prop where
  /-- The relations for crossings, kinks and circles. -/
  skein : IsSkein p ζ κ δ l
  /-- Crossings of neighbours in one side. -/
  side (i : ℕ) : i + 2 ≤ n → i + 1 ≠ a → IsEigen l (front [z] [z]) i (p : R)
  /-- Crossings of the strands of one vertex. -/
  legs (i j : ℕ) : j < k → i + 2 * (j + 1) = n + m → IsEigen l (front [!z] [!z]) i (μ : R)
  /-- Neighbouring vertices. -/
  exchange (i j : ℕ) : j + 1 < k → i + 2 * (j + 2) = n + m →
    IsEigen l (front [!z, !z] [!z, !z]) i (((1 : Rˣ) : R))
  /-- Both strands of the last vertex end at neighbours in one side. -/
  fork {n' m' : ℕ} (hn : n' + 2 = n) (hm : m' + 2 = m) (i : ℕ) (hi : i ≤ n')
    (g : FT.of (zWord z n' m') ⟶ FT.of []) : 0 < k → i + 1 ≠ a →
      l (arc (twoCaps z) (List.replicate i z) (zWord z (n' - i) m')
        (zWord_eq z (d := 2) (by omega) hm) (zWord_eq' z (by omega)) ≫ g) = 0

variable {p μ : Rˣ} {ζ κ δ : R} {a k : ℕ}

/-- **The last vertex** may be taken in front of the other strands, with its strands at both sides
of the end between the two sides. -/
theorem IsSorted.mem_span_joinsAt {l : (FT.of (zWord z (n + 2) (m + 2)) ⟶ FT.of []) → Q}
    (hl : IsSorted p μ ζ κ δ a (k + 1) l) (ha : a ≤ n + 2)
    (f : FT.of (zWord z (n + 2) (m + 2)) ⟶ FT.of []) :
    l f ∈ Submodule.span R {x | ∃ (i : ℕ) (hi : i ≤ n) (g : FT.of (zWord z n m) ⟶ FT.of []),
      a = i + 1 ∧ x = l (joinsAt z i hi ≫ g)} := by
  have hfork (i : ℕ) (hi : i ≤ n) (g : FT.of (zWord z n m) ⟶ FT.of []) (ha : i + 1 ≠ a) :
      l (joinAt z (n := n + 1) (m := m + 1) i (by omega) ≫ joinAt z i hi ≫ g) = 0 := by
    rw [← Category.assoc, joinAt_comp_joinAt]
    exact hl.fork rfl rfl i hi g (by omega) ha
  have hunit (u : Rˣ) (S : Submodule R Q) (x : Q) : (u : R) • x ∈ S ↔ x ∈ S :=
    S.smul_mem_iff_of_isUnit u.isUnit
  have hleft (i : ℕ) (hi : i ≤ n + 1) (j : ℕ) (hj : j + 2 ≤ i) (hja : j + 1 ≠ a) :
      IsEigen (fun f => l (joinAt z i hi ≫ f)) (front [z] [z]) j (p : R) :=
    (hl.side j (by omega) hja).arc_left (d := [z]) (e := [!z]) (capOf z) _ _ (by simpa using hj)
  have hright (i : ℕ) (hi : i ≤ n + 1) (j : ℕ) (hj : i ≤ j) (hj' : j + 2 ≤ n + 1)
      (hja : j + 2 ≠ a) : IsEigen (fun f => l (joinAt z i hi ≫ f)) (front [z] [z]) j (p : R) :=
    (hl.side (j + 1) (by omega) hja).arc_right (d := [z]) (e := [!z]) (capOf z) _ _
      (by simpa using hj)
  refine Submodule.span_le.2 ?_ (hl.skein.mem_span_joinAt f)
  rintro _ ⟨i, hi, g, rfl⟩
  refine Submodule.span_le.2 ?_ ((hl.skein.comp (joinAt z i hi)).mem_span_joinAt g)
  rintro _ ⟨j, hj, g, rfl⟩
  rw [SetLike.mem_coe]
  by_cases hia : i < a
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a by omega)
    obtain ⟨u₁, h₁⟩ := exists_joinAt_eq (l := l) (i := i) (i' := a) (by omega) (by omega)
      fun j hj hj' => hl.side j (by omega) (by omega)
    rw [h₁, hunit]
    by_cases hja : j < a
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a by omega)
      obtain ⟨u₂, h₂⟩ := exists_joinAt_eq (l := fun f => l (joinAt z (a + 1) (by omega) ≫ f))
        (i := j) (i' := a) (by omega) (by omega) fun j hj hj' =>
          hleft _ (by omega) j (by omega) (by omega)
      obtain ⟨u₃, h₃⟩ := exists_joinAt_eq (l := l) (i := a) (i' := a + 1) (by omega) (by omega)
        fun j hj hj' => hl.side j (by omega) (by omega)
      rw [h₂, hunit, ← hunit u₃, ← h₃, hfork a (by omega) g (by omega)]
      exact Submodule.zero_mem _
    · obtain ⟨u₂, h₂⟩ := exists_joinAt_eq (l := fun f => l (joinAt z a (by omega) ≫ f))
        (i := a) (i' := j) (by omega) (by omega) fun j hj hj' =>
          hright _ (by omega) j (by omega) (by omega) (by omega)
      rw [← hunit u₂, ← h₂, ← Category.assoc, joinAt_comp_joinAt]
      exact Submodule.subset_span ⟨a, by omega, g, rfl, rfl⟩
  · obtain ⟨u₁, h₁⟩ := exists_joinAt_eq (l := l) (i := a) (i' := i) (by omega) (by omega)
      fun j hj hj' => hl.side j (by omega) (by omega)
    rw [← hunit u₁, ← h₁]
    by_cases hja : j < a
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a by omega)
      obtain ⟨u₂, h₂⟩ := exists_joinAt_eq (l := fun f => l (joinAt z (a + 1) (by omega) ≫ f))
        (i := j) (i' := a) (by omega) (by omega) fun j hj hj' =>
          hleft _ (by omega) j (by omega) (by omega)
      have h₃ := (hl.legs (n + 2 + m) 0 (by omega) (by omega)).back (zWord z (n + 2) m) []
        (zWord_add z (n + 2) m 2) (by simp [zWord]) (joinAt z a (by omega) ≫
          joinAt z a (by omega) ≫ g)
      have h₄ := joinAt_comp_joinAt_of_le z (n := n) (m := m) (i := a) (j := a) (by omega) le_rfl
      rw [h₂, hunit, ← Category.assoc, h₄]
      simp only [Category.assoc]
      rw [h₃, hunit, ← Category.assoc, joinAt_comp_joinAt]
      exact Submodule.subset_span ⟨a, by omega, g, rfl, rfl⟩
    · obtain ⟨u₂, h₂⟩ := exists_joinAt_eq (l := fun f => l (joinAt z a (by omega) ≫ f))
        (i := a) (i' := j) (by omega) (by omega) fun j hj hj' =>
          hright _ (by omega) j (by omega) (by omega) (by omega)
      rw [← hunit u₂, ← h₂, hfork a (by omega) g (by omega)]
      exact Submodule.zero_mem _

/-- One vertex less. -/
theorem IsSorted.comp_joinsAt {l : (FT.of (zWord z (n + 2) (m + 2)) ⟶ FT.of []) → Q} {i : ℕ}
    (hl : IsSorted p μ ζ κ δ (i + 1) (k + 1) l) (hi : i ≤ n) (hm : 2 * k ≤ m) :
    IsSorted p μ ζ κ δ i k fun f => l (joinsAt z i hi ≫ f) where
  skein := hl.skein.comp _
  side j hj hji := by
    by_cases h : j + 2 ≤ i
    · exact (hl.side j (by omega) (by omega)).arc_left (d := [z, z]) (e := [!z, !z]) (twoCaps z) _ _
        (by simpa using h)
    · exact (hl.side (j + 2) (by omega) (by omega)).arc_right (d := [z, z]) (e := [!z, !z])
        (twoCaps z) _ _ (by simp; omega)
  legs i' j hj hi' := (hl.legs (i' + 2) (j + 1) (by omega) (by omega)).arc_right (d := [z, z])
    (e := [!z, !z]) (twoCaps z) _ _ (by simp; omega)
  exchange i' j hj hi' := (hl.exchange (i' + 2) (j + 1) (by omega) (by omega)).arc_right
    (d := [z, z]) (e := [!z, !z]) (twoCaps z) _ _ (by simp; omega)
  fork {n' m'} hn hm j hj g hk hji := by
    subst hn hm
    change l (joinsAt z i hi ≫ joinsAt z j hj ≫ g) = 0
    have h₁ := hl.exchange (n' + 4 + m') 0 (by omega) (by omega)
    by_cases h : j + 2 ≤ i
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
      rw [← Category.assoc, joinsAt_comp_joinsAt_of_le z (by omega) (by omega)]
      simp only [Category.assoc]
      rw [h₁.back (zWord z (n' + 4) m') [] (zWord_add z (n' + 4) m' 4) (by simp [zWord])]
      have h₂ : l (joinsAt z j (by omega) ≫ joinsAt z i (by omega) ≫ g) = 0 :=
        hl.fork rfl rfl j (by omega) _ (by omega) (by omega)
      rw [h₂, smul_zero]
    · have h₂ : l (joinsAt z (j + 2) (by omega) ≫ joinsAt z i (by omega) ≫ g) = 0 :=
        hl.fork rfl rfl (j + 2) (by omega) _ (by omega) (by omega)
      rw [← Category.assoc, joinsAt_comp_joinsAt_of_le z hj (by omega)] at h₂
      simp only [Category.assoc] at h₂
      rwa [h₁.back (zWord z (n' + 4) m') [] (zWord_add z (n' + 4) m' 4) (by simp [zWord]), inv_one,
        Units.val_one, one_smul] at h₂

/-- The standard tangle of a sorted word: `k` vertices with strands at both sides of the `a`-th
letter, and nested arcs. -/
def sortedTangle (z : Bool) (c : ℕ) :
    (k a : ℕ) → (FT.of (zWord z (c + 2 * k) (c + 2 * k)) ⟶ FT.of [])
  | 0, _ => nestedArcs z c
  | k + 1, a => joinsAt z (min (a - 1) (c + 2 * k)) (min_le_right _ _) ≫ sortedTangle z c k (a - 1)

/-- **The values of the tangles of a sorted word** are multiples of one value. -/
theorem IsSorted.mem_span_sortedTangle {c : ℕ}
    {l : (FT.of (zWord z (c + 2 * k) (c + 2 * k)) ⟶ FT.of []) → Q}
    (hl : IsSorted p μ ζ κ δ a k l) (ha : a ≤ c + 2 * k)
    (h : ∀ i, c + 2 * k ≤ i → i + 2 ≤ c + 2 * k + c → IsEigen l (front [!z] [!z]) i (p : R))
    (f : FT.of (zWord z (c + 2 * k) (c + 2 * k)) ⟶ FT.of []) :
    l f ∈ Submodule.span R {l (sortedTangle z c k a)} := by
  induction k generalizing a with
  | zero => exact hl.skein.mem_span_nestedArcs (fun i hi hi' => h i hi hi') f
  | succ k ih =>
    refine Submodule.span_le.2 ?_ (hl.mem_span_joinsAt (n := c + 2 * k) (m := c + 2 * k) ha f)
    rintro _ ⟨i, hi, g, rfl, rfl⟩
    have h₁ := ih (hl.comp_joinsAt (n := c + 2 * k) (m := c + 2 * k) hi (by omega)) hi
      (fun j hj hj' => (h (j + 2) (by omega) (by omega)).arc_right (d := [z, z]) (e := [!z, !z])
        (twoCaps z) _ _ (by simp; omega)) g
    have h₂ (i' : ℕ) (hi' : i' ≤ c + 2 * k) (h : i' = i) :
        joinsAt z (n := c + 2 * k) (m := c + 2 * k) i' hi' = joinsAt z i hi := by
      subst h
      rfl
    change _ ∈ Submodule.span R {l (joinsAt z (min i (c + 2 * k)) _ ≫ sortedTangle z c k i)}
    rw [h₂ _ _ (min_eq_left hi)]
    exact h₁

/-- Sides with too few letters. -/
theorem IsSorted.eq_zero {l : (FT.of (zWord z n m) ⟶ FT.of []) → Q}
    (hl : IsSorted p μ ζ κ δ a k l) (ha : a ≤ n) (hm : 2 * k ≤ m) (h : ¬ (k ≤ a ∧ a + k ≤ n))
    (f : FT.of (zWord z n m) ⟶ FT.of []) : l f = 0 := by
  induction k generalizing n m a with
  | zero => exact absurd ⟨Nat.zero_le _, ha⟩ h
  | succ k ih =>
    by_cases hnm : n = m
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
      subst hnm
      refine (Submodule.mem_bot R).1 (Submodule.span_le.2 ?_ (hl.mem_span_joinsAt ha f))
      rintro _ ⟨i, hi, g, rfl, rfl⟩
      exact (Submodule.mem_bot R).2 (ih (hl.comp_joinsAt hi (by omega)) hi (by omega) (by omega) g)
    · exact hl.skein.eq_zero hnm f

end FurtherTheorems.SLnInjective
