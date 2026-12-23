/-
Faces with equal two-valent vertices whose sides have at most four parts of one sign.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.SideCrossing
import Canon.Lemmas.FurtherTheorems.SLnInjective.SortedWords

/-!
# Faces with equal two-valent vertices

The word of the sides of a face consists of at most four parts of one sign, and the signs of the
vertices are those of the letters `!z`. The letters `z` pass to the left in front of the others. On
top of the sorted word the relations of `IsSorted` hold, so all values are multiples of one.

## Main definitions

* `FurtherTheorems.SLnInjective.InSide`: neighbours in one side.
* `FurtherTheorems.SLnInjective.IsParted`: a word of at most four parts.
* `FurtherTheorems.SLnInjective.sortFace`: the braid to the sorted word.
* `FurtherTheorems.SLnInjective.partedTangle`: the tangle with the one value.

## Main results

* `FurtherTheorems.SLnInjective.IsFaceFunctional.isSorted`: the relations on top of the sorted word.
* `FurtherTheorems.SLnInjective.IsFaceFunctional.mem_span_partedTangle`: the values are multiples of
  one.
* `FurtherTheorems.SLnInjective.IsFaceFunctional.eq_zero_of_isParted`: they vanish if a side has too
  few letters.
-/

open CategoryTheory MonoidalCategory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

section

variable {a b b' b₀ b₁ b₂ c d e m s t v A D D₁ D₂ V : List Bool} (k : FT.of (d ++ e) ⟶ FT.of [])

/-- Strands that are the ends of an arc, to the left of equal strands. -/
theorem put_front_comp_arc {hs : s = A ++ (e ++ V) ++ []} {hm : m = A ++ (V ++ e) ++ []}
    {hm' : m = b₁ ++ d ++ b₂ ++ e} {ht : t = b₁ ++ b₂}
    {hs' : s = b₁ ++ d ++ (b₀ ++ e) ++ V} (hA : A = b₁ ++ d ++ b₀) (h₂ : b₂ = b₀ ++ V) :
    put (front e V) A [] hs hm ≫ arc k b₁ b₂ hm' ht =
      put (back e b₀) (b₁ ++ d) V hs' rfl ≫ put k b₁ b₂ (by simp [h₂]) (by simp [ht]) := by
  have h₁ : put (back e V) A [] hm hs ≫
      put (back e b₀) (b₁ ++ d) V hs' (by simp [h₂] : b₁ ++ d ++ (e ++ b₂) ++ [] = _) =
        put (back e b₂) (b₁ ++ d) [] (by simp [hm']) rfl :=
    put_back_append e b₀ V h₂ hA (by simp)
  rw [arc, ← h₁, ← Category.assoc, ← Category.assoc, put_front_back, eqToHom_refl, Category.id_comp]
  exact comp_eq_comp _ _ _ _ (by simp [h₂]) (heq_put_put _ _ _ _ _ rfl rfl)
    (heq_put_put _ _ _ _ _ rfl rfl)

/-- An arc to the left of strands that pass. -/
theorem exists_put_back_arc_left {hs : s = a ++ (v ++ D) ++ b'} {hm : m = a ++ (D ++ v) ++ b'}
    {hm' : m = b₁ ++ d ++ b₂ ++ e} {ht : t = b₁ ++ b₂} (ha : a = b₁ ++ d ++ c) (hb : b' = b ++ e)
    (g : FT.of t ⟶ FT.of []) :
    ∃ (b₃ : List Bool) (hs' : s = b₁ ++ d ++ b₃ ++ e) (g' : FT.of (b₁ ++ b₃) ⟶ FT.of []),
      put (back D v) a b' hs hm ≫ arc k b₁ b₂ hm' ht ≫ g = arc k b₁ b₃ hs' rfl ≫ g' := by
  subst ha hb ht
  obtain rfl : b₂ = c ++ (D ++ v) ++ b := by
    refine List.append_cancel_right (List.append_cancel_left (?_ : b₁ ++ d ++ (b₂ ++ e) = _))
    simpa using hm'.symm.trans hm
  refine ⟨c ++ (v ++ D) ++ b, by simp [hs], put (back D v) (b₁ ++ c) b (by simp) (by simp) ≫ g, ?_⟩
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ g) (put_arc_right k (back D v) c b rfl rfl rfl rfl rfl)

/-- An arc that ends at strands that pass. -/
theorem exists_put_back_arc_right {hs : s = a ++ (v ++ D) ++ b'} {hm : m = a ++ (D ++ v) ++ b'}
    {hm' : m = b₁ ++ d ++ b₂ ++ e} {ht : t = b₁ ++ b₂} (hD : D = D₁ ++ d ++ D₂) (h₁ : b₁ = a ++ D₁)
    (hb : b' = b ++ e) (g : FT.of t ⟶ FT.of []) :
    ∃ (b₃ : List Bool) (hs' : s = a ++ v ++ D₁ ++ d ++ b₃ ++ e)
      (g' : FT.of (a ++ v ++ D₁ ++ b₃) ⟶ FT.of []),
        put (back D v) a b' hs hm ≫ arc k b₁ b₂ hm' ht ≫ g =
          arc k (a ++ v ++ D₁) b₃ hs' rfl ≫ g' := by
  subst hD hb h₁ ht
  obtain rfl : b₂ = D₂ ++ v ++ b := by
    refine List.append_cancel_right (List.append_cancel_left (?_ : a ++ D₁ ++ d ++ (b₂ ++ e) = _))
    simpa using hm'.symm.trans hm
  refine ⟨D₂ ++ b, by simp [hs], put (back (D₁ ++ D₂) v) a b (by simp) (by simp) ≫ g, ?_⟩
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ g) (put_back_arc' k v D₁ D₂ rfl rfl rfl rfl rfl rfl rfl)

end

variable {c : Fin 3 → List Bool} {z : Bool} {m₁ c₁ m₂ c₂ k a : ℕ}

/-- The strands of equal vertices. -/
theorem fans_two_replicate (k : ℕ) (x : Bool) :
    fans 2 (List.replicate k x) = List.replicate (2 * k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (congrArg ([x, x] ++ ·) ih).trans (by simp [Nat.mul_add, List.replicate_succ])

/-- The places `i` and `i + 1` belong to one side. -/
def InSide (c : Fin 3 → List Bool) (i : ℕ) : Prop :=
  ∃ k : Fin 3, ∑ l ∈ Finset.Iio k, (c l).length ≤ i ∧ i + 2 ≤ ∑ l ∈ Finset.Iic k, (c l).length

/-- Two places in one side are places of the word of the sides. -/
theorem InSide.add_two_le {i : ℕ} (h : InSide c i) : i + 2 ≤ (portWord c).length := by
  obtain ⟨k, -, h⟩ := h
  refine h.trans ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_)
  simp [portWord, Fin.sum_univ_three, Nat.add_assoc]

variable {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q] {p : Rˣ}
  {L : FaceTangle 2 (portWord c) → Q} {x : Bool} {i : ℕ} {r v v' : List Bool}

/-- Crossings inside a side. -/
theorem IsFaceFunctional.isEigen_side (hL : IsFaceFunctional p c L) (h : InSide c i) :
    IsEigen (fun f => L ⟨r, f⟩) (front [x] [x]) i (p : R) := by
  intro a b hab ha f
  obtain ⟨b, -, rfl⟩ := exists_append_left hab (by simpa [ha] using h.add_two_le)
  obtain ⟨k, h₁, h₂⟩ := h
  exact hL.side _ a b x hab ⟨k, by simpa [ha] using h₁, by simpa [ha] using h₂⟩ f

/-- Crossings of the strands of a vertex. -/
theorem IsFaceFunctional.isEigen_legs (hL : IsFaceFunctional p c L) (hr : r = v ++ x :: v')
    (hi : (portWord c ++ fans 2 v).length = i) :
    IsEigen (fun f => L ⟨r, f⟩) (front [x] [x]) i (((-(p ^ 3)⁻¹ : Rˣ) : R)) := by
  subst hr
  refine isEigen_of_put (b := fans 2 v') (by simp [fans]) hi fun f => ?_
  have h₁ := hL.legs v v' x 0 0 (by simp [fans]) f
  have h₂ : (((-(p ^ 3)⁻¹ : Rˣ) : R)) = -(((p ^ (2 + 1))⁻¹ : Rˣ) : R) := by simp
  rw [h₂]
  refine Eq.trans ?_ h₁
  exact congrArg (fun g => L ⟨v ++ x :: v', g ≫ f⟩) (put_congr _ _ _ (List.append_nil _).symm rfl)

/-- Exchanges of neighbouring vertices. -/
theorem IsFaceFunctional.isEigen_exchange (hL : IsFaceFunctional p c L)
    (hr : r = v ++ x :: x :: v') (hi : (portWord c ++ fans 2 v).length = i) :
    IsEigen (fun f => L ⟨r, f⟩) (front [x, x] [x, x]) i (1 : R) := by
  subst hr
  refine isEigen_of_put (b := fans 2 v') (by simp [fans]) hi fun f => ?_
  exact (hL.exchange v v' x x f).trans (one_smul _ _).symm

/-- A last vertex that is joined with two neighbours in one side. -/
theorem IsFaceFunctional.apply_arc_twoCaps (hL : IsFaceFunctional p c L) {b₁ b₂ t : List Bool}
    (hs : portWord c ++ fans 2 (List.replicate k (!z)) = b₁ ++ [z, z] ++ b₂ ++ [!z, !z])
    (ht : t = b₁ ++ b₂) (hk : 0 < k) (h : InSide c b₁.length) (f : FT.of t ⟶ FT.of []) :
    L ⟨List.replicate k (!z), arc (twoCaps z) b₁ b₂ hs ht ≫ f⟩ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k from hk)
  obtain ⟨V, hV⟩ : ∃ V, V = fans 2 (List.replicate k (!z)) := ⟨_, rfl⟩
  have h₁ : fans 2 (List.replicate (k + 1) (!z)) = V ++ [!z, !z] := by
    rw [List.replicate_succ', hV]
    simp [fans]
  have h₂ : portWord c ++ V = b₁ ++ [z, z] ++ b₂ := by
    rw [h₁, ← List.append_assoc] at hs
    exact List.append_cancel_right hs
  obtain ⟨b₀, h₃, rfl⟩ := exists_append_left h₂ (by simpa using h.add_two_le)
  subst ht
  have h₄ : fans 2 (List.replicate (k + 1) (!z)) = [!z, !z] ++ V := by
    rw [hV]
    rfl
  have h₅ := front_row_eq (R := R) (l := fun f => L ⟨List.replicate (k + 1) (!z), f⟩)
    (d := [!z, !z]) (A := portWord c) (B := V) k (by simp [h₄]) (by simp [h₁])
    (by simp [hV, fans, List.flatMap_replicate]) (fun i hi => ?_)
    (arc (twoCaps z) b₁ (b₀ ++ V) hs rfl ≫ f)
  · refine h₅.symm.trans ?_
    have h₆ : put (s := portWord c ++ fans 2 (List.replicate (k + 1) (!z))) (front [!z, !z] V)
        (portWord c) [] (by simp [h₄]) (by simp [h₁]) ≫ arc (twoCaps z) b₁ (b₀ ++ V) hs rfl =
          put (back [!z, !z] b₀) (b₁ ++ [z, z]) V (by simp [h₄, h₃]) rfl ≫
            put (twoCaps z) b₁ (b₀ ++ V) (by simp) (by simp) :=
      put_front_comp_arc (d := [z, z]) (e := [!z, !z]) (twoCaps z) h₃ rfl
    rw [← Category.assoc, h₆, Category.assoc]
    subst hV
    exact hL.fork (List.replicate k (!z)) b₁ b₀ z 0 rfl (by simp [h₃, fans]) h f
  · refine hL.isEigen_exchange (v := List.replicate i (!z))
      (v' := List.replicate (k - 1 - i) (!z)) ?_ ?_
    · exact (replicate_eq (!z) (i := i) (d := 2) (j := k - 1 - i) (by omega)).trans (by simp)
    · simp [fans_two_replicate, Nat.mul_comm]

/-- The word of the sides consists of at most four parts of one sign. -/
def IsParted (c : Fin 3 → List Bool) (z : Bool) (m₁ c₁ m₂ c₂ : ℕ) : Prop :=
  portWord c = List.replicate m₁ z ++ List.replicate c₁ (!z) ++ List.replicate m₂ z ++
    List.replicate c₂ (!z)

/-- The word of a face with equal vertices. -/
theorem IsParted.append_fans (h : IsParted c z m₁ c₁ m₂ c₂) (k : ℕ) :
    portWord c ++ fans 2 (List.replicate k (!z)) = List.replicate m₁ z ++
      (List.replicate c₁ (!z) ++ List.replicate m₂ z) ++ List.replicate (c₂ + 2 * k) (!z) := by
  rw [h, fans_two_replicate]
  simp [List.replicate_add, -List.replicate_append_replicate]

/-- The sorted word in four parts. -/
theorem zWord_eq_append (z : Bool) (m₁ c₁ m₂ n : ℕ) {N : ℕ} (hN : c₁ + n = N) :
    zWord z (m₁ + m₂) N = List.replicate m₁ z ++
      (List.replicate m₂ z ++ List.replicate c₁ (!z)) ++ List.replicate n (!z) := by
  subst hN
  simp [zWord, List.replicate_add, -List.replicate_append_replicate]

/-- The letters `z` move to the left, in front of the other ones. -/
def sortFace (h : IsParted c z m₁ c₁ m₂ c₂) (k : ℕ) :
    FT.of (portWord c ++ fans 2 (List.replicate k (!z))) ⟶
      FT.of (zWord z (m₁ + m₂) (c₁ + c₂ + 2 * k)) :=
  put (back (List.replicate m₂ z) (List.replicate c₁ (!z))) (List.replicate m₁ z)
    (List.replicate (c₂ + 2 * k) (!z)) (h.append_fans k)
    (zWord_eq_append z m₁ c₁ m₂ (c₂ + 2 * k) (by omega))

/-- Neighbouring letters `z` belong to one side, except at the `a`-th one. -/
def HasZSides (c : Fin 3 → List Bool) (m₁ c₁ m₂ a : ℕ) : Prop :=
  ∀ i, i + 2 ≤ m₁ + m₂ → i + 1 ≠ a → i + 2 ≤ m₁ ∧ InSide c i ∨ m₁ ≤ i ∧ InSide c (i + c₁)

/-- The other letters belong to one side. -/
def HasOneSide (c : Fin 3 → List Bool) (m₁ c₁ m₂ c₂ : ℕ) : Prop :=
  ∀ i, i + 2 ≤ c₁ + c₂ → i + 2 ≤ c₁ ∧ InSide c (m₁ + i) ∨ c₁ ≤ i ∧ InSide c (m₁ + m₂ + i)

/-- The number of the letters of a face with equal vertices. -/
theorem IsParted.length_append_fans (h : IsParted c z m₁ c₁ m₂ c₂) (k : ℕ) :
    (portWord c).length + 2 * k = m₁ + m₂ + (c₁ + c₂ + 2 * k) := by
  rw [h]
  simp
  omega

/-- The relations for the strands of a face with equal vertices. -/
theorem IsFaceFunctional.isSkein (hL : IsFaceFunctional p c L) (r : List Bool) :
    ∃ ζ κ δ : R, IsSkein p ζ κ δ fun f => L ⟨r, f⟩ :=
  ⟨_, _, _, fun x => hL.skein r x⟩

/-- **The relations for a face with equal vertices**, on top of the sorted word. -/
theorem IsFaceFunctional.isSorted (hL : IsFaceFunctional p c L) (h : IsParted c z m₁ c₁ m₂ c₂)
    (hz : HasZSides c m₁ c₁ m₂ a) (k : ℕ) :
    ∃ ζ κ δ : R, IsSorted p (-(p ^ 3)⁻¹) ζ κ δ a k fun f =>
      L ⟨List.replicate k (!z), sortFace h k ≫ f⟩ := by
  obtain ⟨ζ, κ, δ, hs⟩ := hL.isSkein (List.replicate k (!z))
  refine ⟨ζ, κ, δ, hs.comp _, fun i hi hia => ?_, fun i j hj hi => ?_, fun i j hj hi => ?_,
    fun {n' m'} hn hm i hi g hk hia => ?_⟩
  · obtain ⟨hi', h₁⟩ | ⟨hi', h₁⟩ := hz i hi hia
    · exact (hL.isEigen_side h₁).put_left _ _ _ (by simpa using hi')
    · exact (hL.isEigen_side h₁).put_back_front _ _ (by simpa using hi') (by simp)
        (by simpa using hi)
  · have h₁ := hL.isEigen_legs (r := List.replicate k (!z)) (v := List.replicate (k - 1 - j) (!z))
      (v' := List.replicate j (!z)) (x := !z) (i := i)
      ((replicate_eq (!z) (i := k - 1 - j) (d := 1) (j := j) (by omega)).trans (by simp)) (by
        have := h.length_append_fans k
        simp [fans_two_replicate]
        omega)
    have := h.length_append_fans k
    exact h₁.put_right _ _ _ (by simp; omega) (by simp; omega)
  · have h₁ := hL.isEigen_exchange (r := List.replicate k (!z))
      (v := List.replicate (k - 2 - j) (!z)) (v' := List.replicate j (!z)) (x := !z) (i := i)
      ((replicate_eq (!z) (i := k - 2 - j) (d := 2) (j := j) (by omega)).trans (by simp)) (by
        have := h.length_append_fans k
        simp [fans_two_replicate]
        omega)
    have := h.length_append_fans k
    rw [Units.val_one]
    exact h₁.put_right _ _ _ (by simp; omega) (by simp; omega)
  · have hb : List.replicate (c₂ + 2 * k) (!z) =
        List.replicate (c₂ + 2 * k - 2) (!z) ++ [!z, !z] :=
      (replicate_eq (!z) (i := c₂ + 2 * k - 2) (d := 2) (j := 0) (by omega)).trans (by simp)
    have hs₁ : zWord z (m₁ + m₂) (c₁ + c₂ + 2 * k) =
        List.replicate i z ++ [z, z] ++ zWord z (n' - i) m' ++ [!z, !z] :=
      zWord_eq z (d := 2) (e := 2) (by omega) hm
    have hs₂ : zWord z n' m' = List.replicate i z ++ zWord z (n' - i) m' := zWord_eq' z (by omega)
    change L ⟨_, sortFace h k ≫ arc (d := [z, z]) (e := [!z, !z]) (twoCaps z) (List.replicate i z)
      (zWord z (n' - i) m') hs₁ hs₂ ≫ g⟩ = 0
    obtain ⟨hi', h₁⟩ | ⟨hi', h₁⟩ := hz i (by omega) hia
    · obtain ⟨b, h₂, f, h₃⟩ := exists_put_back_arc_left (d := [z, z]) (e := [!z, !z]) (twoCaps z)
        (hs := h.append_fans k) (hm := zWord_eq_append z m₁ c₁ m₂ (c₂ + 2 * k) (by omega))
        (hm' := hs₁) (ht := hs₂)
        (replicate_eq z (i := i) (d := 2) (j := m₁ - 2 - i) (by omega)) hb g
      rw [sortFace, h₃]
      exact hL.apply_arc_twoCaps h₂ rfl hk (by simpa using h₁) f
    · obtain ⟨b, h₂, f, h₃⟩ := exists_put_back_arc_right (d := [z, z]) (e := [!z, !z]) (twoCaps z)
        (hs := h.append_fans k) (hm := zWord_eq_append z m₁ c₁ m₂ (c₂ + 2 * k) (by omega))
        (hm' := hs₁) (ht := hs₂)
        (replicate_eq z (i := i - m₁) (d := 2) (j := m₂ - 2 - (i - m₁)) (by omega))
        ((replicate_eq z (i := m₁) (d := i - m₁) (j := 0) (by omega)).trans (by simp)) hb g
      rw [sortFace, h₃]
      refine hL.apply_arc_twoCaps h₂ rfl hk ?_ f
      have h₄ : m₁ + (c₁ + (i - m₁)) = i + c₁ := by omega
      simpa [h₄] using h₁

/-- The tangle of a face with `k` vertices, with strands at both sides of the `a`-th letter `z`. -/
def partedTangle (h : IsParted c z m₁ c₁ m₂ c₂) (a k : ℕ) (hk : m₁ + m₂ = c₁ + c₂ + 2 * k) :
    FaceTangle 2 (portWord c) :=
  ⟨List.replicate k (!z), sortFace h k ≫
    eqToHom (congrArg (fun n => FT.of (zWord z n (c₁ + c₂ + 2 * k))) hk) ≫
      sortedTangle z (c₁ + c₂) k a⟩

/-- A tangle of a face on top of the sorted word. -/
theorem exists_sortFace_comp (h : IsParted c z m₁ c₁ m₂ c₂)
    (f : FT.of (portWord c ++ fans 2 (List.replicate k (!z))) ⟶ FT.of []) :
    ∃ g, f = sortFace h k ≫ g := by
  refine ⟨put (front (List.replicate m₂ z) (List.replicate c₁ (!z))) (List.replicate m₁ z)
    (List.replicate (c₂ + 2 * k) (!z)) (zWord_eq_append z m₁ c₁ m₂ (c₂ + 2 * k) (by omega))
    (h.append_fans k) ≫ f, ?_⟩
  rw [sortFace, ← Category.assoc, put_back_front, eqToHom_refl, Category.id_comp]

/-- The values of the tangles of a sorted word are multiples of one value, for any way to write the
word. -/
theorem IsSorted.mem_span_eqToHom {μ : Rˣ} {ζ κ δ : R} {n d : ℕ} (hn : n = d + 2 * k)
    {l : (FT.of (zWord z n (d + 2 * k)) ⟶ FT.of []) → Q} (hl : IsSorted p μ ζ κ δ a k l)
    (ha : a ≤ n) (h : ∀ i, n ≤ i → i + 2 ≤ n + d → IsEigen l (front [!z] [!z]) i (p : R))
    (f : FT.of (zWord z n (d + 2 * k)) ⟶ FT.of []) :
    l f ∈ Submodule.span R {l (eqToHom (congrArg (fun n => FT.of (zWord z n (d + 2 * k))) hn) ≫
      sortedTangle z d k a)} := by
  subst hn
  rw [eqToHom_refl, Category.id_comp]
  exact hl.mem_span_sortedTangle ha h f

/-- **Faces with equal vertices.** The values of the tangles are multiples of one value. -/
theorem IsFaceFunctional.mem_span_partedTangle (hL : IsFaceFunctional p c L)
    (h : IsParted c z m₁ c₁ m₂ c₂) (hz : HasZSides c m₁ c₁ m₂ a) (hy : HasOneSide c m₁ c₁ m₂ c₂)
    (ha : a ≤ m₁ + m₂) (hk : m₁ + m₂ = c₁ + c₂ + 2 * k)
    (f : FT.of (portWord c ++ fans 2 (List.replicate k (!z))) ⟶ FT.of []) :
    L ⟨List.replicate k (!z), f⟩ ∈ Submodule.span R {L (partedTangle h a k hk)} := by
  obtain ⟨g, rfl⟩ := exists_sortFace_comp h f
  obtain ⟨ζ, κ, δ, hl⟩ := hL.isSorted h hz k
  refine hl.mem_span_eqToHom hk ha (fun i hi hi' => ?_) g
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨hi, h₁⟩ | ⟨hi, h₁⟩ := hy i (by omega)
  · exact (hL.isEigen_side h₁).put_back_behind _ _ (by simp) (by simp; omega) (by simp; omega)
  · exact (hL.isEigen_side h₁).put_right _ _ _ (by simp; omega) (by simp; omega)

/-- Faces with equal vertices and too few letters in one side. -/
theorem IsFaceFunctional.eq_zero_of_isParted (hL : IsFaceFunctional p c L)
    (h : IsParted c z m₁ c₁ m₂ c₂) (hz : HasZSides c m₁ c₁ m₂ a) (ha : a ≤ m₁ + m₂)
    (hk : ¬ (m₁ + m₂ = c₁ + c₂ + 2 * k ∧ k ≤ a ∧ a + k ≤ m₁ + m₂))
    (f : FT.of (portWord c ++ fans 2 (List.replicate k (!z))) ⟶ FT.of []) :
    L ⟨List.replicate k (!z), f⟩ = 0 := by
  obtain ⟨g, rfl⟩ := exists_sortFace_comp h f
  obtain ⟨ζ, κ, δ, hl⟩ := hL.isSorted h hz k
  by_cases hn : m₁ + m₂ = c₁ + c₂ + 2 * k
  · exact hl.eq_zero ha (by omega) (fun h => hk ⟨hn, h⟩) g
  · exact hl.skein.eq_zero hn g

end FurtherTheorems.SLnInjective
