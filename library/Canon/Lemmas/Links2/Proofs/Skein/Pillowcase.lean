/-
The pillowcase as a quotient of the plane.
-/
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.Pillow
import Canon.Skein.Representation.SmallSurface

/-!
# The pillowcase as a quotient of the plane

Two points of the plane are the same point of the pillowcase of the proofs
(`Canon.QuantumCommutation.PillowRel`) when a translation by multiples of `4π` or a half turn about
a point with odd multiples of `π` as coordinates takes one to the other.  The official pillowcase is
`Skein.Pillowcase`, which is glued from the rectangle `[0, 2] × [0, 1]`.  The two are the same
surface, with the same four corners.

## Main results

* `Published2.Links.Pillowcase.mk_eq_mk_iff`: two points of the rectangle are glued exactly when
  their places in the plane are the same point of the pillowcase of the proofs.
* `Published2.Links.Pillowcase.exists_homeomorph`: the quotient of the plane is homeomorphic to the
  official pillowcase, and the corners correspond.
-/

open Real Set Topology

namespace Published2.Links.Pillowcase

open Canon.QuantumCommutation

/-- The place in the plane of a point of the rectangle: the points with integer coordinates get odd
multiples of `π` as coordinates. -/
noncomputable def planePoint (p : Icc (0 : ℝ) 2 × Icc (0 : ℝ) 1) : ℝ × ℝ :=
  (π + 2 * π * p.1, π + 2 * π * p.2)

theorem equivalence_pillowRel : Equivalence PillowRel where
  refl v := ⟨0, 0, .inl (by simp)⟩
  symm := by
    rintro v w ⟨m, n, ⟨h, h'⟩ | ⟨h, h'⟩⟩
    · exact ⟨-m, -n, .inl ⟨by rw [h]; push_cast; ring, by rw [h']; push_cast; ring⟩⟩
    · exact ⟨m, n, .inr ⟨by rw [h]; ring, by rw [h']; ring⟩⟩
  trans := by
    rintro u v w ⟨m, n, ⟨h, h'⟩ | ⟨h, h'⟩⟩ ⟨k, l, ⟨g, g'⟩ | ⟨g, g'⟩⟩
    · exact ⟨m + k, n + l, .inl ⟨by rw [h, g]; push_cast; ring, by rw [h', g']; push_cast; ring⟩⟩
    · exact ⟨m + k, n + l, .inr ⟨by rw [h, g]; push_cast; ring, by rw [h', g']; push_cast; ring⟩⟩
    · exact ⟨m - k, n - l, .inr ⟨by rw [h, g]; push_cast; ring, by rw [h', g']; push_cast; ring⟩⟩
    · exact ⟨m - k, n - l, .inl ⟨by rw [h, g]; push_cast; ring, by rw [h', g']; push_cast; ring⟩⟩

/-- In the coordinates of the rectangle, the translations go by even integers and the half turns are
about the points with integer coordinates. -/
theorem pillowRel_iff (x y z w : ℝ) :
    PillowRel (π + 2 * π * x, π + 2 * π * y) (π + 2 * π * z, π + 2 * π * w) ↔
      ∃ m n : ℤ, z = x + 2 * m ∧ w = y + 2 * n ∨ z = 2 * m - x ∧ w = 2 * n - y := by
  have h0 : 2 * π ≠ 0 := two_pi_pos.ne'
  have h1 : ∀ (x z : ℝ) (m : ℤ), π + 2 * π * x = π + 2 * π * z + m * (4 * π) ↔
      z = x + 2 * ((-m : ℤ) : ℝ) := fun x z m => by
    rw [Int.cast_neg]
    exact ⟨fun h => mul_left_cancel₀ h0 (by linear_combination -h), fun h => by rw [h]; ring⟩
  have h2 : ∀ (x z : ℝ) (m : ℤ), π + 2 * π * x = 2 * π - (π + 2 * π * z) + m * (4 * π) ↔
      z = 2 * (m : ℝ) - x := fun x z m =>
    ⟨fun h => mul_left_cancel₀ h0 (by linear_combination h), fun h => by rw [h]; ring⟩
  constructor
  · rintro ⟨m, n, ⟨hm, hn⟩ | ⟨hm, hn⟩⟩
    · exact ⟨-m, -n, .inl ⟨(h1 _ _ _).1 hm, (h1 _ _ _).1 hn⟩⟩
    · exact ⟨m, n, .inr ⟨(h2 _ _ _).1 hm, (h2 _ _ _).1 hn⟩⟩
  · rintro ⟨m, n, ⟨hm, hn⟩ | ⟨hm, hn⟩⟩
    · exact ⟨-m, -n, .inl ⟨(h1 _ _ _).2 (by rwa [neg_neg]), (h1 _ _ _).2 (by rwa [neg_neg])⟩⟩
    · exact ⟨m, n, .inr ⟨(h2 _ _ _).2 hm, (h2 _ _ _).2 hn⟩⟩

/-- Every point of the plane is the same point of the pillowcase as one of the rectangle. -/
theorem exists_pillowRel (v : ℝ × ℝ) : ∃ p, PillowRel v (planePoint p) := by
  have hπ : 2 * π ≠ 0 := two_pi_pos.ne'
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, v = (π + 2 * π * x, π + 2 * π * y) :=
    ⟨(v.1 - π) / (2 * π), (v.2 - π) / (2 * π), by
      ext <;> simp only <;> rw [mul_div_cancel₀ _ hπ] <;> ring⟩
  have h : ∀ x : ℝ, ∃ m : ℤ, x + 2 * m ∈ Icc 0 2 := fun x => ⟨-⌊x / 2⌋, by
    push_cast
    constructor <;> linarith [Int.floor_le (x / 2), Int.lt_floor_add_one (x / 2)]⟩
  obtain ⟨n, hn⟩ := h y
  rcases le_total (y + 2 * n) 1 with h₁ | h₁
  · obtain ⟨m, hm⟩ := h x
    exact ⟨(⟨_, hm⟩, ⟨_, hn.1, h₁⟩), (pillowRel_iff _ _ _ _).2 ⟨m, n, .inl ⟨rfl, rfl⟩⟩⟩
  · obtain ⟨m, hm⟩ := h (-x)
    refine ⟨(⟨2 * m - x, ?_, ?_⟩, ⟨2 * (1 - n : ℤ) - y, ?_, ?_⟩),
      (pillowRel_iff _ _ _ _).2 ⟨m, 1 - n, .inr ⟨rfl, rfl⟩⟩⟩ <;>
      push_cast <;> linarith [hm.1, hm.2, hn.2]

/-- **The identifications agree.**  Two points of the rectangle are glued in the official pillowcase
if and only if their places in the plane are the same point of the pillowcase of the proofs. -/
theorem mk_eq_mk_iff (p q : Icc (0 : ℝ) 2 × Icc (0 : ℝ) 1) :
    (Quot.mk _ p : Skein.Pillowcase) = Quot.mk _ q ↔ PillowRel (planePoint p) (planePoint q) := by
  have key : PillowRel (planePoint p) (planePoint q) ↔ (p.2 : ℝ) = q.2 ∧ ((p.1 : ℝ) = q.1 ∨
      (p.1 : ℝ) = 0 ∧ (q.1 : ℝ) = 2 ∨ (p.1 : ℝ) = 2 ∧ (q.1 : ℝ) = 0 ∨
        ((p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1) ∧ (q.1 : ℝ) = 2 - p.1) := by
    obtain ⟨⟨x, h₁, h₂⟩, y, h₃, h₄⟩ := p
    obtain ⟨⟨z, h₅, h₆⟩, w, h₇, h₈⟩ := q
    simp only [planePoint, pillowRel_iff]
    constructor
    · rintro ⟨m, n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hn : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := by constructor <;> linarith
        have hm : (-1 : ℝ) ≤ m ∧ (m : ℝ) ≤ 1 := by constructor <;> linarith
        norm_cast at hn hm
        obtain rfl : n = 0 := by have := hn.1; have := hn.2; omega
        obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by have := hm.1; have := hm.2; omega
        · exact ⟨by simp, .inr (.inr (.inl (by push_cast at *; constructor <;> linarith)))⟩
        · exact ⟨by simp, .inl (by simp)⟩
        · exact ⟨by simp, .inr (.inl (by push_cast at *; constructor <;> linarith))⟩
      · have hn : (0 : ℝ) ≤ n ∧ (n : ℝ) ≤ 1 := by constructor <;> linarith
        have hm : (0 : ℝ) ≤ m ∧ (m : ℝ) ≤ 2 := by constructor <;> linarith
        norm_cast at hn hm
        have hy : (y = 0 ∨ y = 1) ∧ y = 2 * n - y := by
          obtain rfl | rfl : n = 0 ∨ n = 1 := by have := hn.1; have := hn.2; omega
          · exact ⟨.inl (by push_cast at *; linarith), by push_cast at *; linarith⟩
          · exact ⟨.inr (by push_cast at *; linarith), by push_cast at *; linarith⟩
        obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by have := hm.1; have := hm.2; omega
        · exact ⟨hy.2, .inl (by push_cast at *; linarith)⟩
        · exact ⟨hy.2, .inr (.inr (.inr ⟨hy.1, by push_cast; ring⟩))⟩
        · exact ⟨hy.2, .inl (by push_cast at *; linarith)⟩
    · rintro ⟨rfl, rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩⟩
      · exact ⟨0, 0, .inl (by norm_num)⟩
      · exact ⟨1, 0, .inl (by norm_num)⟩
      · exact ⟨-1, 0, .inl (by norm_num)⟩
      · exact ⟨1, 0, .inr (by norm_num)⟩
      · exact ⟨1, 1, .inr (by norm_num)⟩
  rw [Quot.eq]
  constructor
  · intro h
    clear key
    induction h with
    | rel p q h =>
      rcases h with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ <;>
        simp only [planePoint, pillowRel_iff, h, h', h'']
      exacts [⟨1, 0, .inl (by norm_num)⟩, ⟨1, 0, .inr (by norm_num)⟩, ⟨1, 1, .inr (by norm_num)⟩]
    | refl => exact equivalence_pillowRel.refl _
    | symm _ _ _ h => exact equivalence_pillowRel.symm h
    | trans _ _ _ _ _ h h' => exact equivalence_pillowRel.trans h h'
  · rw [key]
    rintro ⟨h, h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1 | h1, h2⟩⟩
    · exact Prod.ext (Subtype.ext h1) (Subtype.ext h) ▸ .refl p
    · exact .rel _ _ (.inl ⟨h1, h2, h⟩)
    · exact .symm _ _ (.rel _ _ (.inl ⟨h2, h1, h.symm⟩))
    · exact .rel _ _ (.inr (.inl ⟨h1, h.symm.trans h1, h2⟩))
    · exact .rel _ _ (.inr (.inr ⟨h1, h.symm.trans h1, h2⟩))

/-- The points that the proofs take out of the rectangle are those with integer coordinates. -/
theorem notMem_pillowDomain_iff {p : Icc (0 : ℝ) 2 × Icc (0 : ℝ) 1} :
    planePoint p ∉ pillowDomain ↔ ∃ m n : ℤ, (p.1 : ℝ) = m ∧ (p.2 : ℝ) = n := by
  have h : ∀ (x : ℝ) (m : ℤ), π + 2 * π * x = (2 * m + 1) * π ↔ x = m := fun x m =>
    ⟨fun h => mul_left_cancel₀ two_pi_pos.ne' (by linear_combination h), fun h => by rw [h]; ring⟩
  simp [mem_pillowDomain_iff, planePoint, h]

/-- The set of the points taken out is a union of classes. -/
theorem notMem_pillowDomain_congr {v w : ℝ × ℝ} (h : PillowRel v w) :
    v ∉ pillowDomain ↔ w ∉ pillowDomain := by
  have key : ∀ {v w : ℝ × ℝ}, PillowRel v w → w ∉ pillowDomain → v ∉ pillowDomain := by
    intro v w h hw
    simp only [mem_pillowDomain_iff, not_forall, not_not] at hw ⊢
    obtain ⟨m, n, hm, hn⟩ := hw
    obtain ⟨k, l, ⟨h, h'⟩ | ⟨h, h'⟩⟩ := h <;> rw [h, h', hm, hn]
    · exact ⟨m + 2 * k, n + 2 * l, by push_cast; ring, by push_cast; ring⟩
    · exact ⟨2 * k - m, 2 * l - n, by push_cast; ring, by push_cast; ring⟩
  exact ⟨key (equivalence_pillowRel.symm h), key h⟩

/-- The quotient of the plane is a Hausdorff space. -/
theorem t2Space_quot : T2Space (Quot PillowRel) := by
  set f : ℝ × ℝ → ℝ × ℝ × ℝ := fun v =>
    (sin (v.1 / 2), sin (v.2 / 2), cos (v.1 / 2) * cos (v.2 / 2))
  have hf : ∀ v w, PillowRel v w → f v = f w := by
    rintro v w ⟨m, n, ⟨h, h'⟩ | ⟨h, h'⟩⟩
    · have e : ∀ x : ℝ, ∀ k : ℤ, (x + k * (4 * π)) / 2 = x / 2 + k * (2 * π) := fun x k => by ring
      simp only [f, h, h', e, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]
    · have e : ∀ x : ℝ, ∀ k : ℤ, (2 * π - x + k * (4 * π)) / 2 = π - x / 2 + k * (2 * π) :=
        fun x k => by ring
      simp only [f, h, h', e, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi, sin_pi_sub,
        cos_pi_sub, neg_mul_neg]
  refine .of_injective_continuous (f := Quot.lift f hf) ?_ (by fun_prop)
  rintro ⟨v⟩ ⟨w⟩ h
  obtain ⟨h₁, h₂, h₃⟩ : sin (v.1 / 2) = sin (w.1 / 2) ∧ sin (v.2 / 2) = sin (w.2 / 2) ∧
      cos (v.1 / 2) * cos (v.2 / 2) = cos (w.1 / 2) * cos (w.2 / 2) := by
    simpa [f] using h
  refine Quot.sound ?_
  have e : ∀ {x y : ℝ} {k : ℤ}, y / 2 = 2 * k * π + x / 2 → cos (y / 2) = cos (x / 2) := by
    intro x y k h
    rw [h, ← cos_add_int_mul_two_pi (x / 2) k]
    ring_nf
  have e' : ∀ {x y : ℝ} {k : ℤ}, y / 2 = (2 * k + 1) * π - x / 2 → cos (y / 2) = -cos (x / 2) := by
    intro x y k h
    rw [h, ← cos_pi_sub, ← cos_add_int_mul_two_pi (π - x / 2) k]
    ring_nf
  obtain ⟨k, hk | hk⟩ := sin_eq_sin_iff.1 h₁ <;> obtain ⟨l, hl | hl⟩ := sin_eq_sin_iff.1 h₂
  · exact ⟨-k, -l, .inl ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  · rw [e hk, e' hl, mul_neg, self_eq_neg, mul_eq_zero, cos_eq_zero_iff, cos_eq_zero_iff] at h₃
    obtain ⟨j, hj⟩ | ⟨j, hj⟩ := h₃
    · exact ⟨j + k, l, .inr ⟨by push_cast; linarith, by linarith⟩⟩
    · exact ⟨-k, j - l, .inl ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  · rw [e' hk, e hl, neg_mul, self_eq_neg, mul_eq_zero, cos_eq_zero_iff, cos_eq_zero_iff] at h₃
    obtain ⟨j, hj⟩ | ⟨j, hj⟩ := h₃
    · exact ⟨j - k, -l, .inl ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
    · exact ⟨k, j + l, .inr ⟨by linarith, by push_cast; linarith⟩⟩
  · exact ⟨k, l, .inr ⟨by linarith, by linarith⟩⟩

/-- **The surfaces agree.**  The quotient of the plane by the identifications of the proofs is
homeomorphic to the official pillowcase.  Its four corners, which are taken out to get the sphere
with four punctures, are the points that the proofs take out. -/
theorem exists_homeomorph : ∃ e : Skein.Pillowcase ≃ₜ Quot PillowRel,
    (∀ p, e (Quot.mk _ p) = Quot.mk _ (planePoint p)) ∧
      ∀ v, e.symm (Quot.mk _ v) ∈ Skein.Pillowcase.punctures ↔ v ∉ pillowDomain := by
  have := t2Space_quot
  have hq : ∀ v w, Quot.mk PillowRel v = Quot.mk PillowRel w ↔ PillowRel v w :=
    equivalence_pillowRel.quot_mk_eq_iff
  set g : Skein.Pillowcase → Quot PillowRel := Quot.lift (fun p => Quot.mk _ (planePoint p))
    fun p q h => Quot.sound ((mk_eq_mk_iff p q).1 (Quot.sound h))
  have hc : Continuous g := continuous_quot_lift _ <| continuous_quot_mk.comp <| by
    unfold planePoint
    fun_prop
  have hb : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro ⟨p⟩ ⟨q⟩ h
      exact (mk_eq_mk_iff p q).2 ((hq _ _).1 h)
    · rintro ⟨v⟩
      obtain ⟨p, hp⟩ := exists_pillowRel v
      exact ⟨Quot.mk _ p, Quot.sound (equivalence_pillowRel.symm hp)⟩
  refine ⟨hc.homeoOfEquivCompactToT2 (f := .ofBijective g hb), fun p => rfl, fun v => ?_⟩
  obtain ⟨p, hp⟩ := exists_pillowRel v
  have hv : hc.homeoOfEquivCompactToT2 (f := .ofBijective g hb) (Quot.mk _ p) = Quot.mk _ v :=
    (Quot.sound hp).symm
  rw [← hv, Homeomorph.symm_apply_apply, notMem_pillowDomain_congr hp, notMem_pillowDomain_iff]
  constructor
  · rintro ⟨q, ⟨m, n, hm, hn⟩, hq⟩
    rw [← notMem_pillowDomain_iff, ← notMem_pillowDomain_congr ((mk_eq_mk_iff q p).1 hq),
      notMem_pillowDomain_iff]
    exact ⟨m, n, hm, hn⟩
  · exact fun ⟨m, n, hm, hn⟩ => ⟨p, ⟨m, n, hm, hn⟩, rfl⟩

end Published2.Links.Pillowcase
