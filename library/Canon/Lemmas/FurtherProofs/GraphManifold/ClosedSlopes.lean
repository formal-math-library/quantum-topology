/-
Slopes of closed trees of pairs of pants times the circle and solid tori.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.GluingSlopes
import Canon.Lemmas.FurtherProofs.GraphManifold.IsolatedSlopes

/-!
# Slopes of closed trees

Whether the tori of a closed tree have slopes that fit together does not depend on the order of the
subtrees at a node.  We find the slopes of a pair of pants times the circle with two solid tori.

## Main results

* `ClosedCode.HasSlopes.rotate`, `ClosedCode.HasSlopes.swap`: the order of the subtrees.
* `Code.mem_slopes_solid_iff`: one pair of pants with two solid tori.
* `not_isCoherent_univ`: lens spaces have no slopes that fit together.
-/

open Set
open scoped OnePoint

namespace FurtherProofs.GraphManifold

/-! ### Closed trees with a node -/

section HasSlopes

variable {A B C : Gluing} {r s t : Code}

/-- The slopes at a node of a closed tree. -/
theorem ClosedCode.hasSlopes_node_iff : (⟨.node A s B t, C, r⟩ : ClosedCode).HasSlopes ↔
    ∃ x : Fin 3 → OnePoint ℝ, C.toGL • x 0 ∈ r.slopes False ∧ A.toGL • x 1 ∈ s.slopes False ∧
      B.toGL • x 2 ∈ t.slopes False ∧
        IsCoherent {j | j = 0 ∧ r = .solid ∨ j = 1 ∧ s = .solid ∨ j = 2 ∧ t = .solid} x := by
  have h : (Code.node A s B t = .solid) = False := eq_false (by simp)
  constructor
  · rintro ⟨x, ⟨y, z, hy, hz, hxyz⟩, hx⟩
    exact ⟨![x, y, z], h ▸ hx, hy, hz, hxyz⟩
  · rintro ⟨x, h0, h1, h2, hx⟩
    refine ⟨x 0, ⟨x 1, x 2, h1, h2, ?_⟩, by simpa only [h] using h0⟩
    convert hx
    ext j
    fin_cases j <;> rfl

/-- The three subtrees at a node may be rotated. -/
theorem ClosedCode.HasSlopes.rotate (h : (⟨.node A s B t, C, r⟩ : ClosedCode).HasSlopes) :
    (⟨.node B t C r, A, s⟩ : ClosedCode).HasSlopes := by
  obtain ⟨x, h0, h1, h2, hx⟩ := ClosedCode.hasSlopes_node_iff.1 h
  refine ClosedCode.hasSlopes_node_iff.2 ⟨x ∘ finRotate 3, h1, h2, h0,
    (hx.comp_perm (finRotate 3)).mono fun j hj => ?_⟩
  fin_cases j <;> simpa [finRotate_apply] using hj

/-- Two subtrees at a node may be exchanged. -/
theorem ClosedCode.HasSlopes.swap (h : (⟨.node A s B t, C, r⟩ : ClosedCode).HasSlopes) :
    (⟨.node B t A s, C, r⟩ : ClosedCode).HasSlopes := by
  obtain ⟨x, h0, h1, h2, hx⟩ := ClosedCode.hasSlopes_node_iff.1 h
  refine ClosedCode.hasSlopes_node_iff.2 ⟨x ∘ Equiv.swap 1 2, h0, h2, h1,
    (hx.comp_perm (Equiv.swap 1 2)).mono fun j hj => ?_⟩
  fin_cases j <;> simpa [Equiv.swap_apply_def] using hj

/-- The two trees may be exchanged. -/
theorem ClosedCode.HasSlopes.symm (h : (⟨s, A, t⟩ : ClosedCode).HasSlopes) :
    (⟨t, A.symm, s⟩ : ClosedCode).HasSlopes := by
  obtain ⟨x, hx, hx'⟩ := h
  exact ⟨_, hx', (A.symm_smul_smul x).symm ▸ hx⟩

/-- A closed tree with a solid torus on the right has slopes if its meridian is a slope along which
the boundary torus of the left tree can be filled. -/
theorem ClosedCode.hasSlopes_solid_iff {x : OnePoint ℝ}
    (hx : C.toGL • x = ((0 : ℝ) : OnePoint ℝ)) :
    (⟨s, C, .solid⟩ : ClosedCode).HasSlopes ↔ x ∈ s.slopes True := by
  have h : (Code.solid = .solid) = True := eq_true rfl
  constructor
  · rintro ⟨y, hy, hy'⟩
    rw [← smul_left_cancel C.toGL (Eq.trans hy' hx.symm), ← h]
    exact hy
  · exact fun h' => ⟨x, by simpa only [h] using h', hx⟩

/-- The slopes of a closed tree with nodes on both sides. -/
theorem ClosedCode.hasSlopes_iff (hs : s ≠ .solid) (ht : t ≠ .solid) :
    (⟨s, A, t⟩ : ClosedCode).HasSlopes ↔ ∃ x ∈ s.slopes False, A.toGL • x ∈ t.slopes False := by
  rw [ClosedCode.HasSlopes, eq_false hs, eq_false ht]

end HasSlopes

/-! ### One pair of pants with two solid tori -/

section Small

variable {A B : Gluing}

/-- The slopes of a pair of pants times the circle with two solid tori. -/
theorem Code.mem_slopes_solid_iff {r u x : OnePoint ℝ} (hr : A.toGL • r = ((0 : ℝ) : OnePoint ℝ))
    (hu : B.toGL • u = ((0 : ℝ) : OnePoint ℝ)) {p : Prop} :
    x ∈ (Code.node A .solid B .solid).slopes p ↔ IsCoherent {j | j = 0 → p} ![x, r, u] := by
  have hF : {j : Fin 3 | j = 0 ∧ p ∨ j = 1 ∧ Code.solid = .solid ∨ j = 2 ∧ Code.solid = .solid} =
      {j | j = 0 → p} := by
    ext j
    fin_cases j <;> simp
  constructor
  · rintro ⟨y, z, hy, hz, h⟩
    rwa [smul_left_cancel A.toGL (Eq.trans hy hr.symm), smul_left_cancel B.toGL
      (Eq.trans hz hu.symm), hF] at h
  · exact fun h => ⟨r, u, hr, hu, by rwa [hF]⟩

/-- A number between two neighbouring integers is no integer. -/
theorem ne_intCast_of_lt {x : ℝ} {m : ℤ} (h : m < x) (h' : x < m + 1) (n : ℤ) : x ≠ n := by
  rintro rfl
  have h1 : m < n := mod_cast h
  have h2 : n < m + 1 := mod_cast h'
  omega

/-- Two numbers that are no integers fit together with an integer. -/
theorem isCoherent_neg_floor {F : Set (Fin 3)} (hF : 0 ∉ F) {r u : ℝ} (hr : ∀ n : ℤ, r ≠ n)
    (hu : ∀ n : ℤ, u ≠ n) :
    IsCoherent F ![((-(⌊r⌋ + ⌊u⌋ + 1) : ℝ) : OnePoint ℝ), (r : OnePoint ℝ), (u : OnePoint ℝ)] := by
  refine Or.inr ⟨![-(⌊r⌋ + ⌊u⌋ + 1), r, u], fun j => by fin_cases j <;> rfl,
    fun _ => ⟨1, one_pos, ![-(⌊r⌋ + ⌊u⌋ + 1), ⌊r⌋ + 1, ⌊u⌋ + 1], ?_, fun j => ?_⟩,
    fun _ => ⟨1, one_pos, ![⌊r⌋ + ⌊u⌋ + 1, -⌊r⌋, -⌊u⌋], ?_, fun j => ?_⟩⟩
  · rw [Fin.sum_univ_three]
    exact (by ring : -(⌊r⌋ + ⌊u⌋ + 1) + (⌊r⌋ + 1) + (⌊u⌋ + 1) = 1)
  · fin_cases j
    · simp [hF]
    · simp [(Int.lt_floor_add_one r).le]
    · simp [(Int.lt_floor_add_one u).le]
  · rw [Fin.sum_univ_three]
    exact (by ring : ⌊r⌋ + ⌊u⌋ + 1 + -⌊r⌋ + -⌊u⌋ = 1)
  · have h1 : (⌊r⌋ : ℝ) < r := (Int.floor_le r).lt_of_ne' (hr _)
    have h2 : (⌊u⌋ : ℝ) < u := (Int.floor_le u).lt_of_ne' (hu _)
    fin_cases j
    · simp [hF]
    · simp [h1, h1.le]
    · simp [h2, h2.le]

/-- An integer does not fit together with two numbers if all tori are filled, unless the sum is
zero: the manifold is a lens space. -/
theorem not_isCoherent_univ {n : ℤ} {r u : ℝ} (h : n + r + u ≠ 0) :
    ¬ IsCoherent Set.univ ![((n : ℝ) : OnePoint ℝ), (r : OnePoint ℝ), (u : OnePoint ℝ)] := by
  have key : ∀ (n : ℤ) (t : Fin 3 → ℝ), t 0 = n → 0 < t 0 + t 1 + t 2 → ¬ HasUnitBound univ t := by
    rintro n t hn hpos ⟨m, hm, a, ha, hle⟩
    have h0 : m * t 0 + 1 ≤ a 0 := by
      have h1 := (hle 0).2 (mem_univ 0)
      rw [hn] at h1 ⊢
      exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast h1 : m * n < a 0)
    have ha' : (a 0 + a 1 + a 2 : ℝ) = 1 := by
      rw [Fin.sum_univ_three] at ha
      exact_mod_cast ha
    have h1 := (hle 1).1
    have h2 := (hle 2).1
    have h3 : (0 : ℝ) < m * (t 0 + t 1 + t 2) := mul_pos (Nat.cast_pos.2 hm) hpos
    linarith
  have hcoe : ![((n : ℝ) : OnePoint ℝ), (r : OnePoint ℝ), (u : OnePoint ℝ)] =
      fun j => ((![(n : ℝ), r, u] j : ℝ) : OnePoint ℝ) := by
    ext j
    fin_cases j <;> rfl
  rw [hcoe, isCoherent_coe_iff, Fin.sum_univ_three]
  rintro ⟨hp, hn⟩
  rcases lt_or_gt_of_ne h with h | h
  · refine key (-n) _ (by simp) ?_ (hn h)
    exact (by linarith : 0 < -(n : ℝ) + -r + -u)
  · exact key n _ rfl h (hp h)

/-- A pair of pants times the circle with two solid tori has an integral slope. -/
theorem Code.neg_floor_mem_slopes (hA : 2 ≤ |A.1 0 0|) (hB : 2 ≤ |B.1 0 0|) {r u : ℝ}
    (hr : A.toGL • (r : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ))
    (hu : B.toGL • (u : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ)) :
    ((-(⌊r⌋ + ⌊u⌋ + 1) : ℝ) : OnePoint ℝ) ∈ (Code.node A .solid B .solid).slopes False :=
  (Code.mem_slopes_solid_iff hr hu).2 (isCoherent_neg_floor (by simp)
    (fun n hn => ((Gluing.two_le_abs_iff hr).1 hA).2 n (congrArg _ hn))
    fun n hn => ((Gluing.two_le_abs_iff hu).1 hB).2 n (congrArg _ hn))

/-- It has other slopes if the sum of the slopes of the solid tori is no integer. -/
theorem Code.nontrivial_slopes_solid (hA : 2 ≤ |A.1 0 0|) (hB : 2 ≤ |B.1 0 0|) {r u : ℝ}
    (hr : A.toGL • (r : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ))
    (hu : B.toGL • (u : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ)) (hru : ∀ n : ℤ, r + u ≠ n) :
    ((Code.node A .solid B .solid).slopes False).Nontrivial := by
  refine ⟨_, Code.neg_floor_mem_slopes hA hB hr hu, ((-(r + u) : ℝ) : OnePoint ℝ),
    (Code.mem_slopes_solid_iff hr hu).2 (isCoherent_neg_add _ (r : OnePoint ℝ) (u : OnePoint ℝ)),
    fun h' => hru (⌊r⌋ + ⌊u⌋ + 1) ?_⟩
  push_cast
  linarith [OnePoint.coe_eq_coe.1 h']

end Small

/-- The slopes of a node do not depend on the order of its subtrees. -/
theorem Code.slopes_swap (A : Gluing) (s : Code) (B : Gluing) (t : Code) (p : Prop) :
    (Code.node B t A s).slopes p = (Code.node A s B t).slopes p := by
  have key : ∀ (A : Gluing) (s : Code) (B : Gluing) (t : Code),
      (Code.node B t A s).slopes p ⊆ (Code.node A s B t).slopes p := by
    rintro A s B t r ⟨x, y, hx, hy, h⟩
    refine ⟨y, x, hy, hx, ?_⟩
    convert h.comp_perm (Equiv.swap 1 2) using 1
    · ext j
      fin_cases j <;> simp [Equiv.swap_apply_def]
    · ext j
      fin_cases j <;> simp [Equiv.swap_apply_def]
  exact (key A s B t).antisymm (key B t A s)

/-- The fibre is a slope of a node if it is one of a subtree. -/
theorem Code.infty_mem_slopes_node {A B : Gluing} {s t : Code}
    (h : A.toGL • ∞ ∈ s.slopes False ∨ B.toGL • ∞ ∈ t.slopes False) :
    ∞ ∈ (Code.node A s B t).slopes False := by
  obtain ⟨x, hx⟩ := s.nonempty_slopes
  obtain ⟨y, hy⟩ := t.nonempty_slopes
  rw [← smul_inv_smul A.toGL x] at hx
  rw [← smul_inv_smul B.toGL y] at hy
  exact h.elim (fun h => ⟨_, _, h, hy, Or.inl ⟨0, 1, by decide, rfl, rfl⟩⟩) fun h =>
    ⟨_, _, hx, h, Or.inl ⟨0, 2, by decide, rfl, rfl⟩⟩

/-- A node has more than one slope if one of its subtrees does, for which the fibre is a slope if it
is one for the other subtree. -/
theorem Code.nontrivial_slopes_node {A B : Gluing} {s t : Code} (ht : (t.slopes False).Nontrivial)
    (hst : A.toGL • ∞ ∈ s.slopes False → B.toGL • ∞ ∈ t.slopes False) :
    ((Code.node A s B t).slopes False).Nontrivial := by
  obtain ⟨x, hx⟩ := s.nonempty_slopes
  rw [← smul_inv_smul A.toGL x] at hx
  rcases eq_or_ne (A.toGL⁻¹ • x) ∞ with h | h
  · rw [h] at hx
    have h' : ∀ r, r ∈ (Code.node A s B t).slopes False := fun r =>
      ⟨∞, ∞, hx, hst hx, Or.inl ⟨1, 2, by decide, rfl, rfl⟩⟩
    exact ⟨∞, h' _, ((0 : ℝ) : OnePoint ℝ), h' _, OnePoint.infty_ne_coe 0⟩
  · obtain ⟨x, hx'⟩ := OnePoint.ne_infty_iff_exists.1 h
    rw [← hx'] at hx
    obtain ⟨y, hy, hy'⟩ := ht.exists_ne t.longitude
    have hinf := (Set.Infinite.of_accPt (t.accPt_slopes hy hy')).preimage (f := (B.toGL • ·))
      fun z _ => ⟨B.toGL⁻¹ • z, smul_inv_smul _ _⟩
    obtain ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, hab⟩ := (hinf.sdiff (finite_singleton ∞)).nontrivial
    obtain ⟨a, rfl⟩ := OnePoint.ne_infty_iff_exists.1 ha'
    obtain ⟨b, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hb'
    exact ⟨_, ⟨x, a, hx, ha, isCoherent_neg_add _ _ _⟩, _, ⟨x, b, hx, hb, isCoherent_neg_add _ _ _⟩,
      fun h' => hab (congrArg _ (by
        have := OnePoint.coe_eq_coe.1 h'
        linarith))⟩

end FurtherProofs.GraphManifold
