/-
Two diagonals through a crossing at which every edge merges, or every edge splits.
-/
import Canon.Lemmas.Khovanov.Thin.Saddle
import Canon.Lemmas.Khovanov.Thin.SquareZero

/-!
# Two diagonals through a crossing at which every edge merges, or every edge splits

Let every edge of the cube of a diagram `D` at a crossing `c` be a merge.  The two arcs at `c`
then lie on one circle in every state with the `B`-smoothing, and on the kernel of multiplication
by `x` at one of them the saddle is onto.  Two diagonals for the homology of the `B`-smoothing
give the same two, lowered by one, for that of `D`.  If every edge at `c` is a split, the saddle
is one-to-one there and the diagonals of the `A`-smoothing are those of `D`.

## Main results

* `KhovanovB.subsingleton_bracketHomology_of_forall_merge`;
* `KhovanovB.subsingleton_bracketHomology_of_forall_split`.
-/

namespace KhovanovB

open Diagram Khovanov.SquareZero

universe u

variable {R : Type u} [CommRing R] {D : PD} (c : D.Crossing)

/-- Multiplications by `x` at two arcs agree on a face in which they always lie on one circle. -/
theorem markMul_eq_of_forall_circleOf_eq {e : Bool} (p q : D.Edge)
    (h : ∀ s : D.State, s c = e → D.circleOf s p = D.circleOf s q) {f : EnhancedState D → R}
    (hf : f ∈ onFace R D c e) : markMul R D q f = markMul R D p f := by
  funext y
  by_cases hy : y.state c = e
  · simp only [markMul_apply, h _ hy]
  · have h0 : ∀ ℓ, f ⟨y.state, ℓ⟩ = 0 := fun ℓ => hf _ hy
    simp [markMul_apply, h0]

/-- Multiplication by `x` keeps every face. -/
theorem markMul_mem_onFace {e : Bool} (p : D.Edge) {f : EnhancedState D → R}
    (hf : f ∈ onFace R D c e) : markMul R D p f ∈ onFace R D c e := by
  intro y hy
  rw [markMul_apply]
  split_ifs
  exacts [hf _ hy, rfl]

/-- A chain of a face that multiplication by `x` at `p` and at `q` kills is `x` at `q` times a
chain of the same face killed at `p`, if `p` and `q` lie on different circles wherever it does
not vanish. -/
theorem exists_markMul_eq_of_ne {e : Bool} (p q : D.Edge) {f : EnhancedState D → R} {i j : ℤ}
    (hne : ∀ y, f y ≠ 0 → D.circleOf y.state p ≠ D.circleOf y.state q)
    (hfC : f ∈ onFace R D c e) (hf : f ∈ bracketPiece R D i j) (hYf : markMul R D p f = 0)
    (hZf : markMul R D q f = 0) :
    ∃ g ∈ onFace R D c e, g ∈ bracketPiece R D i (j + 2) ∧
      markMul R D p g = 0 ∧ markMul R D q g = f := by
  obtain ⟨g, hg, hgf, hsupp⟩ := exists_markMul_eq q hf hZf
  refine ⟨g, fun y hy => ?_, hg, (markMul_eq_zero_iff p g).2 fun y hy => ?_, hgf⟩
  · by_contra h
    exact (hsupp y h).2 (hfC _ hy)
  · by_contra h
    obtain ⟨-, hy'⟩ := hsupp y h
    refine hy' ((markMul_eq_zero_iff p f).1 hYf _ ?_)
    show Function.update y.label (D.circleOf y.state q) true (D.circleOf y.state p) = false
    rw [Function.update_of_ne (hne _ hy'), hy]

/-- On the kernel of multiplication by `x` at both arcs of the crossing the saddle is onto. -/
theorem exists_saddle_preimage {b : EnhancedState D → R} {i j : ℤ} (hbB : b ∈ onFace R D c true)
    (hb : b ∈ bracketPiece R D (i + 1) j) (hYb : markMul R D (D.edgeOf (c, 0)) b = 0)
    (hZb : markMul R D (D.edgeOf (c, 2)) b = 0) :
    ∃ z ∈ onFace R D c false, z ∈ bracketPiece R D i j ∧
      markMul R D (D.edgeOf (c, 0)) z = 0 ∧ faceProj R D c true (differential R D z) = b := by
  classical
  let adm : EnhancedState D → Prop := fun x => x.state c = false ∧
    x.label (D.circleOf x.state (D.edgeOf (c, 0))) = true ∧
    (D.circleOf x.state (D.edgeOf (c, 0)) ≠ D.circleOf x.state (D.edgeOf (c, 2)) →
      x.label (D.circleOf x.state (D.edgeOf (c, 2))) = false)
  let z : EnhancedState D → R := fun x =>
    if adm x then (edgeSign x.state c : R) * b (saddleImage c x) else 0
  have hzC : z ∈ onFace R D c false := fun x hx => if_neg fun h => hx h.1
  have hYz : markMul R D (D.edgeOf (c, 0)) z = 0 :=
    (markMul_eq_zero_iff _ z).2 fun x hx => if_neg fun h => by
      have h' := h.2.1
      rw [hx] at h'
      exact Bool.noConfusion h'
  refine ⟨z, hzC, fun x hx => ?_, hYz, ?_⟩
  · by_cases hax : adm x
    · simp only [z, if_pos hax] at hx
      obtain ⟨h1, h2⟩ := saddleImage_height_qDegree c x hax.1 hax.2.1 hax.2.2
      obtain ⟨h3, h4⟩ := hb _ (right_ne_zero_of_mul hx)
      exact ⟨by omega, by omega⟩
    · exact absurd (if_neg hax) hx
  · funext y
    rw [faceProj_apply]
    split_ifs with hy
    · by_cases hl : y.label (D.circleOf y.state (D.edgeOf (c, 0))) = true ∧
          y.label (D.circleOf y.state (D.edgeOf (c, 2))) = true
      · obtain ⟨x, hc, hx, hq, rfl⟩ := exists_saddleImage_eq c y hy hl.1 hl.2
        rw [differential_apply_saddleImage c hzC hYz hc hx hq]
        simp only [z, if_pos (show adm x from ⟨hc, hx, hq⟩), ← mul_assoc]
        rcases edgeSign_eq_one_or x.state c with h | h <;> simp [h]
      · rw [not_and_or, Bool.not_eq_true, Bool.not_eq_true] at hl
        rw [differential_apply_eq_zero_of_label c hzC hYz hy hl]
        rcases hl with hl | hl
        · exact ((markMul_eq_zero_iff _ b).1 hYb y hl).symm
        · exact ((markMul_eq_zero_iff _ b).1 hZb y hl).symm
    · exact (hbB y hy).symm

/-- A chain killed at the first arc whose component across the edge vanishes is zero at every
state the saddle is used for. -/
theorem apply_eq_zero_of_saddle {u : EnhancedState D → R} (hu : u ∈ onFace R D c false)
    (hYu : markMul R D (D.edgeOf (c, 0)) u = 0)
    (hd : faceProj R D c true (differential R D u) = 0) {x : EnhancedState D}
    (hc : x.state c = false) (hx : x.label (D.circleOf x.state (D.edgeOf (c, 0))) = true)
    (hq : D.circleOf x.state (D.edgeOf (c, 0)) ≠ D.circleOf x.state (D.edgeOf (c, 2)) →
      x.label (D.circleOf x.state (D.edgeOf (c, 2))) = false) : u x = 0 := by
  have h := congrFun hd (saddleImage c x)
  rw [faceProj_apply, if_pos (show (saddleImage c x).state c = true from Function.update_self ..),
    differential_apply_saddleImage c hu hYu hc hx hq, Pi.zero_apply] at h
  rcases edgeSign_eq_one_or x.state c with hs | hs <;> simpa [hs] using h

/-- The chains of height below zero vanish. -/
theorem bracketPiece_eq_bot_of_neg {i : ℤ} (j : ℤ) (h : i < 0) : bracketPiece R D i j = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  funext x
  by_contra hx
  have := (hf x hx).1
  have := x.height_nonneg
  omega

/-- The chains of height above the number of crossings vanish. -/
theorem bracketPiece_eq_bot_of_gt {i : ℤ} (j : ℤ) (h : (D.numCrossings : ℤ) < i) :
    bracketPiece R D i j = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  funext x
  by_contra hx
  have := (hf x hx).1
  have := x.height_le
  omega

/-- The square of the differential vanishes on every chain. -/
theorem differential_differential (f : EnhancedState D → R) :
    differential R D (differential R D f) = 0 := by
  rw [← LinearMap.comp_apply, differential_comp_differential R D.isPlanar, LinearMap.zero_apply]

/-- The chains with the `B`-smoothing at `c` have no component on the other face. -/
theorem faceProj_false_of_mem_true {f : EnhancedState D → R} (hf : f ∈ onFace R D c true) :
    faceProj R D c false f = 0 := by
  funext y
  rw [faceProj_apply]
  split_ifs with h
  · exact hf y (by rw [h]; exact Bool.false_ne_true)
  · rfl

/-- The differential followed by the projection to the states with the `A`-smoothing at `c`
squares to zero. -/
theorem faceProj_differential_sq (f : EnhancedState D → R) :
    faceProj R D c false (differential R D (faceProj R D c false (differential R D f))) = 0 := by
  rw [show faceProj R D c false (differential R D f) =
      differential R D f - faceProj R D c true (differential R D f) from
    eq_sub_of_add_eq (faceProj_add c _), map_sub, map_sub, differential_differential, map_zero,
    zero_sub, faceProj_false_of_mem_true c (differential_mem_onFace_true c (faceProj_mem c true _)),
    neg_zero]

/-- The degree of a chain and of its differential. -/
theorem differential_mem_bracketPiece' (i j : ℤ) (f : EnhancedState D → R)
    (hf : f ∈ bracketPiece R D i j) : differential R D f ∈ bracketPiece R D (i + 1) j :=
  differential_mem_bracketPiece R D.isPlanar hf

/-- **Merge at every state.**  If every edge at `c` merges and the homology of the `B`-smoothing
at `c` vanishes off the diagonals `a + 1 ± 1` of `j - 2 * i`, that of the diagram vanishes off
`a ± 1`. -/
theorem subsingleton_bracketHomology_of_forall_merge
    (hm : ∀ s : D.State, s c = false →
      D.circleOf s (D.edgeOf (c, 0)) ≠ D.circleOf s (D.edgeOf (c, 2))) {a : ℤ}
    (h : ∀ i j : ℤ, j - 2 * i ≠ a → j - 2 * i ≠ a + 2 →
      Subsingleton (bracketHomology R (D.resolve c true) i j))
    (i j : ℤ) (h₁ : j - 2 * i ≠ a - 1) (h₂ : j - 2 * i ≠ a + 1) :
    Subsingleton (bracketHomology R D i j) := by
  set p := D.edgeOf (c, 0)
  set q := D.edgeOf (c, 2)
  set B := onFace R D c true with hBdef
  have hsame : ∀ s : D.State, s c = true → D.circleOf s p = D.circleOf s q := by
    intro t ht
    rcases D.isPlanar.circleOf_merge_or_split (Function.update t c false) c
      (Function.update_self ..) with ⟨-, h2, -⟩ | ⟨h1, -, -⟩
    · rwa [Function.update_idem, ← ht, Function.update_eq_self] at h2
    · exact absurd h1 (hm _ (Function.update_self ..))
  have hZY : ∀ x ∈ B, markMul R D q x = markMul R D p x :=
    fun x hx => markMul_eq_of_forall_circleOf_eq c p q hsame hx
  -- the kernel of `Y` on the face of the `B`-smoothings
  have hBker : ∀ i j : ℤ, j - 2 * i ≠ a - 1 → ∀ b ∈ B, b ∈ bracketPiece R D i j →
      markMul R D p b = 0 → differential R D b = 0 →
      ∃ y ∈ B, y ∈ bracketPiece R D (i - 1) j ∧ markMul R D p y = 0 ∧ differential R D y = b := by
    intro i j hij b hbB hb hYb hdb
    obtain ⟨y, hy, hYy, hdy⟩ := exact_ker_of_exact
      (P := fun i j => bracketPiece R D i j ⊓ B) (d := differential R D) (Y := markMul R D p)
      (fun i j x hx => ⟨differential_mem_bracketPiece' i j x hx.1,
        differential_mem_onFace_true c hx.2⟩)
      (fun _ _ x _ => differential_differential x)
      (fun _ _ x hx => ⟨markMul_mem_bracketPiece p hx.1, markMul_mem_onFace c p hx.2⟩)
      (fun _ _ x _ => differential_markMul p x) (fun _ _ x _ => markMul_markMul p x)
      (fun i j x hx hYx => by
        obtain ⟨e, he, he', hsupp⟩ := exists_markMul_eq p hx.1 hYx
        refine ⟨e, ⟨he, fun y hy => ?_⟩, he'⟩
        by_contra h'
        exact (hsupp y h').2 (hx.2 _ hy))
      (fun i j hi => by rw [bracketPiece_eq_bot_of_neg j hi, bot_inf_eq])
      (N := (D.numCrossings : ℤ))
      (fun i j hi => by rw [bracketPiece_eq_bot_of_gt j hi, bot_inf_eq])
      (A := a - 1) (fun i j h₁ h₂ x hx hdx => by
        obtain ⟨y, hy, hy', hdy⟩ := exact_onTrue_of_resolve c
          (h (i - 1) (j - 1) (by omega) (by omega)) hx.2 hx.1 hdx
        exact ⟨y, ⟨hy', hy⟩, hdy⟩)
      i j hij b ⟨hb, hbB⟩ hYb hdb
    exact ⟨y, hy.2, hy.1, hYy, hdy⟩
  rw [subsingleton_bracketHomology_iff]
  intro x hx hdx
  refine exact_of_exact_ker (P := bracketPiece R D) (Y := markMul R D p)
    differential_mem_bracketPiece' (fun _ _ x _ => differential_differential x)
    (fun _ _ _ hx => markMul_mem_bracketPiece p hx)
    (fun _ _ x _ => differential_markMul p x) (fun _ _ x _ => markMul_markMul p x)
    (fun i j x hx hYx => by
      obtain ⟨e, he, he', -⟩ := exists_markMul_eq p hx hYx
      exact ⟨e, he, he'⟩)
    (A := a - 1) (fun i j hij f hf hYf hdf => ?_) i j h₁ (by omega) x hx hdx
  refine exact_ker_of_merge (C := onFace R D c false) (B := B) (π₀ := faceProj R D c false)
    (π₁ := faceProj R D c true) (Z := markMul R D q)
    differential_mem_bracketPiece' (fun _ _ x _ => differential_differential x)
    (faceProj_add c) (faceProj_mem c false) (faceProj_mem c true)
    (fun x hx => faceProj_false_of_mem_true c hx)
    (fun x hx => differential_mem_onFace_true c hx)
    (fun _ _ x hx => faceProj_mem_bracketPiece c false hx)
    (fun _ _ x _ => differential_markMul p x) (fun x => faceProj_markMul p c false x)
    (fun _ _ _ hx => markMul_mem_bracketPiece q hx)
    (fun _ _ x _ => differential_markMul q x) (fun x => faceProj_markMul q c false x)
    (fun x => markMul_comm p q x) hZY
    (fun i j b hbB hb hYb => exists_saddle_preimage c hbB hb hYb ((hZY b hbB).trans hYb))
    (fun i j u huC hu hYu hdu => ?_) (fun _ _ x _ => markMul_markMul q x)
    (fun i j u huC hu hYu hZu => ?_) (fun b hbB hb hYb hdb => ?_) hf hYf hdf
  · refine exists_markMul_eq_of_ne c p q (fun y hy => hm _ ?_) huC hu hYu ?_
    · by_contra h'
      exact hy (huC y h')
    · refine (markMul_eq_zero_iff q u).2 fun y hy => ?_
      by_contra hne
      have hc : y.state c = false := by_contra fun h' => hne (huC y h')
      have hp : y.label (D.circleOf y.state p) = true := by
        by_contra h'
        exact hne ((markMul_eq_zero_iff p u).1 hYu y (Bool.eq_false_iff.2 h'))
      exact hne (apply_eq_zero_of_saddle c huC hYu hdu hc hp fun _ => hy)
  · funext y
    rw [faceProj_apply]
    split_ifs with hy
    · by_cases hl : y.label (D.circleOf y.state p) = true ∧
          y.label (D.circleOf y.state q) = true
      · obtain ⟨x, hc, hx, hq, rfl⟩ := exists_saddleImage_eq c y hy hl.1 hl.2
        rw [differential_apply_saddleImage c huC hYu hc hx hq,
          (markMul_eq_zero_iff q u).1 hZu x (hq (hm _ hc)), mul_zero, Pi.zero_apply]
      · rw [not_and_or, Bool.not_eq_true, Bool.not_eq_true] at hl
        exact differential_apply_eq_zero_of_label c huC hYu hy hl
    · rfl
  · obtain ⟨y, hyB, hy, hYy, hdy⟩ := hBker (i + 1) (j + 2) (by omega) b hbB hb hYb hdb
    rw [add_sub_cancel_right] at hy
    exact ⟨y, hyB, hy, hYy, hdy⟩

/-- **Split at every state.**  If every edge at `c` splits and the homology of the
`A`-smoothing at `c` vanishes off the diagonals `a ± 1` of `j - 2 * i`, so does that of the
diagram. -/
theorem subsingleton_bracketHomology_of_forall_split
    (hs : ∀ s : D.State, s c = false →
      D.circleOf s (D.edgeOf (c, 0)) = D.circleOf s (D.edgeOf (c, 2))) {a : ℤ}
    (h : ∀ i j : ℤ, j - 2 * i ≠ a - 1 → j - 2 * i ≠ a + 1 →
      Subsingleton (bracketHomology R (D.resolve c false) i j))
    (i j : ℤ) (h₁ : j - 2 * i ≠ a - 1) (h₂ : j - 2 * i ≠ a + 1) :
    Subsingleton (bracketHomology R D i j) := by
  set p := D.edgeOf (c, 0)
  set q := D.edgeOf (c, 2)
  set C := onFace R D c false with hCdef
  have hdiff : ∀ s : D.State, s c = true → D.circleOf s p ≠ D.circleOf s q := by
    intro t ht
    rcases D.isPlanar.circleOf_merge_or_split (Function.update t c false) c
      (Function.update_self ..) with ⟨h1, -, -⟩ | ⟨-, h2, -⟩
    · exact absurd (hs _ (Function.update_self ..)) h1
    · rwa [Function.update_idem, ← ht, Function.update_eq_self] at h2
  have hZY : ∀ x ∈ C, markMul R D q x = markMul R D p x :=
    fun x hx => markMul_eq_of_forall_circleOf_eq c p q hs hx
  -- the kernel of `Y` on the face of the `A`-smoothings
  have hCker : ∀ i j : ℤ, j - 2 * i ≠ a - 1 → ∀ b ∈ C, b ∈ bracketPiece R D i j →
      markMul R D p b = 0 → faceProj R D c false (differential R D b) = 0 →
      ∃ y ∈ C, y ∈ bracketPiece R D (i - 1) j ∧ markMul R D p y = 0 ∧
        faceProj R D c false (differential R D y) = b := by
    intro i j hij b hbC hb hYb hdb
    obtain ⟨y, hy, hYy, hdy⟩ := exact_ker_of_exact
      (P := fun i j => bracketPiece R D i j ⊓ C)
      (d := faceProj R D c false ∘ₗ differential R D) (Y := markMul R D p)
      (fun i j x hx => ⟨faceProj_mem_bracketPiece c false
        (differential_mem_bracketPiece' i j x hx.1), faceProj_mem c false _⟩)
      (fun _ _ x _ => faceProj_differential_sq c x)
      (fun _ _ x hx => ⟨markMul_mem_bracketPiece p hx.1, markMul_mem_onFace c p hx.2⟩)
      (fun _ _ x _ => by
        simp only [LinearMap.comp_apply]
        rw [differential_markMul, faceProj_markMul])
      (fun _ _ x _ => markMul_markMul p x)
      (fun i j x hx hYx => by
        obtain ⟨e, he, he', hsupp⟩ := exists_markMul_eq p hx.1 hYx
        refine ⟨e, ⟨he, fun y hy => ?_⟩, he'⟩
        by_contra h'
        exact (hsupp y h').2 (hx.2 _ hy))
      (fun i j hi => by rw [bracketPiece_eq_bot_of_neg j hi, bot_inf_eq])
      (N := (D.numCrossings : ℤ))
      (fun i j hi => by rw [bracketPiece_eq_bot_of_gt j hi, bot_inf_eq])
      (A := a - 1) (fun i j h₁ h₂ x hx hdx => by
        obtain ⟨y, hy, hy', hdy⟩ := exact_onFalse_of_resolve c
          (h i j h₁ (by omega)) hx.2 hx.1 hdx
        exact ⟨y, ⟨hy', hy⟩, hdy⟩)
      i j hij b ⟨hb, hbC⟩ hYb hdb
    exact ⟨y, hy.2, hy.1, hYy, hdy⟩
  rw [subsingleton_bracketHomology_iff]
  intro x hx hdx
  refine exact_of_exact_ker (P := bracketPiece R D) (Y := markMul R D p)
    differential_mem_bracketPiece' (fun _ _ x _ => differential_differential x)
    (fun _ _ _ hx => markMul_mem_bracketPiece p hx)
    (fun _ _ x _ => differential_markMul p x) (fun _ _ x _ => markMul_markMul p x)
    (fun i j x hx hYx => by
      obtain ⟨e, he, he', -⟩ := exists_markMul_eq p hx hYx
      exact ⟨e, he, he'⟩)
    (A := a - 1) (fun i j hij f hf hYf hdf => ?_) i j h₁ (by omega) x hx hdx
  refine exact_ker_of_split (C := C) (B := onFace R D c true) (π₀ := faceProj R D c false)
    (π₁ := faceProj R D c true) (Z := markMul R D q)
    differential_mem_bracketPiece' (fun _ _ x _ => differential_differential x)
    (faceProj_add c) (faceProj_mem c false) (faceProj_mem c true)
    (fun x hx => faceProj_false_of_mem_true c hx)
    (fun x hx => differential_mem_onFace_true c hx)
    (fun _ _ x hx => faceProj_mem_bracketPiece c false hx)
    (fun _ _ x _ => differential_markMul p x) (fun x => faceProj_markMul p c false x)
    (fun _ _ _ hx => markMul_mem_bracketPiece q hx)
    (fun _ _ x _ => differential_markMul q x) (fun x => faceProj_markMul q c false x)
    (fun x => markMul_comm p q x) hZY (fun _ _ x _ => markMul_markMul q x)
    (fun i j u huC hu hYu hdu => ?_)
    (fun i j b hbB hb hYb hZb => exists_saddle_preimage c hbB hb hYb hZb)
    (fun i j u huC hu hYu => ?_) (fun b hbC hb hYb hdb => ?_) hf hYf hdf
  · funext y
    by_contra hne
    have hc : y.state c = false := by_contra fun h' => hne (huC y h')
    have hp : y.label (D.circleOf y.state p) = true := by
      by_contra h'
      exact hne ((markMul_eq_zero_iff p u).1 hYu y (Bool.eq_false_iff.2 h'))
    exact hne (apply_eq_zero_of_saddle c huC hYu hdu hc hp fun h' => absurd (hs _ hc) h')
  · refine exists_markMul_eq_of_ne c p q (fun y hy => hdiff _ ?_) (faceProj_mem c true _)
      (faceProj_mem_bracketPiece c true (differential_mem_bracketPiece' i j u hu)) ?_ ?_
    · by_contra h'
      exact hy (faceProj_mem c true _ y h')
    · rw [← faceProj_markMul, ← differential_markMul, hYu, map_zero, map_zero]
    · rw [← faceProj_markMul, ← differential_markMul, hZY u huC, hYu, map_zero, map_zero]
  · obtain ⟨y, hyC, hy, hYy, hdy⟩ := hCker (i - 1) (j - 2) (by omega) b hbC hb hYb hdb
    exact ⟨y, hyC, hy, hYy, hdy⟩

end KhovanovB
