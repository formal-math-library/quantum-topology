/-
Hat grid homology with rational coefficients of the mirror image of a knot.
-/
import Canon.Lemmas.Grid.CountOpHomotopy
import Canon.Lemmas.Grid.LabelledCromwell
import Canon.Lemmas.Grid.MinusHatInvariant
import Canon.Lemmas.Grid.SignedTensorV
import Canon.Lemmas.GridConcordance.Mirror.MirrorComplex
import Canon.Lemmas.GridConcordance.Mirror.SignedTildeDual
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# The hat version of grid homology of a mirror image

For a diagram of a knot the tilde homology is the hat homology tensored with `n - 1` copies of a
two-dimensional space, so its dimensions determine those of the hat homology, and the duality of
the tilde homology of the reflected diagram descends: over a field the hat homology of the
reflected diagram in bidegree `(d, a)` has the dimension of that of the diagram in `(-d, -a)`.
With the invariance of the hat homology this gives, over `ℚ`, the symmetry for any grid diagrams
of a knot and of its mirror image, in total and in every `δ`-grading `2 M - 2 A`.

## Main results

* `GridConcordance.finrank_gridHomology_singleton_reflectCols`: the duality for one diagram.
* `GridConcordance.finrank_gridHomology_rat_eq_of_presents`: invariance over `ℚ`.
* `GridConcordance.finrank_gridHomology_rat_sphereMirror`: the symmetry, bidegree by bidegree.
* `GridConcordance.finite_directSum_gridHomology`: finite total dimension.
* `GridConcordance.nonempty_directSum_gridHomology_equiv_sphereMirror`,
  `GridConcordance.nonempty_deltaGraded_gridHomology_equiv_sphereMirror`: in total, and in every
  `δ`-grading.
-/

open scoped Manifold DirectSum

namespace GridConcordance

open Grid Finset

variable {n : ℕ}

/-- A sequence vanishing far out is determined by its sums against fixed weights along the shifts
`0, …, m`, when the weight of the shift `0` is nonzero. -/
theorem eq_of_sum_range_mul_eq {m : ℕ} {w : ℕ → ℕ} (hw : w 0 ≠ 0) {F G : ℤ → ℕ}
    (h : ∀ t, ∑ j ∈ range (m + 1), w j * F (t + j) = ∑ j ∈ range (m + 1), w j * G (t + j))
    {B : ℤ} (hF : ∀ t, B < t → F t = 0) (hG : ∀ t, B < t → G t = 0) (t : ℤ) : F t = G t := by
  suffices ∀ (N : ℕ) t, B - N < t → F t = G t from this ((B - t).toNat + 1) t (by omega)
  intro N
  induction N with
  | zero => exact fun t ht => by rw [hF t (by omega), hG t (by omega)]
  | succ N ih =>
    intro t ht
    have h1 := h t
    rw [sum_range_succ', sum_range_succ'] at h1
    have h2 : ∀ j ∈ range m, w (j + 1) * F (t + ((j + 1 : ℕ) : ℤ)) =
        w (j + 1) * G (t + ((j + 1 : ℕ) : ℤ)) := fun j _ => by
      rw [ih _ (by omega)]
    rw [sum_congr rfl h2, Nat.add_left_cancel_iff, Nat.cast_zero, add_zero] at h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hw) h1

/-- The dimension of a hat homology group depends on the bidegree alone. -/
theorem finrank_gridHomology_congr {k : Type*} [Field k] (G : Diagram n) (S : EmptyRectB n → ℤˣ)
    (Z : Finset (Fin n)) {d d' : ℤ} {a a' : ℚ} (hd : d = d') (ha : a = a') :
    Module.finrank k (G.gridHomology k S Z d fun _ => a) =
      Module.finrank k (G.gridHomology k S Z d' fun _ => a') := by
  subst hd ha
  rfl

/-- Two families of vector spaces that are isomorphic along a bijection of their indices have
isomorphic direct sums. -/
theorem nonempty_directSum_equiv_of_equiv {R ι κ : Type*} [Ring R] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (N : κ → Type*) [∀ j, AddCommGroup (N j)]
    [∀ j, Module R (N j)] (σ : κ ≃ ι) (h : ∀ j, Nonempty (M (σ j) ≃ₗ[R] N j)) :
    Nonempty ((⨁ i, M i) ≃ₗ[R] ⨁ j, N j) :=
  ⟨(DirectSum.lequivCongrLeft R σ.symm).trans
    (DirectSum.congrLinearEquiv fun j => (h j).some)⟩

section Field

variable (k : Type*) [Field k] (G : Diagram n) {S : EmptyRectB n → ℤˣ}

/-- For a diagram of a knot the dimension of the tilde homology in a bidegree is the binomial
combination of the dimensions of the hat homology on the diagonal through it. -/
theorem finrank_gridHomology_univ_eq_sum_choose (hG : ∀ i j, G.comp i = G.comp j)
    (hS : IsSignFunction k S) (c : Fin n) (d : ℤ) (a : ℚ) :
    Module.finrank k (G.gridHomology k S univ d fun _ => a) =
      ∑ j ∈ range n, (n - 1).choose j *
        Module.finrank k (G.gridHomology k S {c} (d + j) fun _ => a + j) := by
  classical
  have hu : ∀ C, G.comp c = C := fun C => by
    obtain ⟨i, rfl⟩ := G.comp_surjective C
    exact hG c i
  have himg : univ.image (fun _ : G.Component => c) = {c} :=
    (Finset.image_const ⟨G.comp c, mem_univ _⟩ c)
  obtain ⟨e⟩ := G.nonempty_gridHomology_univ_equiv_pi_subsets_of_isSignFunction k hS
    (fun _ => c) hu d fun _ => a
  rw [himg] at e
  have : ∀ (d : ℤ) (s : G.Component → ℚ), Module.Finite k (G.gridHomology k S {c} d s) :=
    G.finite_gridHomology k S {c}
  let f : ℕ → ℕ := fun j => Module.finrank k (G.gridHomology k S {c} (d + j) fun _ => a + j)
  have hterm : ∀ T : {T : Finset (Fin n) // T ⊆ ({c} : Finset (Fin n))ᶜ},
      Module.finrank k (G.gridHomology k S {c} (d + T.1.card)
        ((fun _ => a) + ∑ i ∈ T.1, Pi.single (G.comp i) 1)) = f T.1.card := fun T => by
    have hs : ((fun _ => a) + ∑ i ∈ T.1, Pi.single (G.comp i) (1 : ℚ) : G.Component → ℚ) =
        fun _ => a + (T.1.card : ℚ) := funext fun C => by
      simp [← hu C, hG _ c]
    rw [hs]
  rw [e.finrank_eq, Module.finrank_pi_fintype, sum_congr rfl fun T _ => hterm T,
    ← Finset.sum_subtype _ (fun T => Finset.mem_powerset) (fun T => f T.card),
    sum_powerset_apply_card]
  have hcard : (({c} : Finset (Fin n))ᶜ).card = n - 1 := by
    rw [card_compl, card_singleton, Fintype.card_fin]
  rw [hcard, Nat.sub_add_cancel (Fin.pos_iff_nonempty.2 ⟨c⟩)]
  exact sum_congr rfl fun j _ => smul_eq_mul _ _

/-- A bidegree of nonzero hat homology of a diagram of a knot holds a grid state. -/
theorem exists_maslov_eq_of_finrank_singleton_ne_zero (hG : ∀ i j, G.comp i = G.comp j)
    (hS : IsSignFunction k S) (c : Fin n) (d : ℤ) (a : ℚ)
    (h : Module.finrank k (G.gridHomology k S {c} d fun _ => a) ≠ 0) :
    ∃ x : Equiv.Perm (Fin n), G.maslov x = d ∧ G.alexander x = fun _ => a := by
  have h1 : Module.finrank k (G.gridHomology k S univ d fun _ => a) ≠ 0 := by
    rw [finrank_gridHomology_univ_eq_sum_choose k G hG hS c]
    intro h0
    have h2 := (sum_eq_zero_iff.1 h0) 0 (mem_range.2 (Fin.pos_iff_nonempty.2 ⟨c⟩))
    rw [Nat.choose_zero_right, one_mul] at h2
    exact h ((finrank_gridHomology_congr G S {c} (by simp) (by simp)).trans h2)
  have h3 : Module.finrank k (G.gradedPiece k univ d fun _ => a) ≠ 0 := by
    have := finrank_gridHomology_add_rank_add_rank G k hS univ d fun _ => a
    omega
  by_contra hno
  apply h3
  have : G.gradedPiece k univ d (fun _ => a) = ⊥ := by
    rw [Diagram.gradedPiece, show ({g : Equiv.Perm (Fin n) × (Fin n → ℕ) |
      (∀ i ∈ univ, g.2 i = 0) ∧ G.generatorDegree g = (d, fun _ => a)}) = ∅ from
      Set.eq_empty_of_forall_notMem fun g hg => hno ⟨g.1, by
        have h0 : g.2 = 0 := funext fun i => hg.1 i (mem_univ i)
        have h2 := hg.2
        rw [show g = (g.1, 0) from Prod.ext rfl h0, G.generatorDegree_zero, Prod.mk.injEq] at h2
        exact h2⟩, Finsupp.supported_empty]
  rw [this, finrank_bot]

/-- Hat homology of a diagram of a knot vanishes outside a bounded range of Maslov gradings. -/
theorem exists_bound_finrank_gridHomology_singleton (hG : ∀ i j, G.comp i = G.comp j)
    (hS : IsSignFunction k S) (c : Fin n) :
    ∃ B : ℤ, ∀ (d : ℤ) (a : ℚ), B < |d| →
      Module.finrank k (G.gridHomology k S {c} d fun _ => a) = 0 := by
  obtain ⟨B, hB⟩ := (univ.image fun x : Equiv.Perm (Fin n) => |G.maslov x|).exists_le
  refine ⟨B, fun d a hd => by_contra fun h => ?_⟩
  obtain ⟨x, rfl, -⟩ := exists_maslov_eq_of_finrank_singleton_ne_zero k G hG hS c d a h
  exact absurd (hB _ (mem_image_of_mem _ (mem_univ x))) (not_le.2 hd)

/-- Over a field the dimensions of hat homology of a diagram of a knot do not depend on the
column whose variable is set to zero. -/
theorem finrank_gridHomology_singleton_eq (hG : ∀ i j, G.comp i = G.comp j)
    (hS : IsSignFunction k S) (c c' : Fin n) (d : ℤ) (a : ℚ) :
    Module.finrank k (G.gridHomology k S {c} d fun _ => a) =
      Module.finrank k (G.gridHomology k S {c'} d fun _ => a) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := c.isLt; omega⟩
  obtain ⟨B, hB⟩ := exists_bound_finrank_gridHomology_singleton k G hG hS c
  obtain ⟨B', hB'⟩ := exists_bound_finrank_gridHomology_singleton k G hG hS c'
  have key := eq_of_sum_range_mul_eq (m := m) (w := m.choose) (by simp)
    (F := fun t => Module.finrank k (G.gridHomology k S {c} (d + t) fun _ => a + (t : ℚ)))
    (G := fun t => Module.finrank k (G.gridHomology k S {c'} (d + t) fun _ => a + (t : ℚ)))
    (fun t => by
      have h1 := finrank_gridHomology_univ_eq_sum_choose k G hG hS c (d + t) (a + t)
      have h2 := finrank_gridHomology_univ_eq_sum_choose k G hG hS c' (d + t) (a + t)
      rw [h1, Nat.add_sub_cancel] at h2
      refine ((sum_congr rfl fun j _ => ?_).trans h2).trans (sum_congr rfl fun j _ => ?_) <;>
        exact congrArg _ (finrank_gridHomology_congr _ _ _ (by ring) (by push_cast; ring)))
    (B := max B B' - d)
    (fun t ht => hB _ _ (lt_of_lt_of_le (by omega) (le_abs_self _)))
    (fun t ht => hB' _ _ (lt_of_lt_of_le (by omega) (le_abs_self _))) 0
  exact ((finrank_gridHomology_congr _ _ _ (by simp) (by simp)).trans key).trans
    (finrank_gridHomology_congr _ _ _ (by simp) (by simp))

/-- **Mirror duality of hat grid homology with signs.** For a diagram of a knot, over a field,
the hat homology of the reflected diagram in bidegree `(d, a)` has the dimension of that of the
diagram in bidegree `(-d, -a)`, for any sign assignments and marked columns. -/
theorem finrank_gridHomology_singleton_reflectCols (hG : ∀ i j, G.comp i = G.comp j)
    (S S' : SignAssignment n) (c c' : Fin n) (d : ℤ) (a : ℚ) :
    Module.finrank k ((reflectCols G).gridHomology k S'.sign {c'} d fun _ => a) =
      Module.finrank k (G.gridHomology k S.sign {c} (-d) fun _ => -a) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := c.isLt; omega⟩
  have hG' : ∀ i j, (reflectCols G).comp i = (reflectCols G).comp j := fun i j =>
    (Diagram.comp_eq_comp_iff_of_mul_revPerm rfl rfl i j).2 (hG _ _)
  obtain ⟨B, hB⟩ := exists_bound_finrank_gridHomology_singleton k G hG (S.isSignFunction k) c
  obtain ⟨B', hB'⟩ := exists_bound_finrank_gridHomology_singleton k (reflectCols G) hG'
    (S'.isSignFunction k) c'
  let F : ℤ → ℕ := fun t =>
    Module.finrank k (G.gridHomology k S.sign {c} (-d - t) fun _ => -a - (t : ℚ))
  have key := eq_of_sum_range_mul_eq (m := m) (w := m.choose) (by simp)
    (F := fun t => Module.finrank k
      ((reflectCols G).gridHomology k S'.sign {c'} (d + t) fun _ => a + (t : ℚ)))
    (G := F)
    (fun t => by
      have h0 := finrank_gridHomology_univ_reflectCols G k hG S S' (-d - t - m)
        (-a - (t : ℚ) - m)
      rw [show -(-d - t - (m : ℤ)) - m = d + t by ring,
        show -(-a - (t : ℚ) - m) - m = a + t by ring,
        finrank_gridHomology_univ_eq_sum_choose k _ hG' (S'.isSignFunction k) c',
        finrank_gridHomology_univ_eq_sum_choose k G hG (S.isSignFunction k) c,
        Nat.add_sub_cancel] at h0
      refine (Eq.trans ?_ h0).trans ?_
      · exact sum_congr rfl fun j _ =>
          congrArg _ (finrank_gridHomology_congr _ _ _ (by ring) (by push_cast; ring))
      · rw [← sum_range_reflect]
        refine sum_congr rfl fun j hj => ?_
        have hj' : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
        rw [Nat.add_sub_cancel, Nat.choose_symm hj']
        exact congrArg _ (finrank_gridHomology_congr _ _ _ (by push_cast [Nat.cast_sub hj']; ring)
          (by push_cast [Nat.cast_sub hj']; ring)))
    (B := max B B' + |d|)
    (fun t ht => hB' _ _ (lt_of_lt_of_le (by have := neg_abs_le d; omega) (le_abs_self _)))
    (fun t ht => hB _ _ (lt_of_lt_of_le (by have := neg_abs_le d; omega) (neg_le_abs _))) 0
  exact ((finrank_gridHomology_congr _ _ _ (by simp) (by simp)).trans key).trans
    (finrank_gridHomology_congr _ _ _ (by simp) (by simp))

end Field

section Rat

variable {n' : ℕ} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {G : Diagram n} {G' : Diagram n'}

/-- **Invariance of hat grid homology over `ℚ`.** Two grid diagrams of one knot have hat homology
of the same dimension in every bidegree, for any sign assignments and marked columns. -/
theorem finrank_gridHomology_rat_eq_of_presents (h : G.Presents K) (h' : G'.Presents K)
    (S : SignAssignment n) (S' : SignAssignment n') (c : Fin n) (c' : Fin n') (d : ℤ) (a : ℚ) :
    Module.finrank ℚ (G.gridHomology ℚ S.sign {c} d fun _ => a) =
      Module.finrank ℚ (G'.gridHomology ℚ S'.sign {c'} d fun _ => a) := by
  obtain ⟨u, hu⟩ := Diagram.presents_iff_exists_presentsAt.1 h
  obtain ⟨u', hu'⟩ := Diagram.presents_iff_exists_presentsAt.1 h'
  obtain ⟨L, hL, hLK⟩ := hu
  obtain ⟨L', hL', hLK'⟩ := hu'
  let e := (Equiv.ofBijective _ hL.1).symm
  let e' := (Equiv.ofBijective _ hL'.1).symm
  have he : ∀ i, e (G.comp (u i)) = i := (Equiv.ofBijective _ hL.1).symm_apply_apply
  have he' : ∀ i, e' (G'.comp (u' i)) = i := (Equiv.ofBijective _ hL'.1).symm_apply_apply
  have hnext : ∀ {m : ℕ} (D : Diagram m) (i : Fin m), D.comp (D.next i) = D.comp i :=
    fun D i => Quotient.sound ((Equiv.Perm.SameCycle.refl _ _).apply_left)
  have hmove := Diagram.lMoveEquiv_of_presentsAt K G G' u u' ⟨L, hL, hLK⟩
    ⟨L', hL', hLK'⟩ (fun i => e (G.comp i)) (fun i => e' (G'.comp i))
    (fun i => by rw [hnext]) he (fun i => by rw [hnext]) he'
  obtain ⟨-, hhat⟩ := (Diagram.isMoveInvariant_minusHatEquiv ℚ).of_lMoveEquiv hmove e
    (fun _ => rfl) e' (fun _ => rfl) u he u' he' (S.isSignFunction ℚ) (S'.isSignFunction ℚ)
  have him : ∀ {N : ℕ} (v : Fin 1 → Fin N), univ.image v = {v 0} := fun v => by
    rw [univ_unique, image_singleton, Fin.default_eq_zero]
  obtain ⟨f⟩ := hhat d fun _ => a
  rw [him u, him u'] at f
  rw [finrank_gridHomology_singleton_eq ℚ G h.comp_eq (S.isSignFunction ℚ) c (u 0),
    finrank_gridHomology_singleton_eq ℚ G' h'.comp_eq (S'.isSignFunction ℚ) c' (u' 0)]
  exact ({ f with map_smul' := map_rat_smul f } :
    G.gridHomology ℚ S.sign {u 0} d (fun _ => a) ≃ₗ[ℚ]
      G'.gridHomology ℚ S'.sign {u' 0} d (fun _ => a)).finrank_eq

/-- **The hat homology of the mirror image over `ℚ`.** For grid diagrams of a knot and of its
mirror image, the hat homology of the second in bidegree `(d, a)` has the dimension of that of
the first in bidegree `(-d, -a)`. -/
theorem finrank_gridHomology_rat_sphereMirror (h : G.Presents K)
    (h' : G'.Presents K.sphereMirror) (S : SignAssignment n) (S' : SignAssignment n') (c : Fin n)
    (c' : Fin n') (d : ℤ) (a : ℚ) :
    Module.finrank ℚ (G'.gridHomology ℚ S'.sign {c'} d fun _ => a) =
      Module.finrank ℚ (G.gridHomology ℚ S.sign {c} (-d) fun _ => -a) := by
  obtain ⟨m, rfl⟩ := h.exists_add_two
  rw [finrank_gridHomology_rat_eq_of_presents h' (presents_reflectCols h) S'
    (reflectSignAssignment S) c' c]
  exact finrank_gridHomology_singleton_reflectCols ℚ G h.comp_eq S _ c c d a

/-- For grid diagrams of a knot and of its mirror image, opposite bidegrees of the hat homologies
over `ℚ` are isomorphic. -/
theorem nonempty_gridHomology_equiv_sphereMirror (h : G.Presents K)
    (h' : G'.Presents K.sphereMirror) (S : SignAssignment n) (S' : SignAssignment n') (c : Fin n)
    (c' : Fin n') (M A : ℤ) :
    Nonempty (G.gridHomology ℚ S.sign {c} (-M) (fun _ => ((-A : ℤ) : ℚ)) ≃ₗ[ℚ]
      G'.gridHomology ℚ S'.sign {c'} M (fun _ => (A : ℚ))) := by
  have := G.finite_gridHomology ℚ S.sign {c} (-M) fun _ => ((-A : ℤ) : ℚ)
  have := G'.finite_gridHomology ℚ S'.sign {c'} M fun _ => (A : ℚ)
  refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_
  rw [finrank_gridHomology_rat_sphereMirror h h' S S' c c']
  exact finrank_gridHomology_congr _ _ _ rfl (by push_cast; ring)

/-- **The total hat homology of the mirror image.** For grid diagrams of a knot and of its mirror
image, the sums over all bigradings of the hat homologies over `ℚ` are isomorphic. -/
theorem nonempty_directSum_gridHomology_equiv_sphereMirror (h : G.Presents K)
    (h' : G'.Presents K.sphereMirror) (S : SignAssignment n) (S' : SignAssignment n') (c : Fin n)
    (c' : Fin n') :
    Nonempty ((⨁ MA : ℤ × ℤ, G.gridHomology ℚ S.sign {c} MA.1 fun _ => (MA.2 : ℚ)) ≃ₗ[ℚ]
      ⨁ MA : ℤ × ℤ, G'.gridHomology ℚ S'.sign {c'} MA.1 fun _ => (MA.2 : ℚ)) :=
  nonempty_directSum_equiv_of_equiv
    (fun MA : ℤ × ℤ => G.gridHomology ℚ S.sign {c} MA.1 fun _ => (MA.2 : ℚ))
    (fun MA : ℤ × ℤ => G'.gridHomology ℚ S'.sign {c'} MA.1 fun _ => (MA.2 : ℚ))
    (Equiv.neg (ℤ × ℤ)) fun MA =>
      nonempty_gridHomology_equiv_sphereMirror h h' S S' c c' MA.1 MA.2

/-- **The `δ`-graded hat homology of the mirror image.** For grid diagrams of a knot and of its
mirror image, the part of `δ`-grading `2 M - 2 A = δ` of the hat homology over `ℚ` of the first
is isomorphic to that of `δ`-grading `-δ` of the second. -/
theorem nonempty_deltaGraded_gridHomology_equiv_sphereMirror (h : G.Presents K)
    (h' : G'.Presents K.sphereMirror) (S : SignAssignment n) (S' : SignAssignment n') (c : Fin n)
    (c' : Fin n') (δ : ℤ) :
    Nonempty ((⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ},
        G.gridHomology ℚ S.sign {c} MA.1.1 fun _ => (MA.1.2 : ℚ)) ≃ₗ[ℚ]
      ⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = -δ},
        G'.gridHomology ℚ S'.sign {c'} MA.1.1 fun _ => (MA.1.2 : ℚ)) := by
  let ν : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = -δ} ≃ {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ} :=
    (Equiv.neg (ℤ × ℤ)).subtypeEquiv fun MA => by
      simp only [Equiv.neg_apply, Prod.fst_neg, Prod.snd_neg]
      omega
  refine nonempty_directSum_equiv_of_equiv
    (fun MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ} =>
      G.gridHomology ℚ S.sign {c} MA.1.1 fun _ => (MA.1.2 : ℚ))
    (fun MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = -δ} =>
      G'.gridHomology ℚ S'.sign {c'} MA.1.1 fun _ => (MA.1.2 : ℚ)) ν fun MA => ?_
  exact nonempty_gridHomology_equiv_sphereMirror h h' S S' c c' MA.1.1 MA.1.2

/-- The total hat homology over `ℚ` of a grid diagram of a knot is finite-dimensional. -/
theorem finite_directSum_gridHomology (h : G.Presents K) (S : SignAssignment n) (c : Fin n) :
    Module.Finite ℚ (⨁ MA : ℤ × ℤ, G.gridHomology ℚ S.sign {c} MA.1 fun _ => (MA.2 : ℚ)) := by
  have : ∀ MA : ℤ × ℤ, Module.Finite ℚ (G.gridHomology ℚ S.sign {c} MA.1 fun _ => (MA.2 : ℚ)) :=
    fun MA => G.finite_gridHomology ℚ S.sign {c} _ _
  refine Grid.finite_directSum_of_finite_nontrivial (R := ℚ) _ ?_
  refine Set.Finite.subset (Set.finite_range fun x : Equiv.Perm (Fin n) =>
    ((G.maslov x, ⌊G.alexander x (G.comp c)⌋) : ℤ × ℤ)) fun MA hMA => ?_
  have : Nontrivial (G.gridHomology ℚ S.sign {c} MA.1 fun _ => (MA.2 : ℚ)) := hMA
  obtain ⟨x, hM, hA⟩ := exists_maslov_eq_of_finrank_singleton_ne_zero ℚ G h.comp_eq
    (S.isSignFunction ℚ) c MA.1 MA.2 (Module.finrank_pos).ne'
  exact ⟨x, Prod.ext hM (by simp [hA])⟩

end Rat

end GridConcordance
