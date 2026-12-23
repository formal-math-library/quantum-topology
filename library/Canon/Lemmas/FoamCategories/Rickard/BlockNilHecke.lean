/-
Blocks of parallel strands of either direction carry nilHecke rings.
-/
import Canon.Lemmas.KacMoody.DividedPowerIdempotent
import Canon.Lemmas.KacMoody.DivPowIdempotent
import Canon.Lemmas.KLR.NilHeckeBothEnds

/-!
# The nilHecke ring of a block of parallel strands

In a 2-category presented with the generators `KacMoody.Gen` whose relations contain the common
ones, for a matrix `Q` with `Q i i = 0`, the dots and the signed crossings `blockNilCross` of a
block of strands of colour `i` of either direction, standing between two words, satisfy the
relations of the nilHecke ring (`FoamCat.isNilHecke_block`); in these terms the idempotent of the
block is the staircase times the longest crossing (`FoamCat.toEnd_blockIdem_eq_nil`).
-/

universe u v w w'

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra

namespace FoamCat

section Transport

variable {X : Type*} {L : Type*} {G : Type*} {k : Type*} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)}
  {a b a' b' : PresentedBicategory k act reg dom cod R} {f : a ⟶ b} {g : a' ⟶ b'}
  {u v : List L}

/-- A span of diagrams on `g`, with the words `u` and `v` written around it, is one on `f`. -/
theorem whisk_mem_of_eq (hf : f.1 = u ++ g.1 ++ v) (hv : wordAct act v a.as = a'.as)
    {p : PreCell k L G} (hp : p ∈ cells k act reg dom cod a'.as g.1 g.1) :
    whisk k u v p ∈ cells k act reg dom cod a.as f.1 f.1 := by
  rw [hf]
  exact whisk_mem_cells u v (by rw [hv]; exact hp)

/-- Equal 2-endomorphisms of `g` stay equal when the words `u` and `v` are written around
them. -/
theorem toEnd_whisk_congr (hf : f.1 = u ++ g.1 ++ v) (hv : wordAct act v a.as = a'.as)
    {p q : PreCell k L G} (hp : p ∈ cells k act reg dom cod a'.as g.1 g.1)
    (hq : q ∈ cells k act reg dom cod a'.as g.1 g.1) (h : toEnd g p = toEnd g q) :
    toEnd f (whisk k u v p) = toEnd f (whisk k u v q) := by
  refine toEnd_eq_of_sub_mem f (whisk_mem_of_eq hf hv hp) ?_
  rw [← map_sub, hf]
  refine whisk_mem_ideal u v ?_
  rw [hv]
  rw [toEnd_of_mem g hp, toEnd_of_mem g hq] at h
  exact cell_eq_cell_iff.1 h

/-- A map on the 2-endomorphisms of `g` that writes the words `u` and `v` around spans of
diagrams. -/
theorem exists_whiskMap (hf : f.1 = u ++ g.1 ++ v) (hv : wordAct act v a.as = a'.as) :
    ∃ M : End g → End f, (∀ p, p ∈ cells k act reg dom cod a'.as g.1 g.1 →
        M (toEnd g p) = toEnd f (whisk k u v p)) ∧
      M 1 = 1 ∧ M 0 = 0 ∧ (∀ x y, M (x + y) = M x + M y) ∧ ∀ x y, M (x * y) = M x * M y := by
  have hex : ∀ x : End g, ∃ p, p ∈ cells k act reg dom cod a'.as g.1 g.1 ∧ toEnd g p = x :=
    fun x => by
      obtain ⟨p, hp, rfl⟩ := exists_cell x
      exact ⟨p, hp, toEnd_of_mem g hp⟩
  choose P hP hPx using hex
  refine ⟨fun x => toEnd f (whisk k u v (P x)), fun p hp => ?_, ?_, ?_, fun x y => ?_,
    fun x y => ?_⟩
  · exact toEnd_whisk_congr hf hv (hP _) hp (hPx _)
  · show toEnd f _ = 1
    rw [toEnd_whisk_congr hf hv (hP _) (one_mem_cells _ _) ((hPx _).trans (toEnd_one g).symm),
      map_one, toEnd_one]
  · show toEnd f _ = 0
    rw [toEnd_whisk_congr hf hv (hP _) (zero_mem _)
      ((hPx _).trans (toEnd_eq_zero_of_mem g (zero_mem _)).symm), map_zero,
      toEnd_eq_zero_of_mem f (zero_mem _)]
  · rw [← toEnd_add f (whisk_mem_of_eq hf hv (hP x)) (whisk_mem_of_eq hf hv (hP y)), ← map_add]
    exact toEnd_whisk_congr hf hv (hP _) (add_mem (hP x) (hP y))
      ((hPx _).trans (by rw [toEnd_add g (hP x) (hP y), hPx, hPx]))
  · rw [← toEnd_mul f (whisk_mem_of_eq hf hv (hP y)) (whisk_mem_of_eq hf hv (hP x)), ← map_mul]
    exact toEnd_whisk_congr hf hv (hP _) (mul_mem_cells (hP y) (hP x))
      ((hPx _).trans (by rw [toEnd_mul g (hP y) (hP x), hPx, hPx]))

end Transport

section NilHecke

variable {A B : Type*} [Semiring A] [Semiring B] {X T : ℕ → A} {n : ℕ}

/-- A map that keeps sums, products, zero and one takes elements with the relations of the
nilHecke ring to such elements. -/
theorem isNilHecke_map (h : IsNilHecke X T n) (M : A → B) (hone : M 1 = 1) (hzero : M 0 = 0)
    (hadd : ∀ x y, M (x + y) = M x + M y) (hmul : ∀ x y, M (x * y) = M x * M y) :
    IsNilHecke (fun r => M (X r)) (fun r => M (T r)) n where
  dot_comm a b ha hb := by
    show M _ * M _ = M _ * M _
    rw [← hmul, ← hmul, h.dot_comm a b ha hb]
  cross_sq a ha := by
    show M _ * M _ = _
    rw [← hmul, h.cross_sq a ha, hzero]
  cross_comm a b hab hb := by
    show M _ * M _ = M _ * M _
    rw [← hmul, ← hmul, h.cross_comm a b hab hb]
  cross_dot a b ha hb h1 h2 := by
    show M _ * M _ = M _ * M _
    rw [← hmul, ← hmul, h.cross_dot a b ha hb h1 h2]
  cross_dot_lo a ha := by
    show M _ * M _ = M _ * M _ + 1
    rw [← hmul, ← hmul, h.cross_dot_lo a ha, hadd, hone]
  dot_cross_lo a ha := by
    show M _ * M _ = M _ * M _ + 1
    rw [← hmul, ← hmul, h.dot_cross_lo a ha, hadd, hone]
  braid a ha := by
    show M _ * M _ * M _ = M _ * M _ * M _
    rw [← hmul, ← hmul, ← hmul, ← hmul, h.braid a ha]

/-- The strands `s, …, s + m - 1` of a nilHecke ring on `n` strands satisfy the relations of the
nilHecke ring on `m` strands. -/
theorem isNilHecke_shift (h : IsNilHecke X T n) {s m : ℕ} (hsm : s + m ≤ n) :
    IsNilHecke (fun r => X (r + s)) (fun r => T (r + s)) m where
  dot_comm a b ha hb := h.dot_comm _ _ (by omega) (by omega)
  cross_sq a ha := h.cross_sq _ (by omega)
  cross_comm a b hab hb := h.cross_comm _ _ (by omega) (by omega)
  cross_dot a b ha hb h1 h2 := h.cross_dot _ _ (by omega) (by omega) (by omega) (by omega)
  cross_dot_lo a ha := by
    simpa [show a + 1 + s = a + s + 1 by omega] using h.cross_dot_lo (a + s) (by omega)
  dot_cross_lo a ha := by
    simpa [show a + 1 + s = a + s + 1 by omega] using h.dot_cross_lo (a + s) (by omega)
  braid a ha := by
    simpa [show a + 1 + s = a + s + 1 by omega] using h.braid (a + s) (by omega)

/-- The idempotent of all the strands absorbs that of the strands `s, …, s + m - 1`. -/
theorem stair_long_mul_shift (h : IsNilHecke X T n) {s m : ℕ} (hsm : s + m ≤ n) :
    nilStair X n * nilLong T n *
        (nilStair (fun r => X (r + s)) m * nilLong (fun r => T (r + s)) m) =
      nilStair X n * nilLong T n := by
  rw [← mul_assoc]
  exact (isNilHecke_shift h hsm).mul_nilStair_mul_nilLong le_rfl _ fun r hr => by
    rw [mul_assoc, h.nilLong_mul_cross (by omega) le_rfl, mul_zero]

/-- The longest crossing of all the strands absorbs, from the other side, the longest crossing
and the staircase of the strands `s, …, s + m - 1`. -/
theorem long_stair_shift_mul {A : Type*} [Ring A] {X T : ℕ → A} (h : IsNilHecke X T n) {s m : ℕ}
    (hsm : s + m ≤ n) :
    nilLong (fun r => T (r + s)) m * nilStair (fun r => X (r + s)) m * nilLong T n =
      nilLong T n :=
  (isNilHecke_shift h hsm).nilLong_mul_nilStair_mul _ fun r hr =>
    h.cross_mul_nilLong (by omega) le_rfl

end NilHecke

section Block

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}

/-- The crossing of the strands number `r` and `r + 1` of a block, with the opposite sign on
downward strands. -/
noncomputable def blockNilCross (f : a ⟶ b) (ε : ℤˣ) (i : I) (u v : List (Letter I)) (m r : ℕ) :
    End f :=
  if ε = 1 then blockCross f ε i u v m r else -blockCross f ε i u v m r

variable (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (f : a ⟶ b) (ε : ℤˣ) (i : I)
  (u v : List (Letter I)) (m : ℕ)

include hR

/-- The dots and signed crossings of a block of parallel strands of either direction satisfy the
relations of the nilHecke ring. -/
theorem isNilHecke_block (hQ0 : Q i i = 0) (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) :
    IsNilHecke (blockDot f ε i u v m) (blockNilCross f ε i u v m) m := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact isNilHecke_congr (isNilHecke_blockUp f i u v m Q hR hQ0 hf) (fun _ _ => rfl)
      fun r _ => (if_pos rfl).symm
  obtain ⟨lam, hlam⟩ : ∃ lam, wtUp α i lam m = wordAct (act α) v a.as :=
    ⟨wordAct (act α) v a.as - m • α i, by rw [wtUp_eq]; abel⟩
  set g := Fb α regEx domEx codEx R i lam m
  have hfg : f.1 = u ++ g.1 ++ v := by rw [Fb_val]; exact hf
  obtain ⟨M, hM, hone, hzero, hadd, hmul⟩ := exists_whiskMap (f := f) (g := g) hfg hlam.symm
  have hneg : ∀ x, M (-x) = -M x := fun x =>
    eq_neg_of_add_eq_zero_left (by rw [← hadd, neg_add_cancel, hzero])
  refine isNilHecke_congr
    (isNilHecke_map (isNilHecke_Fb Q hR i lam m hQ0) M hone hzero hadd hmul)
    (fun r hr => ?_) fun r hr => ?_
  · show M (toEnd g _) = toEnd f _
    rw [hM _ (strandDot_mem_of_eq g (-1) i [] [] m (Fb_val' ..) hr)]
    exact congrArg (toEnd f) (by
      rw [as_mk, whisk_strandDot_of_eq (-1) i u v _ _ hlam.symm]; simp)
  · show M (-toEnd g _) = blockNilCross f (-1) i u v m r
    rw [hneg, hM _ (strandCross_mem_of_eq g (-1) i [] [] m (Fb_val' ..) hr), blockNilCross,
      if_neg (by decide)]
    refine congrArg Neg.neg (congrArg (toEnd f) ?_)
    rw [as_mk, whisk_strandCross_of_eq (-1) i u v _ _ hlam.symm]; simp

omit hR

/-- The sign `(-1) ^ (m (m - 1) / 2)` of downward strands turns the longest crossing into that of
the signed crossings. -/
theorem sign_smul_nilLong :
    (if ε = 1 then (1 : k) else (-1) ^ m.choose 2) • nilLong (blockCross f ε i u v m) m =
      nilLong (blockNilCross f ε i u v m) m := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [if_pos rfl, one_smul]
    congr 1
  · rw [if_neg (by decide), neg_one_pow_smul, ← nilLong_neg]
    congr 1

/-- The idempotent of a block is the staircase times the longest signed crossing. -/
theorem toEnd_blockIdem_eq_nil (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) :
    toEnd f (blockIdem k α a.as ε i m u v) =
      nilStair (blockDot f ε i u v m) m * nilLong (blockNilCross f ε i u v m) m := by
  rw [toEnd_blockIdem f ε i u v m hf, ← sign_smul_nilLong, mul_smul_comm]

end Block

end FoamCat
