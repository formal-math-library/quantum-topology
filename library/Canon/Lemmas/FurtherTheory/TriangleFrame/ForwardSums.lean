/-
The transport matrix of a corner as a matrix of the lattice.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.Paths

/-!
# The transport matrix of a corner as a matrix of the lattice

The reflection of the lattice that exchanges the left and the bottom side takes the complements of
the regions of one transport matrix to the regions of the other.  So the sums over the paths of the
dual graph that turn around a corner in the direction of the simple arcs are the entries of
`SLnTriangle.topMatrix`.

## Main results

* `FurtherTheory.TriangleFrame.topMatrix_apply`: the entries as sums over the paths.
-/

open Finset Surface SLnTriangle

namespace FurtherTheory.TriangleFrame

variable {n : ℕ}

/-- The reflection of the lattice that exchanges the left and the bottom side. -/
def reflect (p : Point n) : Point n :=
  ⟨(p.1.1, p.1.1 - p.1.2), Nat.sub_le _ _, p.2.2⟩

/-- The reflection is an involution. -/
theorem reflect_reflect (p : Point n) : reflect (reflect p) = p :=
  Subtype.ext (Prod.ext rfl (Nat.sub_sub_self p.2.1))

/-- The reflection of the complement of a region is a region. -/
theorem isRegion_reflect {I J : ℕ} (hI : I < 2 * n) (hJ : J < n) {χ : Point n → Prop}
    (h : IsRegion n I J χ) :
    IsRegion n (2 * n - 1 - I) (n - 1 - J) fun q => ¬ χ (reflect q) where
  succ_mem M j h1 h2 := mt fun h' => by
    have e : M + 1 - j = M - j + 1 := by omega
    simp only [reflect, e] at h'
    exact h.pred_mem M (M - j) _ _ h'
  pred_mem M j h1 h2 := mt fun h' => by
    have e : M + 1 - (j + 1) = M - j := by omega
    simp only [reflect, e]
    exact h.succ_mem M (M - j) _ _ h'
  left_iff M h1 := (h.bottom_iff M ⟨le_rfl, h1.2⟩).not.trans (by omega)
  bottom_iff M h1 := by
    simp only [reflect, Nat.sub_self]
    exact (h.left_iff M ⟨Nat.zero_le M, h1.2⟩).not.trans (by omega)
  right_iff j h1 := (h.right_iff (n - j) ⟨Nat.sub_le n j, le_rfl⟩).not.trans (by omega)

/-- The exponent of the reflection of the complement of a region. -/
theorem regionExponent_reflect {I : ℕ} (hI : I < 2 * n) (χ : Point n → Prop) :
    regionExponent n (2 * n - 1 - I) (fun q => ¬ χ (reflect q)) =
      fun q => -regionExponent n I χ (reflect q) := by
  funext q
  obtain ⟨h1, h2⟩ := q.2
  have h : ((reflect q).1.2 : ℤ) = q.1.1 - q.1.2 := Nat.cast_sub h1
  have h' : (reflect q).1.1 = q.1.1 := rfl
  by_cases hq : χ (reflect q)
  · rw [regionExponent, regionExponent, if_neg (not_not.2 hq), if_pos hq]
    split_ifs <;> omega
  · rw [regionExponent, regionExponent, if_pos hq, if_neg hq]
    split_ifs <;> omega

/-- The reflection exchanges the two transport matrices. -/
theorem transportSum_reflect {B : Type*} [Ring B] (y : (Point n → ℤ) → B)
    {I J : ℕ} (hI : I < 2 * n) (hJ : J < n) :
    transportSum n y I J =
      transportSum n (fun v => y fun q => -v (reflect q)) (2 * n - 1 - I) (n - 1 - J) := by
  classical
  have hn : 0 < n := by omega
  have key : ∀ {I J : ℕ}, I < 2 * n → J < n → ∀ v ∈ pathExponents n I J,
      (fun q => -v (reflect q)) ∈ pathExponents n (2 * n - 1 - I) (n - 1 - J) :=
    fun hI hJ v hv => by
      obtain ⟨χ, hχ, rfl⟩ := (mem_pathExponents_iff hn hI hJ v).1 hv
      exact (mem_pathExponents_iff hn (by omega) (by omega) _).2
        ⟨_, isRegion_reflect hI hJ hχ, regionExponent_reflect hI χ⟩
  rw [transportSum, transportSum, ← List.sum_toFinset _ (nodup_pathExponents hn hI hJ),
    ← List.sum_toFinset _ (nodup_pathExponents hn (by omega) (by omega))]
  refine sum_nbij' (fun v q => -v (reflect q)) (fun v q => -v (reflect q)) (fun v hv => ?_)
    (fun v hv => ?_) (fun v _ => ?_) (fun v _ => ?_) fun v _ => ?_
  · exact List.mem_toFinset.2 (key hI hJ v (List.mem_toFinset.1 hv))
  · have := key (by omega) (by omega) v (List.mem_toFinset.1 hv)
    rw [show 2 * n - 1 - (2 * n - 1 - I) = I by omega,
      show n - 1 - (n - 1 - J) = J by omega] at this
    exact List.mem_toFinset.2 this
  all_goals simp only [reflect_reflect, neg_neg]

/-- The record of a path between the lines `L` and `R`, with the edges counted from the other end of
each line. -/
def flipPath (L R : ℕ) (p : Fin n → Fin n) (d : Fin n) : Fin n :=
  if L ≤ (d : ℕ) ∧ (d : ℕ) < R then ⟨d - (p d - 1), by omega⟩ else p d

/-- Counted from the other end, a path climbs in the other direction. -/
theorem flipPath_mem {L R : ℕ} {dec : Bool} {p : Fin n → Fin n}
    (hp : p ∈ Skein.climbingPaths L R dec) : flipPath L R p ∈ Skein.climbingPaths L R !dec := by
  have hv : ∀ d : Fin n, L ≤ (d : ℕ) → (d : ℕ) < R → (flipPath L R p d : ℕ) = d - (p d - 1) :=
    fun d h1 h2 => by rw [flipPath, if_pos ⟨h1, h2⟩]
  simp only [Skein.climbingPaths, mem_filter, mem_univ, true_and] at hp ⊢
  intro d
  have h0 := hp d
  by_cases hd : L ≤ (d : ℕ) ∧ (d : ℕ) < R
  · rw [if_pos hd] at h0 ⊢
    rw [hv d hd.1 hd.2]
    refine ⟨by omega, by omega, fun d' h h' => ?_⟩
    have hd' : (d : ℕ) < d' := h
    have h1 := hp d'
    rw [if_pos ⟨by omega, h'⟩] at h1
    have h2 := hv d' (by omega) h'
    cases dec
    · have key : ∀ i (hi : (d : ℕ) + i < n), (d : ℕ) + i < R →
          (p d : ℕ) + i ≤ p ⟨d + i, hi⟩ := fun i => by
        induction i with
        | zero => exact fun _ _ => le_rfl
        | succ i ih =>
          intro hi hR
          have h3 := hp ⟨d + i, by omega⟩
          rw [if_pos ⟨by dsimp only; omega, by dsimp only; omega⟩] at h3
          have h4 : (p ⟨d + i, by omega⟩ : ℕ) < p ⟨d + (i + 1), hi⟩ :=
            h3.2.2 ⟨d + (i + 1), hi⟩ (Nat.lt_succ_self _) hR
          have := ih (by omega) (by omega)
          omega
      have := key (d' - d) (by omega) (by omega)
      simp only [Nat.add_sub_cancel' hd'.le, Fin.eta] at this
      rw [Bool.not_false, cond_true, Fin.le_def, h2, hv d hd.1 hd.2]
      omega
    · have h3 : (p d' : ℕ) ≤ p d := h0.2.2 d' h h'
      rw [Bool.not_true, cond_false, Fin.lt_def, h2, hv d hd.1 hd.2]
      omega
  · rw [if_neg hd] at h0 ⊢
    rw [flipPath, if_neg hd, h0]

/-- Counting twice from the other end gives the record back. -/
theorem flipPath_flipPath {L R : ℕ} {dec : Bool} {p : Fin n → Fin n}
    (hp : p ∈ Skein.climbingPaths L R dec) : flipPath L R (flipPath L R p) = p := by
  simp only [Skein.climbingPaths, mem_filter, mem_univ, true_and] at hp
  funext d
  have h0 := hp d
  by_cases hd : L ≤ (d : ℕ) ∧ (d : ℕ) < R
  · rw [if_pos hd] at h0
    refine Fin.ext ?_
    simp only [flipPath, if_pos hd]
    omega
  · simp only [flipPath, if_neg hd]

variable {B : Type*} [Ring B]

open Classical in
/-- The entries of the top matrix are sums over climbing paths. -/
theorem topMatrix_apply (z : (SmallVertex n → ℤ) → B) (a : Fin 3) (s t : Fin n) :
    topMatrix n (fun k => z fun b => k (sidePoint (a + 2) b)) s t =
      if t ≤ s then ∑ p ∈ Skein.climbingPaths ((t : ℕ) + 1) ((s : ℕ) + 1) true,
        z (fun b => (if n ≤ (t : ℕ) + b.1 a ∨
          Skein.IsWestOfPath ((t : ℕ) + 1) ((s : ℕ) + 1) p a b then (n : ℤ) else 0) - (b.1 a : ℤ))
      else 0 := by
  have hs := s.2
  have ht := t.2
  -- the reflection that fixes the corner
  choose σ h0 h1 h2 using fun b : SmallVertex n => exists_smallVertex a (b.1 a).2 (b.1 (a + 2)).2
    (b.1 (a + 1)).2 (by have := coord_sum a b; omega)
  have hr : ∀ b, reflect (sidePoint (a + 2) b) = sidePoint a (σ b) := fun b => by
    have := coord_sum a b
    refine Subtype.ext (Prod.ext ?_ ?_)
    · simp only [reflect, sidePoint, (add_one_add a).2.2.2, h2]
    · simp only [reflect, sidePoint, (add_one_add a).2.2.2, h0]
      omega
  have h := bottomMatrix_apply (fun k => z fun b => -k (σ b)) a t.rev s.rev
  have e1 : n - (t.rev : ℕ) = t + 1 := by rw [Fin.val_rev]; omega
  have e2 : n - (s.rev : ℕ) = s + 1 := by rw [Fin.val_rev]; omega
  rw [e1, e2] at h
  have e3 : topMatrix n (fun k => z fun b => k (sidePoint (a + 2) b)) s t =
      bottomMatrix n (fun k => z fun b => -k (sidePoint a (σ b))) s.rev t.rev := by
    rw [topMatrix, Matrix.of_apply, transportSum_reflect _ (by omega) ht, bottomMatrix,
      Matrix.of_apply, Fin.val_rev, Fin.val_rev,
      show 2 * n - 1 - (s : ℕ) = n + (n - (s + 1)) by omega,
      show n - 1 - (t : ℕ) = n - (t + 1) by omega]
    simp only [hr]
  rw [e3, h]
  by_cases hts : t ≤ s
  swap
  · rw [if_neg (mt Fin.rev_le_rev.1 hts), if_neg hts]
  rw [if_pos (Fin.rev_le_rev.2 hts), if_pos hts]
  refine sum_nbij' (flipPath (t + 1) (s + 1)) (flipPath (t + 1) (s + 1))
    (fun p hp => flipPath_mem hp) (fun p hp => flipPath_mem hp) (fun p hp => flipPath_flipPath hp)
    (fun p hp => flipPath_flipPath hp) fun p hp => congrArg z (funext fun b => ?_)
  have hb := coord_sum a b
  have hp' : ∀ d : Fin n, (t : ℕ) + 1 ≤ d → (d : ℕ) < s + 1 → 0 < (p d : ℕ) ∧ (p d : ℕ) ≤ d :=
    fun d h3 h4 => ⟨((mem_climbingPaths.1 hp).1 d h3 h4).1, ((mem_climbingPaths.1 hp).1 d h3 h4).2.1⟩
  have hv : ∀ d : Fin n, (t : ℕ) + 1 ≤ d → (d : ℕ) < s + 1 →
      (flipPath (t + 1) (s + 1) p d : ℕ) = d - (p d - 1) :=
    fun d h3 h4 => by rw [flipPath, if_pos ⟨h3, h4⟩]
  have hiff : n ≤ (t : ℕ) + b.1 a ∨
      Skein.IsWestOfPath (t + 1) (s + 1) (flipPath (t + 1) (s + 1) p) a b ↔
      ¬ (((σ b).1 a : ℕ) ≤ s.rev ∨ Skein.IsWestOfPath (t + 1) (s + 1) p a (σ b)) := by
    rw [not_or, h0, Fin.val_rev]
    refine ⟨?_, fun ⟨h3, h4⟩ => or_iff_not_imp_left.2 fun h5 => ?_⟩
    · rintro (h3 | ⟨d, hd, h3, h4, h5⟩)
      · refine ⟨by omega, fun ⟨d, hd, h4, h5, h6⟩ => ?_⟩
        rw [h0] at hd
        omega
      · refine ⟨by omega, fun ⟨d', hd', _, _, h6⟩ => ?_⟩
        rw [h0] at hd'
        obtain rfl : d' = d := Fin.ext (by omega)
        rw [hv d' h3 h4] at h5
        rw [h2] at h6
        have := hp' d' h3 h4
        omega
    · have hd : n - (b.1 a : ℕ) < n := by omega
      have h6 := hp' ⟨n - b.1 a, hd⟩ (by dsimp only; omega) (by dsimp only; omega)
      have h7 : ¬ ((σ b).1 (a + 2) : ℕ) < p ⟨n - b.1 a, hd⟩ := fun h7 => h4 ⟨⟨n - b.1 a, hd⟩,
        by rw [h0]; dsimp only; omega, by dsimp only; omega, by dsimp only; omega, h7⟩
      rw [h2] at h7
      refine ⟨⟨n - b.1 a, hd⟩, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_⟩
      rw [hv _ (by dsimp only; omega) (by dsimp only; omega)]
      dsimp only at h6 ⊢
      omega
  beta_reduce
  by_cases hq : ((σ b).1 a : ℕ) ≤ s.rev ∨ Skein.IsWestOfPath (t + 1) (s + 1) p a (σ b)
  · rw [if_pos hq, if_neg (mt hiff.1 (not_not.2 hq)), h0]
    ring
  · rw [if_neg hq, if_pos (hiff.2 hq), h0]
    ring

/-! ### The turn at a side -/

section Turn

variable {D : Type*} [TopologicalSpace D] {F E : Type*} [Fintype F] {τ : IdealTriangulation D F E}
  {R : Type*} [CommRing R]

/-- The values on the arcs at a corner are entries of a top matrix. -/
theorem slnCornerValue_eq_topMatrix (w : Rˣ) (f : F) (a : Fin 3) (s t : Fin n) :
    Skein.slnCornerValue w τ f a s t = topMatrix n (faceMonomial w τ f (a + 2)) s t :=
  (topMatrix_apply (fun k => Skein.QuantumTorus.e w (τ.nForm n) (Skein.triangleExponent τ f k))
    a s t).symm

/-- The values on the reverse arcs at a corner are entries of a bottom matrix. -/
theorem slnReverseCornerValue_eq_bottomMatrix (w : Rˣ) (f : F) (a : Fin 3) (s t : Fin n) :
    Skein.slnReverseCornerValue w τ f a s t = bottomMatrix n (faceMonomial w τ f a) t s :=
  (bottomMatrix_apply (fun k => Skein.QuantumTorus.e w (τ.nForm n) (Skein.triangleExponent τ f k))
    a s t).symm

/-- The rotation takes the monomials of a face seen from one side to those seen from the next. -/
theorem faceMonomial_comp_rotate (w : Rˣ) (f : F) (a : Fin 3) :
    (fun k => faceMonomial w τ f a (k ∘ rotate n)) = faceMonomial w τ f (a + 1) := by
  have h : ∀ b : SmallVertex n, rotate n (sidePoint a b) = sidePoint (a + 1) b := fun b => by
    have := coord_sum a b
    refine Subtype.ext (Prod.ext ?_ ?_)
    · simp only [rotate, sidePoint, (add_one_add a).2.1]
    · simp only [rotate, sidePoint]
      omega
  funext k
  simp only [faceMonomial, Function.comp_apply, h]

/-- **The turn at a side**: on a surface none of whose sides are glued, the values on the arcs at a
corner are sums of products of those on the reverse arcs at the other two corners. -/
theorem slnCornerValue_eq_sum (w : Rˣ)
    (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (f : F) (a : Fin 3)
    (s t : Fin n) :
    Skein.slnCornerValue w τ f a s t = ∑ r : Fin n, (↑(SLnSkein.wallConst (w ^ n) r)⁻¹ : R) •
      (Skein.slnReverseCornerValue w τ f (a + 1) r s *
        Skein.slnReverseCornerValue w τ f (a + 2) t r.rev) := by
  have hy := isMonomialFamily_faceMonomial (n := n) w hinj f (a + 1)
  have hrot := faceMonomial_comp_rotate (n := n) (τ := τ) w f (a + 1)
  rw [(add_one_add a).1] at hrot
  have h : ∀ I : Fin n, ∑ r : Fin n, ((SLnSkein.wallConst (w ^ n) I *
      (SLnSkein.wallConst (w ^ n) r)⁻¹ : Rˣ) : R) •
        (topMatrix n (faceMonomial w τ f (a + 1)) I r *
          bottomMatrix n (faceMonomial w τ f (a + 2)) r.rev t) = if I = t.rev then 1 else 0 :=
    fun I => by
      have h := sum_top_mul_bottom (R := R) hy s.pos I t.rev
      rw [hrot, Fin.rev_rev] at h
      split_ifs with hI
      · subst hI
        rwa [if_pos rfl] at h
      · rw [if_neg hI] at h
        have e := congrArg (((SLnSkein.wallConst (w ^ n) I *
          (SLnSkein.wallConst (w ^ n) t.rev)⁻¹ : Rˣ) : R) • ·) h
        simp only [smul_zero, smul_sum, smul_smul, ← Units.val_mul] at e
        refine Eq.trans (sum_congr rfl fun r _ => ?_) e
        congr 2
        group
  simp only [slnCornerValue_eq_topMatrix, slnReverseCornerValue_eq_bottomMatrix]
  symm
  calc _ = ∑ I, topMatrix n (faceMonomial w τ f (a + 2)) s I.rev *
        ∑ r, ((SLnSkein.wallConst (w ^ n) I * (SLnSkein.wallConst (w ^ n) r)⁻¹ : Rˣ) : R) •
          (topMatrix n (faceMonomial w τ f (a + 1)) I r *
            bottomMatrix n (faceMonomial w τ f (a + 2)) r.rev t) := by
        simp only [mul_sum, mul_smul_comm]
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [bottomMatrix_eq_sum (R := R) hy s.pos s r, hrot, sum_mul, smul_sum]
        simp only [smul_mul_assoc, mul_assoc, smul_smul, Units.val_mul]
        exact sum_congr rfl fun I _ => by rw [mul_comm]
    _ = _ := by simp only [h, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true,
        Fin.rev_rev]

end Turn

end FurtherTheory.TriangleFrame
