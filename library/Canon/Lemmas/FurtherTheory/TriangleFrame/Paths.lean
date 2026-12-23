/-
The paths of a triangle as paths of the lattice.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.Quiver
import Canon.Lemmas.QuantumTrace.SLn.TransportIdentities

/-!
# The reverse transport matrix as a matrix of the lattice

The points left of a path of the dual graph that turns around the corner `a` in the direction of
the reverse arcs form a region of the lattice seen from the side `a`, and every region comes from
one path.  So the sums over these paths are the entries of `SLnTriangle.bottomMatrix`.

## Main results

* `FurtherTheory.TriangleFrame.bottomMatrix_apply`: the entries as sums over the paths.
-/

open Finset Surface SLnTriangle

namespace FurtherTheory.TriangleFrame

variable {n : ℕ}

/-- The strictly increasing records of paths. -/
theorem mem_climbingPaths {L R : ℕ} {p : Fin n → Fin n} :
    p ∈ Skein.climbingPaths L R false ↔
      (∀ d : Fin n, L ≤ d → (d : ℕ) < R → 0 < (p d : ℕ) ∧ (p d : ℕ) ≤ d ∧
        ∀ d' : Fin n, (d : ℕ) < d' → (d' : ℕ) < R → (p d : ℕ) < p d') ∧
      ∀ d : Fin n, (d : ℕ) < L ∨ R ≤ d → (p d : ℕ) = 0 := by
  simp only [Skein.climbingPaths, mem_filter, mem_univ, true_and, cond_false]
  refine ⟨fun h => ⟨fun d h1 h2 => ?_, fun d hd => ?_⟩, fun h d => ?_⟩
  · have := h d
    rwa [if_pos ⟨h1, h2⟩] at this
  · have := h d
    rwa [if_neg (by omega)] at this
  · split_ifs with hd
    · exact h.1 d hd.1 hd.2
    · exact h.2 d (by omega)

/-- The points left of the path recorded by `p`, in the lattice of the triangle. -/
def pathRegion (s t : ℕ) (p : Fin n → Fin n) (q : Point n) : Prop :=
  q.1.2 ≤ t ∨ ∃ h : n - q.1.2 < n, q.1.2 ≤ s ∧ n - q.1.1 < p ⟨n - q.1.2, h⟩

/-- The points left of a path form a region. -/
theorem isRegion_pathRegion {s t : ℕ} (hts : t ≤ s) (hs : s < n) {p : Fin n → Fin n}
    (hp : p ∈ Skein.climbingPaths (n - s) (n - t) false) :
    IsRegion n (n + t) s (pathRegion s t p) := by
  have hp : ∀ {j} (h : n - j < n), j ≤ s → t < j → _ := fun {j} h h1 h2 =>
    (mem_climbingPaths.1 hp).1 ⟨n - j, h⟩ (by dsimp only; omega) (by dsimp only; omega)
  dsimp only at hp
  refine ⟨fun M j _ _ => ?_, fun M j h h' => ?_, fun M _ => ?_, fun M _ => ?_, fun j _ => ?_⟩ <;>
    dsimp only [pathRegion]
  · exact Or.imp_right fun ⟨h, h1, h2⟩ => ⟨h, h1, by omega⟩
  · rintro (hq | ⟨hj, h1, h2⟩)
    · exact Or.inl (by omega)
    · by_cases ht : j ≤ t
      · exact Or.inl ht
      · have := (hp hj h1 (by omega)).2.2 ⟨n - j, by omega⟩ (by dsimp only; omega)
          (by dsimp only; omega)
        exact Or.inr ⟨by omega, by omega, by omega⟩
  · exact iff_of_true (Or.inl (Nat.zero_le t)) (by omega)
  · refine ⟨?_, fun hM => Or.inl (by omega)⟩
    rintro (hq | ⟨hj, h1, h2⟩)
    · omega
    · by_contra ht
      have := hp hj h1 (by omega)
      omega
  · refine ⟨fun hq => hq.elim (by omega) fun h => h.2.1, fun hj => ?_⟩
    by_cases ht : j ≤ t
    · exact Or.inl ht
    · have := hp (by omega) hj (by omega)
      exact Or.inr ⟨by omega, hj, by omega⟩

/-- A decreasing condition holds up to some number. -/
theorem exists_forall_iff_lt {P : ℕ → Prop} {N : ℕ} (h : ∀ l < N, P (l + 1) → P l)
    (hN : ¬ P N) : ∃ k ≤ N, ∀ l ≤ N, P l ↔ l < k := by
  classical
  have hex : ∃ l, ¬ P l := ⟨N, hN⟩
  refine ⟨Nat.find hex, Nat.find_le hN, fun l hl => ⟨fun hP => not_le.1 fun hk => ?_,
    fun hk => not_not.1 (Nat.find_min hex hk)⟩⟩
  exact Nat.find_spec hex (Nat.decreasingInduction' (fun m hm _ => h m (by omega)) hk hP)

/-- Every region is that of a path. -/
theorem exists_pathRegion {s t : ℕ} (hts : t ≤ s) (hs : s < n) {χ : Point n → Prop}
    (hχ : IsRegion n (n + t) s χ) :
    ∃ p ∈ Skein.climbingPaths (n := n) (n - s) (n - t) false, pathRegion s t p = χ := by
  let σ : ℕ → ℕ → Prop := fun d l => ∃ h : n - d ≤ n - l ∧ n - l ≤ n, χ ⟨(n - l, n - d), h⟩
  have h0 : ∀ d : Fin n, σ d 0 ↔ n - s ≤ d := fun d =>
    (exists_prop_of_true ⟨Nat.sub_le n d, le_rfl⟩).trans
      ((hχ.right_iff (n - d) ⟨Nat.sub_le n d, le_rfl⟩).trans (by omega))
  have hd : ∀ d : Fin n, (d : ℕ) < n - t → ¬ σ d d := fun d hd ⟨h, hq⟩ => by
    have := (hχ.bottom_iff (n - d) h).1 hq
    omega
  have hl : ∀ d : Fin n, ∀ l < (d : ℕ), σ d (l + 1) → σ d l := fun d l hl ⟨h, hq⟩ => by
    have e : n - l = n - (l + 1) + 1 := by omega
    refine ⟨by omega, ?_⟩
    simp only [e]
    exact hχ.succ_mem _ _ _ _ hq
  have hdl : ∀ d l : ℕ, d < n → l ≤ d → σ d l → σ (d + 1) (l + 1) := fun d l hd hl ⟨h, hq⟩ => by
    have e : n - l = n - (l + 1) + 1 := by omega
    have e' : n - d = n - (d + 1) + 1 := by omega
    refine ⟨by omega, ?_⟩
    simp only [e, e'] at hq
    exact hχ.pred_mem _ _ _ _ hq
  choose k hk hσ using fun (d : Fin n) h => exists_forall_iff_lt (hl d) (hd d h)
  let p : Fin n → Fin n := fun d => if h : (d : ℕ) < n - t then ⟨k d h, (hk d h).trans_lt d.2⟩ else
    ⟨0, by omega⟩
  have hp : ∀ (d : Fin n) (h : (d : ℕ) < n - t), (p d : ℕ) = k d h := fun d h => by
    simp only [p, dif_pos h]
  refine ⟨p, mem_climbingPaths.2 ⟨fun d h1 h2 => ?_, fun d h => ?_⟩, ?_⟩
  · have hpos := (hσ d h2 0 (Nat.zero_le _)).1 ((h0 d).2 h1)
    have hkd := hk d h2
    rw [hp d h2]
    refine ⟨hpos, hkd, fun d' hd' h' => ?_⟩
    have key : ∀ i, (d : ℕ) + i ≤ d' → σ (d + i) (k d h2 - 1 + i) := fun i => by
      induction i with
      | zero => exact fun _ => (hσ d h2 _ (by omega)).2 (by omega)
      | succ i ih => exact fun hi => hdl (d + i) (k d h2 - 1 + i) (by omega) (by omega) (ih (by omega))
    have := key (d' - d) (by omega)
    rw [Nat.add_sub_cancel' hd'.le] at this
    have := (hσ d' h' _ (by omega)).1 this
    rw [hp d' h']
    omega
  · by_cases h2 : (d : ℕ) < n - t
    · have := mt (fun hd => (h0 d).1 ((hσ d h2 0 (Nat.zero_le _)).2 hd))
      rw [hp d h2]
      omega
    · simp only [p, dif_neg h2]
  · funext ⟨⟨M, j⟩, h⟩
    dsimp only at h
    refine propext ?_
    by_cases ht : j ≤ t
    · have key : ∀ i (hi : j ≤ j + i ∧ j + i ≤ n), χ ⟨(j + i, j), hi⟩ := fun i => by
        induction i with
        | zero => exact fun hi => (hχ.bottom_iff j hi).2 (by omega)
        | succ i ih => exact fun hi => hχ.succ_mem (j + i) j ⟨by omega, by omega⟩ hi (ih _)
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h.1
      exact iff_of_true (Or.inl ht) (key i h)
    · let d : Fin n := ⟨n - j, by omega⟩
      have hd : (d : ℕ) < n - t := by dsimp only [d]; omega
      have hχd : χ ⟨(M, j), h⟩ ↔ σ d (n - M) := by
        simp only [σ, d, Nat.sub_sub_self h.2, Nat.sub_sub_self (h.1.trans h.2)]
        exact ⟨fun hq => ⟨h, hq⟩, fun ⟨_, hq⟩ => hq⟩
      have hs0 := (hσ d hd 0 (Nat.zero_le _)).symm.trans (h0 d)
      rw [hχd, hσ d hd _ (by dsimp only [d]; omega), ← hp d hd]
      rw [← hp d hd] at hs0
      dsimp only [pathRegion, d] at hs0 ⊢
      exact ⟨fun hq => hq.elim (fun h' => absurd h' ht) fun h' => h'.2.2,
        fun hq => Or.inr ⟨by omega, by have := hs0.1 (by omega); omega, hq⟩⟩

/-- A path is determined by the exponent of its region. -/
theorem pathRegion_injOn {s t : ℕ} (hts : t ≤ s) (hs : s < n) :
    Set.InjOn (fun p => regionExponent n (n + t) (pathRegion s t p))
      (Skein.climbingPaths (n := n) (n - s) (n - t) false) := by
  intro p hp p' hp' h
  have hq : ∀ q, pathRegion s t p q ↔ pathRegion s t p' q := fun q => by
    have := congrFun h q
    simp only [regionExponent, sub_left_inj] at this
    split_ifs at this with h1 h2 h2 <;> first | omega | simp only [h1, h2]
  obtain ⟨h1, h2⟩ := mem_climbingPaths.1 hp
  obtain ⟨h1', h2'⟩ := mem_climbingPaths.1 hp'
  refine funext fun d => Fin.ext ?_
  by_cases hd : n - s ≤ d ∧ (d : ℕ) < n - t
  · have e1 : ¬ n ≤ t + (d : ℕ) := by omega
    have e2 : n ≤ s + (d : ℕ) := by omega
    have key : ∀ l ≤ (d : ℕ), l < p d ↔ l < p' d := fun l hl => by
      have := hq ⟨(n - l, n - d), by omega, Nat.sub_le n l⟩
      simp only [pathRegion, Nat.sub_sub_self d.2.le, Nat.sub_sub_self (hl.trans d.2.le)] at this
      simpa [e1, e2] using this
    have := key _ (h1 d hd.1 hd.2).2.1
    have := key _ (h1' d hd.1 hd.2).2.1
    omega
  · rw [h2 d (by omega), h2' d (by omega)]

variable {B : Type*} [Ring B]

open Classical in
/-- The entries of the bottom matrix are sums over climbing paths. -/
theorem bottomMatrix_apply (z : (SmallVertex n → ℤ) → B) (a : Fin 3) (s t : Fin n) :
    bottomMatrix n (fun k => z fun b => k (sidePoint a b)) t s =
      if t ≤ s then ∑ p ∈ Skein.climbingPaths (n - (s : ℕ)) (n - (t : ℕ)) false,
        z (fun b => (if (b.1 a : ℕ) ≤ t ∨
          Skein.IsWestOfPath (n - (s : ℕ)) (n - (t : ℕ)) p a b then (n : ℤ) else 0) -
            ((n : ℤ) - b.1 a))
      else 0 := by
  have hn : 0 < n := s.pos
  symm
  split_ifs with hts
  · rw [bottomMatrix, Matrix.of_apply, transportSum, ← List.sum_toFinset _
      (nodup_pathExponents hn (by omega) s.2)]
    refine sum_nbij (fun p => regionExponent n (n + t) (pathRegion s t p)) (fun p hp => ?_)
      (pathRegion_injOn hts s.2) (fun v hv => ?_) fun p _ => congrArg z (funext fun b => ?_)
    · exact List.mem_toFinset.2 ((mem_pathExponents_iff hn (by omega) s.2 _).2
        ⟨_, isRegion_pathRegion hts s.2 hp, rfl⟩)
    · obtain ⟨χ, hχ, rfl⟩ := (mem_pathExponents_iff hn (by omega) s.2 v).1
        (List.mem_toFinset.1 (mem_coe.1 hv))
      obtain ⟨p, hp, rfl⟩ := exists_pathRegion hts s.2 hχ
      exact ⟨p, hp, rfl⟩
    · have := coord_sum a b
      have hW : pathRegion s t p (sidePoint a b) ↔ (b.1 a : ℕ) ≤ t ∨
          Skein.IsWestOfPath (n - (s : ℕ)) (n - (t : ℕ)) p a b := by
        refine or_congr_right' fun ht => ⟨fun ⟨h, h1, h2⟩ => ?_, fun ⟨d, hd, h1, h2, h3⟩ => ?_⟩
        · dsimp only [sidePoint] at h h1 h2 ht
          exact ⟨⟨n - b.1 a, h⟩, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
            by omega⟩
        · have e : (⟨n - b.1 a, by omega⟩ : Fin n) = d := Fin.ext (by dsimp only; omega)
          dsimp only [sidePoint]
          exact ⟨by omega, by omega, by rw [e]; omega⟩
      rw [regionExponent, if_pos (show n ≤ n + (t : ℕ) by omega), sub_sub]
      refine congrArg₂ (· - ·) (if_congr hW.symm rfl rfl) ?_
      dsimp only [sidePoint]
      omega
  · have hnil : pathExponents n (n + t) s = [] := List.eq_nil_iff_forall_not_mem.2 fun v hv => by
      obtain ⟨χ, hχ, -⟩ := (mem_pathExponents_iff hn (by omega) s.2 v).1 hv
      have key : ∀ i (hi : (t : ℕ) ≤ t + i ∧ t + i ≤ n), χ ⟨(t + i, t), hi⟩ := fun i => by
        induction i with
        | zero => exact fun hi => (hχ.bottom_iff t hi).2 (by omega)
        | succ i ih => exact fun hi => hχ.succ_mem (t + i) t ⟨by omega, by omega⟩ hi (ih _)
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le t.2.le
      have := key i ⟨by omega, by omega⟩
      simp only [← hi] at this
      exact hts ((hχ.right_iff t ⟨t.2.le, le_rfl⟩).1 this)
    simp [bottomMatrix, transportSum, hnil]

end FurtherTheory.TriangleFrame
