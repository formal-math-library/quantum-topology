import Canon.Lemmas.JonesRep.LastBraid

/-!
# Walks between two vertices, and cutting walks

The walks of the path model start at the vertex `1`. The cables of the path model are made of
pieces of walks, which start anywhere: `JonesRep.Seg r a k d` is the type of the walks of `k`
steps from the vertex `a` to the vertex `d` on the line graph with the vertices `1, …, r - 1`, so
that `JonesRep.Path r n ℓ` is `JonesRep.Seg r 1 n ℓ`.

Walks are handled through their vertex functions `ℕ → ℕ` (`JonesRep.Seg.vertex`,
`JonesRep.IsWalkFun`, `JonesRep.Seg.ofFun`, `JonesRep.Seg.ext_vertex`): a walk of `j + k` steps is
cut after `j` steps into two walks (`JonesRep.Seg.take`, `JonesRep.Seg.drop`), two walks that
fit are joined (`JonesRep.Seg.append`), and a sum over the walks of `j + k` steps through a
given middle vertex is a sum over the two pieces (`JonesRep.Seg.sum_eq_sum_append_of_forall`). A
walk exists between two vertices of the right parity and distance when the walk that goes up
first stays on the line (`JonesRep.Seg.nonempty_of_le`).

For the walks from `1` the same is stated with the number `M = N + k` of steps as a parameter, so
that it applies to `M = m * (n + 1)`: `JonesRep.Path.glue`, `JonesRep.Path.take`,
`JonesRep.Path.drop`, `JonesRep.Path.sum_eq_sum_glue_of_forall`.

`JonesRep.Cable.segTL` are the Temperley–Lieb matrices on the walks between two vertices.
-/

namespace JonesRep

variable {r a k d : ℕ}

/-- The function `f` takes the values of a walk of `k` steps from `a` to `d` on the line graph
with the vertices `1, …, r - 1` at the times `0, …, k`. -/
structure IsWalkFun (r a k d : ℕ) (f : ℕ → ℕ) : Prop where
  start : f 0 = a
  stop : f k = d
  ne_zero : ∀ j, j ≤ k → f j ≠ 0
  lt : ∀ j, j ≤ k → f j < r
  step : ∀ j, j < k → f j + 1 = f (j + 1) ∨ f (j + 1) + 1 = f j

/-- A sequence `s 0, …, s k` of vertices is a walk of `k` steps from `a` to `d` on the line
graph with the vertices `1, …, r - 1`. -/
def IsSeg (r a k d : ℕ) (s : Fin (k + 1) → Fin r) : Prop :=
  (s 0 : ℕ) = a ∧ (s (Fin.last k) : ℕ) = d ∧ (∀ j, (s j : ℕ) ≠ 0) ∧
    ∀ j : Fin k, (s j.castSucc : ℕ) + 1 = s j.succ ∨ (s j.succ : ℕ) + 1 = s j.castSucc

/-- It is decidable whether a sequence of vertices is a walk of `k` steps from `a` to `d`. -/
instance IsSeg.instDecidablePred (r a k d : ℕ) : DecidablePred (IsSeg r a k d) := fun _ => by
  unfold IsSeg
  infer_instance

/-- The walks of `k` steps from the vertex `a` to the vertex `d` on the line graph with the
vertices `1, …, r - 1`. -/
def Seg (r a k d : ℕ) : Type :=
  {s : Fin (k + 1) → Fin r // IsSeg r a k d s}

/-- Equality of two walks of `k` steps from `a` to `d` is decidable. -/
instance Seg.instDecidableEq (r a k d : ℕ) : DecidableEq (Seg r a k d) := by
  unfold Seg
  infer_instance

/-- There are finitely many walks of `k` steps from `a` to `d`. -/
instance Seg.instFintype (r a k d : ℕ) : Fintype (Seg r a k d) := by
  unfold Seg
  infer_instance

/-- The vertex that a walk visits after `j` steps; `0` if `j` exceeds the number of steps. -/
def Seg.vertex (s : Seg r a k d) (j : ℕ) : ℕ :=
  if h : j < k + 1 then (s.1 ⟨j, h⟩ : ℕ) else 0

namespace Seg

/-- For `j < k + 1`, the vertex that a walk visits after `j` steps is the term number `j` of its
sequence of vertices. -/
theorem vertex_eq (s : Seg r a k d) {j : ℕ} (h : j < k + 1) : s.vertex j = (s.1 ⟨j, h⟩ : ℕ) := by
  simp [Seg.vertex, h]

/-- The vertex function of a walk. -/
theorem isWalkFun (s : Seg r a k d) : IsWalkFun r a k d s.vertex where
  start := by
    rw [s.vertex_eq (Nat.succ_pos k)]
    exact s.2.1
  stop := by
    rw [s.vertex_eq (Nat.lt_succ_self k)]
    exact s.2.2.1
  ne_zero j hj := by
    rw [s.vertex_eq (by omega)]
    exact s.2.2.2.1 _
  lt j hj := by
    rw [s.vertex_eq (by omega)]
    exact (s.1 _).isLt
  step j hj := by
    rw [s.vertex_eq (by omega : j < k + 1), s.vertex_eq (by omega : j + 1 < k + 1)]
    exact s.2.2.2.2 ⟨j, hj⟩

/-- The walk with a given vertex function. -/
def ofFun (f : ℕ → ℕ) (hf : IsWalkFun r a k d f) : Seg r a k d :=
  ⟨fun j => ⟨f j, hf.lt j (by omega)⟩, hf.start, hf.stop, fun j => hf.ne_zero j (by omega),
    fun j => hf.step j j.isLt⟩

/-- The walk with the vertex function `f` visits the vertex `f j` after `j` steps, for `j ≤ k`. -/
theorem vertex_ofFun {f : ℕ → ℕ} (hf : IsWalkFun r a k d f) {j : ℕ} (hj : j ≤ k) :
    (ofFun f hf).vertex j = f j := by
  rw [vertex_eq _ (by omega)]
  rfl

/-- Two walks with the same vertices are equal. -/
theorem ext_vertex {s t : Seg r a k d} (h : ∀ j, j ≤ k → s.vertex j = t.vertex j) : s = t := by
  apply Subtype.ext
  funext j
  apply Fin.ext
  have := h j (by omega)
  rwa [s.vertex_eq j.isLt, t.vertex_eq j.isLt] at this

/-- A walk from `a` to `d` starts at the vertex `a`: `s.vertex 0 = a`. -/
theorem vertex_zero (s : Seg r a k d) : s.vertex 0 = a :=
  s.isWalkFun.start

/-- A walk of `k` steps from `a` to `d` is at the vertex `d` after `k` steps. -/
theorem vertex_last (s : Seg r a k d) : s.vertex k = d :=
  s.isWalkFun.stop

/-- The vertices that a walk of `k` steps visits are not `0`: `s.vertex j ≠ 0` for `j ≤ k`. -/
theorem vertex_ne_zero (s : Seg r a k d) {j : ℕ} (hj : j ≤ k) : s.vertex j ≠ 0 :=
  s.isWalkFun.ne_zero j hj

/-- The vertices that a walk of `k` steps visits are less than `r`: `s.vertex j < r` for `j ≤ k`. -/
theorem vertex_lt (s : Seg r a k d) {j : ℕ} (hj : j ≤ k) : s.vertex j < r :=
  s.isWalkFun.lt j hj

/-- For `j < k`, the vertices that a walk visits after `j` and after `j + 1` steps differ by one:
the later one is the earlier one plus one, or the earlier one is the later one plus one. -/
theorem vertex_step (s : Seg r a k d) {j : ℕ} (hj : j < k) :
    s.vertex j + 1 = s.vertex (j + 1) ∨ s.vertex (j + 1) + 1 = s.vertex j :=
  s.isWalkFun.step j hj

/-- A walk moves by at most one vertex per step. -/
theorem vertex_le_add (s : Seg r a k d) : ∀ {i j : ℕ}, i + j ≤ k →
    s.vertex (i + j) ≤ s.vertex i + j ∧ s.vertex i ≤ s.vertex (i + j) + j
  | i, 0, _ => by simp
  | i, j + 1, h => by
    have ih := s.vertex_le_add (i := i) (j := j) (by omega)
    have hs := s.vertex_step (j := i + j) (by omega)
    rw [← Nat.add_assoc]
    omega

section Cut

variable {j c : ℕ}

/-- The first `j` steps of a walk of `j + k` steps. -/
def take (s : Seg r a (j + k) d) (c : ℕ) (hc : s.vertex j = c) : Seg r a j c :=
  ofFun s.vertex
    { start := s.vertex_zero
      stop := hc
      ne_zero := fun i hi => s.vertex_ne_zero (by omega)
      lt := fun i hi => s.vertex_lt (by omega)
      step := fun i hi => s.vertex_step (by omega) }

/-- The last `k` steps of a walk of `j + k` steps. -/
def drop (s : Seg r a (j + k) d) (c : ℕ) (hc : s.vertex j = c) : Seg r c k d :=
  ofFun (fun i => s.vertex (j + i))
    { start := hc
      stop := s.vertex_last
      ne_zero := fun i hi => s.vertex_ne_zero (by omega)
      lt := fun i hi => s.vertex_lt (by omega)
      step := fun i hi => s.vertex_step (j := j + i) (by omega) }

/-- The walk that follows a walk of `j` steps and then a walk of `k` steps from its end. -/
def append (u : Seg r a j c) (t : Seg r c k d) : Seg r a (j + k) d :=
  ofFun (fun i => if i ≤ j then u.vertex i else t.vertex (i - j))
    { start := by simp [u.vertex_zero]
      stop := by
        by_cases hk : k = 0
        · subst hk
          have h1 := u.vertex_last
          have h2 := t.vertex_zero
          have h3 := t.vertex_last
          simp only [Nat.add_zero, le_refl, if_true]
          omega
        · rw [if_neg (by omega), Nat.add_sub_cancel_left]
          exact t.vertex_last
      ne_zero := fun i hi => by
        split_ifs with h
        · exact u.vertex_ne_zero h
        · exact t.vertex_ne_zero (by omega)
      lt := fun i hi => by
        split_ifs with h
        · exact u.vertex_lt h
        · exact t.vertex_lt (by omega)
      step := fun i hi => by
        by_cases h1 : i + 1 ≤ j
        · rw [if_pos (by omega), if_pos h1]
          exact u.vertex_step (by omega)
        · by_cases h2 : i = j
          · subst h2
            rw [if_pos le_rfl, if_neg (by omega), Nat.add_sub_cancel_left]
            have h0 := t.vertex_zero
            have hl := u.vertex_last
            have hs := t.vertex_step (j := 0) (by omega)
            rw [Nat.zero_add] at hs
            omega
          · rw [if_neg (by omega), if_neg (by omega)]
            have e : i + 1 - j = i - j + 1 := by omega
            rw [e]
            exact t.vertex_step (by omega) }

/-- For `i ≤ j`, the walk `s.take c hc` of the first `j` steps of `s` is after `i` steps at the
vertex `s.vertex i`. -/
theorem vertex_take (s : Seg r a (j + k) d) (c : ℕ) (hc : s.vertex j = c) {i : ℕ} (hi : i ≤ j) :
    (s.take c hc).vertex i = s.vertex i :=
  vertex_ofFun _ hi

/-- For `i ≤ k`, the walk `s.drop c hc` of the last `k` steps of `s` is after `i` steps at the
vertex `s.vertex (j + i)`. -/
theorem vertex_drop (s : Seg r a (j + k) d) (c : ℕ) (hc : s.vertex j = c) {i : ℕ} (hi : i ≤ k) :
    (s.drop c hc).vertex i = s.vertex (j + i) :=
  vertex_ofFun _ hi

/-- For `i ≤ j`, the joined walk `u.append t` is after `i` steps at the vertex `u.vertex i`. -/
theorem vertex_append_of_le (u : Seg r a j c) (t : Seg r c k d) {i : ℕ} (hi : i ≤ j) :
    (u.append t).vertex i = u.vertex i := by
  rw [append, vertex_ofFun _ (by omega), if_pos hi]

/-- For `i ≤ k`, the joined walk `u.append t` is after `j + i` steps at the vertex `t.vertex i`. -/
theorem vertex_append_add (u : Seg r a j c) (t : Seg r c k d) {i : ℕ} (hi : i ≤ k) :
    (u.append t).vertex (j + i) = t.vertex i := by
  rw [append, vertex_ofFun _ (by omega)]
  by_cases h : i = 0
  · subst h
    rw [if_pos (by omega), Nat.add_zero, u.vertex_last, t.vertex_zero]
  · rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- For `j ≤ i` and `i ≤ j + k`, the joined walk `u.append t` is after `i` steps at the vertex
`t.vertex (i - j)`. -/
theorem vertex_append_of_ge (u : Seg r a j c) (t : Seg r c k d) {i : ℕ} (hj : j ≤ i)
    (hi : i ≤ j + k) : (u.append t).vertex i = t.vertex (i - j) := by
  have h := vertex_append_add u t (i := i - j) (by omega)
  rwa [show j + (i - j) = i by omega] at h

/-- The middle vertex of a joined walk. -/
theorem vertex_append_mid (u : Seg r a j c) (t : Seg r c k d) : (u.append t).vertex j = c := by
  rw [vertex_append_of_le u t le_rfl, u.vertex_last]

/-- Joining the first `j` steps and the last `k` steps of a walk `s` of `j + k` steps gives `s`
back. -/
theorem append_take_drop (s : Seg r a (j + k) d) (c : ℕ) (hc : s.vertex j = c) :
    (s.take c hc).append (s.drop c hc) = s :=
  ext_vertex fun i hi => by
    by_cases h : i ≤ j
    · rw [vertex_append_of_le _ _ h, vertex_take _ _ _ h]
    · rw [vertex_append_of_ge _ _ (by omega) hi, vertex_drop _ _ _ (by omega)]
      congr 1
      omega

/-- Joining is injective. -/
theorem append_injective {u u' : Seg r a j c} {t t' : Seg r c k d}
    (h : u.append t = u'.append t') : u = u' ∧ t = t' := by
  constructor
  · refine ext_vertex fun i hi => ?_
    rw [← vertex_append_of_le u t hi, h, vertex_append_of_le u' t' hi]
  · refine ext_vertex fun i hi => ?_
    rw [← vertex_append_add u t hi, h, vertex_append_add u' t' hi]

variable {M : Type*} [AddCommMonoid M]

/-- A sum over the walks of `j + k` steps through the vertex `c` after `j` steps is a sum over
the two pieces. -/
theorem sum_eq_sum_append_of_forall (c : ℕ) (F : Seg r a (j + k) d → M)
    (hF : ∀ s, s.vertex j ≠ c → F s = 0) :
    ∑ s, F s = ∑ u : Seg r a j c, ∑ t : Seg r c k d, F (u.append t) := by
  classical
  rw [← Finset.sum_product']
  have hinj : Function.Injective fun x : Seg r a j c × Seg r c k d => x.1.append x.2 := by
    rintro ⟨u, t⟩ ⟨u', t'⟩ h
    obtain ⟨h1, h2⟩ := append_injective h
    exact Prod.ext h1 h2
  rw [← Finset.sum_image (f := F) (s := Finset.univ ×ˢ Finset.univ)
    (g := fun x : Seg r a j c × Seg r c k d => x.1.append x.2) (fun x _ y _ h => hinj h)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
  apply hF
  intro hc
  apply hs
  rw [Finset.mem_image]
  exact ⟨(s.take c hc, s.drop c hc), by simp, append_take_drop s c hc⟩

end Cut

end Seg

/-! ### Existence and parity -/

namespace Seg

/-- The parity of the vertices of a walk alternates. -/
theorem vertex_add_parity (s : Seg r a k d) : ∀ {i j : ℕ}, i + j ≤ k →
    (s.vertex i + s.vertex (i + j) + j) % 2 = 0
  | i, 0, _ => by simp; omega
  | i, j + 1, h => by
    have ih := s.vertex_add_parity (i := i) (j := j) (by omega)
    have hs := s.vertex_step (j := i + j) (by omega)
    have e : i + (j + 1) = i + j + 1 := by omega
    rw [e]
    omega

/-- The ends of a walk and its number of steps have an even sum. -/
theorem parity (s : Seg r a k d) : (a + d + k) % 2 = 0 := by
  have h := s.vertex_add_parity (i := 0) (j := k) (by omega)
  rwa [Nat.zero_add, s.vertex_zero, s.vertex_last] at h

/-- The ends of a walk differ by at most its number of steps. -/
theorem le_add (s : Seg r a k d) : d ≤ a + k ∧ a ≤ d + k := by
  have h := s.vertex_le_add (i := 0) (j := k) (by omega)
  rwa [Nat.zero_add, s.vertex_zero, s.vertex_last] at h

/-- There is a walk between two vertices whose distance is at most the number of steps, of the
right parity, when the walk that goes up first and then down stays below `r`. -/
theorem nonempty_of_le (ha : 0 < a) (hd : 0 < d) (hpar : (a + d + k) % 2 = 0) (h1 : a ≤ d + k)
    (h2 : d ≤ a + k) (h3 : a + d + k + 2 ≤ 2 * r) : Nonempty (Seg r a k d) :=
  ⟨ofFun (fun i => if a + i ≤ d + (k - i) then a + i else d + (k - i))
    { start := by simp; omega
      stop := by simp; omega
      ne_zero := fun i hi => by split_ifs <;> omega
      lt := fun i hi => by split_ifs <;> omega
      step := fun i hi => by split_ifs <;> omega }⟩

end Seg

/-! ### Gluing a walk from `1` and a walk from its end -/

section Glue

variable {N M c ℓ : ℕ}

/-- The vertices of a walk from `1`, seen as a walk between two vertices. -/
theorem Path.vertex_eq_segVertex (p : Path r N ℓ) (j : ℕ) :
    p.vertex j = Seg.vertex (a := 1) p j :=
  rfl

/-- The walk of `M = N + k` steps from `1` that follows a walk of `N` steps from `1` to `c` and
then a walk of `k` steps from `c`. -/
def Path.glue (π : Path r N c) (t : Seg r c k ℓ) (h : N + k = M) : Path r M ℓ :=
  Seg.ofFun (Seg.append (a := 1) π t).vertex (h ▸ (Seg.append (a := 1) π t).isWalkFun)

/-- For `i ≤ N`, the glued walk `π.glue t h` is after `i` steps at the vertex `π.vertex i`. -/
theorem Path.vertex_glue_of_le (π : Path r N c) (t : Seg r c k ℓ) (h : N + k = M) {i : ℕ}
    (hi : i ≤ N) : (π.glue t h).vertex i = π.vertex i := by
  subst h
  exact (Seg.vertex_ofFun _ (by omega)).trans (Seg.vertex_append_of_le (a := 1) π t hi)

/-- For `i ≤ k`, the glued walk `π.glue t h` is after `N + i` steps at the vertex `t.vertex i`. -/
theorem Path.vertex_glue_add (π : Path r N c) (t : Seg r c k ℓ) (h : N + k = M) {i : ℕ}
    (hi : i ≤ k) : (π.glue t h).vertex (N + i) = t.vertex i := by
  subst h
  exact (Seg.vertex_ofFun _ (by omega)).trans (Seg.vertex_append_add (a := 1) π t hi)

/-- For `N ≤ i` and `i ≤ M`, the glued walk `π.glue t h` is after `i` steps at the vertex that `t`
visits after `i - N` steps. -/
theorem Path.vertex_glue_of_ge (π : Path r N c) (t : Seg r c k ℓ) (h : N + k = M) {i : ℕ}
    (hN : N ≤ i) (hi : i ≤ M) : (π.glue t h).vertex i = t.vertex (i - N) := by
  have h' := Path.vertex_glue_add π t h (i := i - N) (by omega)
  rwa [show N + (i - N) = i by omega] at h'

/-- The vertex at which the two pieces of a glued walk meet. -/
theorem Path.vertex_glue_mid (π : Path r N c) (t : Seg r c k ℓ) (h : N + k = M) :
    (π.glue t h).vertex N = c := by
  have h' := Path.vertex_glue_add π t h (i := 0) (by omega)
  rwa [Nat.add_zero, t.vertex_zero] at h'

/-- The first `N` steps of a walk of `M = N + k` steps from `1`. -/
def Path.take (p : Path r M ℓ) (h : N + k = M) (c : ℕ) (hc : p.vertex N = c) : Path r N c :=
  Seg.take (a := 1) (j := N) (k := k) (h ▸ p) c (by subst h; exact hc)

/-- The last `k` steps of a walk of `M = N + k` steps from `1`. -/
def Path.drop (p : Path r M ℓ) (h : N + k = M) (c : ℕ) (hc : p.vertex N = c) : Seg r c k ℓ :=
  Seg.drop (a := 1) (j := N) (k := k) (h ▸ p) c (by subst h; exact hc)

/-- Gluing the first `N` steps and the last `k` steps of a walk `p` of `M = N + k` steps from `1`
gives `p` back. -/
theorem Path.glue_take_drop (p : Path r M ℓ) (h : N + k = M) (c : ℕ) (hc : p.vertex N = c) :
    (p.take h c hc).glue (p.drop h c hc) h = p := by
  subst h
  refine Seg.ext_vertex (a := 1) fun i hi => ?_
  rw [Path.glue, Seg.vertex_ofFun _ hi]
  exact congrArg (fun s : Seg r 1 (N + k) ℓ => s.vertex i) (Seg.append_take_drop (a := 1) p c hc)

/-- Gluing is injective. -/
theorem Path.glue_injective {π π' : Path r N c} {t t' : Seg r c k ℓ} {h : N + k = M}
    (e : π.glue t h = π'.glue t' h) : π = π' ∧ t = t' := by
  subst h
  refine Seg.append_injective (a := 1) (Seg.ext_vertex fun i hi => ?_)
  have e' := congrArg (fun s : Seg r 1 (N + k) ℓ => s.vertex i) e
  simp only [Path.glue] at e'
  rwa [Seg.vertex_ofFun _ hi, Seg.vertex_ofFun _ hi] at e'

variable {A : Type*} [AddCommMonoid A]

/-- A sum over the walks of `M = N + k` steps from `1` through the vertex `c` after `N` steps is
a sum over the two pieces. -/
theorem Path.sum_eq_sum_glue_of_forall (h : N + k = M) (c : ℕ) (F : Path r M ℓ → A)
    (hF : ∀ p, p.vertex N ≠ c → F p = 0) :
    ∑ p, F p = ∑ π : Path r N c, ∑ t : Seg r c k ℓ, F (π.glue t h) := by
  subst h
  have e : ∀ (π : Path r N c) (t : Seg r c k ℓ), π.glue t rfl = Seg.append (a := 1) π t :=
    fun π t => Seg.ext_vertex (a := 1) fun i hi => Seg.vertex_ofFun _ hi
  simp only [e]
  exact Seg.sum_eq_sum_append_of_forall (a := 1) c F hF

end Glue

namespace Cable

/-- The Temperley–Lieb matrices of the walks of `k` steps between two vertices, with complex
entries, as a family indexed by the natural numbers: the member `i` changes a walk at the time
`i + 1`, with the entries of `JonesRep.tl`; it is zero unless `i + 2 ≤ k`. -/
noncomputable def segTL (r a k d i : ℕ) : Matrix (Seg r a k d) (Seg r a k d) ℂ := fun p q =>
  if i + 2 ≤ k ∧ (∀ j : Fin (k + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) ∧
      q.vertex i = q.vertex (i + 2) then
    ((Real.sqrt (weight r (p.vertex (i + 1)) * weight r (q.vertex (i + 1))) /
      weight r (q.vertex i) : ℝ) : ℂ)
  else 0

end Cable

end JonesRep
