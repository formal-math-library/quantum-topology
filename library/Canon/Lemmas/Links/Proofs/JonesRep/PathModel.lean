import Canon.Lemmas.JonesRep.PathModel

/-!
# Amplitudes of the Temperley–Lieb generators in the path model

The matrix `JonesRep.tl r n ℓ i` is a Temperley–Lieb generator in the basis of walks on the line
graph with vertices `1, …, r - 1`. Its entries are described by two functions: `JonesRep.kern` takes
the vertices before, at and after the middle site and the new vertex at this site, and
`JonesRep.amp` takes a sequence of vertices and the new vertex at the middle site. This file shows
that their values are the entries of the matrix, and that they vanish where the matrix has no entry.

## Main results

* `Published.Links.PathModel.kern_eq`: the values of `JonesRep.kern` are the entries of
  `JonesRep.tl`.
* `Published.Links.PathModel.amp_eq`: the values of `JonesRep.amp` at a walk are the entries of
  `JonesRep.tl`.
-/

namespace Published.Links.PathModel

open JonesRep

variable {r n ℓ : ℕ}

/-- The walks `p`, `q` agree away from the site `i + 1`. The walk `q` is at the vertices `a`, `b'`,
`c` at the sites `i`, `i + 1`, `i + 2`, and `p` is at the vertex `b` at the site `i + 1`. -/
structure IsChange (i : Fin (n - 1)) (p q : Path r n ℓ) (a b b' c : ℕ) : Prop where
  /-- The walks agree away from the site `i + 1`. -/
  eq_of_ne (j : Fin (n + 1)) : (j : ℕ) ≠ i + 1 → p.1 j = q.1 j
  /-- The vertex before the change. -/
  vertex_left : q.vertex i = a
  /-- The new vertex. -/
  vertex_new : p.vertex (i + 1) = b
  /-- The old vertex. -/
  vertex_old : q.vertex (i + 1) = b'
  /-- The vertex after the change. -/
  vertex_right : q.vertex (i + 2) = c

/-- If two walks agree away from one site, `JonesRep.kern` at their vertices is the entry of the
matrix `JonesRep.tl` at these walks. -/
theorem IsChange.kern_eq_tl {i : Fin (n - 1)} {p q : Path r n ℓ} {a b b' c : ℕ}
    (h : IsChange i p q a b b' c) : kern r a b b' c = tl r n ℓ i p q := by
  rw [tl_apply_eq, bigTL_apply, if_pos h.1, ← h.2, ← h.3, ← h.4, ← h.5, q.vertex_eq (by omega),
    q.vertex_eq (by omega), q.vertex_eq (by omega), p.vertex_eq (by omega)]

/-- The sequence `1, 2, …, a, b, a`, as a function of the site. -/
def tailVertex (a b j : ℕ) : ℕ :=
  if j < a then j + 1 else if j = a then b else a

/-- The walk `1, 2, …, a, b, a` to a vertex `a` and a neighbour `b` of `a`. -/
def tailWalk {a b : ℕ} (ha : a ≠ 0) (har : a < r) (hb : Adj b a) (hbr : b < r) :
    Path r (a + 1) a :=
  ⟨fun j => ⟨tailVertex a b j, by unfold tailVertex; split_ifs <;> omega⟩, by
    obtain ⟨hb0, hb⟩ := hb
    refine ⟨?_, ?_, fun j => ?_, fun j => ?_⟩
    · simp [tailVertex, Nat.pos_of_ne_zero ha]
    · simp [tailVertex]
    · simp only [tailVertex]
      split_ifs <;> omega
    · simp only [tailVertex, Fin.val_castSucc, Fin.val_succ]
      have := j.isLt
      split_ifs <;> omega⟩

/-- If `JonesRep.kern` does not vanish at four vertices, there are walks through them that agree
away from one site. -/
theorem exists_isChange {a b b' c : ℕ} (ha : a < r) (hb : b < r) (hb' : b' < r)
    (h : kern r a b b' c ≠ 0) :
    ∃ (n ℓ : ℕ) (i : Fin (n - 1)) (p q : Path r n ℓ), IsChange i p q a b b' c := by
  unfold kern at h
  obtain ⟨⟨rfl, h1, h2⟩, h3⟩ := ite_ne_right_iff.1 h
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp [weight_zero] at h3
  have hi : ((⟨a - 1, by omega⟩ : Fin (a + 1 - 1)) : ℕ) + 1 = a := Nat.sub_add_cancel (by omega)
  refine ⟨a + 1, a, ⟨a - 1, by omega⟩, tailWalk ha0 ha h1 hb, tailWalk ha0 ha h2 hb',
    fun j hj => Fin.ext ?_, ?_, ?_, ?_, ?_⟩
  · rw [hi] at hj
    simp only [tailWalk, tailVertex, if_neg hj]
  all_goals
    rw [Path.vertex_eq _ (by omega)]
    simp only [tailWalk, tailVertex]
    split_ifs <;> omega

/-- **The values of `JonesRep.kern` are the entries of `JonesRep.tl`.** Let `a`, `b`, `b'`, `c` be
vertices below `r`. For all walks `p`, `q` that agree away from a site and pass through these
vertices, the value of `JonesRep.kern` is the entry of the matrix `JonesRep.tl` at `p`, `q`. If
there are no such walks, the value is `0`. -/
theorem kern_eq {a b b' c : ℕ} (ha : a < r) (hb : b < r) (hb' : b' < r) :
    (∀ (n ℓ : ℕ) (i : Fin (n - 1)) (p q : Path r n ℓ), IsChange i p q a b b' c →
      kern r a b b' c = tl r n ℓ i p q) ∧
    ((∀ (n ℓ : ℕ) (i : Fin (n - 1)) (p q : Path r n ℓ), ¬ IsChange i p q a b b' c) →
      kern r a b b' c = 0) := by
  refine ⟨fun n ℓ i p q h => h.kern_eq_tl, fun h => not_not.1 fun h0 => ?_⟩
  obtain ⟨n, ℓ, i, p, q, hpq⟩ := exists_isChange ha hb hb' h0
  exact h n ℓ i p q hpq

/-- **The values of `JonesRep.amp` are the entries of `JonesRep.tl`.** For a walk `q` and a new
vertex `v` at the site `i + 1`, the value of `JonesRep.amp` is the entry of the matrix `JonesRep.tl`
from `q` to the changed walk; it is `0` if the changed sequence is no walk. At sequences that are no
walks `JonesRep.amp` is given by `JonesRep.kern`, see `kern_eq`. -/
theorem amp_eq (i : Fin (n - 1)) (q : Path r n ℓ) (v : Fin r) :
    amp r n i (by omega) q.1 v =
      if h : IsPath r n ℓ (Function.update q.1 ⟨i + 1, by omega⟩ v) then
        tl r n ℓ i ⟨_, h⟩ q else 0 := by
  have hupd : ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 →
      Function.update q.1 ⟨i + 1, by omega⟩ v j = q.1 j := fun j hj =>
    Function.update_of_ne (fun h => hj (congrArg Fin.val h)) _ _
  have hself : Function.update q.1 ⟨i + 1, by omega⟩ v ⟨i + 1, by omega⟩ = v :=
    Function.update_self _ _ _
  split_ifs with h
  · exact IsChange.kern_eq_tl ⟨hupd, q.vertex_eq _,
      (Path.vertex_eq ⟨_, h⟩ _).trans (congrArg Fin.val hself), q.vertex_eq _, q.vertex_eq _⟩
  · have h1 := bigTL_isBlock (r := r) i (by omega) ℓ q.1 _ q.2 h
    rw [bigTL_apply, if_pos fun j hj => (hupd j hj).symm, hself, hupd ⟨i, by omega⟩ (by simp),
      hupd ⟨i + 2, by omega⟩ (by simp)] at h1
    rw [← h1]
    simp only [amp, kern, and_comm, mul_comm]

end Published.Links.PathModel
