/-
Lemmas only: tongues across the edges of a face of a split layout.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitLayout
import Canon.Lemmas.FloerLinks.Detection.Lattice.Sampled

/-!
# Passing along a face of a split layout

Two squares that share a cube at an edge are opposite on it exactly when the cube sees their sides
with one sign.  So between two subsquares of one face tongues pass both ways where no new square
is put between their cubes, and where one is put they pass from the side that sees it with the
sign of the face, to the other subsquare and to the new square.
-/

open Grid.Cubical
open FloerLinks.Detection (edgeSign edgeSquare sidePlane exists_edgeSquare edgeCube
  cubeOn_edgeSquare orientation_mul_boundary_edgeSquare edgeSquare_injective mem_outerFaces)

namespace FloerLinks.Lattice

namespace Layout

variable {L : Layout} {M : ℕ} {S : Finset Vertex} {next : Equiv.Perm Vertex}
  {slab : Finset Vertex} {above : Vertex → Bool}

/-- The value of a square on an edge is set by its negative side and its place at the edge. -/
theorem edgeValue_edgeSquare (P : Plane) (a : Vertex) (q b : Bool)
    (h : edgeSquare P a q b ∈ L.squares) :
    L.edgeValue ⟨edgeSquare P a q b, h⟩ a (P.normal.translate a) =
      (if L.neg (edgeSquare P a q b) then -1 else 1) * if q = b then 1 else -1 := by
  rw [← orientation_mul_boundary_edgeSquare P a q b]
  have key : ∀ s : Square, (L.orientation s : ℤ) =
      (if L.neg s then -1 else 1) * s.plane.orientation := fun ⟨c, p⟩ => by
    cases p <;> cases e : L.neg _ <;>
      simp [orientation, e, Square.negSide, Plane.orientation]
  simp only [edgeValue, edgeSign, key]
  ring

/-- Two squares at an edge that are alone there with their signs pass to each other. -/
theorem passes_of_pair {s t : L.squares} {u v : Vertex} (hc : curveChain S next u v = 0)
    (hs : L.edgeValue s u v ≠ 0) (ht : L.edgeValue t u v = -L.edgeValue s u v)
    (hall : ∀ r, L.edgeValue r u v = L.edgeValue s u v → r = s ∨ r = t) :
    L.Passes S next s t :=
  ⟨u, v, hc, hs, ht, fun r hr => (hall r hr).resolve_right fun e => by
    subst e
    change L.edgeValue r u v = L.edgeValue s u v at hr
    omega⟩

/-- On a subdivided square the split layout keeps the square. -/
theorem mem_split_of_mem {s : Square} (h : s ∈ (L.refined M).squares) :
    s ∈ (L.split M slab above).squares :=
  Finset.mem_union_left _ h

/-- Where two cubes over neighbouring subsquares of a face are both in the slab or both off it,
or the first sees the square between them with the sign of the face, tongues pass from the first
subsquare to the second, and to the square between if there is one. -/
theorem passes_split_of_flat {P : Plane} {a : Vertex} {q b up : Bool}
    (hf : edgeSquare P a q b ∈ (L.refined M).squares)
    (hf' : edgeSquare P a q (!b) ∈ (L.refined M).squares)
    (hneg : (L.refined M).neg (edgeSquare P a q (!b)) = (L.refined M).neg (edgeSquare P a q b))
    (hold : ∀ b', edgeSquare P a (!q) b' ∉ (L.refined M).squares)
    (hout : ∀ b', (edgeSquare P a q b').cubeOn (!up) ∉ slab)
    (hcurve : curveChain S next a (P.normal.translate a) = 0)
    (hcond : ((edgeSquare P a q b).cubeOn up ∈ slab ↔ (edgeSquare P a q (!b)).cubeOn up ∈ slab) ∨
      ((edgeSquare P a q b).cubeOn up ∉ slab ∧ (edgeSquare P a q (!b)).cubeOn up ∈ slab ∧
        above ((edgeSquare P a q b).cubeOn up) =
          ((L.refined M).neg (edgeSquare P a q b) == up)) ∨
      ((edgeSquare P a q b).cubeOn up ∈ slab ∧ (edgeSquare P a q (!b)).cubeOn up ∉ slab ∧
        above ((edgeSquare P a q (!b)).cubeOn up) =
          !((L.refined M).neg (edgeSquare P a q b) == up))) :
    (L.split M slab above).Passes S next ⟨_, mem_split_of_mem hf⟩ ⟨_, mem_split_of_mem hf'⟩ ∧
      ∀ hn : edgeSquare P a (!q) (!up) ∈ (L.split M slab above).squares,
        (L.split M slab above).Passes S next ⟨_, mem_split_of_mem hf⟩ ⟨_, hn⟩ := by
  set L' := L.split M slab above with hL'
  set c := (edgeSquare P a q b).cubeOn up with hc
  set c' := (edgeSquare P a q (!b)).cubeOn up with hc'
  set n := edgeSquare P a (!q) (!up) with hn'
  have hnf : n.cubeOn (!b) = c ∧ n.cubeOn b = c' := by
    simp only [hn', hc, hc', cubeOn_edgeSquare]
    cases q <;> cases b <;> simp
  have hnin : n ∈ L'.squares → ¬(c ∈ slab ↔ c' ∈ slab) := fun h hiff => by
    rcases mem_split.1 h with h | h
    · exact hold _ h
    · rw [Ne, decide_eq_decide] at h
      cases b <;> simp only [Bool.not_false, Bool.not_true] at hnf <;> rw [hnf.1, hnf.2] at h
      exacts [h hiff, h hiff.symm]
  -- the values at the edge
  have hval : ∀ (b' : Bool) (h : edgeSquare P a q b' ∈ L'.squares),
      edgeSquare P a q b' ∈ (L.refined M).squares →
      L'.edgeValue ⟨_, h⟩ a (P.normal.translate a) =
        (if (L.refined M).neg (edgeSquare P a q b') then -1 else 1) *
          if q = b' then 1 else -1 := fun b' h h' => by
    rw [edgeValue_edgeSquare, hL', split_neg_of_mem h']
  have hvf := hval b (mem_split_of_mem hf) hf
  have hvf' := hval (!b) (mem_split_of_mem hf') hf'
  rw [hneg] at hvf'
  have hopp : L'.edgeValue ⟨_, mem_split_of_mem hf'⟩ a (P.normal.translate a) =
      -L'.edgeValue ⟨_, mem_split_of_mem hf⟩ a (P.normal.translate a) := by
    rw [hvf, hvf']
    cases q <;> cases b <;> simp
  have hne : L'.edgeValue ⟨_, mem_split_of_mem hf⟩ a (P.normal.translate a) ≠ 0 := by
    rw [hvf]
    cases q <;> cases b <;> split <;> simp
  have hvn : ∀ h : n ∈ L'.squares, L'.edgeValue ⟨n, h⟩ a (P.normal.translate a) =
      -L'.edgeValue ⟨_, mem_split_of_mem hf⟩ a (P.normal.translate a) := fun h => by
    have hs := hnin h
    rw [hvf, edgeValue_edgeSquare, hL', split_neg_of_notMem (hold _)]
    obtain ⟨h₁, h₂⟩ := hnf
    rcases hcond with h | ⟨hcs, hcs', ha⟩ | ⟨hcs, hcs', ha⟩
    · exact absurd h hs
    all_goals
      generalize (L.refined M).neg (edgeSquare P a q b) = m at ha ⊢
      cases b <;> simp only [Bool.not_false, Bool.not_true] at h₁ h₂ <;>
        simp only [← hn', h₁, h₂, hcs, hcs', if_true, if_false, ha] <;>
        cases q <;> cases up <;> cases m <;> decide
  -- nothing else is at the edge
  have hall : ∀ r : L'.squares, L'.edgeValue r a (P.normal.translate a) ≠ 0 →
      (r : Square) = edgeSquare P a q b ∨ (r : Square) = edgeSquare P a q (!b) ∨
        (r : Square) = n := fun r hr => by
    obtain ⟨q', b', he⟩ := exists_edgeSquare (right_ne_zero_of_mul hr)
    rcases Bool.eq_or_eq_not q' q with rfl | rfl
    · rcases Bool.eq_or_eq_not b' b with rfl | rfl
      exacts [.inl he.symm, .inr (.inl he.symm)]
    · rcases Bool.eq_or_eq_not b' (!up) with rfl | rfl
      · exact .inr (.inr he.symm)
      · exfalso
        have hmem : edgeSquare P a (!q) (!!up) ∈ L'.squares := by rw [he]; exact r.2
        rcases mem_split.1 hmem with h | h
        · exact hold _ h
        · have key : ∀ t, (edgeSquare P a (!q) (!!up)).cubeOn t =
              (edgeSquare P a q (!t)).cubeOn (!up) := fun t => by
            simp only [cubeOn_edgeSquare]
            cases q <;> simp
          rw [key, key] at h
          simp [hout] at h
  have halone : ∀ r, L'.edgeValue r a (P.normal.translate a) =
      L'.edgeValue ⟨_, mem_split_of_mem hf⟩ a (P.normal.translate a) →
        r = ⟨_, mem_split_of_mem hf⟩ := fun r hr => by
    rcases hall r (hr.trans_ne hne) with e | e | e
    · exact Subtype.ext e
    · rw [show r = ⟨_, mem_split_of_mem hf'⟩ from Subtype.ext e, hopp] at hr
      omega
    · have hm : n ∈ L'.squares := e ▸ r.2
      rw [show r = ⟨n, hm⟩ from Subtype.ext e, hvn hm] at hr
      omega
  exact ⟨⟨_, _, hcurve, hne, hopp, halone⟩, fun hm => ⟨_, _, hcurve, hne, hvn hm, halone⟩⟩

end Layout

end FloerLinks.Lattice
