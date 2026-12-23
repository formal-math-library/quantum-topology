/-
Lemmas only: who gets each point of a refined edge.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.Doors
import Canon.Lemmas.FloerLinks.Detection.Forest.Transfer

/-!
# The receivers of the points of refined edges

A point within a refined edge off the curve lies in one pair or is next to the end of a mated
edge, so it has one receiver, a square alone with its sign on the edge
(`FloerLinks.Detection.VertexPairing.existsUnique_getsPoint`,
`FloerLinks.Detection.VertexPairing.GetsPoint.isAloneAt`), whichever way the edge is read.  No
square receives at the place of its own door
(`FloerLinks.Detection.VertexPairing.not_gets_doorOffset`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {ι : Type*} {S : Finset Vertex} {next : Equiv.Perm Vertex} {sq : ι → Square}
  {τ : ι → ℤˣ}

namespace VertexPairing

variable (M : VertexPairing S sq τ) (P : TonguePlan S next sq τ) {k m : ℕ} {t r : ι}
  {u v : Vertex}

/-- The square receives the point `m` of the edge. -/
def GetsPoint (k : ℕ) (r : ι) (u v : Vertex) (m : ℕ) : Prop :=
  (M.IsMated u v ∧ (m = 1 ∨ m + 1 = k) ∧ r = M.square u) ∨
    ∃ x, M.IsPairStart k u v x ∧ (m = x ∨ m = x + 1) ∧ M.Gets P k r u v x

/-- **Every point within an edge off the curve has one receiver.** -/
theorem existsUnique_getsPoint (hk : k % 2 = 1) (hk' : 4 ≤ k) (hm : 1 ≤ m) (hm' : m < k)
    (hc : curveChain S next u v = 0) (ht : edgeSign sq τ t u v ≠ 0) :
    ∃! r, M.GetsPoint P k r u v m := by
  by_cases hend : M.IsMated u v ∧ (m = 1 ∨ m + 1 = k)
  · refine ⟨M.square u, .inl ⟨hend.1, hend.2, rfl⟩, fun r hr => ?_⟩
    rcases hr with ⟨-, -, h⟩ | ⟨x, hx, hmx, -⟩
    · exact h
    · rcases hx with ⟨-, h₁, h₂, h₃⟩ | ⟨h₁, -, -⟩
      · omega
      · exact absurd hend.1 h₁
  · obtain ⟨x, ⟨hx, hmx⟩, huniq⟩ :=
      M.existsUnique_isPairStart hk u v hm hm' fun h =>
        ⟨fun e => hend ⟨h, .inl e⟩, fun e => hend ⟨h, .inr e⟩⟩
    obtain ⟨r, hr, hruniq⟩ := M.existsUnique_gets P (x := x) hk' hc ht
    refine ⟨r, .inr ⟨x, hx, hmx, hr⟩, fun r' hr' => ?_⟩
    rcases hr' with ⟨h₁, h₂, -⟩ | ⟨x', hx', hmx', hg⟩
    · exact absurd ⟨h₁, h₂⟩ hend
    · obtain rfl := huniq x' ⟨hx', hmx'⟩
      exact hruniq r' hg

/-- Receivers of points do not depend on the direction of the edge. -/
theorem getsPoint_swap (hk : k % 2 = 1) (hm : m ≤ k) :
    M.GetsPoint P k r v u (k - m) ↔ M.GetsPoint P k r u v m := by
  suffices key : ∀ {u v m}, m ≤ k → M.GetsPoint P k r u v m → M.GetsPoint P k r v u (k - m) from
    ⟨fun h => by simpa [show k - (k - m) = m by omega] using key (Nat.sub_le k m) h, key hm⟩
  rintro u v m hm (⟨hmated, hm₁, rfl⟩ | ⟨x, hx, hmx, hg⟩)
  · exact .inl ⟨M.isMated_comm.1 hmated, by omega, (M.boundary_square_ne_zero hmated).2.symm⟩
  · have hxk : x + 2 ≤ k := by rcases hx with ⟨-, -, -, h⟩ | ⟨-, -, h⟩ <;> omega
    exact .inr ⟨k - 1 - x, M.isPairStart_swap hk hx, by omega, (M.gets_swap P hxk).2 hg⟩

variable [Fintype ι] {lo hi : Vertex} {lev : ι → ℕ}

omit [Fintype ι] in
/-- An edge with an end off the curve is off the curve. -/
theorem curveChain_eq_zero_of_notMem (hS : IsCurve S next) (hu : u ∉ S) :
    curveChain S next u v = 0 := by
  have : ¬(v ∈ S ∧ next v = u) := fun hw => hu (hw.2 ▸ (hS.mem _).1 hw.1)
  simp [curveChain, hu, this]

/-- The square of a vertex is alone with its sign on its sides there. -/
theorem isAloneAt_square (h : IsSampledChain lo hi S next sq τ lev) (hu : u ∉ S)
    (hmem : ∃ x, u ∈ squareVertices (sq x)) (hb : (sq (M.square u)).boundary u v ≠ 0) :
    IsAloneAt sq τ (M.square u) u v := by
  obtain ⟨x, hx⟩ := hmem
  exact h.isAloneAt_of_isFreeAt hu (M.paired x u hx hu).2.2.2.2.isFreeAt
    (mul_ne_zero (Units.ne_zero _) hb)

/-- **A receiver is alone with its sign on the edge, which is off the curve.** -/
theorem Gets.isAloneAt (h : IsSampledChain lo hi S next sq τ lev) {x : ℕ}
    (hg : M.Gets P k r u v x) : curveChain S next u v = 0 ∧ IsAloneAt sq τ r u v := by
  rcases hg with ⟨-, hb, hcase⟩ | ⟨-, ho⟩
  · have hmem : u ∈ squareVertices (sq r) := mem_squareVertices_of_boundary_ne_zero hb
    have hmem' : v ∈ squareVertices (sq r) := mem_squareVertices_of_boundary_ne_zero
      (u := v) (v := u) (by rw [boundary_swap]; exact neg_ne_zero.2 hb)
    rcases hcase with ⟨hm, rfl⟩ | ⟨-, -, hu, rfl⟩ | ⟨-, -, hv, rfl⟩
    · exact ⟨curveChain_eq_zero_of_notMem h.curve hm.2.1,
        M.isAloneAt_square h hm.2.1 ⟨_, hmem⟩ hb⟩
    · exact ⟨curveChain_eq_zero_of_notMem h.curve hu, M.isAloneAt_square h hu ⟨_, hmem⟩ hb⟩
    · refine ⟨?_, IsAloneAt.comm.1 (M.isAloneAt_square h hv ⟨_, hmem'⟩ ?_)⟩
      · rw [curveChain_swap, curveChain_eq_zero_of_notMem h.curve hv, neg_zero]
      · rw [boundary_swap]
        exact neg_ne_zero.2 hb
  · exact P.alone r u v ho

/-- A receiver of a point is alone with its sign on the edge. -/
theorem GetsPoint.isAloneAt (h : IsSampledChain lo hi S next sq τ lev)
    (hg : M.GetsPoint P k r u v m) : curveChain S next u v = 0 ∧ IsAloneAt sq τ r u v := by
  rcases hg with ⟨hm, -, rfl⟩ | ⟨x, -, -, hg⟩
  · obtain ⟨hb, -⟩ := M.boundary_square_ne_zero hm
    exact ⟨curveChain_eq_zero_of_notMem h.curve hm.2.1,
      M.isAloneAt_square h hm.2.1 ⟨_, mem_squareVertices_of_boundary_ne_zero hb⟩ hb⟩
  · exact Gets.isAloneAt M P h hg

/-- **No square receives at the place of its own door.** -/
theorem not_gets_doorOffset (hk : 13 ≤ k) (t : ι) :
    ¬M.Gets P k t (P.doorStart t) (P.doorStop t) (M.doorOffset P k t) := by
  rw [M.gets_iff_of_isDoorPlace (M.isDoorPlace_doorOffset P hk t)]
  intro ho
  by_cases h0 : P.rank t = 0
  · exact (P.curveChain_door_iff t).2 h0 (P.alone _ _ _ ho).1
  · obtain ⟨r, hr, hlt, -⟩ := P.exists_parent_door h0
    obtain ⟨hc, halone⟩ := P.alone _ _ _ ho
    obtain ⟨o, -, huniq⟩ := P.existsUnique_owns t _ _ hc halone.1
    obtain rfl := (huniq r hr).trans (huniq t ho).symm
    exact lt_irrefl _ hlt

end VertexPairing

end FloerLinks.Detection
