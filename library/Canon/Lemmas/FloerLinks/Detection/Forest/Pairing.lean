/-
Lemmas only: who gets the points of a refined edge once the vertices off the curve are paired.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.Plan
import Canon.Lemmas.FloerLinks.Detection.LayerBlocks

/-!
# Paired vertices and the points of refined edges

In a *pairing* (`FloerLinks.Detection.VertexPairing`) every vertex off the curve has a mate
next to it through a square sole free at both.  When the lattice is refined `k` times, `k` odd,
the points `1`, ..., `k - 1` of an edge off the curve are handed out in fixed pairs.  On the edge
between two mates, a *mated* edge, these are the pairs from even places, and the two end points
stay with the mated vertices.  On another edge they are those from odd places.  Four places are
kept for the doors and pushed by the owner of the edge; a first or last pair next to a paired
vertex goes to its square; the others go to the square of the mates or the owner
(`FloerLinks.Detection.VertexPairing.Gets`).

* Every pair has one receiver, a square at the edge, whichever way the edge is read
  (`FloerLinks.Detection.VertexPairing.existsUnique_gets`,
  `FloerLinks.Detection.VertexPairing.gets_swap`).
* Two children at one edge get two doors
  (`FloerLinks.Detection.TonguePlan.card_sharesDoor_le`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {ι : Type*} {S : Finset Vertex} {next : Equiv.Perm Vertex} {sq : ι → Square}
  {τ : ι → ℤˣ}

/-- Every vertex of the squares off the curve has a mate next to it through a square sole free at
both. -/
structure VertexPairing (S : Finset Vertex) (sq : ι → Square) (τ : ι → ℤˣ) where
  /-- The mate of a vertex. -/
  mate : Vertex → Vertex
  /-- The square through which a vertex meets its mate. -/
  square : Vertex → ι
  /-- A vertex off the curve and its mate are joined by a side of their square, free at both. -/
  paired : ∀ t, ∀ v ∈ squareVertices (sq t), v ∉ S →
    mate v ∉ S ∧ mate (mate v) = v ∧ square (mate v) = square v ∧
      (sq (square v)).boundary v (mate v) ≠ 0 ∧ IsSoleFreeAt sq τ (square v) v

namespace VertexPairing

variable (M : VertexPairing S sq τ)

/-- The edge joins two mates. -/
def IsMated (u v : Vertex) : Prop :=
  (∃ t, u ∈ squareVertices (sq t) ∧ v ∈ squareVertices (sq t)) ∧ u ∉ S ∧ v ∉ S ∧ M.mate u = v

/-- The pairs of a refined edge begin at even places on a mated edge and at odd ones otherwise. -/
def IsPairStart (k : ℕ) (u v : Vertex) (x : ℕ) : Prop :=
  (M.IsMated u v ∧ x % 2 = 0 ∧ 2 ≤ x ∧ x + 3 ≤ k) ∨ (¬M.IsMated u v ∧ x % 2 = 1 ∧ x + 2 ≤ k)

/-- The two places kept for doors. -/
def IsDoorPlace (k : ℕ) (u v : Vertex) (x : ℕ) : Prop :=
  (M.IsMated u v ∧ (x = 4 ∨ x + 5 = k)) ∨ (¬M.IsMated u v ∧ (x = 5 ∨ x + 6 = k))

/-- The pair at `x` is asked for: by the square of the mates, or at an end of the edge by the square
of that end. -/
def Claims (k : ℕ) (r : ι) (u v : Vertex) (x : ℕ) : Prop :=
  ¬M.IsDoorPlace k u v x ∧ (sq r).boundary u v ≠ 0 ∧
    ((M.IsMated u v ∧ r = M.square u) ∨
      (¬M.IsMated u v ∧ x = 1 ∧ u ∉ S ∧ r = M.square u) ∨
      (¬M.IsMated u v ∧ x + 2 = k ∧ v ∉ S ∧ r = M.square v))

/-- The square receives the pair at `x`. -/
def Gets (P : TonguePlan S next sq τ) (k : ℕ) (r : ι) (u v : Vertex) (x : ℕ) : Prop :=
  M.Claims k r u v x ∨ ((∀ r', ¬M.Claims k r' u v x) ∧ P.Owns r u v)

/-- Mates both ways. -/
theorem isMated_comm {u v : Vertex} : M.IsMated u v ↔ M.IsMated v u := by
  suffices key : ∀ {u v}, M.IsMated u v → M.IsMated v u from ⟨key, key⟩
  rintro u v ⟨⟨t, hu, hv⟩, huS, hvS, rfl⟩
  exact ⟨⟨t, hv, hu⟩, hvS, huS, (M.paired t u hu huS).2.1⟩

/-- The square of two mates has their edge. -/
theorem boundary_square_ne_zero {u v : Vertex} (h : M.IsMated u v) :
    (sq (M.square u)).boundary u v ≠ 0 ∧ M.square v = M.square u := by
  obtain ⟨⟨t, hu, -⟩, huS, -, rfl⟩ := h
  exact ⟨(M.paired t u hu huS).2.2.2.1, (M.paired t u hu huS).2.2.1⟩

/-- Every point of a refined edge off the mated ends begins or ends just one pair. -/
theorem existsUnique_isPairStart {k m : ℕ} (hk : k % 2 = 1) (u v : Vertex) (hm : 1 ≤ m)
    (hm' : m < k) (hend : M.IsMated u v → m ≠ 1 ∧ m + 1 ≠ k) :
    ∃! x, M.IsPairStart k u v x ∧ (m = x ∨ m = x + 1) := by
  by_cases h : M.IsMated u v
  · obtain ⟨h₁, h₂⟩ := hend h
    simp only [IsPairStart, h, true_and, not_true_eq_false, false_and, or_false]
    exact ⟨if m % 2 = 0 then m else m - 1, by dsimp only; split_ifs <;> omega,
      fun y hy => by split_ifs <;> omega⟩
  · simp only [IsPairStart, h, false_and, false_or, not_false_eq_true, true_and]
    exact ⟨if m % 2 = 1 then m else m - 1, by dsimp only; split_ifs <;> omega,
      fun y hy => by split_ifs <;> omega⟩

/-- Pairs backwards. -/
theorem isPairStart_swap {k x : ℕ} (hk : k % 2 = 1) {u v : Vertex} (h : M.IsPairStart k u v x) :
    M.IsPairStart k v u (k - 1 - x) := by
  rcases h with ⟨hm, h₁, h₂, h₃⟩ | ⟨hm, h₁, h₂⟩
  · exact .inl ⟨M.isMated_comm.1 hm, by omega, by omega, by omega⟩
  · exact .inr ⟨fun e => hm (M.isMated_comm.1 e), by omega, by omega⟩

/-- Places for doors backwards. -/
theorem isDoorPlace_swap {k x : ℕ} (hx : x + 1 ≤ k) {u v : Vertex} :
    M.IsDoorPlace k v u (k - 1 - x) ↔ M.IsDoorPlace k u v x := by
  simp only [IsDoorPlace, M.isMated_comm (u := v) (v := u)]
  refine or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => ?_) <;> omega

/-- The places for doors begin pairs. -/
theorem isPairStart_of_isDoorPlace {k x : ℕ} (hk : k % 2 = 1) (hk' : 13 ≤ k) {u v : Vertex}
    (h : M.IsDoorPlace k u v x) : M.IsPairStart k u v x := by
  rcases h with ⟨hm, h₁⟩ | ⟨hm, h₁⟩
  · exact .inl ⟨hm, by omega, by omega, by omega⟩
  · exact .inr ⟨hm, by omega, by omega⟩

/-- At a place for a door the owner receives. -/
theorem gets_iff_of_isDoorPlace {P : TonguePlan S next sq τ} {k x : ℕ} {r : ι} {u v : Vertex}
    (h : M.IsDoorPlace k u v x) : M.Gets P k r u v x ↔ P.Owns r u v := by
  simp [Gets, Claims, h]

/-- At the end of a side of the square of a vertex this square receives. -/
theorem gets_square {P : TonguePlan S next sq τ} {k : ℕ} (hk : 8 ≤ k) {u v : Vertex}
    (hu : u ∉ S) (hm : ¬M.IsMated u v) (hb : (sq (M.square u)).boundary u v ≠ 0) :
    M.Gets P k (M.square u) u v 1 :=
  .inl ⟨by simp [IsDoorPlace, hm]; omega, hb, .inr (.inl ⟨hm, rfl, hu, rfl⟩)⟩

/-- The square of two mates receives on their edge away from the doors. -/
theorem gets_square_of_isMated {P : TonguePlan S next sq τ} {k x : ℕ} {u v : Vertex}
    (hm : M.IsMated u v) (hx : ¬M.IsDoorPlace k u v x) : M.Gets P k (M.square u) u v x :=
  .inl ⟨hx, (M.boundary_square_ne_zero hm).1, .inl ⟨hm, rfl⟩⟩

/-- A pair is asked for by one square. -/
theorem Claims.eq {k x : ℕ} (hk : 4 ≤ k) {r r' : ι} {u v : Vertex}
    (h : M.Claims k r u v x) (h' : M.Claims k r' u v x) : r = r' := by
  obtain ⟨-, -, ⟨hm, rfl⟩ | ⟨hm, rfl, -, rfl⟩ | ⟨hm, hx, -, rfl⟩⟩ := h <;>
    obtain ⟨-, -, ⟨hm', rfl⟩ | ⟨hm', hx', -, rfl⟩ | ⟨hm', hx', -, rfl⟩⟩ := h' <;>
    first | rfl | contradiction | omega

/-- **Every pair has one receiver.** -/
theorem existsUnique_gets (P : TonguePlan S next sq τ) {k x : ℕ} (hk : 4 ≤ k) {t : ι}
    {u v : Vertex} (hc : curveChain S next u v = 0) (ht : edgeSign sq τ t u v ≠ 0) :
    ∃! r, M.Gets P k r u v x := by
  by_cases hex : ∃ r, M.Claims k r u v x
  · obtain ⟨r, hr⟩ := hex
    exact ⟨r, .inl hr, fun r' hr' => hr'.elim (fun h => Claims.eq M hk h hr)
      fun h => absurd hr (h.1 r)⟩
  · push Not at hex
    obtain ⟨r, hr, huniq⟩ := P.existsUnique_owns t u v hc ht
    exact ⟨r, .inr ⟨hex, hr⟩, fun r' hr' => hr'.elim (fun h => absurd h (hex r'))
      fun h => huniq r' h.2⟩

/-- The receiver has the edge. -/
theorem Gets.edgeSign_ne_zero {P : TonguePlan S next sq τ} {k x : ℕ} {r : ι} {u v : Vertex}
    (h : M.Gets P k r u v x) : edgeSign sq τ r u v ≠ 0 := by
  rcases h with ⟨-, hb, -⟩ | ⟨-, h⟩
  · exact mul_ne_zero (Units.ne_zero _) hb
  · exact (P.alone r u v h).2.1

/-- **Receivers do not depend on the direction of the edge.** -/
theorem gets_swap (P : TonguePlan S next sq τ) {k x : ℕ} (hx : x + 2 ≤ k) {r : ι}
    {u v : Vertex} : M.Gets P k r v u (k - 1 - x) ↔ M.Gets P k r u v x := by
  have hclaims : ∀ r, M.Claims k r v u (k - 1 - x) ↔ M.Claims k r u v x := by
    intro r
    simp only [Claims, M.isDoorPlace_swap (show x + 1 ≤ k by omega),
      show (sq r).boundary v u = -(sq r).boundary u v from boundary_swap _ _ _, neg_ne_zero,
      M.isMated_comm (u := v) (v := u)]
    refine and_congr_right fun _ => and_congr_right fun _ => or_congr ?_ ?_
    · exact and_congr_right fun hm => by rw [(M.boundary_square_ne_zero hm).2]
    · rw [show k - 1 - x = 1 ↔ x + 2 = k by omega, show k - 1 - x + 2 = k ↔ x = 1 by omega,
        or_comm]
  simp only [Gets, hclaims, P.owns_comm r v u]

end VertexPairing

namespace TonguePlan

variable (P : TonguePlan S next sq τ)

/-- The door begins here when the square runs along it. -/
noncomputable def doorStart (t : ι) : Vertex :=
  if edgeSign sq τ t (P.start t) (P.stop t) = 1 then P.start t else P.stop t

/-- The door ends here when the square runs along it. -/
noncomputable def doorStop (t : ι) : Vertex :=
  if edgeSign sq τ t (P.start t) (P.stop t) = 1 then P.stop t else P.start t

/-- The square runs along its door. -/
theorem edgeSign_door (t : ι) : edgeSign sq τ t (P.doorStart t) (P.doorStop t) = 1 := by
  rcases edgeSign_cases (sq := sq) (τ := τ) t (P.start t) (P.stop t) with h | h | h
  · exact absurd h (P.door_ne_zero t)
  · simp [doorStart, doorStop, h]
  · simp [doorStart, doorStop, h, edgeSign_swap t (P.start t) (P.stop t)]

/-- The doors on the curve are those of rank zero. -/
theorem curveChain_door_iff (t : ι) :
    curveChain S next (P.doorStart t) (P.doorStop t) ≠ 0 ↔ P.rank t = 0 := by
  rw [← P.root_iff]
  unfold doorStart doorStop
  split_ifs <;> simp [curveChain_swap S next (P.start t) (P.stop t)]

/-- A door off the curve is entered from its owner, of lower rank, running against the square. -/
theorem exists_parent_door {t : ι} (h : P.rank t ≠ 0) :
    ∃ r, P.Owns r (P.doorStart t) (P.doorStop t) ∧ P.rank r < P.rank t ∧
      edgeSign sq τ r (P.doorStart t) (P.doorStop t) = -1 := by
  obtain ⟨r, ho, hlt, he⟩ := P.parent t h
  refine ⟨r, ?_, hlt, ?_⟩ <;> unfold doorStart doorStop <;> split_ifs with hs
  · exact ho
  · exact (P.owns_comm _ _ _).1 ho
  · omega
  · rcases edgeSign_cases (sq := sq) (τ := τ) t (P.start t) (P.stop t) with e | e | e
    · exact absurd e (P.door_ne_zero t)
    · exact absurd e hs
    · rw [edgeSign_swap]
      omega

variable [Fintype ι] {lo hi : Vertex} {lev : ι → ℕ}

open Classical in
/-- **At most two squares share a door.** -/
theorem card_sharesDoor_le (h : IsSampledChain lo hi S next sq τ lev) (t : ι) :
    (Finset.univ.filter fun t' =>
      P.doorStart t' = P.doorStart t ∧ P.doorStop t' = P.doorStop t).card ≤ 2 := by
  have hsign : ∀ t', P.doorStart t' = P.doorStart t ∧ P.doorStop t' = P.doorStop t →
      edgeSign sq τ t' (P.doorStart t) (P.doorStop t) = 1 := fun t' ht' => by
    simpa only [ht'.1, ht'.2] using P.edgeSign_door t'
  suffices key : ∃ r r', ∀ e, edgeSign sq τ e (P.doorStart t) (P.doorStop t) = 1 →
      e = r ∨ e = r' by
    obtain ⟨r, r', hr⟩ := key
    refine (Finset.card_le_card (t := {r, r'}) fun e he => ?_).trans Finset.card_le_two
    simpa using hr e (hsign e (Finset.mem_filter.1 he).2)
  by_cases hc : curveChain S next (P.doorStart t) (P.doorStop t) = 0
  · obtain ⟨r, r', -, hr, hr', hothers⟩ :=
      h.edges _ _ t hc (by rw [P.edgeSign_door]; norm_num)
    obtain ⟨p, -, -, hp⟩ := P.exists_parent_door fun e => (P.curveChain_door_iff t).2 e hc
    by_cases hpr : p = r ∨ p = r'
    · by_cases hex : ∃ e, edgeSign sq τ e (P.doorStart t) (P.doorStop t) = 1 ∧ e ≠ r ∧ e ≠ r'
      · obtain ⟨e, he, her, her'⟩ := hex
        have hall := (hothers e (by rw [he]; norm_num) her her').2
        refine ⟨if p = r then r' else r, e, fun x hx => ?_⟩
        have hxp : x ≠ p := fun e' => by rw [e', hp] at hx; norm_num at hx
        rcases hall x (by rw [hx]; norm_num) with rfl | rfl | rfl <;> rcases hpr with rfl | rfl <;>
          simp_all
      · push Not at hex
        exact ⟨r, r', fun x hx => or_iff_not_imp_left.2 (hex x hx)⟩
    · push Not at hpr
      have hall := (hothers p (by rw [hp]; norm_num) hpr.1 hpr.2).2
      refine ⟨r, r', fun x hx => ?_⟩
      rcases hall x (by rw [hx]; norm_num) with rfl | rfl | rfl
      exacts [.inl rfl, .inr rfl, by rw [hp] at hx; norm_num at hx]
  · obtain ⟨t₀, t₁, -, -, -, -, hall⟩ := h.knot _ _ hc
    exact ⟨t₀, t₁, fun e he => hall e (by rw [he]; norm_num)⟩

end TonguePlan

end FloerLinks.Detection
