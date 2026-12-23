/-
Lemmas only: several bumps apart from one another keep a chain sampled.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.BumpExact
import Canon.Lemmas.FloerLinks.Detection.Balance.BumpVertices

/-!
# Several bumps at once

Flat spots whose blocks have no corner in common stay flat when one of them is bumped, so they
can all be bumped (`FloerLinks.Detection.IsSampledChain.exists_bumps`).  In the bumped squares
(`FloerLinks.Detection.IsBumped`, the count of the first level unchanged) the middles of the spots are gone, the corners above have
come, every square at a block is sole free there, neighbours at a block have a square with their
edge and everything away from the blocks is as before.
-/

open Grid.Cubical

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace)

/-- The corners of the block of a spot on a side. -/
def blockCorners (q : Square × Bool) : Finset Vertex :=
  cubeVertices (bumpCubes q.1 q.2)

variable {X X' : Finset Square} {τ τ' : Square → ℤˣ} {lev lev' : Square → ℕ}
  {L : List (Square × Bool)} {s₀ : Square} {up n : Bool} {m : ℕ}

/-- The squares `X'` come from `X` by bumps on the spots of `L`. -/
structure IsBumped (X : Finset Square) (τ : Square → ℤˣ) (lev : Square → ℕ)
    (L : List (Square × Bool)) (X' : Finset Square) (τ' : Square → ℤˣ) (lev' : Square → ℕ) :
    Prop where
  /-- The squares not inside one block do not change. -/
  same : ∀ s, (∀ q ∈ L, ¬squareVertices s ⊆ blockCorners q) →
    (s ∈ X' ↔ s ∈ X) ∧ (s ∈ X → τ' s = τ s ∧ lev' s = lev s)
  /-- The middles of the spots go, the other corners of the blocks are on squares. -/
  vertices : ∀ v, v ∈ X'.biUnion squareVertices ↔
    (v ∈ X.biUnion squareVertices ∨ ∃ q ∈ L, v ∈ blockCorners q) ∧
      ∀ q ∈ L, v ≠ bumpPoint q.1 q.2 1 1 false
  /-- Every square at a block is sole free there. -/
  soleFree : ∀ t : X', ∀ v ∈ squareVertices t.1, (∃ q ∈ L, v ∈ blockCorners q) →
    IsSoleFreeAt (Subtype.val : X' → Square) (fun t => τ' t.1) t v
  /-- New neighbours at a block have a square with their edge. -/
  neighbours : ∀ q ∈ L, ∀ v ∈ blockCorners q, ∀ w ∈ blockCorners q,
    v ≠ bumpPoint q.1 q.2 1 1 false → w ≠ bumpPoint q.1 q.2 1 1 false → Adjacent v w →
      ∃ t : X', (t.1).boundary v w ≠ 0

/-- At a vertex off the blocks nothing changes. -/
theorem IsBumped.same_at (h : IsBumped X τ lev L X' τ' lev') {v : Vertex}
    (hv : ∀ q ∈ L, v ∉ blockCorners q) {s : Square} (hvs : v ∈ squareVertices s) :
    (s ∈ X' ↔ s ∈ X) ∧ (s ∈ X → τ' s = τ s ∧ lev' s = lev s) :=
  h.same s fun q hq hsub => hv q hq (hsub hvs)

/-- Squares not inside a block are as before its bump. -/
theorem cubeMove_bump_same {s : Square} (hs : ¬squareVertices s ⊆ blockCorners (s₀, up)) :
    (s ∈ cubeMove X lev m (bumpCubes s₀ up) ↔ s ∈ X) ∧
      (s ∈ X → moveSign X τ (bumpCubes s₀ up) (decide (up = n)) s = τ s ∧
        moveLevel X lev m s = lev s) :=
  ⟨mem_cubeMove_of_notMem fun h => hs (squareVertices_subset_cubeVertices h),
    fun hs => ⟨by simp [moveSign, hs], by simp [moveLevel, hs]⟩⟩

/-- A flat spot apart from a bump stays flat. -/
theorem IsFlatSpot.cubeMove_of_disjoint {s₁ : Square} {up₁ n₁ : Bool} {m₁ : ℕ}
    (h : IsFlatSpot X τ lev s₁ up₁ n₁ m₁)
    (hdis : Disjoint (blockCorners (s₀, up)) (blockCorners (s₁, up₁))) :
    IsFlatSpot (cubeMove X lev m (bumpCubes s₀ up))
      (moveSign X τ (bumpCubes s₀ up) (decide (up = n))) (moveLevel X lev m) s₁ up₁ n₁ m₁ := by
  intro s hs
  obtain ⟨v, hv, hvs⟩ := hs
  obtain ⟨hiff, heq⟩ := cubeMove_bump_same (τ := τ) (n := n) (lev := lev) (m := m) (X := X)
    fun hsub => Finset.disjoint_right.1 hdis hv (hsub hvs)
  obtain ⟨h₁, h₂⟩ := h s ⟨v, hv, hvs⟩
  refine ⟨hiff.trans h₁, fun hmv => ?_⟩
  have hX := hiff.1 hmv
  rw [(heq hX).1, (heq hX).2]
  exact h₂ hX

variable {lo hi : Vertex} {S : Finset Vertex} {next : Equiv.Perm Vertex}

open Classical in
/-- **Bumps apart from one another keep a chain sampled.** -/
theorem IsSampledChain.exists_bumps :
    ∀ {L : List (Square × Bool)} {X : Finset Square} {τ : Square → ℤˣ} {lev : Square → ℕ},
      IsSampledChain lo hi S next (Subtype.val : X → Square) (fun t => τ t.1)
        (fun t => lev t.1) →
      (∀ q ∈ L, ∃ n m, IsFlatSpot X τ lev q.1 q.2 n m) →
      L.Pairwise (fun q q' => Disjoint (blockCorners q) (blockCorners q')) →
      (∀ q ∈ L, ∀ v ∈ blockCorners q, v ∉ S ∧ ∀ o, IsBoxCube lo hi (Lattice.octantCube v o)) →
        ∃ (X' : Finset Square) (τ' : Square → ℤˣ) (lev' : Square → ℕ),
          IsSampledChain lo hi S next (Subtype.val : X' → Square) (fun t => τ' t.1)
            (fun t => lev' t.1) ∧ IsBumped X τ lev L X' τ' lev' ∧
            firstLevelCount S (Subtype.val : X' → Square) (fun t => lev' t.1) =
              firstLevelCount S (Subtype.val : X → Square) fun t => lev t.1
  | [], X, τ, lev, h, _, _, _ => ⟨X, τ, lev, h, .intro
      { same := fun _ _ => ⟨Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩
        vertices := fun v => by simp
        soleFree := fun _ _ _ hq => by simp at hq
        neighbours := fun q hq => by simp at hq } rfl⟩
  | (s₀, up) :: L, X, τ, lev, h, hflat, hapart, hgood => by
    obtain ⟨n, m, hspot⟩ := hflat _ List.mem_cons_self
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.1 hapart
    obtain ⟨hS, hroom⟩ : (∀ v ∈ cubeVertices (bumpCubes s₀ up), v ∉ S) ∧
        ∀ v ∈ cubeVertices (bumpCubes s₀ up), ∀ o, IsBoxCube lo hi (Lattice.octantCube v o) :=
      ⟨fun v hv => (hgood _ List.mem_cons_self v hv).1,
        fun v hv => (hgood _ List.mem_cons_self v hv).2⟩
    obtain ⟨X', τ', lev', h', hb, hcount⟩ := exists_bumps (L := L) (h.bump_of_flat hspot hS hroom)
      (fun q hq => by
        obtain ⟨n', m', hq'⟩ := hflat q (List.mem_cons_of_mem _ hq)
        exact ⟨n', m', hq'.cubeMove_of_disjoint (hhead q hq)⟩)
      htail fun q hq => hgood q (List.mem_cons_of_mem _ hq)
    set X₁ := cubeMove X lev m (bumpCubes s₀ up)
    set τ₁ := moveSign X τ (bumpCubes s₀ up) (decide (up = n))
    set lev₁ := moveLevel X lev m
    have hoff : ∀ {v : Vertex}, v ∈ blockCorners (s₀, up) → ∀ q ∈ L, v ∉ blockCorners q :=
      fun hv q hq => Finset.disjoint_left.1 (hhead q hq) hv
    have hcorner : ∀ {v : Vertex}, v ∈ blockCorners (s₀, up) → ∀ o p,
        (octantFace v o p ∈ X' ↔ octantFace v o p ∈ X₁) ∧
          (octantFace v o p ∈ X₁ → τ' (octantFace v o p) = τ₁ (octantFace v o p)) :=
      fun {v} hv o p =>
        ⟨(hb.same_at (hoff hv) (squareVertices_octantFace v o p)).1,
          fun hs => ((hb.same_at (hoff hv) (squareVertices_octantFace v o p)).2 hs).1⟩
    refine ⟨X', τ', lev', h', ⟨fun s hs => ?_, fun v => ?_, fun t v hvt hv => ?_,
      fun q hq v hv w hw hne hne' hadj => ?_⟩, hcount.trans (hspot.firstLevelCount_cubeMove S)⟩
    · obtain ⟨h₁, h₂⟩ := hb.same s fun q hq => hs q (List.mem_cons_of_mem _ hq)
      obtain ⟨g₁, g₂⟩ := cubeMove_bump_same (τ := τ) (n := n) (lev := lev) (m := m) (X := X)
        (hs _ List.mem_cons_self)
      refine ⟨h₁.trans g₁, fun hX => ?_⟩
      rw [(h₂ (g₁.2 hX)).1, (h₂ (g₁.2 hX)).2]
      exact g₂ hX
    · rw [hb.vertices v]
      by_cases hv : v ∈ blockCorners (s₀, up)
      · obtain ⟨i, j, off, hi, hj, rfl⟩ := exists_bumpPoint hv
        have hnot : ¬∃ q ∈ L, bumpPoint s₀ up i j off ∈ blockCorners q :=
          fun ⟨q, hq, hvq⟩ => hoff hv q hq hvq
        have hmid : ∀ q ∈ L, bumpPoint s₀ up i j off ≠ bumpPoint q.1 q.2 1 1 false :=
          fun q hq e => hoff hv q hq (e ▸ bumpPoint_mem (by omega) (by omega) false)
        rw [or_iff_left hnot, and_iff_left hmid,
          show bumpPoint s₀ up i j off ∈ X₁.biUnion squareVertices ↔ _ from
            hspot.mem_vertices_cubeMove_iff hi hj]
        simp only [List.mem_cons, forall_eq_or_imp]
        refine ⟨fun hne => ⟨.inr ⟨_, .inl rfl, hv⟩, fun e => hne ?_, hmid⟩,
          fun ⟨_, hne, _⟩ he => hne ?_⟩
        · exact bumpPoint_injective e
        · rw [he.1, he.2.1, he.2.2]
      · have e : v ∈ X₁.biUnion squareVertices ↔ v ∈ X.biUnion squareVertices :=
          mem_vertices_cubeMove hv
        simp only [e, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp, hv, false_or]
        have hne : v ≠ bumpPoint s₀ up 1 1 false := fun eq =>
          hv (eq ▸ bumpPoint_mem (by omega) (by omega) false)
        exact and_congr_right fun _ => (and_iff_right hne).symm
    · by_cases hv₀ : v ∈ blockCorners (s₀, up)
      · obtain ⟨hcol, hc⟩ := hspot.isCutAt hv₀
        have ht₁ : t.1 ∈ X₁ := (hb.same_at (hoff hv₀) hvt).1.1 t.2
        exact (hc.isSoleFreeAt hcol ⟨t.1, ht₁⟩ hvt).of_same (hcorner hv₀) rfl
      · obtain ⟨q, hq, hvq⟩ := hv
        rcases List.mem_cons.1 hq with rfl | hq
        · exact absurd hvq hv₀
        · exact hb.soleFree t v hvt ⟨q, hq, hvq⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · obtain ⟨t, ht, -, -⟩ := hspot.exists_square_of_adjacent hv hw hne hne' hadj
        exact ⟨⟨t.1, (hb.same_at (hoff hv)
          (mem_squareVertices_of_boundary_ne_zero ht)).1.2 t.2⟩, ht⟩
      · exact hb.neighbours q hq v hv w hw hne hne' hadj

end FloerLinks.Detection
