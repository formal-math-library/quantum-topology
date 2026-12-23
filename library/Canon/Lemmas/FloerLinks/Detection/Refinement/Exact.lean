/-
Lemmas only: subdivided sheets keep exactness.
-/
import Canon.Lemmas.FloerLinks.Detection.Refinement.Fields
import Canon.Lemmas.FloerLinks.Detection.Refinement.OctantPotential
import Canon.Lemmas.FloerLinks.Detection.Tongue.FlipExact
import Mathlib.Analysis.Convex.Contractible

/-!
# Exactness after refinement

A function on the fine squares that is a coboundary round every odd fine vertex is the change of
a potential inside each coarse cube and, this taken away, constant on the squares subdividing one
coarse square.  The constants are a coboundary round every odd coarse vertex: for an odd factor
its image is odd, and for an even one the six edges there have odd points, which suffices when
the negative faces of each sector are chained by edges.  So exact sheets stay exact.

## Main results

* `FloerLinks.Detection.isCubeExact_subsheets`: refinement keeps exactness.
-/

open Grid.Cubical

namespace FloerLinks.Detection

open FloerLinks.Lattice (subsheets IsSubsquare coarseCube coordinate octantFace octantCube
  IsExposed SameSector IsAcuteAt IsNegConnectedAt edgeEnd SolvesAt)

variable {k : ℕ} {lo hi : Vertex} {sheets : Set Square} {neg neg' : Square → Bool}
  {A : Square → ℚ}

/-- **A box without sheets is exact.** -/
theorem exists_boxPotential {lo' hi' : Vertex} {sheets' : Set Square}
    (hinside : ∀ s : Square, s.IsInner lo' hi' → s.IsInner lo hi ∧ s ∉ sheets')
    (hA : ∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
      IsCubeCoboundary lo hi sheets' neg' A u fun s => s.IsRowEnd b) :
    ∃ g : Vertex → ℚ, ∀ s : Square, s.IsInner lo' hi' →
      A s = g (s.cubeOn true) - g (s.cubeOn false) := by
  have hcut : cutSpace lo' hi' ∅ = Set.Ioo (lo'.x : ℝ) hi'.x ×ˢ
      (Set.Ioo (lo'.y : ℝ) hi'.y ×ˢ Set.Ioo (lo'.z : ℝ) hi'.z) := by simp [cutSpace]
  have hconv : Convex ℝ (cutSpace lo' hi' ∅) := by
    rw [hcut]
    exact (convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))
  obtain ⟨G, hG⟩ := exists_isCubeCoboundary_of_simplyConnected (sheets := (∅ : Set Square))
    (neg := neg') (A := A) (fun c hc => by
      have hmem := centre_mem_cutSpace (sheets := (∅ : Set Square)) hc
      rw [regionOf, hconv.isPreconnected.connectedComponentIn hmem]
      have := hconv.contractibleSpace ⟨_, hmem⟩
      infer_instance)
    (fun s hs => hs.elim)
    (fun b hb => by
      obtain ⟨u, hu⟩ := hA b hb
      exact ⟨u, fun s hs hp => ⟨fun _ => (hu s (hinside s hs).1 hp).1 (hinside s hs).2,
        fun h => h.elim⟩⟩)
  exact ⟨G, fun s hs => (hG s hs trivial).1 (Set.notMem_empty s)⟩

/-- A subdividing square is inner exactly when its square is. -/
theorem isInner_scaled_iff (hk : 0 < k) {s s' : Square} (h : IsSubsquare k s s') :
    s'.IsInner (scaled k lo) (scaled k hi) ↔ s.IsInner lo hi :=
  forall_congr' fun up => by rw [isBoxCube_scaled_iff hk, h.coarseCube_cubeOn hk up]

/-- A square inside a coarse cube subdivides none. -/
theorem notMem_subsheets_of_coarseCube_eq (hk : 0 < k) {s' : Square}
    (h : coarseCube k (s'.cubeOn true) = coarseCube k (s'.cubeOn false)) :
    s' ∉ subsheets k sheets := by
  rintro ⟨s, -, hs⟩
  exact Lattice.cubeOn_true_ne_false s (by
    rw [← hs.coarseCube_cubeOn hk, ← hs.coarseCube_cubeOn hk, h])

/-- A potential inside the coarse cubes. -/
theorem exists_innerPotential (hk : 0 < k)
    (hA : ∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
      IsCubeCoboundary (scaled k lo) (scaled k hi) (subsheets k sheets) neg' A u
        fun s => s.IsRowEnd b) :
    ∃ G₀ : Vertex → ℚ, ∀ s' : Square, s'.IsInner (scaled k lo) (scaled k hi) →
      coarseCube k (s'.cubeOn true) = coarseCube k (s'.cubeOn false) →
        A s' = G₀ (s'.cubeOn true) - G₀ (s'.cubeOn false) := by
  have h₁ : ∀ C : Vertex, IsBoxCube lo hi C → ∃ g : Vertex → ℚ, ∀ s' : Square,
      s'.IsInner (scaled k C) (scaled k ⟨C.x + 1, C.y + 1, C.z + 1⟩) →
        A s' = g (s'.cubeOn true) - g (s'.cubeOn false) := fun C hC => by
    refine exists_boxPotential (fun s hs => ?_) hA
    have e : ∀ up, coarseCube k (s.cubeOn up) = C := fun up => by
      have := (isBoxCube_scaled_iff hk).1 (hs up)
      simp only [IsBoxCube] at this
      exact Vertex.ext (by omega) (by omega) (by omega)
    exact ⟨fun up => (isBoxCube_scaled_iff hk).2 (e up ▸ hC),
      notMem_subsheets_of_coarseCube_eq hk ((e true).trans (e false).symm)⟩
  choose! g hg using h₁
  refine ⟨fun c => g (coarseCube k c) c, fun s' hs' he => ?_⟩
  show A s' = g (coarseCube k (s'.cubeOn true)) _ - g (coarseCube k (s'.cubeOn false)) _
  rw [← he]
  refine hg _ ((isBoxCube_scaled_iff hk).1 (hs' true)) s' fun up => ?_
  rw [isBoxCube_scaled_iff hk]
  have e : coarseCube k (s'.cubeOn up) = coarseCube k (s'.cubeOn true) := by
    cases up <;> first | rfl | exact he.symm
  rw [e]
  simp only [IsBoxCube]
  omega

open Classical in
/-- The part of a function on the fine squares that a potential inside the cubes leaves. -/
noncomputable def remainder (sheets' : Set Square) (neg' : Square → Bool) (A : Square → ℚ)
    (G₀ : Vertex → ℚ) (s : Square) : ℚ :=
  if s ∈ sheets' then A s - G₀ (s.cubeOn (neg' s))
  else A s - (G₀ (s.cubeOn true) - G₀ (s.cubeOn false))

/-- Squares one step apart in their plane have an odd vertex in common. -/
theorem exists_odd_common {s₁ s₂ : Square} {r : Plane} (hr : r ≠ s₁.plane)
    (hp : s₂.plane = s₁.plane) (hb : s₂.base = r.normal.translate s₁.base) :
    ∃ b : Vertex, b.level % 2 = 1 ∧ s₁.IsRowEnd b ∧ s₂.IsRowEnd b := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s₁
  obtain ⟨b₂, p₂⟩ := s₂
  simp only at hp hb hr
  subst hp hb
  obtain ⟨q, hq⟩ : ∃ q : Plane, q ≠ r ∧ q ≠ p₂ := by
    cases r <;> cases p₂ <;>
      first | exact absurd rfl hr | exact ⟨.xy, by decide, by decide⟩ |
        exact ⟨.xz, by decide, by decide⟩ | exact ⟨.yz, by decide, by decide⟩
  set w := r.normal.translate (⟨x, y, z⟩ : Vertex) with hw
  refine ⟨if w.level % 2 = 1 then w else q.normal.translate w, ?_, ?_, ?_⟩
  · split_ifs with h
    · exact h
    · cases q <;> simp [Vertex.level, Vertex.translate, Plane.normal] at h ⊢ <;> omega
  all_goals
    refine Square.isRowEnd_of_vertex _ ?_ ?_
    · split_ifs with h
      · exact h
      · cases q <;> simp [Vertex.level, Vertex.translate, Plane.normal] at h ⊢ <;> omega
    · obtain ⟨hqr, hqp⟩ := hq
      rw [hw]
      cases r <;> cases p₂ <;> cases q <;> simp at hr hqr hqp <;> split_ifs <;>
        simp [Square.top, Square.middle₁, Square.middle₂, Vertex.translate, Plane.normal]

/-- **The remainder is constant along a step inside a coarse square.** -/
theorem remainder_eq_of_step (hk : 0 < k) {G₀ : Vertex → ℚ}
    (hG₀ : ∀ s' : Square, s'.IsInner (scaled k lo) (scaled k hi) →
      coarseCube k (s'.cubeOn true) = coarseCube k (s'.cubeOn false) →
        A s' = G₀ (s'.cubeOn true) - G₀ (s'.cubeOn false))
    (hA : ∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
      IsCubeCoboundary (scaled k lo) (scaled k hi) (subsheets k sheets) neg' A u
        fun s => s.IsRowEnd b)
    (hneg : ∀ s ∈ sheets, ∀ s', IsSubsquare k s s' → neg' s' = neg s)
    {s s₁ s₂ : Square} (hs : s.IsInner lo hi) (h₁ : IsSubsquare k s s₁) (h₂ : IsSubsquare k s s₂)
    {r : Plane} (hr : r ≠ s.plane) (hb : s₂.base = r.normal.translate s₁.base) :
    remainder (subsheets k sheets) neg' A G₀ s₁ = remainder (subsheets k sheets) neg' A G₀ s₂ := by
  obtain ⟨b, hodd, he₁, he₂⟩ := exists_odd_common (h₁.1.symm ▸ hr) (h₂.1.trans h₁.1.symm) hb
  obtain ⟨u, hu⟩ := hA b hodd
  have hi₁ := (isInner_scaled_iff hk h₁).2 hs
  have hi₂ := (isInner_scaled_iff hk h₂).2 hs
  have hstep : ∀ up, u (s₁.cubeOn up) - G₀ (s₁.cubeOn up) =
      u (s₂.cubeOn up) - G₀ (s₂.cubeOn up) := fun up => by
    set w : Square := ⟨s₂.cubeOn up, r⟩ with hw
    have hwt : w.cubeOn true = s₂.cubeOn up := by simp [hw, Square.cubeOn]
    have hwf : w.cubeOn false = s₁.cubeOn up := by
      obtain ⟨⟨x, y, z⟩, p⟩ := s₁
      obtain ⟨b₂, p₂⟩ := s₂
      obtain rfl : p = p₂ := h₁.1.trans h₂.1.symm
      simp only at hb
      subst hb
      cases r <;> cases p <;> cases up <;>
        simp [hw, Square.cubeOn, Plane.normal, Vertex.translate]
    have hinner : w.IsInner (scaled k lo) (scaled k hi) := fun i => by
      cases i
      exacts [hwf ▸ hi₁ up, hwt ▸ hi₂ up]
    have hsame : coarseCube k (w.cubeOn true) = coarseCube k (w.cubeOn false) := by
      rw [hwt, hwf, h₁.coarseCube_cubeOn hk, h₂.coarseCube_cubeOn hk]
    have hend : w.IsRowEnd b := Square.isRowEnd_of_vertex _ hodd (Square.vertex_of_hasCorner _
      (hwt ▸ s₂.hasCorner_cubeOn up he₂) (hwf ▸ s₁.hasCorner_cubeOn up he₁))
    have e₁ := (hu w hinner hend).1 (notMem_subsheets_of_coarseCube_eq hk hsame)
    have e₂ := hG₀ w hinner hsame
    rw [hwt, hwf] at e₁ e₂
    linarith
  by_cases hm : s ∈ sheets
  · have m₁ : s₁ ∈ subsheets k sheets := ⟨s, hm, h₁⟩
    have m₂ : s₂ ∈ subsheets k sheets := ⟨s, hm, h₂⟩
    rw [remainder, remainder, if_pos m₁, if_pos m₂, (hu s₁ hi₁ he₁).2 m₁, (hu s₂ hi₂ he₂).2 m₂,
      hneg s hm s₁ h₁, hneg s hm s₂ h₂]
    exact hstep _
  · have m₁ : s₁ ∉ subsheets k sheets := fun ⟨t, ht, h⟩ => hm (h₁.eq hk h ▸ ht)
    have m₂ : s₂ ∉ subsheets k sheets := fun ⟨t, ht, h⟩ => hm (h₂.eq hk h ▸ ht)
    rw [remainder, remainder, if_neg m₁, if_neg m₂, (hu s₁ hi₁ he₁).1 m₁, (hu s₂ hi₂ he₂).1 m₂]
    linarith [hstep true, hstep false]

/-- **The remainder is constant on a coarse square.** -/
theorem remainder_eq (hk : 0 < k) {G₀ : Vertex → ℚ}
    (hG₀ : ∀ s' : Square, s'.IsInner (scaled k lo) (scaled k hi) →
      coarseCube k (s'.cubeOn true) = coarseCube k (s'.cubeOn false) →
        A s' = G₀ (s'.cubeOn true) - G₀ (s'.cubeOn false))
    (hA : ∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
      IsCubeCoboundary (scaled k lo) (scaled k hi) (subsheets k sheets) neg' A u
        fun s => s.IsRowEnd b)
    (hneg : ∀ s ∈ sheets, ∀ s', IsSubsquare k s s' → neg' s' = neg s)
    {s s' : Square} (hs : s.IsInner lo hi) (h : IsSubsquare k s s') :
    remainder (subsheets k sheets) neg' A G₀ s' =
      remainder (subsheets k sheets) neg' A G₀ ⟨scaled k s.base, s.plane⟩ := by
  obtain ⟨i, j, rfl⟩ := exists_refinedSquare_eq hk (sq := fun _ : Unit => s) (t := ()) h
  set f : Fin k → Fin k → ℚ := fun i j =>
    remainder (subsheets k sheets) neg' A G₀ (refinedSquare k (fun _ : Unit => s) ((), i, j))
  have hsub : ∀ i j : Fin k, IsSubsquare k s (refinedSquare k (fun _ : Unit => s) ((), i, j)) :=
    fun i j => isSubsquare_refinedSquare (fun _ : Unit => s) ((), i, j)
  have hsucc : ∀ i i' j j' : Fin k,
      ((i' : ℕ) = i + 1 ∧ j' = j) ∨ (i' = i ∧ (j' : ℕ) = j + 1) → f i j = f i' j' := by
    intro i i' j j' hn
    obtain ⟨⟨x, y, z⟩, p⟩ := s
    rcases hn with ⟨hi, rfl⟩ | ⟨rfl, hj⟩
    · refine remainder_eq_of_step hk hG₀ hA hneg hs (hsub _ _) (hsub _ _)
        (r := if p = .yz then .xz else .yz) ?_ ?_
      · cases p <;> simp
      · cases p <;> simp [refinedSquare, Square.shift, Square.corner, scaled, Plane.normal,
          Vertex.translate, hi] <;> ring
    · refine remainder_eq_of_step hk hG₀ hA hneg hs (hsub _ _) (hsub _ _)
        (r := if p = .xy then .xz else .xy) ?_ ?_
      · cases p <;> simp
      · cases p <;> simp [refinedSquare, Square.shift, Square.corner, scaled, Plane.normal,
          Vertex.translate, hj] <;> ring
  have key : ∀ (n : ℕ) (i j : Fin k), (i : ℕ) + j = n → f i j = f ⟨0, hk⟩ ⟨0, hk⟩ := by
    intro n
    induction n with
    | zero =>
      intro i j e
      rw [show i = ⟨0, hk⟩ from Fin.ext (show (i : ℕ) = 0 by omega),
        show j = ⟨0, hk⟩ from Fin.ext (show (j : ℕ) = 0 by omega)]
    | succ n ih =>
      intro i j e
      by_cases hi : (i : ℕ) = 0
      · rw [← hsucc i i ⟨j - 1, by omega⟩ j (.inr ⟨rfl, by simp only; omega⟩)]
        exact ih _ _ (by simp only; omega)
      · rw [← hsucc ⟨i - 1, by omega⟩ i j j (.inl ⟨by simp only; omega, rfl⟩)]
        exact ih _ _ (by simp only; omega)
  refine (key _ i j rfl).trans ?_
  show remainder _ _ _ _ _ = _
  congr 1
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  cases p <;> simp [refinedSquare, Square.shift, Square.corner, scaled]

/-- Edges from a vertex on one side end at one point. -/
theorem edgeEnd_eq_of_side (v : Vertex) {o o' : Lattice.Octant} {r : Plane}
    (h : o'.side r = o.side r) : edgeEnd v o' r = edgeEnd v o r := by
  cases r <;> simp only [Lattice.Octant.side] at h <;> simp [edgeEnd, h]

/-- The vertex over a coarse vertex is on the coarse planes, over it. -/
theorem coarseCube_scaled (hk : 0 < k) (b : Vertex) :
    coarseCube k (scaled k b) = b ∧ ∀ p, Lattice.OnCoarse k (scaled k b) p := by
  have hk' : (k : ℤ) ≠ 0 := by omega
  exact ⟨by simp [coarseCube, scaled, Int.mul_ediv_cancel_left _ hk'],
    fun p => by cases p <;> exact dvd_mul_right _ _⟩

/-- The parity of a vertex over a coarse one. -/
theorem level_scaled (k : ℕ) (b : Vertex) : (scaled k b).level = k * b.level := by
  simp [scaled, Vertex.level, mul_add]

/-- **Refinement keeps exactness**, for an even factor if the negative faces of the sectors at
odd vertices are chained by edges. -/
theorem isCubeExact_subsheets (hk : 0 < k) (hac : ∀ v, IsAcuteAt sheets v)
    (hmargin : ∀ v o p, IsExposed sheets v o p → ∀ o', IsBoxCube lo hi (octantCube v o'))
    (hneg : ∀ s ∈ sheets, ∀ s', IsSubsquare k s s' → neg' s' = neg s)
    (hconn : k % 2 = 0 → ∀ v : Vertex, v.level % 2 = 1 → IsNegConnectedAt sheets neg v)
    (hexact : IsCubeExact lo hi sheets neg) :
    IsCubeExact (scaled k lo) (scaled k hi) (subsheets k sheets) neg' := by
  classical
  intro A hA
  obtain ⟨G₀, hG₀⟩ := exists_innerPotential hk hA
  set R := remainder (subsheets k sheets) neg' A G₀
  set A₀ : Square → ℚ := fun s => R ⟨scaled k s.base, s.plane⟩
  have hR : ∀ s s', s.IsInner lo hi → IsSubsquare k s s' → R s' = A₀ s :=
    fun s s' hs h => remainder_eq hk hG₀ hA hneg hs h
  have hlocal : ∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
      IsCubeCoboundary lo hi sheets neg A₀ u fun s => s.IsRowEnd b := by
    intro b hb
    obtain ⟨hq, hall⟩ := coarseCube_scaled hk b
    set w := scaled k b
    have hface : ∀ o p, IsSubsquare k (octantFace b o p) (octantFace w o p) := fun o p =>
      (Lattice.isSubsquare_octantFace_iff hk _).2
        ⟨hall p, by rw [hq, Lattice.coarseOctant_eq_self hall]⟩
    -- from a potential on the octants
    suffices h : ∃ g : Lattice.Octant → ℚ, ∀ o p, (octantFace b o p).IsInner lo hi →
        SolvesAt sheets neg b A₀ g o p by
      obtain ⟨g, hg⟩ := h
      refine ⟨Function.extend (octantCube b) g 0, fun s hs hend => ?_⟩
      have hext : ∀ o, Function.extend (octantCube b) g 0 (octantCube b o) = g o := fun o =>
        (Lattice.octantCube_injective b).extend_apply _ _ o
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · obtain ⟨o, hf, hside, hc⟩ := exists_octantFace_eq (eq_vertex_of_isRowEnd hend) true
        have hne : ¬IsExposed sheets b o s.plane := fun he => hm (hf ▸ he)
        have := (hg o s.plane (hf.symm ▸ hs)).1 hne hside
        rw [hf] at this
        rw [this, ← hc, hext,
          show s.cubeOn false = octantCube b (o.flip s.plane) by
            rw [← Lattice.cubeOn_octantFace_not b o s.plane, hf, hside]; rfl, hext]
      · obtain ⟨o, hf, hside, hc⟩ := exists_octantFace_eq (eq_vertex_of_isRowEnd hend) (neg s)
        have := (hg o s.plane (hf.symm ▸ hs)).2 (show octantFace b o s.plane ∈ sheets from hf.symm ▸ hm)
          (by rw [hf, hside])
        rw [hf] at this
        rw [this, ← hc, hext]
    -- the equations at a fine face from a potential of it
    have hsolve : ∀ (u : Vertex → ℚ) o p, (octantFace b o p).IsInner lo hi →
        ((octantFace w o p ∉ subsheets k sheets →
            A (octantFace w o p) = u ((octantFace w o p).cubeOn true) -
              u ((octantFace w o p).cubeOn false)) ∧
          (octantFace w o p ∈ subsheets k sheets →
            A (octantFace w o p) = u ((octantFace w o p).cubeOn (neg' (octantFace w o p))))) →
        SolvesAt sheets neg b A₀ (fun o => u (octantCube w o) - G₀ (octantCube w o)) o p := by
      intro u o p hs hu
      refine ⟨fun hp hside => ?_, fun hp hn => ?_⟩
      · have hm : octantFace w o p ∉ subsheets k sheets := fun ⟨t, ht, h⟩ =>
          hp (show octantFace b o p ∈ sheets from ((hface o p).eq hk h).symm ▸ ht)
        have e₁ := Lattice.cubeOn_octantFace w o p
        have e₂ := Lattice.cubeOn_octantFace_not w o p
        rw [hside] at e₁ e₂
        simp only [Bool.not_true] at e₂
        rw [← hR _ _ hs (hface o p)]
        simp only [R, remainder, if_neg hm, hu.1 hm, e₁, e₂]
        ring
      · have hm : octantFace w o p ∈ subsheets k sheets := ⟨_, hp, hface o p⟩
        rw [← hR _ _ hs (hface o p)]
        simp only [R, remainder, if_pos hm, hu.2 hm, hneg _ hp _ (hface o p), hn,
          Lattice.cubeOn_octantFace]
    by_cases hodd : w.level % 2 = 1
    · obtain ⟨u, hu⟩ := hA w hodd
      exact ⟨_, fun o p hs => hsolve u o p hs
        (hu _ ((isInner_scaled_iff hk (hface o p)).2 hs) (isRowEnd_octantFace hodd o p))⟩
    -- the even factor
    have heven : k % 2 = 0 := by
      rw [level_scaled] at hodd
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · exact h
      · exfalso
        apply hodd
        rw [Int.mul_emod, hb, show (k : ℤ) % 2 = 1 by omega]
        rfl
    by_cases hex : ∃ o p, IsExposed sheets b o p
    · obtain ⟨o₀, p₀, he₀⟩ := hex
      have hbox := hmargin b o₀ p₀ he₀
      have hinner : ∀ o p, (octantFace b o p).IsInner lo hi :=
        Lattice.isInner_octantFace hbox
      obtain ⟨g, hg⟩ := Lattice.exists_octantPotential (a := A₀) (hac b) (hconn heven b hb)
        fun o r => by
          have hwr : (edgeEnd w o r).level % 2 = 1 := by
            have := Lattice.level_edgeEnd w o r
            omega
          obtain ⟨u, hu⟩ := hA _ hwr
          exact ⟨_, fun o' ho' p hpr => hsolve u o' p (hinner o' p)
            (hu _ ((isInner_scaled_iff hk (hface o' p)).2 (hinner o' p))
              (Square.isRowEnd_of_vertex _ hwr
                (edgeEnd_eq_of_side w ho' ▸ Lattice.edgeEnd_octantFace w o' hpr)))⟩
      exact ⟨g, fun o p _ => hg o p⟩
    · -- no sheet at the vertex
      push Not at hex
      let lo'' : Vertex := ⟨max lo.x (b.x - 1), max lo.y (b.y - 1), max lo.z (b.z - 1)⟩
      let hi'' : Vertex := ⟨min hi.x (b.x + 1), min hi.y (b.y + 1), min hi.z (b.z + 1)⟩
      obtain ⟨u, hu⟩ := exists_boxPotential (lo' := scaled k lo'') (hi' := scaled k hi'')
        (fun s hs => by
          have hc : ∀ up, IsBoxCube lo hi (coarseCube k (s.cubeOn up)) ∧
              HasCorner (coarseCube k (s.cubeOn up)) b := fun up => by
            have := (isBoxCube_scaled_iff hk).1 (hs up)
            simp only [IsBoxCube, HasCorner, lo'', hi''] at this ⊢
            omega
          refine ⟨fun up => (isBoxCube_scaled_iff hk).2 (hc up).1, fun ⟨t, ht, hts⟩ => ?_⟩
          have hv : ∀ up, HasCorner (t.cubeOn up) b := fun up =>
            hts.coarseCube_cubeOn hk up ▸ (hc up).2
          obtain ⟨o, hf, -, -⟩ :=
            exists_octantFace_eq (t.vertex_of_hasCorner (hv true) (hv false)) true
          exact hex o t.plane (show octantFace b o t.plane ∈ sheets from hf.symm ▸ ht)) hA
      refine ⟨_, fun o p hs => hsolve u o p hs ⟨fun _ => hu _ fun up => ?_, fun hm => ?_⟩⟩
      · rw [isBoxCube_scaled_iff hk, (hface o p).coarseCube_cubeOn hk]
        have h₁ := hs up
        have h₂ : HasCorner ((octantFace b o p).cubeOn up) b := by
          rcases Bool.eq_or_eq_not up (o.side p) with rfl | rfl
          · rw [Lattice.cubeOn_octantFace]
            obtain ⟨o₁, o₂, o₃⟩ := o
            cases o₁ <;> cases o₂ <;> cases o₃ <;> simp [HasCorner, octantCube]
          · rw [Lattice.cubeOn_octantFace_not]
            generalize o.flip p = o'
            obtain ⟨o₁, o₂, o₃⟩ := o'
            cases o₁ <;> cases o₂ <;> cases o₃ <;> simp [HasCorner, octantCube]
        simp only [IsBoxCube, HasCorner, lo'', hi''] at h₁ h₂ ⊢
        omega
      · obtain ⟨t, ht, h⟩ := hm
        exact absurd (show octantFace b o p ∈ sheets from ((hface o p).eq hk h).symm ▸ ht) (hex o p)
  obtain ⟨G, hG⟩ := hexact A₀ hlocal
  refine ⟨fun c => G₀ c + G (coarseCube k c), fun s' hs' _ => ?_⟩
  rcases Lattice.exists_isSubsquare_or_coarseCube_eq hk s' with ⟨s, hs⟩ | he
  · have hin := (isInner_scaled_iff hk hs).1 hs'
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have hns : s ∉ sheets := fun h => hm ⟨s, h, hs⟩
      have e := (hR s s' hin hs).trans ((hG s hin trivial).1 hns)
      simp only [R, remainder, if_neg hm] at e
      simp only [hs.coarseCube_cubeOn hk]
      linarith
    · obtain ⟨t, ht, hts⟩ := hm
      obtain rfl := hs.eq hk hts
      have e := (hR s s' hin hs).trans ((hG s hin trivial).2 ht)
      simp only [R, remainder, if_pos (show s' ∈ subsheets k sheets from ⟨s, ht, hts⟩)] at e
      simp only [hs.coarseCube_cubeOn hk, hneg s ht s' hs] at e ⊢
      linarith
  · refine ⟨fun _ => ?_, fun hm => absurd hm (notMem_subsheets_of_coarseCube_eq hk he)⟩
    simp only [he, hG₀ s' hs' he]
    ring

end FloerLinks.Detection
