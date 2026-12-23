/-
Lemmas only: potentials of closed functions on the sectors at a vertex.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.NegativeSides
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Sector

/-!
# Potentials on sectors

A function on the squares that sums to zero round every edge off the sheets is, on each acute
sector at a vertex, the change of a function of its octants, since a sector is joined to the
octant against its direction by steps on one axis after another.  When the negative faces of the
sector are chained by edges and the function is the change of a potential round each edge, the
potential can be taken with the values of the function on them.  A function on the inner squares
of a box that is closed round the odd vertices extends, by pushing squares into the box, to one
that is closed round every edge, so it has such potentials at every vertex of space.

## Main results

* `FloerLinks.Lattice.exists_groundedPotential`: the potential on a sector.
* `FloerLinks.Lattice.exists_potential_boxExtension`: potentials for the extension from a box.
-/

open Grid.Cubical

namespace FloerLinks.Lattice

variable (sheets : Set Square) (neg : Square → Bool) (A : Square → ℚ)

/-- The change of a function on the squares from an octant to its neighbour across the plane. -/
def faceChange (v : Vertex) (o : Octant) (q : Plane) : ℚ :=
  if o.side q then -A (octantFace v o q) else A (octantFace v o q)

/-- At the vertex the changes round two ways of an edge off the sheets agree. -/
def IsClosedAt (v : Vertex) : Prop :=
  ∀ o q r, q ≠ r → ¬IsExposed sheets v o q → ¬IsExposed sheets v (o.flip q) r →
    ¬IsExposed sheets v o r → ¬IsExposed sheets v (o.flip r) q →
      faceChange A v o q + faceChange A v (o.flip q) r =
        faceChange A v o r + faceChange A v (o.flip r) q

/-- A potential on the sector of an octant: the changes off the sheets, the values on the
negative faces. -/
def IsSectorPotential (v : Vertex) (o : Octant) (u : Octant → ℚ) : Prop :=
  ∀ a q, SameSector sheets v o a →
    (¬IsExposed sheets v a q → faceChange A v a q = u (a.flip q) - u a) ∧
      (IsNegFace sheets neg v a q → A (octantFace v a q) = u a)

variable {sheets neg A} {v : Vertex} {o : Octant}

/-- Back across the plane the change is the opposite. -/
theorem faceChange_flip (o : Octant) (q : Plane) :
    faceChange A v (o.flip q) q = -faceChange A v o q := by
  simp only [faceChange, octantFace_flip, Octant.side_flip_self]
  cases o.side q <;> simp

/-- A function of the cubes has its changes as changes. -/
theorem faceChange_eq_sub {u : Vertex → ℚ} (o : Octant) (q : Plane)
    (h : A (octantFace v o q) =
      u ((octantFace v o q).cubeOn true) - u ((octantFace v o q).cubeOn false)) :
    faceChange A v o q = u (octantCube v (o.flip q)) - u (octantCube v o) := by
  rw [← cubeOn_octantFace_not, ← cubeOn_octantFace v o q, faceChange, h]
  cases o.side q <;> simp

/-- **A potential on a sector.** -/
theorem exists_potential_of_isClosedAt {d : Plane → ℤ} (hd : IsDirection sheets v o d)
    (hc : IsClosedAt sheets A v) :
    ∃ u : Octant → ℚ, ∀ a q, SameSector sheets v o a → ¬IsExposed sheets v a q →
      faceChange A v a q = u (a.flip q) - u a := by
  let g : Plane → Bool := fun q => decide (d q = -1)
  let tow : Plane → Octant → Octant := fun q a => if a.side q = g q then a else a.flip q
  let c : Plane → Octant → ℚ := fun q a => if a.side q = g q then 0 else faceChange A v a q
  let u : Octant → ℚ := fun a =>
    -(c .xy a + c .xz (tow .xy a) + c .yz (tow .xz (tow .xy a)))
  have toward : ∀ a q, SameSector sheets v o a → a.side q ≠ g q →
      ¬IsExposed sheets v a q ∧ SameSector sheets v o (a.flip q) := fun a q ha hq =>
    hd.sameSector_flip ha fun e => hq (by
      rcases Bool.eq_false_or_eq_true (a.side q) with h | h <;> simp [g, e, h])
  have htow : ∀ a q, SameSector sheets v o a → SameSector sheets v o (tow q a) := fun a q ha => by
    simp only [tow]
    split_ifs with h
    exacts [ha, (toward a q ha h).2]
  have hside : ∀ (a : Octant) {q r : Plane}, q ≠ r → (tow r a).side q = a.side q :=
    fun a q r h => by
    simp only [tow]
    split_ifs
    exacts [rfl, a.side_flip_of_ne h]
  have hcomm : ∀ (a : Octant) {q r : Plane}, q ≠ r → tow r (a.flip q) = (tow r a).flip q :=
    fun a q r h => by
      simp only [tow, a.side_flip_of_ne h.symm]
      split_ifs
      exacts [rfl, by cases q <;> cases r <;> rfl]
  have swap : ∀ a q r, q ≠ r → SameSector sheets v o a → a.side q ≠ g q →
      faceChange A v a q + c r (a.flip q) = c r a + faceChange A v (tow r a) q := by
    intro a q r hqr ha hq
    simp only [c, tow, a.side_flip_of_ne hqr.symm]
    split_ifs with hr
    · ring
    · obtain ⟨hfq, hsq⟩ := toward a q ha hq
      obtain ⟨hfr, hsr⟩ := toward a r ha hr
      exact hc a q r hqr hfq (toward _ r hsq (by rwa [a.side_flip_of_ne hqr.symm])).1 hfr
        (toward _ q hsr (by rwa [a.side_flip_of_ne hqr])).1
  have hzero : ∀ a q, a.side q ≠ g q → c q a = faceChange A v a q ∧ c q (a.flip q) = 0 ∧
      tow q (a.flip q) = a.flip q ∧ tow q a = a.flip q := fun a q hq => by
    have : (a.flip q).side q = g q := by
      rw [Octant.side_flip_self]
      revert hq
      cases a.side q <;> cases g q <;> simp
    simp only [c, tow, if_neg hq, if_pos this, and_self]
  have main : ∀ a q, SameSector sheets v o a → a.side q ≠ g q →
      faceChange A v a q = u (a.flip q) - u a := by
    intro a q ha hq
    cases q
    · obtain ⟨e₁, e₂, e₃, e₄⟩ := hzero a .xy hq
      simp only [u, e₁, e₂, e₃, e₄]
      ring
    · have h₁ := swap a .xz .xy (by decide) ha hq
      obtain ⟨e₁, e₂, e₃, e₄⟩ := hzero (tow .xy a) .xz (by rwa [hside a (by decide)])
      simp only [u, hcomm a (show Plane.xz ≠ Plane.xy by decide), e₁, e₂, e₃, e₄]
      linarith
    · have h₁ := swap a .yz .xy (by decide) ha hq
      have hq₁ : (tow .xy a).side .yz ≠ g .yz := by rwa [hside a (by decide)]
      have h₂ := swap (tow .xy a) .yz .xz (by decide) (htow a .xy ha) hq₁
      obtain ⟨e₁, e₂, -, -⟩ := hzero (tow .xz (tow .xy a)) .yz (by rwa [hside _ (by decide)])
      simp only [u, hcomm a (show Plane.yz ≠ Plane.xy by decide),
        hcomm (tow .xy a) (show Plane.yz ≠ Plane.xz by decide), e₁, e₂]
      linarith
  refine ⟨u, fun a q ha hf => ?_⟩
  by_cases hq : a.side q = g q
  · have h := main (a.flip q) q (ha.trans (SameSector.flip hf))
      (by rw [Octant.side_flip_self, hq]; cases g q <;> simp)
    rw [faceChange_flip, Octant.flip_flip] at h
    linarith
  · exact main a q ha hq

/-- **A potential with the values on the negative faces.** -/
theorem exists_groundedPotential (hac : IsAcuteAt sheets v) (hc : IsClosedAt sheets A v)
    (hneg : IsNegConnectedAt sheets neg v)
    (hedge : ∀ a r p, IsNegFace sheets neg v a p → ∃ w : Octant → ℚ, ∀ x q,
      x.side r = a.side r → q ≠ r →
        (¬IsExposed sheets v x q → faceChange A v x q = w (x.flip q) - w x) ∧
          (IsNegFace sheets neg v x q → A (octantFace v x q) = w x)) :
    ∃ u, IsSectorPotential sheets neg A v o u := by
  obtain ⟨d, hd⟩ := hac.exists_direction o
  obtain ⟨u, hu⟩ := exists_potential_of_isClosedAt hd hc
  by_cases hg : ∃ a₀ p₀, SameSector sheets v o a₀ ∧ IsNegFace sheets neg v a₀ p₀
  swap
  · exact ⟨u, fun a q ha => ⟨hu a q ha, fun h => absurd ⟨a, q, ha, h⟩ hg⟩⟩
  obtain ⟨a₀, p₀, ha₀, hp₀⟩ := hg
  let e : Octant × Plane → ℚ := fun b => u b.1 - A (octantFace v b.1 b.2)
  have key : ∀ {b}, Relation.ReflTransGen (EdgeJoinedAt sheets neg v) (a₀, p₀) b →
      SameSector sheets v o b.1 ∧ IsNegFace sheets neg v b.1 b.2 ∧ e b = e (a₀, p₀) := by
    intro b hb
    induction hb with
    | refl => exact ⟨ha₀, hp₀, rfl⟩
    | @tail b b' _ hbb ih =>
      obtain ⟨ihs, ihn, ihe⟩ := ih
      obtain ⟨hn, r, hbr, hbr', hchain⟩ := hbb
      obtain ⟨w, hw⟩ := hedge b.1 r b.2 ihn
      have : ∀ {x}, Relation.ReflTransGen (IsEdgeStep sheets v r) b.1 x →
          x.side r = b.1.side r ∧ SameSector sheets v o x ∧ u x - w x = u b.1 - w b.1 := by
        intro x hx
        induction hx with
        | refl => exact ⟨rfl, ihs, rfl⟩
        | @tail x _ _ hxy ihx =>
          obtain ⟨q, hqr, hq, rfl⟩ := hxy
          refine ⟨(x.side_flip_of_ne hqr.symm).trans ihx.1, ihx.2.1.trans (SameSector.flip hq), ?_⟩
          have h₁ := (hw x q ihx.1 hqr).1 hq
          have h₂ := hu x q ihx.2.1 hq
          linarith [ihx.2.2]
      obtain ⟨hside, hs, heq⟩ := this hchain
      refine ⟨hs, hn, ?_⟩
      have h₁ := (hw b.1 b.2 rfl hbr).2 ihn
      have h₂ := (hw b'.1 b'.2 hside hbr').2 hn
      rw [← ihe]
      simp only [e]
      linarith
  refine ⟨fun a => u a - e (a₀, p₀), fun a q ha => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only [hu a q ha h]
    ring
  · have := (key (hneg a₀ a p₀ q (ha₀.symm.trans ha) hp₀ h)).2.2
    simp only [e] at this ⊢
    linarith

variable {lo hi : Vertex}

/-- Round an edge of inner squares a function closed at the odd vertices is a coboundary. -/
theorem exists_edgePotential
    (hA : ∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
      IsCubeCoboundary lo hi sheets neg A u fun s => s.IsRowEnd b)
    (v : Vertex) (a : Octant) (r : Plane) :
    ∃ w : Octant → ℚ, ∀ x q, x.side r = a.side r → q ≠ r →
      (octantFace v x q).IsInner lo hi →
        (¬IsExposed sheets v x q → faceChange A v x q = w (x.flip q) - w x) ∧
          (IsNegFace sheets neg v x q → A (octantFace v x q) = w x) := by
  obtain ⟨b, hb, hcorner⟩ : ∃ b : Vertex, b.level % 2 = 1 ∧ ∀ x q, x.side r = a.side r → q ≠ r →
      b = (octantFace v x q).base ∨ b = (octantFace v x q).top ∨
        b = (octantFace v x q).middle₁ ∨ b = (octantFace v x q).middle₂ := by
    rcases Int.emod_two_eq v.level with hv | hv
    · refine ⟨edgeEnd v a r, ?_, fun x q hx hq => ?_⟩
      · have := level_edgeEnd v a r
        omega
      · have : edgeEnd v x r = edgeEnd v a r := by
          cases r <;> simp only [Octant.side] at hx <;> simp [edgeEnd, hx]
        exact this ▸ edgeEnd_octantFace v x hq
    · exact ⟨v, hv, fun x q _ _ => vertex_octantFace v x q⟩
  obtain ⟨u, hu⟩ := hA b hb
  refine ⟨fun x => u (octantCube v x), fun x q hx hq hin => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact faceChange_eq_sub x q
      ((hu _ hin (Square.isRowEnd_of_vertex _ hb (hcorner x q hx hq))).1 h)
  · show _ = u (octantCube v x)
    rw [← cubeOn_octantFace v x q, ← h.2]
    exact (hu _ hin (Square.isRowEnd_of_vertex _ hb (hcorner x q hx hq))).2 h.1

/-- A coordinate pushed into the cubes of a box. -/
def clampCoord (a b x : ℤ) : ℤ := max a (min x (b - 1))

/-- A cube pushed into a box. -/
def clampCube (lo hi c : Vertex) : Vertex :=
  ⟨clampCoord lo.x hi.x c.x, clampCoord lo.y hi.y c.y, clampCoord lo.z hi.z c.z⟩

/-- The coordinates of a pushed cube. -/
theorem normalCoord_clampCube (c : Vertex) (q : Plane) :
    normalCoord q (clampCube lo hi c) =
      clampCoord (normalCoord q lo) (normalCoord q hi) (normalCoord q c) := by
  cases q <;> rfl

open Classical in
/-- A function on the squares of a box extended by pushing squares into the box. -/
noncomputable def boxExtension (lo hi : Vertex) (A : Square → ℚ) (s : Square) : ℚ :=
  if normalCoord s.plane lo < normalCoord s.plane s.base ∧
      normalCoord s.plane s.base < normalCoord s.plane hi
  then A ⟨clampCube lo hi s.base, s.plane⟩ else 0

/-- The plane of a face. -/
theorem plane_octantFace (v : Vertex) (o : Octant) (q : Plane) : (octantFace v o q).plane = q := by
  cases q <;> rfl

/-- The base of a face along each axis. -/
theorem normalCoord_base_octantFace (v : Vertex) (o : Octant) (q t : Plane) :
    normalCoord t (octantFace v o q).base =
      if t = q then normalCoord t v else normalCoord t (octantCube v o) := by
  cases q <;> cases t <;> rfl

/-- A square is inner when its base lies in the box and off its first layer along the normal. -/
theorem isInner_iff (s : Square) : s.IsInner lo hi ↔
    ∀ t, (if t = s.plane then normalCoord t lo < normalCoord t s.base
      else normalCoord t lo ≤ normalCoord t s.base) ∧ normalCoord t s.base < normalCoord t hi := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  constructor
  · intro h t
    obtain ⟨h₁, h₂⟩ := And.intro (h true) (h false)
    cases p <;> cases t <;>
      simp [IsBoxCube, Square.cubeOn, Plane.normal, normalCoord] at h₁ h₂ ⊢ <;> omega
  · intro h up
    obtain ⟨h₁, h₂, h₃⟩ := And.intro (h .xy) (And.intro (h .xz) (h .yz))
    cases p <;> cases up <;>
      simp [IsBoxCube, Square.cubeOn, Plane.normal, normalCoord] at h₁ h₂ h₃ ⊢ <;> omega

/-- On inner squares nothing is changed. -/
theorem boxExtension_of_isInner {s : Square} (h : s.IsInner lo hi) :
    boxExtension lo hi A s = A s := by
  rw [isInner_iff] at h
  have hn := h s.plane
  rw [if_pos rfl] at hn
  rw [boxExtension, if_pos hn]
  refine congrArg A (Square.ext ?_ rfl)
  refine ext_normalCoord fun t => ?_
  obtain ⟨h₁, h₂⟩ := h t
  rw [normalCoord_clampCube, clampCoord]
  split_ifs at h₁ <;> omega

/-- **Round every edge off the sheets the extension is closed.** -/
theorem isClosedAt_boxExtension (hlh : ∀ t, normalCoord t lo < normalCoord t hi)
    (hin : ∀ s ∈ sheets, ∀ t, normalCoord t lo < normalCoord t s.base ∧
      normalCoord t s.top < normalCoord t hi)
    (hA : ∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
      IsCubeCoboundary lo hi sheets neg A u fun s => s.IsRowEnd b)
    (v : Vertex) : IsClosedAt sheets (boxExtension lo hi A) v := by
  intro o q r hqr h₁ h₂ h₃ h₄
  obtain ⟨t, htq, htr⟩ : ∃ t, t ≠ q ∧ t ≠ r := by
    cases q <;> cases r <;> first
      | exact absurd rfl hqr | exact ⟨.xy, by decide, by decide⟩ | exact ⟨.xz, by decide, by decide⟩
      | exact ⟨.yz, by decide, by decide⟩
  -- where an axis leaves the box the squares across it vanish, the others agree
  have hdeg : ∀ (x : Octant) {q r : Plane}, q ≠ r →
      ¬(normalCoord q lo < normalCoord q v ∧ normalCoord q v < normalCoord q hi) →
      faceChange (boxExtension lo hi A) v x q = 0 ∧
        faceChange (boxExtension lo hi A) v (x.flip q) r =
          faceChange (boxExtension lo hi A) v x r := by
    intro x q r hqr hq
    refine ⟨?_, ?_⟩
    · simp [faceChange, boxExtension, plane_octantFace, normalCoord_base_octantFace, hq]
    · have hb : clampCube lo hi (octantFace v (x.flip q) r).base =
          clampCube lo hi (octantFace v x r).base := ext_normalCoord fun s => by
        simp only [normalCoord_clampCube, normalCoord_base_octantFace, normalCoord_octantCube]
        by_cases hsr : s = r
        · simp [hsr]
        rw [if_neg hsr, if_neg hsr]
        by_cases hsq : s = q
        · subst hsq
          rw [Octant.side_flip_self]
          have := hlh s
          cases x.side s <;> simp [clampCoord] <;> omega
        · rw [x.side_flip_of_ne hsq]
      simp only [faceChange, boxExtension, plane_octantFace, normalCoord_base_octantFace, if_true,
        hb, x.side_flip_of_ne hqr.symm]
  by_cases hq : normalCoord q lo < normalCoord q v ∧ normalCoord q v < normalCoord q hi
  swap
  · obtain ⟨e₁, e₂⟩ := hdeg o hqr hq
    rw [e₁, e₂, (hdeg (o.flip r) hqr hq).1, zero_add, add_zero]
  by_cases hr : normalCoord r lo < normalCoord r v ∧ normalCoord r v < normalCoord r hi
  swap
  · obtain ⟨e₁, e₂⟩ := hdeg o hqr.symm hr
    rw [e₁, e₂, (hdeg (o.flip q) hqr.symm hr).1, zero_add, add_zero]
  -- otherwise push the vertex into the box along the edge
  let k : ℤ := clampCoord (normalCoord t lo) (normalCoord t hi) (normalCoord t (octantCube v o)) +
    if o.side t then 0 else 1
  let v' : Vertex := ⟨if t = .yz then k else v.x, if t = .xz then k else v.y,
    if t = .xy then k else v.z⟩
  have hv' : ∀ s, normalCoord s v' = if s = t then k else normalCoord s v := fun s => by
    cases s <;> cases t <;> simp [v', normalCoord]
  have face : ∀ (x : Octant) (p : Plane), x.side t = o.side t → p ≠ t → (p = q ∨ p = r) →
      ¬IsExposed sheets v x p →
      (octantFace v' x p).IsInner lo hi ∧ ¬IsExposed sheets v' x p ∧
        faceChange (boxExtension lo hi A) v x p = faceChange A v' x p := by
    intro x p hx hpt hp hfree
    have hmid : ∀ s, s ≠ t → normalCoord s lo < normalCoord s v ∧
        normalCoord s v < normalCoord s hi := fun s hs => by
      have : s = q ∨ s = r := by
        cases s <;> cases q <;> cases r <;> cases t <;>
          first | exact .inl rfl | exact .inr rfl | exact absurd rfl hs | exact absurd rfl hqr |
            exact absurd rfl htq | exact absurd rfl htr
      rcases this with rfl | rfl <;> assumption
    have hbase : ∀ s, normalCoord s (octantFace v' x p).base =
        clampCoord (normalCoord s lo) (normalCoord s hi) (normalCoord s (octantFace v x p).base) :=
      fun s => by
        have := hlh s
        simp only [normalCoord_base_octantFace, normalCoord_octantCube, hv']
        by_cases hst : s = t
        · subst hst
          rw [if_neg (Ne.symm hpt), if_neg (Ne.symm hpt), if_pos rfl, hx]
          simp only [k, normalCoord_octantCube]
          ring
        · obtain ⟨_, _⟩ := hmid s hst
          simp only [if_neg hst, clampCoord]
          by_cases hsp : s = p
          · simp only [if_pos hsp]
            omega
          · simp only [if_neg hsp]
            cases x.side s <;> simp <;> omega
    have hbase' : (octantFace v' x p).base = clampCube lo hi (octantFace v x p).base :=
      ext_normalCoord fun s => (hbase s).trans (normalCoord_clampCube _ s).symm
    have hnorm := hmid p hpt
    have hin' : (octantFace v' x p).IsInner lo hi := by
      rw [isInner_iff]
      intro s
      rw [hbase s, plane_octantFace]
      have := hlh s
      by_cases hsp : s = p
      · subst hsp
        simp only [if_true, normalCoord_base_octantFace, clampCoord]
        omega
      · simp only [hsp, if_false, clampCoord]
        omega
    refine ⟨hin', fun hexp => hfree ?_, ?_⟩
    · show octantFace v x p ∈ sheets
      have hs := hin _ hexp
      have e : octantFace v x p = octantFace v' x p := by
        refine Square.ext (ext_normalCoord fun s => ?_) ((plane_octantFace ..).trans
          (plane_octantFace ..).symm)
        obtain ⟨a₁, a₂⟩ := hs s
        have := hlh s
        have etop : normalCoord s (octantFace v' x p).top =
            normalCoord s (octantFace v' x p).base + if s = p then 0 else 1 := by
          cases s <;> cases p <;> simp [octantFace, Square.top, normalCoord]
        rw [etop] at a₂
        rw [hbase s] at a₁ a₂ ⊢
        by_cases hsp : s = p
        · subst hsp
          simp only [normalCoord_base_octantFace, if_true, clampCoord]
          omega
        · simp only [hsp, if_false, clampCoord] at a₁ a₂ ⊢
          omega
      exact e ▸ hexp
    · have e : (⟨clampCube lo hi (octantFace v x p).base, p⟩ : Square) = octantFace v' x p :=
        Square.ext hbase'.symm (plane_octantFace ..).symm
      simp only [faceChange, boxExtension, plane_octantFace, normalCoord_base_octantFace,
        if_true, if_pos hnorm, e]
  obtain ⟨w, hw⟩ := exists_edgePotential hA v' o t
  have hflip : ∀ {p : Plane}, t ≠ p → (o.flip p).side t = o.side t := fun h =>
    o.side_flip_of_ne h
  obtain ⟨i₁, f₁, e₁⟩ := face o q rfl (Ne.symm htq) (.inl rfl) h₁
  obtain ⟨i₂, f₂, e₂⟩ := face (o.flip q) r (hflip htq) (Ne.symm htr) (.inr rfl) h₂
  obtain ⟨i₃, f₃, e₃⟩ := face o r rfl (Ne.symm htr) (.inr rfl) h₃
  obtain ⟨i₄, f₄, e₄⟩ := face (o.flip r) q (hflip htr) (Ne.symm htq) (.inl rfl) h₄
  rw [e₁, e₂, e₃, e₄, (hw o q rfl (Ne.symm htq) i₁).1 f₁,
    (hw _ r (hflip htq) (Ne.symm htr) i₂).1 f₂, (hw o r rfl (Ne.symm htr) i₃).1 f₃,
    (hw _ q (hflip htr) (Ne.symm htq) i₄).1 f₄,
    show (o.flip q).flip r = (o.flip r).flip q by cases q <;> cases r <;> rfl]
  ring

/-- **Potentials for the extension from a box.** -/
theorem exists_potential_boxExtension (hlh : ∀ t, normalCoord t lo < normalCoord t hi)
    (hac : ∀ w, IsAcuteAt sheets w) (hneg : ∀ w, IsNegConnectedAt sheets neg w)
    (hin : ∀ s ∈ sheets, ∀ t, normalCoord t lo < normalCoord t s.base ∧
      normalCoord t s.top < normalCoord t hi)
    (hA : ∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
      IsCubeCoboundary lo hi sheets neg A u fun s => s.IsRowEnd b)
    (v : Vertex) (o : Octant) :
    ∃ u, IsSectorPotential sheets neg (boxExtension lo hi A) v o u := by
  refine exists_groundedPotential (hac v) (isClosedAt_boxExtension hlh hin hA v) (hneg v)
    fun a r p hap => ?_
  obtain ⟨w, hw⟩ := exists_edgePotential hA v a r
  have hinner : ∀ x q, (octantFace v x q).IsInner lo hi := fun x q => by
    rw [isInner_iff]
    intro t
    have hv : normalCoord t lo < normalCoord t v ∧ normalCoord t v < normalCoord t hi := by
      obtain ⟨h₁, h₂⟩ := hin _ hap.1 t
      rw [normalCoord_base_octantFace] at h₁
      have etop : normalCoord t (octantFace v a p).top =
          if t = p then normalCoord t v else normalCoord t (octantCube v a) + 1 := by
        cases t <;> cases p <;> simp [octantFace, octantCube, Square.top, normalCoord]
      rw [etop] at h₂
      simp only [normalCoord_octantCube] at h₁ h₂
      split_ifs at h₁ h₂ <;> omega
    rw [normalCoord_base_octantFace, plane_octantFace, normalCoord_octantCube]
    split_ifs <;> omega
  refine ⟨w, fun x q hx hq => ?_⟩
  rw [faceChange, boxExtension_of_isInner (hinner x q)]
  exact hw x q hx hq (hinner x q)

end FloerLinks.Lattice
