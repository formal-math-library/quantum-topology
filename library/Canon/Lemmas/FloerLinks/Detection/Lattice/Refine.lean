/-
Lemmas only: subdivided squares and the regions of the refined lattice.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Layout

/-!
# Refining the lattice

When the lattice is refined `M` times a square becomes the squares subdividing it, and a square
of the fine lattice either subdivides one coarse square or has both its cubes in one coarse cube.
So the regions between subdivided sheets are those of the coarse sheets, and extensions of
layouts compose.

## Main results

* `FloerLinks.Lattice.sameRegion_subsheets_iff`: regions between subdivided sheets.
* `FloerLinks.Lattice.Layout.IsExtension.trans`: extensions compose.
* `FloerLinks.Lattice.Layout.IsExtension.sameRegion_iff`: the other regions are unchanged.
* `FloerLinks.Lattice.Layout.IsExtension.exists_finset_regions`: finitely many new regions.
-/

open Grid.Cubical

namespace FloerLinks.Lattice

variable {M : ℕ}

/-- The squares that subdivide a set of squares. -/
def subsheets (M : ℕ) (sheets : Set Square) : Set Square :=
  {s' | ∃ s ∈ sheets, IsSubsquare M s s'}

/-- Refining twice is refining by the product. -/
theorem coarseCube_coarseCube (M M' : ℕ) (c : Vertex) :
    coarseCube M (coarseCube M' c) = coarseCube (M * M') c := by
  simp only [coarseCube, Nat.cast_mul, Int.ediv_ediv_of_nonneg (Int.natCast_nonneg M')]
  rw [mul_comm (M : ℤ)]

/-- A multiple of `M` less one lies in the interval before. -/
theorem mul_sub_one_ediv (hM : 0 < M) (z : ℤ) : ((M : ℤ) * z - 1) / M = z - 1 := by
  rw [Int.ediv_eq_iff_of_pos (by exact_mod_cast hM)]
  constructor <;> nlinarith [(by exact_mod_cast hM : (1 : ℤ) ≤ M)]

/-- The two cubes of a square differ. -/
theorem cubeOn_true_ne_false (s : Square) : s.cubeOn true ≠ s.cubeOn false := by
  obtain ⟨b, p⟩ := s
  cases p <;> simp [Square.cubeOn, Plane.normal, Vertex.ext_iff] <;> omega

/-- The side of a subdividing square lies in the side of the square. -/
theorem IsSubsquare.coarseCube_cubeOn (hM : 0 < M) {s s' : Square} (h : IsSubsquare M s s')
    (up : Bool) : coarseCube M (s'.cubeOn up) = s.cubeOn up := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  obtain ⟨⟨x', y', z'⟩, p'⟩ := s'
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  obtain ⟨rfl, h⟩ := h
  cases p' <;> obtain ⟨h₁, h₂, h₃⟩ := h <;> cases up <;>
    simp_all [coarseCube, Square.cubeOn, Plane.normal, mul_sub_one_ediv hM,
      Int.mul_ediv_cancel_left _ hM']

/-- A square subdivides one square only. -/
theorem IsSubsquare.eq (hM : 0 < M) {s t s' : Square} (h : IsSubsquare M s s')
    (h' : IsSubsquare M t s') : s = t := by
  have e := fun up => (h.coarseCube_cubeOn hM up).symm.trans (h'.coarseCube_cubeOn hM up)
  have et := e true
  have hp : s.plane = t.plane := h.1.symm.trans h'.1
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  obtain ⟨⟨x', y', z'⟩, p'⟩ := t
  obtain rfl : p = p' := hp
  simpa [Square.cubeOn, Square.ext_iff, Vertex.ext_iff] using et

/-- A square of a subdivided square subdivides it further. -/
theorem IsSubsquare.trans {M' : ℕ} {s t u : Square} (h : IsSubsquare M s t)
    (h' : IsSubsquare M' t u) : IsSubsquare (M * M') s u := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  obtain ⟨⟨x', y', z'⟩, p'⟩ := t
  obtain ⟨⟨x'', y'', z''⟩, p''⟩ := u
  have hd : ∀ a : ℤ, a / ((M * M' : ℕ) : ℤ) = a / M' / M := fun a => by
    rw [Int.ediv_ediv_of_nonneg (Int.natCast_nonneg M'), Nat.cast_mul, mul_comm]
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, h'⟩ := h'
  cases p'' <;> obtain ⟨h₁, h₂, h₃⟩ := h <;> obtain ⟨h₁', h₂', h₃'⟩ := h' <;>
    exact ⟨rfl, by rw [hd, h₁', h₁], by rw [hd, h₂', h₂],
      by simp only at h₃ h₃' ⊢; rw [h₃', h₃]; push_cast; ring⟩

/-- A square subdividing at the product subdivides at each factor. -/
theorem IsSubsquare.exists_between {M' : ℕ} (hM' : 0 < M') {s u : Square}
    (h : IsSubsquare (M * M') s u) : ∃ t, IsSubsquare M s t ∧ IsSubsquare M' t u := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  obtain ⟨⟨x'', y'', z''⟩, p''⟩ := u
  have hd : ∀ a : ℤ, a / M' / M = a / ((M * M' : ℕ) : ℤ) := fun a => by
    rw [Int.ediv_ediv_of_nonneg (Int.natCast_nonneg M'), Nat.cast_mul, mul_comm]
  have hn : ∀ a : ℤ, ((M * M' : ℕ) : ℤ) * a / M' = M * a := fun a => by
    rw [Nat.cast_mul, mul_comm (M : ℤ), mul_assoc,
      Int.mul_ediv_cancel_left _ (by exact_mod_cast hM'.ne')]
  have hz : ∀ a : ℤ, ((M * M' : ℕ) : ℤ) * a = M' * (M * a) := fun a => by push_cast; ring
  obtain ⟨rfl, h⟩ := h
  refine ⟨⟨⟨x'' / M', y'' / M', z'' / M'⟩, p''⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩ <;>
    cases p'' <;> obtain ⟨h₁, h₂, h₃⟩ := h <;> simp only at h₁ h₂ h₃ ⊢
  · exact ⟨(hd _).trans h₁, (hd _).trans h₂, h₃ ▸ hn _⟩
  · exact ⟨(hd _).trans h₁, (hd _).trans h₂, h₃ ▸ hn _⟩
  · exact ⟨(hd _).trans h₁, (hd _).trans h₂, h₃ ▸ hn _⟩
  · exact ⟨trivial, trivial, by rw [h₃, hn]; exact hz _⟩
  · exact ⟨trivial, trivial, by rw [h₃, hn]; exact hz _⟩
  · exact ⟨trivial, trivial, by rw [h₃, hn]; exact hz _⟩

/-- Every square is subdivided. -/
theorem exists_isSubsquare (hM : 0 < M) (s : Square) : ∃ s', IsSubsquare M s s' := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  have h := fun a : ℤ => Int.mul_ediv_cancel_left a (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
  refine ⟨⟨⟨M * x, M * y, M * z⟩, p⟩, rfl, ?_⟩
  cases p <;> simp [h]

/-- A fine square lies on a coarse square or inside a coarse cube. -/
theorem exists_isSubsquare_or_coarseCube_eq (hM : 0 < M) (s' : Square) :
    (∃ s, IsSubsquare M s s') ∨
      coarseCube M (s'.cubeOn true) = coarseCube M (s'.cubeOn false) := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s'
  have key : ∀ a : ℤ, a = (M : ℤ) * (a / M) ∨ a / M = (a - 1) / M := fun a => by
    have hpos : (0 : ℤ) < M := by exact_mod_cast hM
    have h₁ := Int.mul_ediv_add_emod a M
    have h₂ := Int.emod_nonneg a hpos.ne'
    have h₃ := Int.emod_lt_of_pos a hpos
    rcases eq_or_ne (a % M) 0 with h | h
    · exact Or.inl (by omega)
    · refine Or.inr (Eq.symm ?_)
      rw [Int.ediv_eq_iff_of_pos hpos]
      constructor <;> nlinarith [lt_of_le_of_ne h₂ (Ne.symm h)]
  cases p
  · rcases key z with h | h
    · exact Or.inl ⟨⟨⟨x / M, y / M, z / M⟩, .xy⟩, rfl, rfl, rfl, h⟩
    · exact Or.inr (by simp [coarseCube, Square.cubeOn, Plane.normal, h])
  · rcases key y with h | h
    · exact Or.inl ⟨⟨⟨x / M, y / M, z / M⟩, .xz⟩, rfl, rfl, rfl, h⟩
    · exact Or.inr (by simp [coarseCube, Square.cubeOn, Plane.normal, h])
  · rcases key x with h | h
    · exact Or.inl ⟨⟨⟨x / M, y / M, z / M⟩, .yz⟩, rfl, rfl, rfl, h⟩
    · exact Or.inr (by simp [coarseCube, Square.cubeOn, Plane.normal, h])

/-- An integer between two of one interval lies in it. -/
theorem ediv_eq_of_between {a b x : ℤ} (h : a / (M : ℤ) = b / (M : ℤ)) (hM : 0 < M)
    (h₁ : min a b ≤ x) (h₂ : x ≤ max a b) : x / (M : ℤ) = a / M := by
  have hmin : min a b / (M : ℤ) = a / M := by
    rcases min_choice a b with e | e <;> simp [e, h]
  have hmax : max a b / (M : ℤ) = a / M := by
    rcases max_choice a b with e | e <;> simp [e, h]
  exact le_antisymm (hmax ▸ Int.ediv_le_ediv (by exact_mod_cast hM) h₂)
    (hmin ▸ Int.ediv_le_ediv (by exact_mod_cast hM) h₁)

/-- Cubes in one coarse cube are in one region if no sheet is inside it. -/
theorem sameRegion_of_coarseCube_eq (hM : 0 < M) {sheets : Set Square} (C : Vertex)
    (hC : ∀ s : Square, (∀ up, coarseCube M (s.cubeOn up) = C) → s ∉ sheets) {c c' : Vertex}
    (h : coarseCube M c = C) (h' : coarseCube M c' = C) : SameRegion sheets c c' := by
  generalize hn : (c'.x - c.x).natAbs + (c'.y - c.y).natAbs + (c'.z - c.z).natAbs = n
  induction n using Nat.strong_induction_on generalizing c with
  | _ n ih =>
  -- the next cube towards `c'`, across a square inside the coarse cube
  have step : ∀ (d : Vertex) (s : Square) (up : Bool), c = s.cubeOn up → d = s.cubeOn (!up) →
      coarseCube M d = C →
      (c'.x - d.x).natAbs + (c'.y - d.y).natAbs + (c'.z - d.z).natAbs < n →
      SameRegion sheets c c' := by
    intro d s up hc hd hdC hlt
    refine Relation.ReflTransGen.head ⟨s, hC s fun u => ?_, up, hc, hd⟩ (ih _ hlt hdC rfl)
    rcases Bool.eq_or_eq_not u up with rfl | rfl
    · rw [← hc, h]
    · rw [← hd, hdC]
  obtain ⟨x, y, z⟩ := c
  obtain ⟨x', y', z'⟩ := c'
  simp only [coarseCube, Vertex.ext_iff] at h h' hn step ⊢
  subst hn
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨hx', hy', hz'⟩ := h'
  rcases lt_trichotomy x x' with l | rfl | l
  · refine step ⟨x + 1, y, z⟩ ⟨⟨x + 1, y, z⟩, .yz⟩ false (by simp [Square.cubeOn, Plane.normal])
      (by simp [Square.cubeOn]) ⟨?_, hy, hz⟩ (by simp only; omega)
    rw [← hx, ediv_eq_of_between (hx.trans hx'.symm) hM (by simp only; omega) (by simp only; omega)]
  · rcases lt_trichotomy y y' with l | rfl | l
    · refine step ⟨x, y + 1, z⟩ ⟨⟨x, y + 1, z⟩, .xz⟩ false
        (by simp [Square.cubeOn, Plane.normal]) (by simp [Square.cubeOn]) ⟨hx, ?_, hz⟩
          (by simp only; omega)
      rw [← hy, ediv_eq_of_between (hy.trans hy'.symm) hM (by simp only; omega)
        (by simp only; omega)]
    · rcases lt_trichotomy z z' with l | rfl | l
      · refine step ⟨x, y, z + 1⟩ ⟨⟨x, y, z + 1⟩, .xy⟩ false
          (by simp [Square.cubeOn, Plane.normal]) (by simp [Square.cubeOn]) ⟨hx, hy, ?_⟩
          (by simp only; omega)
        rw [← hz, ediv_eq_of_between (hz.trans hz'.symm) hM (by simp only; omega)
          (by simp only; omega)]
      · exact .refl
      · refine step ⟨x, y, z - 1⟩ ⟨⟨x, y, z⟩, .xy⟩ true (by simp [Square.cubeOn])
          (by simp [Square.cubeOn, Plane.normal]) ⟨hx, hy, ?_⟩ (by simp only; omega)
        rw [← hz, ediv_eq_of_between (hz.trans hz'.symm) hM (by simp only; omega)
          (by simp only; omega)]
    · refine step ⟨x, y - 1, z⟩ ⟨⟨x, y, z⟩, .xz⟩ true (by simp [Square.cubeOn])
        (by simp [Square.cubeOn, Plane.normal]) ⟨hx, ?_, hz⟩ (by simp only; omega)
      rw [← hy, ediv_eq_of_between (hy.trans hy'.symm) hM (by simp only; omega)
        (by simp only; omega)]
  · refine step ⟨x - 1, y, z⟩ ⟨⟨x, y, z⟩, .yz⟩ true (by simp [Square.cubeOn])
      (by simp [Square.cubeOn, Plane.normal]) ⟨?_, hy, hz⟩ (by simp only; omega)
    rw [← hx, ediv_eq_of_between (hx.trans hx'.symm) hM (by simp only; omega) (by simp only; omega)]

/-- Regions of finer sheets map to coarse regions. -/
theorem sameRegion_coarse (hM : 0 < M) {sheets fine : Set Square}
    (hkeep : subsheets M sheets ⊆ fine) {c c' : Vertex} (h : SameRegion fine c c') :
    SameRegion sheets (coarseCube M c) (coarseCube M c') := by
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    obtain ⟨s', hs', up, rfl, rfl⟩ := hab
    rcases exists_isSubsquare_or_coarseCube_eq hM s' with ⟨s, hs⟩ | he
    · exact ih.tail ⟨s, fun hm => hs' (hkeep ⟨s, hm, hs⟩), up, hs.coarseCube_cubeOn hM up,
        hs.coarseCube_cubeOn hM _⟩
    · cases up
      · rwa [Bool.not_false, he]
      · rwa [Bool.not_true, ← he]

/-- Fine sheets that only subdivide near a coarse region keep it one region. -/
theorem sameRegion_of_coarse (hM : 0 < M) {sheets fine : Set Square} {c c' : Vertex}
    (hsub : ∀ s', SameRegion sheets (coarseCube M c) (coarseCube M (s'.cubeOn true)) →
      SameRegion sheets (coarseCube M c) (coarseCube M (s'.cubeOn false)) →
      s' ∈ fine → s' ∈ subsheets M sheets)
    (h : SameRegion sheets (coarseCube M c) (coarseCube M c')) : SameRegion fine c c' := by
  have hin : ∀ C, SameRegion sheets (coarseCube M c) C → ∀ {a a' : Vertex},
      coarseCube M a = C → coarseCube M a' = C → SameRegion fine a a' := fun C hC a a' ha ha' => by
    refine sameRegion_of_coarseCube_eq hM C (fun s' hs' hmem => ?_) ha ha'
    obtain ⟨s, -, hs⟩ := hsub s' (by rw [hs']; exact hC) (by rw [hs']; exact hC) hmem
    exact cubeOn_true_ne_false s (by
      rw [← hs.coarseCube_cubeOn hM, ← hs.coarseCube_cubeOn hM, hs', hs'])
  suffices key : ∀ C, SameRegion sheets (coarseCube M c) C →
      ∀ a, coarseCube M a = C → SameRegion fine c a from key _ h c' rfl
  intro C hC
  induction hC with
  | refl => exact fun a ha => hin _ .refl rfl ha
  | @tail A B hA hAB ih =>
    obtain ⟨s, hs, up, rfl, rfl⟩ := hAB
    intro a ha
    obtain ⟨s', hs'⟩ := exists_isSubsquare hM s
    have hB := hA.tail ⟨s, hs, up, rfl, rfl⟩
    have hmem : s' ∉ fine := fun hm => by
      obtain ⟨t, ht, hts⟩ := hsub s'
        (by rw [hs'.coarseCube_cubeOn hM]; cases up <;> assumption)
        (by rw [hs'.coarseCube_cubeOn hM]; cases up <;> assumption) hm
      exact hs (hs'.eq hM hts ▸ ht)
    exact ((ih _ (hs'.coarseCube_cubeOn hM up)).tail ⟨s', hmem, up, rfl, rfl⟩).trans
      (hin _ hB (hs'.coarseCube_cubeOn hM _) ha)

/-- **The regions between subdivided sheets.** -/
theorem sameRegion_subsheets_iff (hM : 0 < M) {sheets : Set Square} {c c' : Vertex} :
    SameRegion (subsheets M sheets) c c' ↔
      SameRegion sheets (coarseCube M c) (coarseCube M c') :=
  ⟨sameRegion_coarse hM subset_rfl, sameRegion_of_coarse hM fun _ _ _ h => h⟩

namespace Layout.IsExtension

variable {L L' L'' : Layout} {M' : ℕ} {c₀ c : Vertex}

/-- An extension keeps the subdivided sheets. -/
theorem subsheets_subset (h : L.IsExtension L' M c₀) : subsheets M L.sheets ⊆ L'.sheets :=
  fun _ ⟨s, hs, hsub⟩ => (h.keep s hs _ hsub).1

/-- An extension does not join regions. -/
theorem sameRegion_coarse (h : L.IsExtension L' M c₀) {c c' : Vertex}
    (hc : SameRegion L'.sheets c c') :
    SameRegion L.sheets (coarseCube M c) (coarseCube M c') :=
  Lattice.sameRegion_coarse h.pos h.subsheets_subset hc

/-- A sheet with a cube outside the region is an old one. -/
theorem mem_subsheets (h : L.IsExtension L' M c₀) {s' : Square} (hs' : s' ∈ L'.squares) {up : Bool}
    (hup : ¬SameRegion L.sheets c₀ (coarseCube M (s'.cubeOn up))) :
    s' ∈ subsheets M L.sheets := by
  by_contra hn
  exact hup ((h.new s' hs' fun s hs hsub => hn ⟨s, hs, hsub⟩).1 up)

/-- **The other regions are unchanged.** -/
theorem sameRegion_iff (h : L.IsExtension L' M c₀)
    (hc : ¬SameRegion L.sheets c₀ (coarseCube M c)) {c' : Vertex} :
    SameRegion L'.sheets c c' ↔ SameRegion L.sheets (coarseCube M c) (coarseCube M c') :=
  ⟨h.sameRegion_coarse, sameRegion_of_coarse h.pos fun _ ht _ hm =>
    h.mem_subsheets hm (up := true) fun h₀ => hc (h₀.trans ht.symm)⟩

/-- **Extensions compose**, the second inside the region of the first. -/
theorem trans (h : L.IsExtension L' M c₀) (h' : L'.IsExtension L'' M' c)
    (hc : SameRegion L.sheets c₀ (coarseCube M c)) : L.IsExtension L'' (M * M') c₀ where
  pos := Nat.mul_pos h.pos h'.pos
  keep s hs u hu := by
    obtain ⟨t, hst, htu⟩ := hu.exists_between h'.pos
    obtain ⟨ht, hn, hl⟩ := h.keep s hs t hst
    obtain ⟨hu', hn', hl'⟩ := h'.keep t ht u htu
    exact ⟨hu', hn'.trans hn, hl'.trans hl⟩
  new u hu hold := by
    by_cases hmid : ∃ t ∈ L'.squares, IsSubsquare M' t u
    · obtain ⟨t, ht, htu⟩ := hmid
      obtain ⟨hin, hlev⟩ := h.new t ht fun s hs hst => hold s hs (hst.trans htu)
      refine ⟨fun up => ?_, fun s hs => ?_⟩
      · rw [← coarseCube_coarseCube, htu.coarseCube_cubeOn h'.pos]
        exact hin up
      · rw [(h'.keep t ht u htu).2.2]
        exact hlev s hs
    · obtain ⟨hin, hlev⟩ := h'.new u hu fun t ht htu => hmid ⟨t, ht, htu⟩
      refine ⟨fun up => ?_, fun s hs => ?_⟩
      · rw [← coarseCube_coarseCube]
        exact hc.trans (h.sameRegion_coarse (hin up))
      · obtain ⟨t, hst⟩ := exists_isSubsquare h.pos s
        obtain ⟨ht, -, hl⟩ := h.keep s hs t hst
        exact hl ▸ hlev t ht

open Classical in
/-- **Finitely many new regions.** -/
theorem exists_finset_regions (h : L.IsExtension L' M c₀) :
    ∃ T : Finset Vertex, (∀ r ∈ T, SameRegion L.sheets c₀ (coarseCube M r)) ∧
      ∀ c, SameRegion L.sheets c₀ (coarseCube M c) → ∃ r ∈ T, SameRegion L'.sheets r c := by
  set a : Vertex := ⟨M * c₀.x, M * c₀.y, M * c₀.z⟩ with ha
  have hz : (M : ℤ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hac : coarseCube M a = c₀ := by simp [ha, coarseCube, Int.mul_ediv_cancel_left _ hz]
  refine ⟨(insert a ((L'.squares ×ˢ Finset.univ).image fun t => t.1.cubeOn t.2)).filter
    fun r => SameRegion L.sheets c₀ (coarseCube M r), fun r hr => (Finset.mem_filter.1 hr).2,
    fun c hc => ?_⟩
  have hpath : SameRegion (subsheets M L.sheets) a c :=
    (sameRegion_subsheets_iff h.pos).2 (by rw [hac]; exact hc)
  clear hc
  induction hpath with
  | refl =>
    exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, by rw [hac]; exact .refl⟩, .refl⟩
  | @tail b d hab hstep ih =>
    have hd := (hac ▸ Lattice.sameRegion_coarse h.pos subset_rfl (hab.tail hstep) :
      SameRegion L.sheets c₀ (coarseCube M d))
    obtain ⟨s', -, up, rfl, rfl⟩ := hstep
    by_cases hs' : s' ∈ L'.squares
    · exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨(s', !up), by simp [hs'], rfl⟩), hd⟩, .refl⟩
    · obtain ⟨r, hr, hrb⟩ := ih
      exact ⟨r, hr, hrb.tail ⟨s', hs', up, rfl, rfl⟩⟩

end Layout.IsExtension

end FloerLinks.Lattice
