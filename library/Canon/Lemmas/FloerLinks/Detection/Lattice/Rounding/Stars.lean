/-
Lemmas only: the cubes seen from the points of a rounding.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Components
import Canon.Lemmas.FloerLinks.Detection.Lattice.SectorPotential
import Mathlib.Topology.Order.IntermediateValue

/-!
# The cubes seen from a point

A point sees the cubes that are within a quarter of the overlap of it and in the sector of its own
cube; their sets shrink near each point.  Potentials on sectors make potentials on these stars,
with the same changes on nested stars.  A point of a rounding is joined to the centre of each cube
it sees by two segments along which the cube is seen, and next to the middle of every sheet the
level fifteen sixteenths has a point that sees only that sheet.

## Main results

* `FloerLinks.Lattice.eventually_starCubes_subset`: the stars shrink nearby.
* `FloerLinks.Lattice.IsStarPotential.sub_eq_sub`: nested stars have one change.
* `FloerLinks.Lattice.joinedIn_centre_of_mem_starCubes`: paths along which a cube is seen.
* `FloerLinks.Lattice.exists_overlapFun_eq`: the point next to the middle of a sheet.
-/

open Grid.Cubical Finset

noncomputable section

namespace FloerLinks.Lattice

variable (κ : ℝ) (sheets : Set Square) (neg : Square → Bool) (A : Square → ℚ)

/-- The cubes within a quarter of the overlap of a point on each axis. -/
def nearCubes (p : ℝ × ℝ × ℝ) : Set Vertex :=
  {c | ∀ q, (normalCoord q c : ℝ) - κ / 4 ≤ pointCoord q p ∧
    pointCoord q p ≤ normalCoord q c + 1 + κ / 4}

/-- The near cubes in the sector of the cube of a point. -/
def starCubes (p : ℝ × ℝ × ℝ) : Set Vertex :=
  {c ∈ nearCubes κ p | InSector sheets (cubeAt p) c}

/-- A potential on a star: the changes off the sheets, the values on near sheets seen from it. -/
def IsStarPotential (p : ℝ × ℝ × ℝ) (u : Vertex → ℚ) : Prop :=
  (∀ s ∉ sheets, (∀ up, s.cubeOn up ∈ starCubes κ sheets p) →
    A s = u (s.cubeOn true) - u (s.cubeOn false)) ∧
  ∀ s ∈ sheets, (∀ up, s.cubeOn up ∈ nearCubes κ p) →
    s.cubeOn (neg s) ∈ starCubes κ sheets p → A s = u (s.cubeOn (neg s))

variable {κ sheets neg A} {v : Vertex} {o : Octant} {p p' : ℝ × ℝ × ℝ} {c d : Vertex}
  {R : Set Vertex}

/-- A cube containing a point is near it. -/
theorem mem_nearCubes_of_mem_closedCube (hκ : 0 ≤ κ) (h : p ∈ closedCube c) :
    c ∈ nearCubes κ p := fun q => ⟨by linarith [(h q).1], by linarith [(h q).2]⟩

/-- The near cubes are cubes at each vertex within a half of the point. -/
theorem exists_octant_of_mem_nearCubes (hκ₁ : κ ≤ 1)
    (hv : ∀ q, |pointCoord q p - normalCoord q v| ≤ 1 / 2) (h : c ∈ nearCubes κ p) :
    ∃ o, c = octantCube v o := by
  refine exists_eq_octantCube fun q => ?_
  obtain ⟨h₁, h₂⟩ := h q
  obtain ⟨h₃, h₄⟩ := abs_le.1 (hv q)
  have l : (normalCoord q c : ℝ) < normalCoord q v + 1 := by linarith
  have u : (normalCoord q v : ℝ) < normalCoord q c + 2 := by linarith
  have l' : normalCoord q c < normalCoord q v + 1 := by exact_mod_cast l
  have u' : normalCoord q v < normalCoord q c + 2 := by exact_mod_cast u
  omega

/-- The cube of a point at its nearest vertex. -/
theorem exists_octant_cubeAt (p : ℝ × ℝ × ℝ) :
    ∃ o, cubeAt p = octantCube (nearestVertex p) o :=
  exists_octant_of_mem_nearCubes (κ := 0) zero_le_one (abs_sub_nearestVertex p)
    (mem_nearCubes_of_mem_closedCube le_rfl (mem_closedCube_cubeAt p))

/-- An octant of positive weight after magnifying is near. -/
theorem mem_nearCubes_of_octantWeight_pos (hκ : 0 < κ)
    (hv : ∀ q, |pointCoord q p - normalCoord q v| ≤ 1 / 2)
    (h : 0 < octantWeight v o (magnifyAt κ v p)) : octantCube v o ∈ nearCubes κ p := by
  intro q
  obtain ⟨h₁, h₂⟩ := abs_le.1 (hv q)
  have hq := prod_ne_zero_iff.1 h.ne' q (mem_planes q)
  rw [magnifyAt, pointCoord_ofCoord, add_sub_cancel_left] at hq
  rw [normalCoord_octantCube]
  set t := pointCoord q p - normalCoord q v
  cases hs : o.side q <;> simp only [hs, sideWeight, if_true, if_false, Bool.false_eq_true] at hq ⊢
  · have h₃ : t / κ < 1 / 4 := lt_of_not_ge fun h' => hq (by rw [step_of_ge h', sub_self])
    rw [div_lt_iff₀ hκ] at h₃
    push_cast
    constructor <;> simp only [t] at * <;> linarith
  · have h₃ : -1 / 4 < t / κ := lt_of_not_ge fun h' => hq (step_of_le h')
    rw [lt_div_iff₀ hκ] at h₃
    push_cast
    constructor <;> simp only [t] at * <;> linarith

/-- Cubes at a common vertex: being in one sector is transitive. -/
theorem InSector.trans_of_octantCube (hac : ∀ w, IsAcuteAt sheets w) {o o' : Octant}
    (h : InSector sheets c (octantCube v o))
    (h' : InSector sheets (octantCube v o) (octantCube v o'))
    (hc : ∃ a, c = octantCube v a) : InSector sheets c (octantCube v o') := by
  obtain ⟨a, rfl⟩ := hc
  rw [inSector_iff hac] at h h' ⊢
  exact h.trans h'

/-- Two cubes of a point above `7/8` are in one sector. -/
theorem inSector_of_lt_overlapFun (hκ : 0 < κ) (hac : ∀ w, IsAcuteAt sheets w)
    (hR : IsRegion sheets R) (h : 7 / 8 < overlapFun κ sheets R p) (hc : p ∈ closedCube c)
    (hd : p ∈ closedCube d) : InSector sheets c d := by
  have hn := isNear_nearestVertex (shrinkPoint κ p)
  obtain ⟨o, -, hF, -⟩ := exists_sector_of_lt hac hR hn h
  obtain ⟨a, rfl, ha⟩ := exists_octant_of_mem_closedCube hn hF (shrinkPoint_mem_closedCube hκ hc)
  obtain ⟨b, rfl, hb⟩ := exists_octant_of_mem_closedCube hn hF (shrinkPoint_mem_closedCube hκ hd)
  exact (inSector_iff hac).2 (ha.symm.trans hb)

/-- **The stars shrink nearby.** -/
theorem eventually_starCubes_subset (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    (hR : IsRegion sheets R) (hp : 7 / 8 < overlapFun κ sheets R p) :
    ∀ᶠ a in nhds p,
      nearCubes κ a ⊆ nearCubes κ p ∧ starCubes κ sheets a ⊆ starCubes κ sheets p := by
  have key : ∀ (q : Plane) (r : ℝ), ∀ᶠ a in nhds p, ∀ n : ℤ, (n : ℝ) - r ≤ pointCoord q a →
      pointCoord q a ≤ n + 1 + r → (n : ℝ) - r ≤ pointCoord q p ∧ pointCoord q p ≤ n + 1 + r := by
    intro q r
    set t₀ := pointCoord q p
    have hmem : t₀ ∈ Set.Ioo ((⌈t₀ - r⌉ : ℝ) - 1 + r) (⌊t₀ + r⌋ + 1 - r) :=
      ⟨by linarith [Int.ceil_lt_add_one (t₀ - r)], by linarith [Int.lt_floor_add_one (t₀ + r)]⟩
    filter_upwards [((contDiff_pointCoord q).continuous.tendsto p).eventually
      (isOpen_Ioo.mem_nhds hmem)] with a ha n h₁ h₂
    have l : (n : ℝ) < ⌊t₀ + r⌋ + 1 := by linarith [ha.2]
    have u : ((⌈t₀ - r⌉ : ℤ) : ℝ) - 1 < n + 1 := by linarith [ha.1]
    have l' : n < ⌊t₀ + r⌋ + 1 := by exact_mod_cast l
    have u' : ⌈t₀ - r⌉ - 1 < n + 1 := by exact_mod_cast u
    have l'' := Int.le_floor.1 (show n ≤ ⌊t₀ + r⌋ by omega)
    have u'' := Int.ceil_le.1 (show ⌈t₀ - r⌉ ≤ n + 1 by omega)
    push_cast at u''
    constructor <;> linarith
  filter_upwards [key .xy (κ / 4), key .xz (κ / 4), key .yz (κ / 4), key .xy 0, key .xz 0,
    key .yz 0] with a h₁ h₂ h₃ g₁ g₂ g₃
  have hnear : nearCubes κ a ⊆ nearCubes κ p := fun c hc q => by
    cases q
    exacts [h₁ _ (hc .xy).1 (hc .xy).2, h₂ _ (hc .xz).1 (hc .xz).2, h₃ _ (hc .yz).1 (hc .yz).2]
  have hcube : p ∈ closedCube (cubeAt a) := fun q => by
    have h := mem_closedCube_cubeAt a q
    have e : ∀ n : ℤ, (n : ℝ) - 0 ≤ pointCoord q p ∧ pointCoord q p ≤ n + 1 + 0 →
        (n : ℝ) ≤ pointCoord q p ∧ pointCoord q p ≤ n + 1 := fun n h => by simpa using h
    cases q
    exacts [e _ (g₁ _ (by linarith [h.1]) (by linarith [h.2])),
      e _ (g₂ _ (by linarith [h.1]) (by linarith [h.2])),
      e _ (g₃ _ (by linarith [h.1]) (by linarith [h.2]))]
  refine ⟨hnear, fun c hc => ⟨hnear hc.1, ?_⟩⟩
  obtain ⟨o, rfl⟩ := exists_octant_of_mem_nearCubes hκ₁ (abs_sub_nearestVertex p) (hnear hc.1)
  obtain ⟨o', ho'⟩ := exists_octant_of_mem_nearCubes hκ₁ (abs_sub_nearestVertex p)
    (mem_nearCubes_of_mem_closedCube hκ.le hcube)
  exact InSector.trans_of_octantCube hac
    (ho' ▸ inSector_of_lt_overlapFun hκ hac hR hp (mem_closedCube_cubeAt p) hcube)
    (ho' ▸ hc.2) (exists_octant_cubeAt p)

/-- A square between two cubes at a vertex is a face there. -/
theorem exists_octantFace_of_cubeOn {s : Square} (h : ∀ up, ∃ a, s.cubeOn up = octantCube v a)
    (up : Bool) : ∃ a, s = octantFace v a s.plane ∧ a.side s.plane = up ∧
      s.cubeOn up = octantCube v a := by
  obtain ⟨a, ha⟩ := h up
  obtain ⟨b, hb⟩ := h (!up)
  have e : ∀ w q, normalCoord q (s.cubeOn w) =
      normalCoord q s.base - if q = s.plane ∧ w = false then 1 else 0 := fun w q => by
    obtain ⟨⟨x, y, z⟩, P⟩ := s
    cases P <;> cases q <;> cases w <;> simp [Square.cubeOn, Plane.normal, normalCoord]
  have hside : a.side s.plane = up := by
    have h₁ := e up s.plane
    have h₂ := e (!up) s.plane
    rw [ha, normalCoord_octantCube] at h₁
    rw [hb, normalCoord_octantCube] at h₂
    cases up <;> cases hw : a.side s.plane <;> cases hw' : b.side s.plane <;>
      simp [hw, hw'] at h₁ h₂ ⊢ <;> omega
  refine ⟨a, Square.ext (ext_normalCoord fun q => ?_) (plane_octantFace ..).symm, hside, ha⟩
  have h₁ := e up q
  rw [ha, normalCoord_octantCube] at h₁
  rw [normalCoord_base_octantFace, normalCoord_octantCube]
  by_cases hq : q = s.plane
  · subst hq
    cases up <;> simp [hside] at h₁ ⊢ <;> omega
  · simp only [hq, if_false, false_and] at h₁ ⊢
    omega

/-- **Potentials on sectors make potentials on stars.** -/
theorem exists_isStarPotential (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    (hpot : ∀ v o, ∃ u, IsSectorPotential sheets neg A v o u) (p : ℝ × ℝ × ℝ) :
    ∃ u, IsStarPotential κ sheets neg A p u := by
  obtain ⟨o₀, ho₀⟩ := exists_octant_cubeAt p
  obtain ⟨U, hU⟩ := hpot (nearestVertex p) o₀
  refine ⟨Function.extend (octantCube (nearestVertex p)) U 0, ?_⟩
  have hext := (octantCube_injective (nearestVertex p)).extend_apply U 0
  have hcubes : ∀ {s : Square}, (∀ up, s.cubeOn up ∈ nearCubes κ p) → ∀ up,
      ∃ a, s.cubeOn up = octantCube (nearestVertex p) a := fun h up =>
    exists_octant_of_mem_nearCubes hκ₁ (abs_sub_nearestVertex p) (h up)
  have hsec : ∀ {a}, octantCube (nearestVertex p) a ∈ starCubes κ sheets p →
      SameSector sheets (nearestVertex p) o₀ a := fun h => (inSector_iff hac).1 (ho₀ ▸ h.2)
  refine ⟨fun s hs hst => ?_, fun s hs hnear hneg => ?_⟩
  · obtain ⟨a, he, hside, hc⟩ := exists_octantFace_of_cubeOn (hcubes fun up => (hst up).1) true
    have h := (hU a s.plane (hsec (hc ▸ hst true))).1 fun hx => hs (he ▸ hx)
    have hc' : s.cubeOn false = octantCube (nearestVertex p) (a.flip s.plane) := by
      have := cubeOn_octantFace_not (nearestVertex p) a s.plane
      rwa [← he, hside] at this
    rw [faceChange, ← he, if_pos hside] at h
    rw [hc, hc', hext, hext]
    linarith
  · obtain ⟨a, he, hside, hc⟩ := exists_octantFace_of_cubeOn (hcubes hnear) (neg s)
    have h := (hU a s.plane (hsec (hc ▸ hneg))).2
      ⟨show octantFace _ _ _ ∈ sheets from he ▸ hs, by rw [← he]; exact hside.symm⟩
    rw [← he] at h
    rw [hc, hext, h]

/-- **Nested stars have one change.** -/
theorem IsStarPotential.sub_eq_sub (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    {u u' : Vertex → ℚ} (hu : IsStarPotential κ sheets neg A p u)
    (hu' : IsStarPotential κ sheets neg A p' u')
    (hsub : starCubes κ sheets p' ⊆ starCubes κ sheets p) (hc : c ∈ starCubes κ sheets p')
    (hd : d ∈ starCubes κ sheets p') : u' d - u' c = u d - u c := by
  obtain ⟨o₀, ho₀⟩ := exists_octant_cubeAt p'
  set v := nearestVertex p'
  obtain ⟨a, rfl⟩ := exists_octant_of_mem_nearCubes hκ₁ (abs_sub_nearestVertex p') hc.1
  obtain ⟨b, rfl⟩ := exists_octant_of_mem_nearCubes hκ₁ (abs_sub_nearestVertex p') hd.1
  have hsec : ∀ {w}, octantCube v w ∈ starCubes κ sheets p' → SameSector sheets v o₀ w :=
    fun h => (inSector_iff hac).1 (ho₀ ▸ h.2)
  -- a step between two cubes of the smaller star
  have hstep : ∀ w q, ¬IsExposed sheets v w q → octantCube v w ∈ starCubes κ sheets p' →
      octantCube v (w.flip q) ∈ starCubes κ sheets p' →
      u' (octantCube v (w.flip q)) - u' (octantCube v w) =
        u (octantCube v (w.flip q)) - u (octantCube v w) := by
    intro w q hq hw hw'
    have hboth : ∀ up, (octantFace v w q).cubeOn up ∈ starCubes κ sheets p' := fun up => by
      rcases Bool.eq_or_eq_not up (w.side q) with rfl | rfl
      · rwa [cubeOn_octantFace]
      · rwa [cubeOn_octantFace_not]
    have h₁ := hu.1 _ hq fun up => hsub (hboth up)
    have h₂ := hu'.1 _ hq hboth
    rw [← cubeOn_octantFace v w q, ← cubeOn_octantFace_not v w q]
    cases w.side q <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
  -- flipping toward a near cube stays near
  have hmix : ∀ (w w' : Octant) (q : Plane), w.side q ≠ w'.side q →
      octantCube v w ∈ nearCubes κ p' → octantCube v w' ∈ nearCubes κ p' →
      octantCube v (w.flip q) ∈ nearCubes κ p' := fun w w' q hne hw hw' r => by
    have e : (w.flip q).side r = w.side r ∨ (w.flip q).side r = w'.side r := by
      by_cases hr : r = q
      · subst hr
        right
        rw [Octant.side_flip_self]
        revert hne
        cases w.side r <;> cases w'.side r <;> simp
      · exact .inl (w.side_flip_of_ne hr)
    rw [normalCoord_octantCube]
    rcases e with e | e <;> rw [e, ← normalCoord_octantCube]
    exacts [hw r, hw' r]
  refine (hac v).induction_toward ((hsec hc).symm.trans (hsec hd))
    (P := fun a b => octantCube v a ∈ starCubes κ sheets p' →
      octantCube v b ∈ starCubes κ sheets p' →
      u' (octantCube v b) - u' (octantCube v a) = u (octantCube v b) - u (octantCube v a))
    (fun _ _ _ => by ring) (fun a b q hq hne ih ha hb => ?_) (fun a b q hq hne ih ha hb => ?_) hc hd
  · have hm : octantCube v (a.flip q) ∈ starCubes κ sheets p' := ⟨hmix a b q hne ha.1 hb.1,
      ho₀ ▸ (inSector_iff hac).2 ((hsec ha).trans (SameSector.flip hq))⟩
    linarith [ih hm hb, hstep a q hq ha hm]
  · have hm : octantCube v (b.flip q) ∈ starCubes κ sheets p' := ⟨hmix b a q hne.symm hb.1 ha.1,
      ho₀ ▸ (inSector_iff hac).2 ((hsec hb).trans (SameSector.flip hq))⟩
    linarith [ih ha hm, hstep b q hq hb hm]

/-- Nested stars have one value if the smaller is grounded. -/
theorem IsStarPotential.eq_of_mem (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    {u u' : Vertex → ℚ} (hu : IsStarPotential κ sheets neg A p u)
    (hu' : IsStarPotential κ sheets neg A p' u') (hnear : nearCubes κ p' ⊆ nearCubes κ p)
    (hsub : starCubes κ sheets p' ⊆ starCubes κ sheets p) {s : Square} (hs : s ∈ sheets)
    (hsn : ∀ up, s.cubeOn up ∈ nearCubes κ p') (hneg : s.cubeOn (neg s) ∈ starCubes κ sheets p')
    (hc : c ∈ starCubes κ sheets p') : u' c = u c := by
  have h₁ := hu.2 s hs (fun up => hnear (hsn up)) (hsub hneg)
  have h₂ := hu'.2 s hs hsn hneg
  have h₃ := hu.sub_eq_sub hκ₁ hac hu' hsub hneg hc
  linarith

/-- **Paths along which a cube is seen.** -/
theorem joinedIn_centre_of_mem_starCubes (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt sheets w) (hR : IsRegion sheets R) (hp : p ∈ rounding κ sheets R)
    (hc : c ∈ starCubes κ sheets p) :
    JoinedIn {x ∈ rounding κ sheets R | c ∈ starCubes κ sheets x} p (centre c) := by
  set v := nearestVertex p
  have hv : ∀ q, |pointCoord q p - normalCoord q v| ≤ 1 / 2 := abs_sub_nearestVertex p
  obtain ⟨o, ho, hF, heq⟩ := exists_sector_of_lt_overlapFun hκ hκ₁ hac hR (isNear_nearestVertex p)
    (lt_of_lt_of_le (by norm_num) hp)
  obtain ⟨a, rfl⟩ := exists_octant_of_mem_nearCubes hκ₁ hv hc.1
  -- the sector of the point is that of the cube
  have hoa : SameSector sheets v o a := by
    rw [← sectorFun_shrinkPoint hκ hκ₁ (isNear_nearestVertex p)] at hF
    obtain ⟨b, hb, hsb⟩ := exists_octant_of_mem_closedCube
      (isNear_shrinkPoint hκ hκ₁ (isNear_nearestVertex p)) hF
      (shrinkPoint_mem_closedCube hκ (mem_closedCube_cubeAt p))
    exact hsb.trans ((inSector_iff hac).1 (hb ▸ hc.2))
  obtain ⟨d, hd⟩ := (hac v).exists_direction o
  -- a point in the half cube round the vertex where the sector weighs enough sees the cube
  have hgood : ∀ x, (∀ q, |pointCoord q x - normalCoord q v| ≤ 1 / 2) →
      15 / 16 ≤ sectorFun sheets v o (magnifyAt κ v x) → octantCube v a ∈ nearCubes κ x →
      x ∈ rounding κ sheets R ∧ octantCube v a ∈ starCubes κ sheets x := by
    intro x hx hFx hnear
    have hn : IsNear v x := fun q => (hx q).trans_lt (by norm_num)
    refine ⟨hFx.trans_eq ?_, hnear, ?_⟩
    · rw [overlapFun_eq_of_lt hκ hκ₁ hac hR hn ho (by linarith), cutoff_of_ge (by linarith),
        mul_one]
    · have h7 : 7 / 8 < sectorFun sheets v o (magnifyAt κ v x) := by linarith
      rw [← sectorFun_shrinkPoint hκ hκ₁ hn] at h7
      obtain ⟨b, hb, hsb⟩ := exists_octant_of_mem_closedCube (isNear_shrinkPoint hκ hκ₁ hn) h7
        (shrinkPoint_mem_closedCube hκ (mem_closedCube_cubeAt x))
      rw [hb, inSector_iff hac]
      exact hsb.symm.trans hoa
  set z := centre (octantCube v a)
  have hz : ∀ q, pointCoord q z - normalCoord q v = if a.side q then 1 / 2 else -(1 / 2) :=
    fun q => by
    have e : pointCoord q z = (normalCoord q (octantCube v a) : ℝ) + 1 / 2 := by cases q <;> rfl
    rw [e, normalCoord_octantCube]
    cases a.side q <;> simp
    ring
  let G : Plane → Prop := fun q => d q = 0 ∨ a.side q = decide (d q = -1)
  have hdec : DecidablePred G := fun q => instDecidableOr
  let m : ℝ × ℝ × ℝ := ofCoord fun q => if G q then pointCoord q z else pointCoord q p
  -- convexity
  have hcoord : ∀ (x y : ℝ × ℝ × ℝ) (q : Plane) (t : ℝ), pointCoord q (x + t • (y - x)) =
      (1 - t) * pointCoord q x + t * pointCoord q y := fun x y q t => by
    rw [pointCoord_add_smul, show pointCoord q (y - x) = pointCoord q y - pointCoord q x by
      cases q <;> rfl]
    ring
  have hconv : ∀ (x y : ℝ × ℝ × ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      (∀ q, |pointCoord q x - normalCoord q v| ≤ 1 / 2) →
      (∀ q, |pointCoord q y - normalCoord q v| ≤ 1 / 2) →
      octantCube v a ∈ nearCubes κ x → octantCube v a ∈ nearCubes κ y →
      (∀ q, |pointCoord q (x + t • (y - x)) - normalCoord q v| ≤ 1 / 2) ∧
        octantCube v a ∈ nearCubes κ (x + t • (y - x)) := by
    intro x y t h0 h1 hx hy hx' hy'
    have h1' := sub_nonneg.2 h1
    refine ⟨fun q => ?_, fun q => ?_⟩ <;> rw [hcoord]
    · obtain ⟨a₁, a₂⟩ := abs_le.1 (hx q)
      obtain ⟨b₁, b₂⟩ := abs_le.1 (hy q)
      rw [abs_le]
      constructor <;> nlinarith
    · obtain ⟨a₁, a₂⟩ := hx' q
      obtain ⟨b₁, b₂⟩ := hy' q
      constructor <;> nlinarith
  have hznear : octantCube v a ∈ nearCubes κ z :=
    mem_nearCubes_of_mem_closedCube hκ.le (centre_mem_closedCube _)
  have hzv : ∀ q, |pointCoord q z - normalCoord q v| ≤ 1 / 2 := fun q => by
    rw [hz]; split_ifs <;> norm_num
  have hmv : ∀ q, |pointCoord q m - normalCoord q v| ≤ 1 / 2 := fun q => by
    simp only [m, pointCoord_ofCoord]
    split_ifs
    exacts [hzv q, hv q]
  have hmnear : octantCube v a ∈ nearCubes κ m := fun q => by
    simp only [m, pointCoord_ofCoord]
    split_ifs
    exacts [hznear q, hc.1 q]
  -- first against the direction
  have hfirst : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      15 / 16 ≤ sectorFun sheets v o (magnifyAt κ v (p + t • (m - p))) := by
    intro t h0 h1
    have e : magnifyAt κ v (p + t • (m - p)) = magnifyAt κ v p + t • (κ⁻¹ • (m - p)) := by
      refine ext_pointCoord fun q => ?_
      rw [magnifyAt, pointCoord_ofCoord, pointCoord_add_smul, pointCoord_add_smul, magnifyAt,
        pointCoord_ofCoord, show pointCoord q (κ⁻¹ • (m - p)) = κ⁻¹ * pointCoord q (m - p) by
          cases q <;> rfl, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [e]
    refine le_trans ?_ (sectorFun_le_sectorFun_add hd _ (fun q => ?_) h0)
    · rw [zero_smul, add_zero, ← heq]
      exact hp
    rw [show pointCoord q (κ⁻¹ • (m - p)) = κ⁻¹ * pointCoord q (m - p) by cases q <;> rfl,
        mul_assoc]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hκ.le) ?_
    rw [show pointCoord q (m - p) = pointCoord q m - pointCoord q p by cases q <;> rfl]
    simp only [m, pointCoord_ofCoord]
    split_ifs with hG
    · obtain ⟨a₁, a₂⟩ := abs_le.1 (hv q)
      have hzq := hz q
      rcases hG with h | h
      · simp [h]
      rcases eq_or_ne (d q) 0 with h' | h'
      · simp [h']
      obtain ⟨o', hs', he'⟩ : ∃ o', SameSector sheets v o o' ∧ IsExposed sheets v o' q := by
        by_contra! hne
        exact h' ((hd.1 q).2 hne)
      rw [hd.2 o' q hs' he'] at h ⊢
      cases hside : o'.side q <;> simp [hside] at h ⊢ <;> simp [h] at hzq <;> linarith
    · simp
  -- then the cubes left are all in the sector
  have hsecond : ∀ x, (∀ q, G q → pointCoord q x = pointCoord q z) →
      15 / 16 ≤ sectorFun sheets v o (magnifyAt κ v x) := by
    intro x hx
    classical
    refine le_trans (show (15 : ℝ) / 16 ≤ 1 by norm_num) (le_of_eq ?_)
    rw [sectorFun, ← sum_octantWeight v (magnifyAt κ v x)]
    refine (sum_subset (subset_univ _) fun b _ hb => by_contra fun hw => hb ?_).symm
    rw [mem_sector]
    -- an octant of positive weight agrees with the cube where it has settled
    have hagree : ∀ q, G q → b.side q = a.side q := fun q hq => by
      have hbq := prod_ne_zero_iff.1 hw q (mem_planes q)
      rw [magnifyAt, pointCoord_ofCoord, add_sub_cancel_left, hx q hq, hz] at hbq
      have hk : (1 / 4 : ℝ) ≤ 1 / 2 / κ := by rw [le_div_iff₀ hκ]; linarith
      have hk' : -(1 / 2 : ℝ) / κ ≤ -1 / 4 := by rw [div_le_iff₀ hκ]; linarith
      cases hb' : b.side q <;> cases ha' : a.side q <;> simp only [hb', ha', sideWeight,
        if_true, if_false, Bool.false_eq_true] at hbq ⊢
      · exact absurd (by rw [step_of_ge hk, sub_self]) hbq
      · exact absurd (step_of_le hk') hbq
    -- change the other axes one after another
    have move : ∀ (w : Octant) (q : Plane), SameSector sheets v o w → w.side q = a.side q →
        ∃ w', SameSector sheets v o w' ∧ w'.side q = b.side q ∧
          ∀ r, r ≠ q → w'.side r = w.side r := by
      intro w q hw hwq
      by_cases hq : b.side q = a.side q
      · exact ⟨w, hw, hwq.trans hq.symm, fun _ _ => rfl⟩
      refine ⟨w.flip q, (hd.sameSector_flip hw ?_).2, ?_, fun r hr => w.side_flip_of_ne hr⟩
      · have hnG : ¬G q := fun h => hq (hagree q h)
        simp only [G, not_or] at hnG
        rw [hwq]
        obtain ⟨h₀, h₁⟩ := hnG
        intro e
        cases has : a.side q <;> simp [has] at e h₁ <;> omega
      · rw [Octant.side_flip_self, hwq]
        revert hq
        cases b.side q <;> cases a.side q <;> simp
    obtain ⟨w₁, s₁, e₁, k₁⟩ := move a .yz hoa rfl
    obtain ⟨w₂, s₂, e₂, k₂⟩ := move w₁ .xz s₁ (k₁ .xz (by decide))
    obtain ⟨w₃, s₃, e₃, k₃⟩ := move w₂ .xy s₂ ((k₂ .xy (by decide)).trans (k₁ .xy (by decide)))
    have : w₃ = b := Octant.ext_side fun q => by
      cases q
      · exact e₃
      · rw [k₃ .xz (by decide), e₂]
      · rw [k₃ .yz (by decide), k₂ .yz (by decide), e₁]
    exact this ▸ s₃
  have hseg : ∀ x y : ℝ × ℝ × ℝ, (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      x + t • (y - x) ∈ {x ∈ rounding κ sheets R | octantCube v a ∈ starCubes κ sheets x}) →
      JoinedIn {x ∈ rounding κ sheets R | octantCube v a ∈ starCubes κ sheets x} x y := by
    intro x y h
    refine JoinedIn.of_segment_subset ?_
    rw [segment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht.1 ht.2
  refine (hseg p m fun t h0 h1 => ?_).trans (hseg m z fun t h0 h1 => ?_)
  · obtain ⟨g₁, g₂⟩ := hconv p m t h0 h1 hv hmv hc.1 hmnear
    exact hgood _ g₁ (hfirst t h0 h1) g₂
  · obtain ⟨g₁, g₂⟩ := hconv m z t h0 h1 hmv hzv hmnear hznear
    refine hgood _ g₁ (hsecond _ fun q hq => ?_) g₂
    rw [hcoord]
    simp only [m, pointCoord_ofCoord, if_pos hq]
    ring

/-- **The point next to the middle of a sheet.** -/
theorem exists_overlapFun_eq (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    (hR : IsRegion sheets R) {s : Square} (hs : s ∈ sheets) {up : Bool} (hc : s.cubeOn up ∈ R) :
    ∃ x ∈ rounding κ sheets R, ∃ a, overlapFun κ sheets R x = 15 / 16 ∧
      s = octantFace (nearestVertex x) a s.plane ∧ a.side s.plane = up ∧
      (∀ b, 0 < octantWeight (nearestVertex x) b (magnifyAt κ (nearestVertex x) x) →
        b = a ∨ b = a.flip s.plane) ∧
      (∀ w, s.cubeOn w ∈ nearCubes κ x) ∧ s.cubeOn up ∈ starCubes κ sheets x := by
  obtain ⟨τ, ⟨hτ₀, hτ₁⟩, hτ⟩ : ∃ τ ∈ Set.Ioo (0 : ℝ) (1 / 4), step τ = 15 / 16 := by
    refine intermediate_value_Ioo (by norm_num) contDiff_step.continuous.continuousOn ⟨?_, ?_⟩
    · have h := step_neg 0
      rw [neg_zero] at h
      linarith
    · rw [step_of_ge (le_refl _)]
      norm_num
  let x : ℝ × ℝ × ℝ := ofCoord fun q => normalCoord q s.base +
    if q = s.plane then (if up then κ * τ else -(κ * τ)) else 1 / 2
  have hκτ : κ * τ < 1 / 4 := by nlinarith
  have hκτ₀ : 0 < κ * τ := mul_pos hκ hτ₀
  have hxq : ∀ q, pointCoord q x = normalCoord q s.base +
      if q = s.plane then (if up then κ * τ else -(κ * τ)) else 1 / 2 := fun q =>
    pointCoord_ofCoord _ q
  set v := nearestVertex x
  have hv : ∀ q, normalCoord q v = normalCoord q s.base + if q = s.plane then 0 else 1 :=
    fun q => by
    have e : normalCoord q v = ⌊pointCoord q x + 1 / 2⌋ := by cases q <;> rfl
    rw [e, hxq, Int.floor_eq_iff]
    split_ifs <;> push_cast <;> constructor <;> linarith
  let a : Octant := (decide (s.plane = .yz) && up, decide (s.plane = .xz) && up,
    decide (s.plane = .xy) && up)
  have ha : ∀ q, a.side q = (decide (s.plane = q) && up) := fun q => by cases q <;> rfl
  have hface : s = octantFace v a s.plane := by
    refine Square.ext (ext_normalCoord fun q => ?_) (plane_octantFace ..).symm
    rw [normalCoord_base_octantFace, normalCoord_octantCube, hv, ha]
    by_cases hq : q = s.plane
    · simp [hq]
    · simp [hq, Ne.symm hq]
  have hside : a.side s.plane = up := by simp [ha]
  have hw : ∀ (b : Octant) q,
      sideWeight (b.side q) (pointCoord q (magnifyAt κ v x) - normalCoord q v) =
      if q = s.plane then (if b.side q = up then 15 / 16 else 1 / 16)
      else if b.side q then 0 else 1 := by
    intro b q
    rw [magnifyAt, pointCoord_ofCoord, add_sub_cancel_left, hxq, hv]
    by_cases hq : q = s.plane
    · subst hq
      simp only [if_true, add_zero, add_sub_cancel_left]
      cases up <;> cases b.side s.plane <;>
        simp [sideWeight, neg_div, mul_div_cancel_left₀ _ hκ.ne', step_neg, hτ] <;> norm_num
    · simp only [if_neg hq]
      push_cast
      have e : step (((2 : ℝ)⁻¹ - 1) / κ) = 0 :=
        step_of_le (by rw [div_le_iff₀ hκ]; linarith)
      cases b.side q <;> simp [sideWeight, e]
  have honly : ∀ b, 0 < octantWeight v b (magnifyAt κ v x) → b = a ∨ b = a.flip s.plane := by
    intro b hb
    have hoff : ∀ q, q ≠ s.plane → b.side q = a.side q := fun q hq => by
      have h := prod_ne_zero_iff.1 hb.ne' q (mem_planes q)
      rw [hw, if_neg hq] at h
      rw [ha]
      cases hb' : b.side q <;> simp [hb', Ne.symm hq] at h ⊢
    by_cases hp : b.side s.plane = a.side s.plane
    · exact .inl (Octant.ext_side fun q => (eq_or_ne q s.plane).elim (fun e => e ▸ hp) (hoff q))
    · refine .inr (Octant.ext_side fun q => ?_)
      rcases eq_or_ne q s.plane with rfl | hq
      · rw [Octant.side_flip_self]
        revert hp
        cases b.side s.plane <;> cases a.side s.plane <;> simp
      · rw [a.side_flip_of_ne hq, hoff q hq]
  have hwa : octantWeight v a (magnifyAt κ v x) = 15 / 16 := by
    rw [octantWeight, ← mul_prod_erase _ _ (mem_planes s.plane), hw, if_pos rfl, if_pos hside,
      prod_eq_one fun q hq => ?_, mul_one]
    rw [hw, if_neg (ne_of_mem_erase hq), ha]
    simp [Ne.symm (ne_of_mem_erase hq)]
  have hexp : IsExposed sheets v a s.plane := show _ ∈ sheets from hface ▸ hs
  have hF : sectorFun sheets v a (magnifyAt κ v x) = 15 / 16 := by
    rw [← hwa, sectorFun]
    refine sum_eq_single a (fun b hb hne => by_contra fun hwb => ?_)
      fun h => absurd mem_sector_self h
    rcases honly b ((octantWeight_nonneg v b _).lt_of_ne' hwb) with rfl | rfl
    · exact hne rfl
    · exact (hac v).sameSector_flip_iff.1 (mem_sector.1 hb) hexp
  have hcube : s.cubeOn up = octantCube v a :=
    hside ▸ (congrArg (·.cubeOn (a.side s.plane)) hface).trans (cubeOn_octantFace v a s.plane)
  have hval : overlapFun κ sheets R x = 15 / 16 := by
    rw [overlapFun_eq_of_lt hκ hκ₁ hac hR (isNear_nearestVertex x) (hcube ▸ hc) (by
      rw [hF]; norm_num), hF, cutoff_of_ge (by norm_num), mul_one]
  have hnear : ∀ w, s.cubeOn w ∈ nearCubes κ x := by
    intro w q
    have e : normalCoord q (s.cubeOn w) =
        normalCoord q s.base - if q = s.plane ∧ w = false then 1 else 0 := by
      obtain ⟨⟨x, y, z⟩, P⟩ := s
      cases P <;> cases q <;> cases w <;> simp [Square.cubeOn, Plane.normal, normalCoord]
    rw [e, hxq]
    have : κ * τ ≤ κ / 4 := by nlinarith
    by_cases hq : q = s.plane
    · cases w <;> cases up <;> simp [hq] <;> constructor <;> linarith
    · simp [hq]
      constructor <;> linarith
  refine ⟨x, hval.ge, a, hval, hface, hside, honly, hnear, hnear up, ?_⟩
  refine inSector_of_lt_overlapFun hκ hac hR (by rw [hval]; norm_num) (mem_closedCube_cubeAt x)
    fun q => ?_
  have e : normalCoord q (s.cubeOn up) =
      normalCoord q s.base - if q = s.plane ∧ up = false then 1 else 0 := by
    obtain ⟨⟨x, y, z⟩, P⟩ := s
    cases P <;> cases q <;> cases up <;> simp [Square.cubeOn, Plane.normal, normalCoord]
  rw [e, hxq]
  by_cases hq : q = s.plane
  · cases up <;> simp [hq] <;> constructor <;> linarith
  · simp [hq]
    norm_num

end FloerLinks.Lattice

end
