/-
Lemmas only: the signs on the faces next to a rim opposite to a sign.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.FaceClimb
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.RimShape

/-!
# The faces beside the rim

For a map with its rim in the faces of one sign next to those of the other, each face has the
pushed values above a half where it is farther than `δ` from its border.  On a side near its
straight end either the values are so up to the side, or a face of the other sign begins there and
the pushed values rise inwards where they are small.

## Main results

* `FloerLinks.Lattice.HasOppositeRim.pushed_of_inner`
* `FloerLinks.Lattice.HasOppositeRim.side_or_edgeFace`
-/

noncomputable section

open Set Grid.Cubical
open scoped ContDiff Manifold

namespace FloerLinks.Lattice

/-- The sign of an exposed face of a sector is that of the square seen from its side. -/
theorem Layout.faceUnit_eq_sideFactor (L : Layout) {v : Vertex} {o : Octant} {p : Plane}
    (he : IsExposed L.sheets v o p) :
    faceUnit L.sheets L.neg v o p = L.sideFactor (octantFace v o p) (o.side p) := by
  simp [faceUnit, IsNegFace, he, sideFactor]

/-- Every corner of a square, seen from a side. -/
theorem exists_corner (s : Square) (up : Bool) (hi : Plane → Bool) :
    ∃ v o, octantFace v o s.plane = s ∧ o.side s.plane = up ∧
      normalCoord s.plane v = normalCoord s.plane s.base ∧ ∀ q, q ≠ s.plane →
        o.side q = !hi q ∧ normalCoord q v = normalCoord q s.base + if hi q then 1 else 0 := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  let c : Plane → Bool := fun q => if q = p then up else !hi q
  let n : Plane → ℤ := fun q => normalCoord q ⟨x, y, z⟩ +
    if q = p then 0 else if hi q then 1 else 0
  refine ⟨⟨n .yz, n .xz, n .xy⟩, (c .yz, c .xz, c .xy), ?_, ?_, ?_, fun q hq => ?_⟩
  · cases p <;> simp [octantFace, n, c, normalCoord]
    all_goals
      constructor <;> split_ifs <;> simp_all
  · cases p <;> simp [Octant.side, c]
  · cases p <;> simp [normalCoord, n]
  · cases p <;> cases q <;> simp [Octant.side, c, normalCoord, n] at hq ⊢

/-- A square has with a corner the points between it and the far ends. -/
theorem mem_carrier_octantFace {v : Vertex} {o : Octant} {p : Plane} {y : ℝ × ℝ × ℝ}
    (hp : pointCoord p y = normalCoord p v)
    (hq : ∀ q, q ≠ p → if o.side q then pointCoord q y - normalCoord q v ∈ Icc (0 : ℝ) 1
      else pointCoord q y - normalCoord q v ∈ Icc (-1 : ℝ) 0) :
    y ∈ (octantFace v o p).carrier := by
  have key : ∀ a : Octant, (∀ q, q ≠ p → a.side q = o.side q) →
      y ∈ closedCube (octantCube v a) := fun a ha q => by
    rw [normalCoord_octantCube]
    by_cases hqp : q = p
    · subst hqp
      rw [hp]
      cases a.side q <;> simp
    · have := hq q hqp
      rw [ha q hqp]
      cases hs : o.side q <;> simp [hs] at this ⊢ <;> constructor <;> linarith
  have e₁ := cubeOn_octantFace v o p
  have e₂ := cubeOn_octantFace v (o.flip p) p
  rw [octantFace_flip, Octant.side_flip_self] at e₂
  have k₁ := key o fun _ _ => rfl
  have k₂ := key (o.flip p) fun q hq' => Octant.side_flip_of_ne _ hq'
  refine mem_carrier_iff.2 ?_
  cases hs : o.side p <;> rw [hs] at e₁ e₂
  · exact ⟨e₂.symm ▸ k₂, e₁.symm ▸ k₁⟩
  · exact ⟨e₁.symm ▸ k₁, e₂.symm ▸ k₂⟩

variable {N : ℕ} {κ a δ : ℝ} {L : Layout} {c₀ v : Vertex} {o : Octant}
  {P : Canon.Sutured.Piece Canon.SphereThree} {φ : Canon.SphereThree → ℂ}
  {e : Canon.SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ Canon.SphereThree} {g : Space → ℂ}
  {G : ℝ × ℝ × ℝ → ℂ} {s : Square} {up : Bool} {y : ℝ × ℝ × ℝ}

/-- Where a face of the other sign is near a point of a face, it is seen along the near axes. -/
theorem near_sectorFace (hN : 0 < N) (hyC : y ∈ closedCube (octantCube v o)) {b : Octant}
    {p' : Plane} {z : Space} (hz : z ∈ faceBox N v b p')
    (hd : ∀ q, |latticeSpace N y (axisIndex q) - z (axisIndex q)| * N ≤ δ) {q : Plane}
    (hq : δ < |pointCoord q y - normalCoord q v|) : p' ≠ q ∧ b.side q = o.side q := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hdq : |pointCoord q y - z (axisIndex q) * N| ≤ δ := by
    refine le_trans (le_of_eq ?_) (hd q)
    rw [latticeSpace_apply, ← abs_of_pos hN', ← abs_mul, abs_of_pos hN', sub_mul,
      div_mul_cancel₀ _ hN'.ne']
  have hy := hyC q
  rw [normalCoord_octantCube] at hy
  refine ⟨fun h => ?_, ?_⟩
  · subst h
    rw [hz.2] at hdq
    linarith
  · have hzq : if b.side q then z (axisIndex q) * N - normalCoord q v ∈ Icc (0 : ℝ) 1
        else z (axisIndex q) * N - normalCoord q v ∈ Icc (-1 : ℝ) 0 := hz.1 q
    obtain ⟨h₁, h₂⟩ := abs_le.1 hdq
    cases hb : b.side q <;> cases ho : o.side q <;> simp [hb, ho] at hzq hy ⊢
    all_goals
      rcases abs_cases (pointCoord q y - normalCoord q v) with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> linarith

/-- **At a point of a face** the pushed value is at least a half, unless the face is not of the
sign and one of the sign is near. -/
theorem HasOppositeRim.pushed_or_near (hrim : HasOppositeRim N a δ L c₀ g) (hN : 0 < N)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hg : IsPlacedSheet N κ L c₀ P φ e g) (ha : a = 1 ∨ a = -1)
    (hs : L.IsFaceOf c₀ s up) (hG : IsCubeExtension N g (s.cubeOn up) G)
    (hface : octantFace v o s.plane = s) (hup : o.side s.plane = up) (hy : y ∈ s.carrier)
    (hclose : ∀ q, |pointCoord q y - normalCoord q v| ≤ 5 / 8) :
    1 / 2 ≤ L.sideFactor s up * (G y).im ∨ (L.sideFactor s up = -a ∧
      ∃ h ∈ sectorFaces L.sheets v o, faceUnit L.sheets L.neg v h.1 h.2 = a ∧
        ∃ z ∈ faceBox N v h.1 h.2,
          ∀ q, |latticeSpace N y (axisIndex q) - z (axisIndex q)| * N ≤ δ) := by
  have hcube := cubeOn_eq_octantCube hface hup
  have hreg : SameRegion L.sheets c₀ (octantCube v o) := hcube ▸ hs.2
  obtain ⟨Gs, hGs, he, -⟩ := hg.sector v o hreg
  have hexp : IsExposed L.sheets v o s.plane := show octantFace v o s.plane ∈ L.sheets from
    hface.symm ▸ hs.1
  have hmem : (o, s.plane) ∈ sectorFaces L.sheets v o := mem_sectorFaces.2 ⟨.refl, hexp⟩
  have hunit : faceUnit L.sheets L.neg v o s.plane = L.sideFactor s up := by
    rw [L.faceUnit_eq_sideFactor hexp, hface, hup]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hyC : y ∈ closedCube (octantCube v o) := hcube ▸ mem_closedCube_of_mem_carrier hy up
  have hv : normalCoord s.plane v = normalCoord s.plane s.base := by
    rw [← hface]
    cases hp : s.plane <;> simp [octantFace, normalCoord]
  have hbox : latticeSpace N y ∈ faceBox N v o s.plane :=
    ⟨(latticeSpace_mem_octantBox_iff hN).2 hyC, by
      rw [latticeSpace_apply, div_mul_cancel₀ _ hN', pointCoord_eq_of_mem_carrier hy, hv]⟩
  rw [(hG.eq_sector hN hac hcube.symm hs.2 hGs he (mem_closedCube_of_mem_carrier hy up)).1]
  by_cases h : L.sideFactor s up = a
  · left
    rw [h]
    exact hrim.same v o hreg Gs ⟨hGs, he⟩ _ hmem (hunit.trans h) _ hbox
  have hneg : L.sideFactor s up = -a := by
    rcases (abs_eq zero_le_one).1 (L.abs_sideFactor s up) with h₁ | h₁ <;>
      rcases ha with rfl | rfl <;> simp_all
  by_cases hno : ∀ h' ∈ sectorFaces L.sheets v o, faceUnit L.sheets L.neg v h'.1 h'.2 = a →
      ∀ z ∈ faceBox N v h'.1 h'.2,
        ∃ q, δ < |latticeSpace N y (axisIndex q) - z (axisIndex q)| * N
  · left
    rw [hneg]
    have := hrim.opposite v o hreg Gs ⟨hGs, he⟩ _ hmem (hunit.trans hneg) _ hbox (fun q => by
      rw [latticeSpace_apply, div_mul_cancel₀ _ hN']; exact hclose q) hno
    linarith
  · push Not at hno
    obtain ⟨h', hh', hu, z, hz, hd⟩ := hno
    exact .inr ⟨hneg, h', hh', hu, z, hz, hd⟩

/-- Two faces of one sector at one plane and side are one. -/
theorem eq_of_sides (hac : ∀ w, IsAcuteAt L.sheets w) {b : Octant} {p : Plane}
    (hexp : IsExposed L.sheets v o p) (hb : (b, p) ∈ sectorFaces L.sheets v o)
    (h : ∀ q, q ≠ p → b.side q = o.side q) : b = o := by
  obtain ⟨hsec, hbe⟩ := mem_sectorFaces.1 hb
  have key : ∀ q, b.side q = o.side q := fun q => by
    by_cases hq : q = p
    · exact hq ▸ (hac v o b p hsec hexp hbe).symm
    · exact h q hq
  exact Prod.ext (key .yz) (Prod.ext (key .xz) (key .xy))

/-- **Away from the border of a face** the pushed value is at least a half. -/
theorem HasOppositeRim.pushed_of_inner (hrim : HasOppositeRim N a δ L c₀ g) (hN : 0 < N)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hg : IsPlacedSheet N κ L c₀ P φ e g) (ha : a = 1 ∨ a = -1)
    (hs : L.IsFaceOf c₀ s up) (hG : IsCubeExtension N g (s.cubeOn up) G) (hy : y ∈ s.carrier)
    (hin : ∀ q, q ≠ s.plane →
      (normalCoord q s.base : ℝ) + δ < pointCoord q y ∧
        pointCoord q y < normalCoord q s.base + 1 - δ) :
    1 / 2 ≤ L.sideFactor s up * (G y).im := by
  obtain ⟨v, o, hface, hup, hv, hcorner⟩ := exists_corner s up
    fun q => decide (1 / 2 < pointCoord q y - normalCoord q s.base)
  have hclose : ∀ q, |pointCoord q y - normalCoord q v| ≤ 5 / 8 := fun q => by
    by_cases hq : q = s.plane
    · rw [hq, pointCoord_eq_of_mem_carrier hy, hv, sub_self, abs_zero]
      norm_num
    · have := pointCoord_mem_of_mem_carrier hy q
      rw [if_neg hq] at this
      rw [(hcorner q hq).2, abs_le]
      by_cases h : 1 / 2 < pointCoord q y - normalCoord q s.base <;> simp only [h, decide_true,
        decide_false, if_true, Bool.false_eq_true, if_false] <;> push_cast <;>
        constructor <;> linarith
  refine (hrim.pushed_or_near hN hac hg ha hs hG hface hup hy hclose).resolve_right ?_
  rintro ⟨hneg, ⟨b, p'⟩, hb, hu, z, hz, hd⟩
  have hyC : y ∈ closedCube (octantCube v o) :=
    cubeOn_eq_octantCube hface hup ▸ mem_closedCube_of_mem_carrier hy up
  have hkey : ∀ q, q ≠ s.plane → p' ≠ q ∧ b.side q = o.side q := fun q hq => by
    refine near_sectorFace hN hyC hz hd ?_
    rw [(hcorner q hq).2, lt_abs]
    obtain ⟨h₁, h₂⟩ := hin q hq
    by_cases h : 1 / 2 < pointCoord q y - normalCoord q s.base
    · right
      simp only [h, decide_true, if_true]
      push_cast
      linarith
    · left
      simp only [h, decide_false, Bool.false_eq_true, if_false]
      push_cast
      linarith
  obtain rfl : p' = s.plane := by_contra fun h => (hkey p' h).1 rfl
  have hexp : IsExposed L.sheets v o s.plane := show octantFace v o s.plane ∈ L.sheets from
    hface.symm ▸ hs.1
  obtain rfl := eq_of_sides hac hexp hb fun q hq => (hkey q hq).2
  rw [L.faceUnit_eq_sideFactor hexp, hface, hup, hneg] at hu
  rcases ha with rfl | rfl <;> norm_num at hu

/-- **On a side near its straight end** either the pushed values are at least a half up to it, or a
face of the other sign begins there and the pushed values rise inwards where they are small. -/
theorem HasOppositeRim.side_or_edgeFace (hrim : HasOppositeRim N a δ L c₀ g) (hN : 0 < N)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hg : IsPlacedSheet N κ L c₀ P φ e g) (ha : a = 1 ∨ a = -1)
    (hδ : δ ≤ 1 / 16) (hs : L.IsFaceOf c₀ s up) (hG : IsCubeExtension N g (s.cubeOn up) G)
    {r q : Plane} {ι hi : Bool} (hr : r ≠ s.plane) (hq : q ≠ s.plane) (hrq : r ≠ q)
    (hn : ¬(3 : ℤ) ∣ normalCoord r s.base + if hi then 1 else 0) :
    let E : ℝ := normalCoord q s.base + if ι then 0 else 1
    let A : ℝ := normalCoord r s.base + if hi then 1 else 0
    let K := {y ∈ s.carrier | |pointCoord r y - A| ∈ Icc (1 / 8 : ℝ) (3 / 16) ∧
      |pointCoord q y - E| ≤ 1 / 4}
    (∀ y ∈ K, 1 / 2 ≤ L.sideFactor s up * (G y).im) ∨
      ((∃ t : L.squares, ∃ ut, L.IsFaceOf c₀ t ut ∧
          InSector L.sheets (s.cubeOn up) ((t : Square).cubeOn ut) ∧
          L.sideFactor s up ≠ L.sideFactor t ut ∧
          ∀ y ∈ s.carrier, pointCoord q y = E → y ∈ (t : Square).carrier) ∧
        ∀ y ∈ K, |(G y).im| ≤ 1 / 4 → 0 < L.sideFactor s up *
          fderiv ℝ (fun z => (G z).im) y (sideSgn ι • axisUnit q)) := by
  intro E A K
  obtain ⟨v, o, hface, hup, hv, hcorner⟩ := exists_corner s up fun t => if t = q then !ι else hi
  obtain ⟨hor, hvr⟩ := hcorner r hr
  obtain ⟨hoq, hvq⟩ := hcorner q hq
  simp only [if_neg hrq] at hor hvr
  simp only [if_true, Bool.not_not] at hoq hvq
  have hvr' : (normalCoord r v : ℝ) = A := by cases hi <;> simp [hvr, A]
  have hvq' : (normalCoord q v : ℝ) = E := by
    rw [hvq]
    cases ι <;> simp [E]
  have hcube := cubeOn_eq_octantCube hface hup
  have hexp : IsExposed L.sheets v o s.plane := show octantFace v o s.plane ∈ L.sheets from
    hface.symm ▸ hs.1
  have hthird : ∀ t, t ≠ r → t ≠ q → t = s.plane := fun t h₁ h₂ => by
    revert hr hq hrq h₁ h₂
    generalize s.plane = p
    cases t <;> cases r <;> cases q <;> cases p <;> simp
  have hclose : ∀ y ∈ K, ∀ t, |pointCoord t y - normalCoord t v| ≤ 5 / 8 := fun y hy t => by
    obtain ⟨hys, hyr, hyq⟩ := hy
    rcases eq_or_ne t r with rfl | htr
    · rw [hvr']
      linarith [hyr.2]
    rcases eq_or_ne t q with rfl | htq
    · rw [hvq']
      linarith
    rw [hthird t htr htq, pointCoord_eq_of_mem_carrier hys, hv, sub_self, abs_zero]
    norm_num
  by_cases hedge : L.sideFactor s up = -a ∧ ∃ h ∈ sectorFaces L.sheets v o,
      faceUnit L.sheets L.neg v h.1 h.2 = a ∧ h.2 ≠ r ∧ h.1.side r = o.side r ∧
        (h.2 = q ∨ (h.2 = s.plane ∧ h.1.side q ≠ o.side q))
  swap
  · refine .inl fun y hy => ?_
    refine (hrim.pushed_or_near hN hac hg ha hs hG hface hup hy.1 (hclose y hy)).resolve_right ?_
    rintro ⟨hneg, ⟨b, p'⟩, hb, hu, z, hz, hd⟩
    have hyC : y ∈ closedCube (octantCube v o) := hcube ▸ mem_closedCube_of_mem_carrier hy.1 up
    obtain ⟨hne, hbr⟩ := near_sectorFace hN hyC hz hd (q := r) (by
      rw [hvr']
      linarith [hy.2.1.1])
    refine hedge ⟨hneg, (b, p'), hb, hu, hne, hbr, ?_⟩
    rcases eq_or_ne p' q with hpq | hpq
    · exact .inl hpq
    obtain rfl : p' = s.plane := hthird p' hne hpq
    refine .inr ⟨rfl, fun hbq => ?_⟩
    obtain rfl := eq_of_sides hac hexp hb fun t ht => by
      rcases eq_or_ne t r with rfl | htr
      · exact hbr
      rcases eq_or_ne t q with rfl | htq
      · exact hbq
      · exact absurd (hthird t htr htq) ht
    rw [L.faceUnit_eq_sideFactor hexp, hface, hup, hneg] at hu
    rcases ha with rfl | rfl <;> norm_num at hu
  obtain ⟨hneg, ⟨b, p'⟩, hb, hu, hp'r, hbr, hkind⟩ := hedge
  obtain ⟨hsec, hbe⟩ := mem_sectorFaces.1 hb
  have hreg : SameRegion L.sheets c₀ (octantCube v o) := hcube ▸ hs.2
  refine .inr ⟨⟨⟨octantFace v b p', hbe⟩, b.side p', ⟨hbe, ?_⟩, ?_, ?_, fun y hy hyE => ?_⟩,
    fun y hy him => ?_⟩
  · rw [cubeOn_octantFace]
    exact hreg.trans hsec.sameRegion
  · rw [cubeOn_octantFace, hcube, inSector_iff hac]
    exact hsec
  · rw [← L.faceUnit_eq_sideFactor hbe, hu, hneg]
    rcases ha with rfl | rfl <;> norm_num
  · have hcoord := pointCoord_mem_of_mem_carrier hy
    have hp : ∀ t, t ≠ r → pointCoord t y = normalCoord t v := fun t ht => by
      rcases eq_or_ne t q with rfl | htq
      · rw [hyE, hvq']
      · have h := hcoord t
        rw [if_pos (hthird t ht htq)] at h
        rw [h, hthird t ht htq, hv]
    refine mem_carrier_octantFace (hp p' hp'r) fun t ht => ?_
    rcases eq_or_ne t r with rfl | htr
    · have h := hcoord t
      rw [if_neg hr] at h
      rw [hbr, hor, hvr']
      cases hi <;> simp only [A, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false,
        if_true] <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · rw [hp t htr]
      cases b.side t <;> simp
  -- the derivative inwards
  obtain ⟨Gs, hGs, he, -⟩ := hg.sector v o hreg
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  obtain ⟨hval, hder⟩ := hG.eq_sector hN hac hcube.symm hs.2 hGs he
    (mem_closedCube_of_mem_carrier hy.1 up)
  have hmem : (o, s.plane) ∈ sectorFaces L.sheets v o := mem_sectorFaces.2 ⟨.refl, hexp⟩
  have hunit : faceUnit L.sheets L.neg v o s.plane = -a := by
    rw [L.faceUnit_eq_sideFactor hexp, hface, hup, hneg]
  have hbox : latticeSpace N y ∈ faceBox N v o s.plane :=
    ⟨(latticeSpace_mem_octantBox_iff hN).2 (hcube ▸ mem_closedCube_of_mem_carrier hy.1 up), by
      rw [latticeSpace_apply, div_mul_cancel₀ _ hN', pointCoord_eq_of_mem_carrier hy.1, hv]⟩
  have hgraph := hrim.graph v o hreg Gs ⟨hGs, he⟩ _ hmem hunit r q hr hq hrq (hvr ▸ hn) _ hb hu
    hp'r hbr hkind _ hbox (by
      rw [latticeSpace_apply, div_mul_cancel₀ _ hN', hvr']
      exact hy.2.1)
    (by rw [latticeSpace_apply, div_mul_cancel₀ _ hN', hvq']; exact hy.2.2) (hval ▸ him)
  have hdiff : Differentiable ℝ fun z => (Gs z).im :=
    (Complex.imCLM.contDiff.comp hGs).differentiable (by simp)
  have hsingle : EuclideanSpace.single (axisIndex q) (sideSgn ι) =
      sideSgn ι • EuclideanSpace.single (axisIndex q) (1 : ℝ) := by
    ext i
    simp
  simp only [hoq, hsingle, map_smul, smul_eq_mul] at hgraph
  rw [hder, map_smul, smul_eq_mul, fderiv_comp_latticeSpace hdiff, hneg]
  have := inv_pos.2 (show (0 : ℝ) < N by exact_mod_cast hN)
  nlinarith

end FloerLinks.Lattice

end
