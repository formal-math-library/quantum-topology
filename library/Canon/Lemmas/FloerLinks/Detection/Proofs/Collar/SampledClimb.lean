/-
Lemmas only: on the faces of a sampled sheet with an opposite rim one climbs to those of its sign.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.FacesAtPoint
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.BandFaces
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.FaceClimb
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.RimShape
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.EnteredPoints

/-!
# Climbing to the faces of the sign of the rim

For a sheet with a rim in the faces opposite to the sign `a` some potential rises in fine samplings
from every subsquare of positive rank to a neighbour in its square of no lower rank, unless the
subsquare is within `η` of a face of sign `a` of its sector
(`FloerLinks.Lattice.HasOppositeRim.exists_climb`).
-/

noncomputable section

open Set Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open FloerLinks.Sampling (point)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {L : Layout} {c₀ : Vertex}

/-- A point of the cube of an octant in the plane of a face is on the square of that face. -/
theorem mem_carrier_octantFace_of_mem_closedCube {v : Vertex} {o : Octant} {p : Plane}
    {x : ℝ × ℝ × ℝ} (hx : x ∈ closedCube (octantCube v o))
    (hp : pointCoord p x = normalCoord p v) : x ∈ (octantFace v o p).carrier :=
  mem_carrier_octantFace hp fun q _ => by
    obtain ⟨h₁, h₂⟩ := hx q
    rw [normalCoord_octantCube] at h₁ h₂
    cases hs : o.side q <;> simp only [if_true, if_false, Bool.false_eq_true, mem_Icc] <;>
      simp [hs] at h₁ h₂ <;> constructor <;> linarith

/-- In a plane other than its own a square goes from the vertex to the side of the octant. -/
theorem normalCoord_eq_base_add {v : Vertex} {o : Octant} {s : Square}
    (h : octantFace v o s.plane = s) {q : Plane} (hq : q ≠ s.plane) :
    normalCoord q v = normalCoord q s.base + if o.side q then 0 else 1 := by
  have h₁ := congrArg (fun t : Square => normalCoord q t.base) h
  simp only [normalCoord_base_octantFace, if_neg hq, normalCoord_octantCube] at h₁
  linarith

/-- The differential in the coordinates of the lattice. -/
theorem fderiv_comp_latticeSpace_apply {F : Space → ℝ} (hF : Differentiable ℝ F) (x : ℝ × ℝ × ℝ)
    (u : Space) :
    fderiv ℝ (fun z => F (latticeSpace N z)) x (ofCoord fun q => u (axisIndex q)) =
      (N : ℝ)⁻¹ * fderiv ℝ F (latticeSpace N x) u := by
  have e : ofCoord (fun q => u (axisIndex q)) = u (axisIndex .yz) • axisUnit .yz +
      u (axisIndex .xz) • axisUnit .xz + u (axisIndex .xy) • axisUnit .xy :=
    ext_pointCoord fun q => by
      rw [pointCoord_ofCoord]
      cases q <;> simp [axisUnit, directionVec, pointCoord]
  have hu : u = u (axisIndex .yz) • EuclideanSpace.single (axisIndex .yz) (1 : ℝ) +
      u (axisIndex .xz) • EuclideanSpace.single (axisIndex .xz) (1 : ℝ) +
      u (axisIndex .xy) • EuclideanSpace.single (axisIndex .xy) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [axisIndex]
  conv_rhs => rw [hu]
  rw [e]
  simp only [map_add, map_smul, smul_eq_mul, fderiv_comp_latticeSpace hF]
  ring

/-- Properties of fine samplings, finitely many, hold together. -/
theorem HoldsForFineSamplings.forall {g : Space → ℂ} {ι : Type*} [Finite ι]
    {Q : ι → ℕ → ℝ → ℝ → ℝ × (Fin 3 → ℝ) → Prop}
    (h : ∀ i, HoldsForFineSamplings N L c₀ g (Q i)) :
    HoldsForFineSamplings N L c₀ g fun M R δ l => ∀ i, Q i M R δ l := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ T : Finset ι, HoldsForFineSamplings N L c₀ g fun M R δ l => ∀ i ∈ T, Q i M R δ l from
    (this Finset.univ).mono fun _ _ _ _ h i => h i (Finset.mem_univ i)
  intro T
  induction T using Finset.induction with
  | empty => exact holdsForFineSamplings_of_forall 0 fun _ _ _ _ _ i hi => by simp at hi
  | @insert i T _ ih =>
    exact ((h i).and ih).mono fun _ _ _ _ h j hj => by
      rcases Finset.mem_insert.1 hj with rfl | hj
      exacts [h.1, h.2 j hj]

variable {κ a d : ℝ} {P : Piece SphereThree} {φ : SphereThree → ℂ}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

/-- **The climb in one square.** -/
theorem HasOppositeRim.exists_climb_square (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (hg : IsPlacedSheet N κ L c₀ P φ e g) (hrim : HasOppositeRim N a d L c₀ g) {η : ℝ} (hη : 0 < η)
    {s : Square} {up : Bool} (hs : L.IsFaceOf c₀ s up)
    (hother : ¬SameRegion L.sheets c₀ (s.cubeOn !up)) (hsa : L.sideFactor s up = -a) :
    ∃ V : ℝ × ℝ × ℝ → ℝ, HoldsForFineSamplings N L c₀ g fun M R δ l =>
      ∀ c₁, SameRegion L.sheets c₀ (coarseCube M c₁) → ∀ f, IsSubsquare M s f →
        0 < (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ f →
        (∃ t ut, L.IsFaceOf c₀ t ut ∧ InSector L.sheets (s.cubeOn up) (t.cubeOn ut) ∧
          L.sideFactor t ut = a ∧
            ∃ z ∈ t.carrier, ‖point (M : ℝ)⁻¹ (f.cubeOn up) - z‖ < η) ∨
        ∃ b, IsNextSubsquare M s b f ∧
          (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ f ≤
            (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ b ∧
          V (point (M : ℝ)⁻¹ (f.cubeOn up)) < V (point (M : ℝ)⁻¹ (b.cubeOn up)) := by
  obtain ⟨G, hG, hnorm⟩ := hg.exists_cubeExtension hN hac hs.2
  set C := s.cubeOn up with hC
  set o₁ : Octant := (true, true, true)
  have hC₁ : octantCube C o₁ = C := by simp [octantCube, o₁]
  have hbox : ∀ {v o} {x : ℝ × ℝ × ℝ}, octantCube v o = C → x ∈ closedCube C →
      latticeSpace N x ∈ sectorBox N L.sheets v o := fun {v o x} h hx =>
    mem_biUnion (x := o) .refl ((latticeSpace_mem_octantBox_iff hN).2 (h ▸ hx))
  obtain ⟨Gs₁, hGs₁, he₁, -⟩ := hg.sector C o₁ (by rw [hC₁]; exact hs.2)
  obtain ⟨W, hW⟩ := hrim.ascent
  obtain ⟨W₁, ⟨hW₁, hWe₁⟩, -⟩ := hW C o₁ (by rw [hC₁]; exact hs.2) Gs₁ ⟨hGs₁, he₁⟩
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hre : ∀ y ∈ s.carrier, (G y).im = 0 → 0 < (G y).re := fun y hy him => by
    have hyC : y ∈ closedCube C := mem_closedCube_of_mem_carrier hy up
    have hne : G y ≠ -1 := by
      rw [(hG.eq_sector hN hac hC₁ hs.2 hGs₁ he₁ hyC).1]
      exact hrim.ne_neg_one_sector C o₁ (by rw [hC₁]; exact hs.2) Gs₁ ⟨hGs₁, he₁⟩ _
        (hbox hC₁ hyC)
    have habs : |(G y).re| = 1 := by
      rw [Complex.abs_re_eq_norm.2 him]
      exact hnorm y hyC
    rcases (abs_eq zero_le_one).1 habs with h | h
    · linarith
    · exact absurd (Complex.ext (by simpa using h) (by simpa using him)) hne
  set O := ⋃ (t : Square) (ut : Bool) (_ : L.IsFaceOf c₀ t ut ∧
    InSector L.sheets C (t.cubeOn ut) ∧ L.sideFactor t ut = a), Metric.thickening (η / 2) t.carrier
  obtain ⟨V, hV⟩ := hG.exists_climb hs hother hre
    (w := fun z => W₁ (latticeSpace N z)) (hW₁.comp contDiff_latticeSpace)
    (O := O) (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      Metric.isOpen_thickening)
    fun y hy hyO hlow => by
      have hyC : y ∈ closedCube C := mem_closedCube_of_mem_carrier hy up
      -- the nearest corner
      let hi : Plane → Bool := fun q =>
        decide (q ≠ s.plane ∧ (normalCoord q s.base : ℝ) + 1 / 2 < pointCoord q y)
      let v : Vertex := ⟨s.base.x + (if hi .yz then 1 else 0), s.base.y + (if hi .xz then 1 else 0),
        s.base.z + (if hi .xy then 1 else 0)⟩
      have hv : ∀ q, normalCoord q v = normalCoord q s.base + if hi q then 1 else 0 := fun q => by
        cases q <;> rfl
      have hhalf : ∀ q, |pointCoord q y - normalCoord q v| ≤ 1 / 2 := fun q => by
        have h := pointCoord_mem_of_mem_carrier hy q
        rw [hv q, abs_le]
        by_cases hq : q = s.plane
        · rw [if_pos hq] at h
          simp only [hi, hq, ne_eq, not_true_eq_false, false_and, decide_false]
          rw [hq] at h
          norm_num [h]
        · rw [if_neg hq] at h
          by_cases hh : (normalCoord q s.base : ℝ) + 1 / 2 < pointCoord q y
          · simp only [hi, hq, ne_eq, not_false_eq_true, hh, and_self, decide_true, if_true]
            push_cast
            constructor <;> linarith [h.2]
          · simp only [hi, hh, and_false, decide_false, Bool.false_eq_true, if_false, add_zero]
            constructor <;> linarith [h.1]
      obtain ⟨b, hb, hbu⟩ := exists_octantFace_of_close hy
        (fun q => (hhalf q).trans_lt (by norm_num)) up
      have hbc : octantCube v b = C := (cubeOn_eq_octantCube hb hbu).symm
      have hexp : IsExposed L.sheets v b s.plane := show octantFace v b s.plane ∈ L.sheets from
        hb.symm ▸ hs.1
      have hreg : SameRegion L.sheets c₀ (octantCube v b) := by rw [hbc]; exact hs.2
      obtain ⟨Gs, hGs, he, -⟩ := hg.sector v b hreg
      obtain ⟨W₀, ⟨hW₀, hWe⟩, hasc⟩ := hW v b hreg Gs ⟨hGs, he⟩
      obtain ⟨hval, hder⟩ := hG.eq_sector hN hac hbc hs.2 hGs he hyC
      have hscale : ∀ q, latticeSpace N y (axisIndex q) * N = pointCoord q y := fun q => by
        rw [latticeSpace_apply, div_mul_cancel₀ _ hN']
      have hunit : faceUnit L.sheets L.neg v b s.plane = -a := by
        rw [L.faceUnit_eq_sideFactor hexp, hb, hbu, hsa]
      obtain ⟨u, hu₀, hinto, huW, huI⟩ := hasc (b, s.plane) (mem_sectorFaces.2 ⟨.refl, hexp⟩)
        hunit (latticeSpace N y)
        ⟨(latticeSpace_mem_octantBox_iff hN).2 (hbc ▸ hyC), by
          rw [hscale, pointCoord_eq_of_mem_carrier hy, hv]
          simp [hi]⟩
        (fun q => by rw [hscale]; exact (hhalf q).trans (by norm_num))
        (by rw [← hval]; rw [hsa] at hlow; linarith)
        (fun h hh hha hyh => hyO (by
          obtain ⟨hsec, he'⟩ := mem_sectorFaces.1 hh
          refine mem_iUnion₂.2 ⟨octantFace v h.1 h.2, h.1.side h.2, mem_iUnion.2 ⟨⟨⟨he', ?_⟩,
            ?_, ?_⟩, Metric.self_subset_thickening (half_pos hη) _
                (mem_carrier_octantFace_of_mem_closedCube
              ((latticeSpace_mem_octantBox_iff hN).1 hyh.1) (by rw [← hyh.2, hscale]))⟩⟩
          · rw [cubeOn_octantFace]
            exact hreg.trans hsec.sameRegion
          · rw [cubeOn_octantFace, ← hbc, inSector_iff hac]
            exact hsec
          · rw [← L.faceUnit_eq_sideFactor he', hha]))
      have hWy : fderiv ℝ (fun z => W₁ (latticeSpace N z)) y =
          fderiv ℝ (fun z => W₀ (latticeSpace N z)) y :=
        (eq_and_fderiv_eq_of_eqOn_cube isOpen_univ (hW₁.comp contDiff_latticeSpace).contDiffOn
          (hW₀.comp contDiff_latticeSpace).contDiffOn (c := C) (fun z hz => by
            have hzC : z ∈ closedCube C := fun q => ⟨(hz.2 q).1.le, (hz.2 q).2.le⟩
            have hzo := latticeSpace_mem_openRegion_of_mem_openCube hN hac hs.2 hz.2
            exact (hWe₁ ⟨hbox hC₁ hzC, hzo⟩).trans (hWe ⟨hbox hbc hzC, hzo⟩).symm)
          (mem_univ y) hyC).2
      refine ⟨ofCoord fun q => u (axisIndex q), ⟨?_, fun q hq => ⟨fun e => ?_, fun e => ?_⟩⟩,
        ?_, fun him => ?_⟩
      · rw [pointCoord_ofCoord]
        exact hu₀
      · have hlo : hi q = false := by simp [hi, e]
        have hvq : normalCoord q v = normalCoord q s.base := by simp [hv q, hlo]
        have hside : b.side q = true := by
          have h1 := normalCoord_eq_base_add hb hq
          by_contra hc
          rw [if_neg hc, hvq] at h1
          omega
        have := hinto q hq (by rw [hscale, e, hvq])
        rw [pointCoord_ofCoord]
        simpa [hside, sideSgn] using this
      · have hhi : hi q = true := by simp [hi, hq, e]; norm_num
        have hvq : normalCoord q v = normalCoord q s.base + 1 := by simp [hv q, hhi]
        have hside : b.side q = false := by
          have h1 := normalCoord_eq_base_add hb hq
          by_contra hc
          rw [if_pos (Bool.not_eq_false _ ▸ hc), hvq] at h1
          omega
        have := hinto q hq (by rw [hscale, e, hvq]; push_cast; rfl)
        rw [pointCoord_ofCoord]
        simpa [hside, sideSgn] using this
      · rw [hWy, fderiv_comp_latticeSpace_apply (hW₀.differentiable (by simp))]
        positivity
      · have := huI (hval ▸ him)
        rw [hder, fderiv_comp_latticeSpace_apply (F := fun z => (Gs z).im)
          ((Complex.imCLM.contDiff.comp hGs).differentiable (by simp)), hsa]
        have hpos := mul_pos (inv_pos.2 (Nat.cast_pos.2 hN : (0 : ℝ) < N)) this
        linarith
  refine ⟨V, (hV.and (holdsForFineSamplings_bounds N L c₀ g 0 one_pos one_pos
    (show (0 : ℝ) < η / 4 by positivity) 0)).mono
    fun M R δ l ⟨h, _, _, _, _, hmesh, _, _⟩ c₁ hc₁ f hf hfr =>
      (h c₁ hc₁ f hf hfr).imp_left fun ⟨y, ⟨_, hyO⟩, hpy⟩ => ?_⟩
  obtain ⟨t, ut, hmem⟩ := mem_iUnion₂.1 hyO
  obtain ⟨⟨ht, hsec, hta⟩, hyt⟩ := mem_iUnion.1 hmem
  obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.1 hyt
  refine ⟨t, ut, ht, hsec, hta, z, hz, ?_⟩
  rw [dist_eq_norm] at hyz
  linarith [norm_sub_le_norm_sub_add_norm_sub (point (M : ℝ)⁻¹ (f.cubeOn up)) y z]

open Classical in
/-- **The climb.**  In fine samplings some potential rises from every subsquare of positive rank
to a neighbour in its square of no lower rank, unless a face of sign `a` of its sector is within
`η`. -/
theorem HasOppositeRim.exists_climb (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (hg : IsPlacedSheet N κ L c₀ P φ e g) (hrim : HasOppositeRim N a d L c₀ g)
    (ha : a = 1 ∨ a = -1) {η : ℝ} (hη : 0 < η) :
    HoldsForFineSamplings N L c₀ g fun M R δ l => ∃ V : Square → ℝ,
      ∀ c₁, SameRegion L.sheets c₀ (coarseCube M c₁) →
      ∀ K S next, L.IsSampledAt K S next → c₀ ∉ K → ∀ f : (L.refined M).squares,
        0 < (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ f →
        (∃ s up t ut, IsSubsquare M s f ∧ L.IsFaceOf c₀ s up ∧ L.IsFaceOf c₀ t ut ∧
          InSector L.sheets (s.cubeOn up) (t.cubeOn ut) ∧ L.sideFactor t ut = a ∧
            ∃ z ∈ t.carrier, ‖point (M : ℝ)⁻¹ ((f : Square).cubeOn up) - z‖ < η) ∨
        ∃ b : (L.refined M).squares,
          (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ f ≤
            (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ b ∧
          V f < V b ∧ ∃ s ∈ L.squares, IsNextSubsquare M s b f := by
  -- the side in the region
  let side : Square → Bool := fun s => decide (SameRegion L.sheets c₀ (s.cubeOn true))
  let good : Square → Prop := fun s => L.IsFaceOf c₀ s (side s) ∧
    ¬SameRegion L.sheets c₀ (s.cubeOn !side s) ∧ L.sideFactor s (side s) = -a
  have hall : ∀ s : L.squares, ∃ V : ℝ × ℝ × ℝ → ℝ, HoldsForFineSamplings N L c₀ g
      fun M R δ l => good s → ∀ c₁, SameRegion L.sheets c₀ (coarseCube M c₁) → ∀ f,
        IsSubsquare M s f →
        0 < (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ f →
        (∃ t ut, L.IsFaceOf c₀ t ut ∧
          InSector L.sheets ((s : Square).cubeOn (side s)) (t.cubeOn ut) ∧ L.sideFactor t ut = a ∧
            ∃ z ∈ t.carrier, ‖point (M : ℝ)⁻¹ (f.cubeOn (side s)) - z‖ < η) ∨
        ∃ b, IsNextSubsquare M s b f ∧
          (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ f ≤
            (L.refined M).splitRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l) c₁ b ∧
          V (point (M : ℝ)⁻¹ (f.cubeOn (side s))) < V (point (M : ℝ)⁻¹ (b.cubeOn (side s))) :=
    fun s => by
    by_cases h : good s
    · obtain ⟨V, hV⟩ := hrim.exists_climb_square hN hac hg hη h.1 h.2.1 h.2.2
      exact ⟨V, hV.mono fun M R δ l h' _ => h'⟩
    · exact ⟨0, ⟨0, fun _ _ => ⟨1, one_pos, fun _ _ => ⟨1, one_pos, fun _ _ => ⟨0,
        fun _ _ _ _ _ _ h' => absurd h' h⟩⟩⟩⟩⟩
  choose V hV using hall
  refine ((HoldsForFineSamplings.forall hV).and (holdsForFineSamplings_bounds N L c₀ g 0 one_pos
    one_pos (show (0 : ℝ) < η / 2 by positivity) 0)).mono
    fun M R δ l ⟨h, _, _, _, _, hmesh, _, hgood⟩ => ?_
  have hM := hgood.pos
  refine ⟨fun f => if hf : ∃ s : L.squares, IsSubsquare M s f then
    V hf.choose (point (M : ℝ)⁻¹ (f.cubeOn (side hf.choose))) else 0,
    fun c₁ hc₁ K S next hK hc₀ f hfr => ?_⟩
  obtain ⟨s, hs, hfs⟩ := (Layout.mem_refined hM _).1 f.2
  have hpick : ∀ x, IsSubsquare M s x →
      (if hf : ∃ s : L.squares, IsSubsquare M s x then
        V hf.choose (point (M : ℝ)⁻¹ (x.cubeOn (side hf.choose))) else 0) =
      V ⟨s, hs⟩ (point (M : ℝ)⁻¹ (x.cubeOn (side s))) := fun x hx => by
    have hex : ∃ s : L.squares, IsSubsquare M s x := ⟨⟨s, hs⟩, hx⟩
    rw [dif_pos hex, show hex.choose = ⟨s, hs⟩ from Subtype.ext (hex.choose_spec.eq hM hx)]
  -- the square is a face of the region
  have hboth : ∀ up, SameRegion L.sheets c₀ (s.cubeOn up) →
      ¬SameRegion L.sheets c₀ (s.cubeOn !up) := fun up h₁ h₂ => by
    obtain ⟨up', hK'⟩ := hK.side ⟨s, hs⟩
    refine hc₀ (hK.regions _ _ ?_ hK')
    rcases Bool.eq_or_eq_not up' up with e | e <;> rw [e]
    exacts [h₁.symm, h₂.symm]
  have hface : L.IsFaceOf c₀ s (side s) := by
    refine ⟨hs, ?_⟩
    by_contra hn
    have hnone : ∀ up, ¬SameRegion L.sheets c₀ (s.cubeOn up) := by
      intro up h'
      cases up
      · by_cases ht : SameRegion L.sheets c₀ (s.cubeOn true)
        · simp [side, ht] at hn
        · simp [side, ht, h'] at hn
      · simp [side, h'] at hn
    rw [Layout.splitRank] at hfr
    have hno : ∀ up, ¬SameRegion (L.refined M).sheets c₁ ((f : Square).cubeOn up) := fun up h' => by
      have := hc₁.trans ((Layout.sameRegion_refined_iff hM).1 h')
      rw [hfs.coarseCube_cubeOn hM] at this
      exact hnone up this
    rw [if_neg (hno true), if_neg (hno false)] at hfr
    exact lt_irrefl 0 hfr
  by_cases hsa : L.sideFactor s (side s) = -a
  · rcases h ⟨s, hs⟩ ⟨hface, hboth _ hface.2, hsa⟩ c₁ hc₁ f hfs hfr with
      ⟨t, ut, ht⟩ | ⟨b, hbf, hle, hlt⟩
    · exact .inl ⟨s, side s, t, ut, hfs, hface, ht⟩
    · refine .inr ⟨⟨b, (Layout.mem_refined hM _).2 ⟨s, hs, hbf.isSubsquare.1⟩⟩, hle, ?_, s, hs, hbf⟩
      simp only
      rw [hpick _ hfs, hpick _ hbf.isSubsquare.1]
      exact hlt
  · have hsa' : L.sideFactor s (side s) = a := by
      have := L.abs_sideFactor s (side s)
      rcases ha with rfl | rfl <;> rcases (abs_eq zero_le_one).1 this with e | e <;>
        rw [e] at hsa ⊢ <;> norm_num at hsa
    obtain ⟨v, b, hb, hbu⟩ : ∃ v b, octantFace v b s.plane = s ∧ b.side s.plane = side s := by
      have hy : (ofCoord fun q => (normalCoord q s.base : ℝ)) ∈ s.carrier :=
        mem_carrier_of_pointCoord fun q => by rw [pointCoord_ofCoord]; split_ifs <;> simp
      obtain ⟨b, hb⟩ := exists_octantFace_of_close (v := s.base) hy
        (fun q => by simp [pointCoord_ofCoord]) (side s)
      exact ⟨s.base, b, hb⟩
    have hself : InSector L.sheets (s.cubeOn (side s)) (s.cubeOn (side s)) :=
      ⟨v, b, b, (cubeOn_eq_octantCube hb hbu).symm, (cubeOn_eq_octantCube hb hbu).symm, .refl⟩
    obtain ⟨z, hz, hpz⟩ := exists_point_near_subsquare hM hfs (side s)
    exact .inl ⟨s, side s, s, side s, hfs, hface, hface, hself, hsa', z, hz,
      hpz.trans_lt (by linarith [inv_pos.2 (Nat.cast_pos.2 hM : (0 : ℝ) < M)])⟩

end FloerLinks.Lattice

end
