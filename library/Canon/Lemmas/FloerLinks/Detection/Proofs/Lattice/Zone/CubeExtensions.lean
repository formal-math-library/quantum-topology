/-
Lemmas only: a placed sheet on the closed cubes of its region.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Sectors
import Canon.Lemmas.FloerLinks.Detection.Lattice.FaceRules
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitRegular
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Extend
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Coordinates

/-!
# A placed sheet on closed cubes

The map of a placed sheet extends smoothly from the inner points of each cube of its region, with
values on the circle; the extension is that of every sector at the corners of the cube.  So at a
zero on a face of the region some axis in the face, along which the point is inner, has a
derivative that is not zero.

## Main results

* `FloerLinks.Lattice.IsPlacedSheet.exists_cubeExtension`
* `FloerLinks.Lattice.IsPlacedSheet.exists_faceAxis`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ}

/-- A unit vector along the normal of a plane, in the coordinates of the lattice. -/
def axisUnit (r : Plane) : ℝ × ℝ × ℝ := directionVec fun q => if q = r then 1 else 0

/-- The coordinates of a unit vector. -/
theorem pointCoord_axisUnit (r q : Plane) :
    pointCoord q (axisUnit r) = if q = r then 1 else 0 := by
  cases r <;> cases q <;> simp [axisUnit, directionVec, pointCoord]

/-- A step along an axis of the lattice is one in space, shortened by the mesh. -/
theorem latticeSpace_add_smul (x : ℝ × ℝ × ℝ) (r : Plane) (t : ℝ) :
    latticeSpace N (x + t • axisUnit r) =
      latticeSpace N x + t • ((N : ℝ)⁻¹ • EuclideanSpace.single (axisIndex r) (1 : ℝ)) := by
  ext i
  cases r <;> fin_cases i <;>
    simp [latticeSpace, axisUnit, directionVec, axisIndex, div_eq_inv_mul] <;>
    ring

/-- The derivative along an axis of the lattice. -/
theorem fderiv_comp_latticeSpace {F : Space → ℝ} (hF : Differentiable ℝ F) (x : ℝ × ℝ × ℝ)
    (r : Plane) :
    fderiv ℝ (fun z => F (latticeSpace N z)) x (axisUnit r) =
      (N : ℝ)⁻¹ * fderiv ℝ F (latticeSpace N x) (EuclideanSpace.single (axisIndex r) 1) := by
  have hd : Differentiable ℝ fun z => F (latticeSpace N z) :=
    hF.comp (contDiff_latticeSpace.differentiable (by simp))
  rw [← hd.differentiableAt.lineDeriv_eq_fderiv]
  refine HasDerivAt.deriv ?_
  have hline : HasDerivAt
      (fun t : ℝ =>
        latticeSpace N x + t • ((N : ℝ)⁻¹ • EuclideanSpace.single (axisIndex r) (1 : ℝ)))
      ((N : ℝ)⁻¹ • EuclideanSpace.single (axisIndex r) (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add (latticeSpace N x)
  have h := (hF (latticeSpace N x)).hasFDerivAt.comp_hasDerivAt_of_eq (f := fun t : ℝ =>
    latticeSpace N x + t • ((N : ℝ)⁻¹ • EuclideanSpace.single (axisIndex r) (1 : ℝ))) (0 : ℝ) hline
    (by simp)
  rw [map_smul, smul_eq_mul] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    simp only [Function.comp_apply, latticeSpace_add_smul])

/-- The smooth extension of a map from the inner points of a closed cube, in the coordinates of
the lattice. -/
structure IsCubeExtension (N : ℕ) (g : Space → ℂ) (C : Vertex) (G : ℝ × ℝ × ℝ → ℂ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ G
  /-- At inner points it is the map. -/
  eqOn : EqOn G (fun x => g (latticeSpace N x)) (openCube C)

variable {κ : ℝ} {L : Layout} {c₀ C : Vertex} {P : Piece SphereThree} {φ : SphereThree → ℂ}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ} {G : ℝ × ℝ × ℝ → ℂ}

/-- Inner points of cubes of the region are in its open part. -/
theorem latticeSpace_mem_openRegion_of_mem_openCube (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (hC : SameRegion L.sheets c₀ C) {x : ℝ × ℝ × ℝ} (hx : x ∈ openCube C) :
    latticeSpace N x ∈ openRegion N L.sheets c₀ := by
  rw [openRegion_eq hac, mem_preimage, latticeCoords_latticeSpace hN]
  exact openCube_subset_openCells (R := {c | SameRegion L.sheets c₀ c}) hC hx

/-- The extension of every sector at a corner of the cube is that of the cube, with the
differential. -/
theorem IsCubeExtension.eq_sector (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (hG : IsCubeExtension N g C G) {v : Vertex} {o : Octant} (hvo : octantCube v o = C)
    (hC : SameRegion L.sheets c₀ C) {Gs : Space → ℂ} (hGs : ContDiff ℝ ∞ Gs)
    (he : EqOn Gs g (sectorBox N L.sheets v o ∩ openRegion N L.sheets c₀)) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ closedCube C) :
    G y = Gs (latticeSpace N y) ∧
      fderiv ℝ (fun z => (G z).im) y = fderiv ℝ (fun z => (Gs (latticeSpace N z)).im) y := by
  have heq : EqOn (fun z => Gs (latticeSpace N z)) G (openCube C) := fun z hz => by
    rw [hG.eqOn hz]
    exact he ⟨mem_biUnion (x := o) .refl ((latticeSpace_mem_octantBox_iff hN).2
      (hvo ▸ fun q => ⟨(hz q).1.le, (hz q).2.le⟩)),
      latticeSpace_mem_openRegion_of_mem_openCube hN hac hC hz⟩
  refine ⟨((eq_and_fderiv_eq_of_eqOn_cube isOpen_univ hG.contDiff.contDiffOn
    (hGs.comp contDiff_latticeSpace).contDiffOn (fun z hz => (heq hz.2).symm) (mem_univ y) hy).1),
    ?_⟩
  exact (eq_and_fderiv_eq_of_eqOn_cube isOpen_univ
    (G := fun z => (G z).im) (h := fun z => (Gs (latticeSpace N z)).im)
    (Complex.imCLM.contDiff.comp hG.contDiff).contDiffOn
    (Complex.imCLM.contDiff.comp (hGs.comp contDiff_latticeSpace)).contDiffOn
    (fun z hz => congrArg Complex.im (heq hz.2).symm) (mem_univ y) hy).2

/-- **Every cube of the region has an extension.** -/
theorem IsPlacedSheet.exists_cubeExtension (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : IsPlacedSheet N κ L c₀ P φ e g) (hC : SameRegion L.sheets c₀ C) :
    ∃ G, IsCubeExtension N g C G ∧ ∀ y ∈ closedCube C, ‖G y‖ = 1 := by
  have hC' : octantCube C (true, true, true) = C := by simp [octantCube]
  obtain ⟨Gs, hGs, he, hn, -⟩ := h.sector C (true, true, true) (by rwa [hC'])
  refine ⟨fun z => Gs (latticeSpace N z), ⟨hGs.comp contDiff_latticeSpace, fun z hz => ?_⟩,
    fun y hy => hn _ (mem_biUnion (x := (true, true, true)) .refl
      ((latticeSpace_mem_octantBox_iff hN).2 (by rwa [hC'])))⟩
  exact he ⟨mem_biUnion (x := (true, true, true)) .refl ((latticeSpace_mem_octantBox_iff hN).2
    (by rw [hC']; exact fun q => ⟨(hz q).1.le, (hz q).2.le⟩)),
    latticeSpace_mem_openRegion_of_mem_openCube hN hac hC hz⟩

/-- The plane of a face is a coordinate of its points. -/
theorem pointCoord_eq_of_mem_carrier {s : Square} {y : ℝ × ℝ × ℝ} (hy : y ∈ s.carrier) :
    pointCoord s.plane y = normalCoord s.plane s.base := by
  obtain ⟨b, p⟩ := s
  have h₁ := (mem_carrier_iff.1 hy).1 p
  have h₂ := (mem_carrier_iff.1 hy).2 p
  cases p <;> simp [Square.cubeOn, normalCoord, Plane.normal] at h₁ h₂ ⊢ <;> linarith [h₁.1, h₂.2]

/-- **At a zero on a face** some axis in the face along which the point is inner has a derivative
that is not zero. -/
theorem IsPlacedSheet.exists_faceAxis (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : IsPlacedSheet N κ L c₀ P φ e g) {s : Square} {up : Bool}
    (hs : L.IsFaceOf c₀ s up) (hG : IsCubeExtension N g (s.cubeOn up) G) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ s.carrier) (h1 : G y = 1) :
    ∃ r, r ≠ s.plane ∧ fderiv ℝ (fun z => (G z).im) y (axisUnit r) ≠ 0 ∧
      (normalCoord r (s.cubeOn up) : ℝ) < pointCoord r y ∧
      pointCoord r y < normalCoord r (s.cubeOn up) + 1 := by
  set C := s.cubeOn up with hCdef
  have hyC : y ∈ closedCube C := mem_closedCube_of_mem_carrier hy up
  -- the corner of the cube at the ends of the coordinates on the boundary
  let hi : Plane → Bool := fun q => decide (pointCoord q y = normalCoord q C + 1)
  let o : Octant := (!hi .yz, !hi .xz, !hi .xy)
  let v : Vertex := ⟨C.x + (if hi .yz then 1 else 0), C.y + (if hi .xz then 1 else 0),
    C.z + (if hi .xy then 1 else 0)⟩
  have hside : ∀ q, o.side q = !hi q := fun q => by cases q <;> rfl
  have hv : ∀ q, normalCoord q v = normalCoord q C + if hi q then 1 else 0 := fun q => by
    cases q <;> rfl
  have hvo : octantCube v o = C := ext_normalCoord fun q => by
    rw [normalCoord_octantCube, hside, hv]
    cases hi q <;> simp
  obtain ⟨Gs, hGs, he, -, hvert, hface, hedge⟩ := h.sector v o (by rw [hvo]; exact hs.2)
  obtain ⟨hval, hder⟩ := hG.eq_sector hN hac hvo hs.2 hGs he hyC
  rw [hval] at h1
  have hplane : pointCoord s.plane y = normalCoord s.plane s.base :=
    pointCoord_eq_of_mem_carrier hy
  have hface' : octantFace v o s.plane = s := by
    have hup : o.side s.plane = up := by
      rw [hside]
      simp only [hi, hplane, hCdef]
      obtain ⟨b, p⟩ := s
      cases p <;> cases up <;> simp [Square.cubeOn, normalCoord, Plane.normal]
    have hc := cubeOn_octantFace v o s.plane
    rw [hup, hvo, hCdef] at hc
    obtain ⟨b, p⟩ := s
    generalize hf : octantFace v o p = f at hc
    have hp : f.plane = p := by rw [← hf]; cases p <;> rfl
    obtain ⟨fb, fp⟩ := f
    obtain rfl : fp = p := hp
    have := congrArg (fun c => (c.x, c.y, c.z)) hc
    cases fp <;> cases up <;>
      simp [Square.cubeOn, Plane.normal, Square.ext_iff, Vertex.ext_iff] at this ⊢ <;> omega
  have hexp : IsExposed L.sheets v o s.plane := show octantFace v o s.plane ∈ L.sheets by
    rw [hface']; exact hs.1
  have hbox : latticeSpace N y ∈ faceBox N v o s.plane := by
    refine ⟨(latticeSpace_mem_octantBox_iff hN).2 (hvo ▸ hyC), ?_⟩
    rw [latticeSpace_apply, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hN.ne'), hplane, hv]
    simp only [hi, hplane, hCdef]
    obtain ⟨b, p⟩ := s
    cases p <;> cases up <;> simp [Square.cubeOn, normalCoord, Plane.normal]
  -- the coordinates in the middle
  have hmid : ∀ q, pointCoord q y ≠ normalCoord q v →
      (normalCoord q C : ℝ) < pointCoord q y ∧ pointCoord q y < normalCoord q C + 1 :=
    fun q hq => by
    obtain ⟨h₁, h₂⟩ := hyC q
    rw [hv] at hq
    by_cases htop : pointCoord q y = normalCoord q C + 1
    · simp [hi, htop] at hq
    · simp only [hi, htop, decide_false] at hq
      exact ⟨lt_of_le_of_ne h₁ (Ne.symm (by simpa using hq)), lt_of_le_of_ne h₂ htop⟩
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hdiff : Differentiable ℝ fun z => (Gs z).im :=
    (Complex.imCLM.contDiff.comp hGs).differentiable (by simp)
  have hres : ∀ r, r ≠ s.plane → pointCoord r y ≠ normalCoord r v →
      fderiv ℝ (fun z => (Gs z).im) (latticeSpace N y) (EuclideanSpace.single (axisIndex r) 1) ≠ 0 →
      ∃ r, r ≠ s.plane ∧ fderiv ℝ (fun z => (G z).im) y (axisUnit r) ≠ 0 ∧
        (normalCoord r C : ℝ) < pointCoord r y ∧ pointCoord r y < normalCoord r C + 1 :=
    fun r hr hne hd => ⟨r, hr, by
      rw [hder, fderiv_comp_latticeSpace hdiff]
      exact mul_ne_zero (inv_ne_zero hN') hd, hmid r hne⟩
  by_cases hall : ∀ q, pointCoord q y = normalCoord q v
  · refine absurd ?_ (hvert ⟨o, s.plane, .refl, hexp⟩)
    have : latticeSpace N y = vertexPoint N v := by
      ext i
      fin_cases i
      exacts [by simpa [latticeSpace, vertexPoint, latticePoint, div_eq_inv_mul, pointCoord,
          normalCoord] using congrArg (fun t => (N : ℝ)⁻¹ * t) (hall .xz),
        by simpa [latticeSpace, vertexPoint, latticePoint, div_eq_inv_mul, pointCoord,
          normalCoord] using congrArg (fun t => (N : ℝ)⁻¹ * t) (hall .yz),
        by simpa [latticeSpace, vertexPoint, latticePoint, div_eq_inv_mul, pointCoord,
          normalCoord] using congrArg (fun t => (N : ℝ)⁻¹ * t) (hall .xy)]
    rwa [← this]
  push Not at hall
  obtain ⟨q₀, hq₀⟩ := hall
  have hq₀p : q₀ ≠ s.plane := fun e => hq₀ (by
    rw [e, hplane, hv]
    simp only [hi, hplane, hCdef]
    obtain ⟨b, p⟩ := s
    cases p <;> cases up <;> simp [Square.cubeOn, normalCoord, Plane.normal])
  by_cases hone : ∀ q, q ≠ q₀ → pointCoord q y = normalCoord q v
  · refine hres q₀ hq₀p hq₀ (hedge o s.plane q₀ .refl hexp hq₀p _ hbox (fun q hq => ?_) h1).1
    rw [latticeSpace_apply, div_mul_cancel₀ _ hN', hone q hq]
  obtain ⟨w, hw0, hw⟩ := hface o s.plane .refl hexp _ hbox h1
  have hwsum : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three]
  obtain ⟨i, hi'⟩ : ∃ i, w i * fderiv ℝ (fun z => (Gs z).im) (latticeSpace N y)
      (EuclideanSpace.single i 1) ≠ 0 := by
    by_contra hz
    push Not at hz
    apply hw
    rw [hwsum, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, smul_eq_mul, hz i]
  obtain ⟨r, rfl⟩ : ∃ r, axisIndex r = i := by
    fin_cases i
    exacts [⟨.xz, rfl⟩, ⟨.yz, rfl⟩, ⟨.xy, rfl⟩]
  have hrp : r ≠ s.plane := fun e => left_ne_zero_of_mul hi' (e ▸ hw0)
  refine hres r hrp (fun e => hone fun q hq => ?_) (right_ne_zero_of_mul hi')
  by_contra hne
  have hqp : q ≠ s.plane := fun e' => hne (by
    rw [e', hplane, hv]
    simp only [hi, hplane, hCdef]
    obtain ⟨b, p⟩ := s
    cases p <;> cases up <;> simp [Square.cubeOn, normalCoord, Plane.normal])
  have hrq : r ≠ q := fun e' => hne (e' ▸ e)
  have hrq₀ : r ≠ q₀ := fun e' => hq₀ (e' ▸ e)
  exact hq (eq_of_ne_of_ne hrp.symm hqp hrq.symm q₀ hq₀p hrq₀.symm).symm

end FloerLinks.Lattice

end
