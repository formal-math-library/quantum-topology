/-
Lemmas only: a placed sheet near a vertex of a fine lattice.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Extend
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.GoodSampling

/-!
# A placed sheet near a fine vertex

At a point of the open region a smooth extension over a sector has the differential of the map.
So on a fine lattice, inside a radius, the extensions of the finitely many sectors keep the map and
its differential close between a point and all centres of cubes of its sector at the fine vertex.

## Main results

* `FloerLinks.Lattice.IsPlacedSheet.fderiv_im_eq`: extensions share the differential.
* `FloerLinks.Lattice.IsPlacedSheet.eventually_close`: closeness on fine lattices.
-/

noncomputable section

open Set Metric Filter Topology Grid.Cubical
open FloerLinks.Sampling (point vertexVector)
open Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N M : ℕ}

/-- Coordinates in the refined lattice. -/
theorem latticeCoords_mul (N M : ℕ) (y : Space) :
    latticeCoords (N * M) y = (M : ℝ) • latticeCoords N y := by
  simp only [latticeCoords, Nat.cast_mul, Prod.smul_mk, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- A point of space is the one with its coordinates. -/
theorem latticeSpace_latticeCoords (hN : 0 < N) (y : Space) :
    latticeSpace N (latticeCoords N y) = y := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  ext i
  fin_cases i <;> simp [latticeCoords, latticeSpace] <;> field_simp

/-- A point of a fine cube is in the coarse cube over it. -/
theorem smul_mem_closedCube_coarseCube (hM : 0 < M) {c : Vertex} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ closedCube c) : (M : ℝ)⁻¹ • p ∈ closedCube (coarseCube M c) := fun q => by
  obtain ⟨h₁, h₂⟩ := hp q
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have e : pointCoord q ((M : ℝ)⁻¹ • p) = pointCoord q p / M := by
    cases q <;> simp [pointCoord, div_eq_inv_mul]
  rw [e, normalCoord_coarseCube, le_div_iff₀ (by exact_mod_cast hM),
    div_le_iff₀ (by exact_mod_cast hM)]
  set a := normalCoord q c
  have k₁ : (M : ℤ) * (a / M) ≤ a := Int.mul_ediv_self_le hM'.ne'
  have k₂ : a + 1 ≤ (M : ℤ) * (a / M) + M := Int.lt_mul_ediv_self_add hM'
  have k₁' : (M : ℝ) * ((a / M : ℤ) : ℝ) ≤ a := by exact_mod_cast k₁
  have k₂' : (a : ℝ) + 1 ≤ (M : ℝ) * ((a / M : ℤ) : ℝ) + M := by exact_mod_cast k₂
  constructor <;> linarith

/-- The point of a fine cube in coarse coordinates, its coarse cube and its distance from the
fine vertex. -/
theorem mem_closedCube_of_fine (hM : 0 < M) {y : Space} {v : Vertex} {o : Octant}
    (hy : latticeCoords (N * M) y ∈ closedCube (octantCube v o)) :
    latticeCoords N y ∈ closedCube (octantCube (coarseCube M v) (coarseOctant M v o)) ∧
      ‖latticeCoords N y - (M : ℝ)⁻¹ • vertexVector v‖ ≤ (M : ℝ)⁻¹ := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [latticeCoords_mul] at hy
  constructor
  · have := smul_mem_closedCube_coarseCube hM hy
    rwa [coarseCube_octantCube hM, inv_smul_smul₀ hM'] at this
  · have h := norm_sub_vertexVector_le hy
    calc ‖latticeCoords N y - (M : ℝ)⁻¹ • vertexVector v‖
        = (M : ℝ)⁻¹ * ‖(M : ℝ) • latticeCoords N y - vertexVector v‖ := by
          rw [show latticeCoords N y - (M : ℝ)⁻¹ • vertexVector v =
              (M : ℝ)⁻¹ • ((M : ℝ) • latticeCoords N y - vertexVector v) by
                rw [smul_sub, inv_smul_smul₀ hM'], norm_smul,
            Real.norm_of_nonneg (by positivity)]
      _ ≤ (M : ℝ)⁻¹ := mul_le_of_le_one_right (by positivity) h

/-- A point of a fine cube is within two fine steps of the centre of each cube at the vertex. -/
theorem norm_sub_centre_le (hM : 0 < M) {y : Space} {v : Vertex} {o : Octant}
    (hy : latticeCoords (N * M) y ∈ closedCube (octantCube v o)) (a : Octant) :
    ‖point (M : ℝ)⁻¹ (octantCube v a) - latticeCoords N y‖ ≤ 2 / M := by
  have h₁ := (mem_closedCube_of_fine hM hy).2
  have h₂ := Sampling.norm_point_sub_vertex_le (h := (M : ℝ)⁻¹) (by positivity)
    (hasCorner_octantCube v a)
  rw [norm_sub_rev] at h₁
  calc ‖point (M : ℝ)⁻¹ (octantCube v a) - latticeCoords N y‖
      ≤ ‖point (M : ℝ)⁻¹ (octantCube v a) - (M : ℝ)⁻¹ • vertexVector v‖ +
          ‖(M : ℝ)⁻¹ • vertexVector v - latticeCoords N y‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ 2 / M := by rw [div_eq_mul_inv]; linarith

variable {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree} {φ : SphereThree → ℂ}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

/-- The imaginary part of a placed sheet has a continuous differential between the sheets. -/
theorem IsPlacedSheet.contDiffOn_im (h : IsPlacedSheet N κ L c₀ P φ e g) :
    ContDiffOn ℝ ∞ (fun z => (g z).im) (openRegion N L.sheets c₀) :=
  Complex.imCLM.contDiff.comp_contDiffOn h.contDiffOn

/-- The inner points of a cube are open in space. -/
theorem isOpen_preimage_openCube (c : Vertex) : IsOpen (latticeCoords N ⁻¹' openCube c) := by
  obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
  have : IsOpen (openCube c) := by
    have : Fintype Plane := ⟨planes, mem_planes⟩
    simp only [openCube, ofPred_forall]
    exact isOpen_iInter_of_finite fun q =>
      (isOpen_lt continuous_const (contDiff_pointCoord q).continuous).inter
        (isOpen_lt (contDiff_pointCoord q).continuous continuous_const)
  exact this.preimage (hT ▸ T.continuous)

/-- Functions that agree inside a cube share every continuous value on it. -/
theorem eq_of_eqOn_openCube (hN : 0 < N) {X : Type*} [TopologicalSpace X] [T2Space X]
    {f f' : Space → X} {c : Vertex} (he : EqOn f f' (latticeCoords N ⁻¹' openCube c))
    {y : Space} (hy : latticeCoords N y ∈ closedCube c) (hf : ContinuousAt f y)
    (hf' : ContinuousAt f' y) : f y = f' y := by
  have hcl : y ∈ closure (latticeCoords N ⁻¹' openCube c) := by
    have h₁ : y ∈ latticeSpace N '' closure (openCube c) :=
      ⟨_, mem_closure_openCube hy, latticeSpace_latticeCoords hN y⟩
    refine closure_mono ?_ (image_closure_subset_closure_image
      contDiff_latticeSpace.continuous h₁)
    rintro z ⟨x, hx, rfl⟩
    show latticeCoords N (latticeSpace N x) ∈ openCube c
    rwa [latticeCoords_latticeSpace hN]
  have : (𝓝[latticeCoords N ⁻¹' openCube c] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  exact tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall he)) (hf'.tendsto.mono_left nhdsWithin_le_nhds)

/-- **Extensions share the differential.**  A smooth map equal to a placed sheet on a cube of the
region has its differential at the points of the open region in that cube. -/
theorem IsPlacedSheet.fderiv_im_eq (hN : 0 < N) (hac : ∀ w, IsAcuteAt L.sheets w)
    (h : IsPlacedSheet N κ L c₀ P φ e g) {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) {c : Vertex}
    (hc : SameRegion L.sheets c₀ c)
    (he : ∀ x ∈ closedCube c, latticeSpace N x ∈ openRegion N L.sheets c₀ →
      G (latticeSpace N x) = g (latticeSpace N x))
    {y : Space} (hy : y ∈ openRegion N L.sheets c₀) (hyc : latticeCoords N y ∈ closedCube c) :
    fderiv ℝ (fun z => (G z).im) y = fderiv ℝ (fun z => (g z).im) y := by
  set U := latticeCoords N ⁻¹' openCube c
  have hsub : U ⊆ openRegion N L.sheets c₀ := fun z hz => by
    rw [openRegion_eq hac]
    exact openCube_subset_openCells (R := {c | SameRegion L.sheets c₀ c}) hc hz
  refine eq_of_eqOn_openCube hN (f := fderiv ℝ fun z => (G z).im)
    (f' := fderiv ℝ fun z => (g z).im) (fun z hz => ?_) hyc
    ((Complex.imCLM.contDiff.comp hG).continuous_fderiv (by simp)).continuousAt
    ((h.contDiffOn_im.continuousOn_fderiv_of_isOpen (isOpen_openRegion hac) (by simp)).continuousAt
      ((isOpen_openRegion hac).mem_nhds hy))
  refine (eventuallyEq_of_mem ((isOpen_preimage_openCube c).mem_nhds hz) fun z' hz' => ?_).fderiv_eq
  have hz'' : latticeCoords N z' ∈ closedCube c := fun q => ⟨(hz' q).1.le, (hz' q).2.le⟩
  have := he _ hz'' (by rw [latticeSpace_latticeCoords hN]; exact hsub hz')
  rw [latticeSpace_latticeCoords hN] at this
  simp only [this]

/-- Only finitely many sectors have their vertex in a ball. -/
theorem finite_sectors (R : ℝ) :
    {σ : Vertex × Octant | ‖vertexVector σ.1‖ ≤ R}.Finite := by
  refine ((finite_setOf_norm_point_le one_pos (R + 1)).prod (finite_univ (α := Octant))).subset
    fun σ hσ => ⟨?_, mem_univ _⟩
  have := Sampling.norm_point_sub_vertex_le (h := 1) zero_le_one (v := σ.1) (c := σ.1)
    ⟨.inl rfl, .inl rfl, .inl rfl⟩
  rw [one_smul] at this
  rw [mem_ofPred_eq, Nat.cast_one, inv_one]
  have h₂ : ‖vertexVector σ.1‖ ≤ R := hσ
  linarith [norm_le_norm_add_norm_sub' (point 1 σ.1) (vertexVector σ.1)]

/-- **Closeness on fine lattices.**  Given smooth extensions over the sectors, on every fine
lattice, for every point of the open region in a fine cube inside a radius and every octant of the
sector of that cube at the fine vertex, the extension at the coarse octant over it has the value
and differential of the map at the point, is the map at the centres of the sector, and varies
little within three fine steps. -/
theorem IsPlacedSheet.eventually_close (hN : 0 < N) (hac : ∀ w, IsAcuteAt L.sheets w)
    (h : IsPlacedSheet N κ L c₀ P φ e g) {G : Vertex → Octant → Space → ℂ}
    (hG : ∀ w o, SameRegion L.sheets c₀ (octantCube w o) → ContDiff ℝ ∞ (G w o) ∧
      ∀ o' x, SameSector L.sheets w o o' → x ∈ closedCube (octantCube w o') →
        latticeSpace N x ∈ openRegion N L.sheets c₀ →
          G w o (latticeSpace N x) = g (latticeSpace N x))
    (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ M : ℕ in atTop, 0 < M ∧ ∀ v o b y, y ∈ openRegion N L.sheets c₀ →
      latticeCoords (N * M) y ∈ closedCube (octantCube v o) → ‖latticeCoords N y‖ ≤ R →
      SameSector (L.refined M).sheets v o b →
        ‖vertexVector (coarseCube M v)‖ ≤ R + 1 ∧
        SameRegion L.sheets c₀ (octantCube (coarseCube M v) (coarseOctant M v b)) ∧
        G (coarseCube M v) (coarseOctant M v b) y = g y ∧
        fderiv ℝ (fun z => (G (coarseCube M v) (coarseOctant M v b) z).im) y =
          fderiv ℝ (fun z => (g z).im) y ∧
        (∀ a, SameSector (L.refined M).sheets v o a →
          SameRegion L.sheets c₀ (coarseCube M (octantCube v a)) ∧
          G (coarseCube M v) (coarseOctant M v b) (centrePoint N M (octantCube v a)) =
            g (centrePoint N M (octantCube v a))) ∧
        ∀ x, ‖x - latticeCoords N y‖ ≤ 3 / M →
          ‖G (coarseCube M v) (coarseOctant M v b) (latticeSpace N x) - g y‖ < η ∧
          ‖fderiv ℝ (fun z => (G (coarseCube M v) (coarseOctant M v b) z).im) (latticeSpace N x) -
            fderiv ℝ (fun z => (g z).im) y‖ < η := by
  classical
  let I : Set (Vertex × Octant) :=
    {σ | ‖vertexVector σ.1‖ ≤ R + 1 ∧ SameRegion L.sheets c₀ (octantCube σ.1 σ.2)}
  have : Fintype I := ((finite_sectors (R + 1)).subset fun σ hσ => hσ.1).fintype
  let F : ℝ × ℝ × ℝ → I → ℂ × (Space →L[ℝ] ℝ) := fun x σ =>
    (G σ.1.1 σ.1.2 (latticeSpace N x),
      fderiv ℝ (fun z => (G σ.1.1 σ.1.2 z).im) (latticeSpace N x))
  obtain ⟨d, hd, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℝ × ℝ × ℝ) (R + 3)).uniformContinuousOn_of_continuous
      (f := F) (continuous_pi fun σ => ((hG _ _ σ.2.2).1.continuous.comp
        contDiff_latticeSpace.continuous).prodMk
          (((Complex.imCLM.contDiff.comp (hG _ _ σ.2.2).1).continuous_fderiv (by simp)).comp
            contDiff_latticeSpace.continuous)).continuousOn) η hη
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).eventually_lt_const
    (lt_min hd one_pos), eventually_gt_atTop 0] with M hlt hM
  rw [lt_min_iff] at hlt
  refine ⟨hM, fun v o b y hy hmem hR hb => ?_⟩
  set w := coarseCube M v
  set O := coarseOctant M v b
  obtain ⟨hXc, -⟩ := mem_closedCube_of_fine hM hmem
  have hOo : SameSector L.sheets w O (coarseOctant M v o) :=
    hb.symm.coarseOctant hM (Layout.mem_refined hM)
  have hreg₀ : SameRegion L.sheets c₀ (octantCube w (coarseOctant M v o)) :=
    (hy w (coarseOctant M v o) (by simpa only [latticeSpace_latticeCoords hN] using
      (latticeSpace_mem_octantBox_iff hN).2 hXc)).1
  have hreg : SameRegion L.sheets c₀ (octantCube w O) := hreg₀.trans hOo.sameRegion.symm
  have hw : ‖vertexVector w‖ ≤ R + 1 := by
    linarith [norm_sub_vertexVector_le hXc,
      norm_le_norm_add_norm_sub' (vertexVector w) (latticeCoords N y),
      norm_sub_rev (latticeCoords N y) (vertexVector w)]
  obtain ⟨hGs, hGeq⟩ := hG w O hreg
  have hval : G w O y = g y := by
    simpa only [latticeSpace_latticeCoords hN] using
      hGeq _ _ hOo hXc (by rwa [latticeSpace_latticeCoords hN])
  have hD := h.fderiv_im_eq hN hac hGs hreg₀ (fun x hx => hGeq _ x hOo hx) hy hXc
  refine ⟨hw, hreg, hval, hD, fun a ha => ?_, fun x hx => ?_⟩
  · have hs := SameSector.coarseOctant hM (Layout.mem_refined hM) (hb.symm.trans ha)
    have hr : SameRegion L.sheets c₀ (coarseCube M (octantCube v a)) := by
      rw [coarseCube_octantCube hM]
      exact hreg.trans hs.sameRegion
    exact ⟨hr, hGeq _ _ hs (point_mem_closedCube_octantCube hM v a)
      (latticeSpace_point_mem_openRegion hN hM hr)⟩
  · have hxR : x ∈ closedBall (0 : ℝ × ℝ × ℝ) (R + 3) := by
      rw [mem_closedBall_zero_iff]
      linarith [norm_le_norm_add_norm_sub' x (latticeCoords N y)]
    have hyR : latticeCoords N y ∈ closedBall (0 : ℝ × ℝ × ℝ) (R + 3) := by
      rw [mem_closedBall_zero_iff]
      linarith
    have hlt' := (dist_le_pi_dist (F x) (F (latticeCoords N y)) ⟨(w, O), hw, hreg⟩).trans_lt
      (huc x hxR _ hyR (by rw [dist_eq_norm]; exact hx.trans_lt hlt.1))
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hlt'
    simp only [F, latticeSpace_latticeCoords hN, hval, hD] at hlt'
    exact hlt'

end FloerLinks.Lattice

end
