/-
Lemmas only: a placed sheet has good samplings at every fine mesh.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.SheetMargins
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.SlabColour
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Overlap
import Canon.Lemmas.FloerLinks.Detection.Sampling.Band

/-!
# Good samplings of a placed sheet

A placed sheet extends smoothly over each of the finitely many sectors near its zeros, keeps away
from one at their vertices and, on the coarse lines next to old sheets, is straightened near its
zeros.  So for every small width, every small size of tilt and every fine mesh some tilt of that
size gives a good sampling.

## Main results

* `FloerLinks.Lattice.IsPlacedSheet.exists_sectorMargins`: the margins in one sector.
* `FloerLinks.Lattice.IsPlacedSheet.exists_goodSampling`: good samplings exist.
-/

noncomputable section

open Set Metric Filter Topology Grid.Cubical
open FloerLinks.Sampling (point vertexVector tilt sampled intCoords coords)
open Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N M : ℕ}

/-- A tilt of size `ε` at a point. -/
theorem abs_tilt_le {l : ℝ × (Fin 3 → ℝ)} {ε : ℝ} (ht : |l.1| ≤ ε) (hq : ∀ m, |l.2 m| ≤ ε)
    (x : ℝ × ℝ × ℝ) : |tilt l x| ≤ ε * (1 + 3 * ‖x‖) := by
  refine (abs_add_le _ _).trans ?_
  have := Sampling.abs_sum_mul_le hq (Sampling.abs_coords_le x)
  linarith

/-- The lattice position of a vertex. -/
theorem latticeSpace_vertexVector (w : Vertex) :
    latticeSpace N (vertexVector w) = vertexPoint N w := by
  ext i
  fin_cases i <;> simp [latticeSpace, vertexVector, vertexPoint, latticePoint, div_eq_inv_mul]

/-- The coordinates along the axes of lattice vectors. -/
theorem intCoords_axisIndex (c : Vertex) (q : Plane) :
    intCoords c (Sampling.axisIndex q) = normalCoord q c := by
  cases q <;> rfl

/-- A point of the cube of an octant is near its vertex. -/
theorem norm_sub_vertexVector_le {x : ℝ × ℝ × ℝ} {w : Vertex} {o : Octant}
    (hx : x ∈ closedCube (octantCube w o)) : ‖x - vertexVector w‖ ≤ 1 := by
  have key : ∀ q, |pointCoord q x - normalCoord q w| ≤ 1 := fun q => by
    obtain ⟨h₁, h₂⟩ := hx q
    rw [normalCoord_octantCube] at h₁ h₂
    rw [abs_le]
    cases hs : o.side q <;> simp [hs] at h₁ h₂ <;> constructor <;> linarith
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  exact max_le (key .yz) (max_le (key .xz) (key .xy))

/-- A vertex is in the cube of each of its octants. -/
theorem vertexVector_mem_closedCube_octantCube (w : Vertex) (o : Octant) :
    vertexVector w ∈ closedCube (octantCube w o) := fun q => by
  rw [normalCoord_octantCube]
  cases q <;> split <;> simp [vertexVector, pointCoord, normalCoord]

/-- On a coarse plane the coordinate of a fine vertex is that of the coarse one. -/
theorem pointCoord_smul_vertexVector_of_on (hM : 0 < M) {v : Vertex} {q : Plane}
    (h : OnCoarse M v q) :
    pointCoord q ((M : ℝ)⁻¹ • vertexVector v) = normalCoord q (coarseCube M v) := by
  obtain ⟨a, ha⟩ : (M : ℤ) ∣ normalCoord q v := by cases q <;> exact h
  rw [pointCoord_smul_vertexVector, normalCoord_coarseCube, ha,
    Int.mul_ediv_cancel_left _ (by exact_mod_cast hM.ne')]
  push_cast
  field_simp

/-- A number of modulus one with small imaginary part and positive real part. -/
theorem half_lt_re {z : ℂ} (hz : ‖z‖ = 1) (hi : |z.im| ≤ 1 / 2) (hr : 0 < z.re) :
    1 / 2 < z.re := by
  have := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at this
  have h₁ := abs_le.1 hi
  nlinarith

variable {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree} {φ : SphereThree → ℂ}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

/-- **The margins in one sector.**  A smooth extension over the sector keeps away from one at the
vertex where the sector reaches a sheet, and on a line at the vertex in an octant reaching a sheet
across it either keeps away from one or is straightened. -/
theorem IsPlacedSheet.exists_sectorMargins (hN : 0 < N) (h : IsPlacedSheet N κ L c₀ P φ e g)
    {w : Vertex} {o : Octant} (ho : SameRegion L.sheets c₀ (octantCube w o)) :
    ∃ G : Space → ℂ, ContDiff ℝ ∞ G ∧
      (∀ o' x, SameSector L.sheets w o o' → x ∈ closedCube (octantCube w o') →
        ‖G (latticeSpace N x)‖ = 1 ∧
          (latticeSpace N x ∈ openRegion N L.sheets c₀ →
            G (latticeSpace N x) = g (latticeSpace N x))) ∧
      ∃ μ, 0 < μ ∧ ((∃ o' p, SameSector L.sheets w o o' ∧ IsExposed L.sheets w o' p) →
          μ ≤ |(G (latticeSpace N (vertexVector w))).im| ∨
            (G (latticeSpace N (vertexVector w))).re ≤ 0) ∧
        ∃ (Z : Plane → Finset (ℝ × ℝ × ℝ)) (ρ k : Plane → ℝ × ℝ × ℝ → ℝ),
          (∀ r, ∀ z ∈ Z r, 0 < ρ r z ∧ 0 < k r z ∧
            ∀ x ∈ ball z (ρ r z), ∀ y ∈ ball z (ρ r z),
              (coords x (Sampling.axisIndex r) = coords y (Sampling.axisIndex r) →
                (G (latticeSpace N x)).im = (G (latticeSpace N y)).im) ∧
              k r z * |coords x (Sampling.axisIndex r) - coords y (Sampling.axisIndex r)| ≤
                |(G (latticeSpace N x)).im - (G (latticeSpace N y)).im|) ∧
          ∀ r p, p ≠ r → IsExposed L.sheets w o p → ∀ x ∈ closedCube (octantCube w o),
            (∀ q, q ≠ r → pointCoord q x = normalCoord q w) →
              μ ≤ |(G (latticeSpace N x)).im| ∨ (G (latticeSpace N x)).re ≤ 0 ∨
                ∃ z ∈ Z r, x ∈ ball z (ρ r z / 2) := by
  obtain ⟨G, hG, hGg, hGn, hGv, -, hGc⟩ := h.sector w o ho
  have hbox : ∀ o' x, SameSector L.sheets w o o' → x ∈ closedCube (octantCube w o') →
      latticeSpace N x ∈ sectorBox N L.sheets w o := fun o' x hs hx =>
    mem_biUnion hs ((latticeSpace_mem_octantBox_iff hN).2 hx)
  refine ⟨G, hG, fun o' x hs hx => ⟨hGn _ (hbox o' x hs hx),
    fun hy => hGg ⟨hbox o' x hs hx, hy⟩⟩, ?_⟩
  obtain ⟨μ₀, hμ₀, hv⟩ : ∃ μ, 0 < μ ∧
      ((∃ o' p, SameSector L.sheets w o o' ∧ IsExposed L.sheets w o' p) →
        μ ≤ |(G (latticeSpace N (vertexVector w))).im| ∨
          (G (latticeSpace N (vertexVector w))).re ≤ 0) := by
    by_cases hex : ∃ o' p, SameSector L.sheets w o o' ∧ IsExposed L.sheets w o' p
    · obtain ⟨μ, hμ, hm⟩ := exists_margin_of_ne_one
        (hGn _ (hbox o _ .refl (vertexVector_mem_closedCube_octantCube w o)))
        (by rw [latticeSpace_vertexVector]; exact hGv hex)
      exact ⟨μ, hμ, fun _ => hm.imp le_of_lt fun hr => hr.le.trans (neg_nonpos.2 hμ.le)⟩
    · exact ⟨1, one_pos, fun hx => absurd hx hex⟩
  have hr : ∀ r, ∃ (Z : Finset (ℝ × ℝ × ℝ)) (ρ k : ℝ × ℝ × ℝ → ℝ),
      (∀ z ∈ Z, 0 < ρ z ∧ 0 < k z ∧ ∀ x ∈ ball z (ρ z), ∀ y ∈ ball z (ρ z),
        (coords x (Sampling.axisIndex r) = coords y (Sampling.axisIndex r) →
          (G (latticeSpace N x)).im = (G (latticeSpace N y)).im) ∧
        k z * |coords x (Sampling.axisIndex r) - coords y (Sampling.axisIndex r)| ≤
          |(G (latticeSpace N x)).im - (G (latticeSpace N y)).im|) ∧
      ∃ μ > 0, ∀ p, p ≠ r → IsExposed L.sheets w o p → ∀ x ∈ closedCube (octantCube w o),
        (∀ q, q ≠ r → pointCoord q x = normalCoord q w) →
          μ ≤ |(G (latticeSpace N x)).im| ∨ (G (latticeSpace N x)).re ≤ 0 ∨
            ∃ z ∈ Z, x ∈ ball z (ρ z / 2) := by
    intro r
    by_cases hex : ∃ p, p ≠ r ∧ IsExposed L.sheets w o p
    swap
    · exact ⟨∅, fun _ => 1, fun _ => 1, by simp, 1, one_pos, fun p hp he => absurd ⟨p, hp, he⟩ hex⟩
    obtain ⟨p₀, hp₀, he₀⟩ := hex
    set S := closedCube (octantCube w o) ∩
      {x | ∀ q, q ≠ r → pointCoord q x = normalCoord q w}
    have hS : IsCompact S := (isCompact_closedCube _).inter_right (by
      simp only [ofPred_forall]
      exact isClosed_iInter fun q => isClosed_iInter fun _ =>
        isClosed_eq (contDiff_pointCoord q).continuous continuous_const)
    obtain ⟨Z, ρ, k, hball, μ, hμ, hcov⟩ := exists_crossingCover hG hN (r := r) hS
      (fun x hx => hGn _ (hbox o x .refl hx.1)) fun x hx h1 => by
        have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
        refine hGc o p₀ r .refl he₀ hp₀.symm _
          ⟨(latticeSpace_mem_octantBox_iff hN).2 hx.1, ?_⟩ (fun q hq => ?_) h1 <;>
          rw [latticeSpace_apply, div_mul_cancel₀ _ hN']
        · exact hx.2 p₀ hp₀
        · exact hx.2 q hq
    exact ⟨Z, ρ, k, hball, μ, hμ, fun _ _ _ x hx hq => (hcov x ⟨hx, hq⟩).imp_right
      fun hc => hc.imp_left fun hre => hre.trans (neg_nonpos.2 hμ.le)⟩
  choose Z ρ k hball μ hμ hcov using hr
  refine ⟨min μ₀ (min (μ .xy) (min (μ .xz) (μ .yz))),
    lt_min hμ₀ (lt_min (hμ _) (lt_min (hμ _) (hμ _))),
    fun hx => (hv hx).imp_left fun hle => (min_le_left _ _).trans hle, Z, ρ, k, hball,
    fun r p hp he x hx hq => (hcov r p hp he x hx hq).imp_left fun hle => le_trans ?_ hle⟩
  cases r <;> simp

/-- **Good samplings exist.**  For every large radius, every
small width, every size of tilt and every fine mesh some tilt of that size gives a good sampling of
a placed sheet. -/
theorem IsPlacedSheet.exists_goodSampling (hN : 0 < N)
    (h : IsPlacedSheet N κ L c₀ P φ e g) :
    ∃ R₁, ∀ R ≥ R₁, ∃ δ₀, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, ∀ ε, 0 < ε → ∃ M₀ : ℕ, ∀ M, M₀ ≤ M →
      ∃ l, |l.1| ≤ ε ∧ (∀ m, |l.2 m| ≤ ε) ∧ IsGoodSampling N M L c₀ g R δ l := by
  classical
  obtain ⟨R₀, μ₀, hμ₀, hfar⟩ := h.exists_farMargin hN
  refine ⟨max R₀ 0 + 6, fun R hR => ?_⟩
  have hR6 : 6 ≤ R := by linarith [le_max_right R₀ 0]
  let I : Set (Vertex × Octant) :=
    {σ | ‖vertexVector σ.1‖ ≤ R + 1 ∧ SameRegion L.sheets c₀ (octantCube σ.1 σ.2)}
  have hI : I.Finite := by
    refine ((finite_setOf_norm_point_le one_pos (R + 2)).prod (finite_univ (α := Octant))).subset
      fun σ hσ => ⟨?_, mem_univ _⟩
    have := Sampling.norm_point_sub_vertex_le (h := 1) zero_le_one (v := σ.1) (c := σ.1)
      ⟨.inl rfl, .inl rfl, .inl rfl⟩
    rw [one_smul] at this
    rw [mem_ofPred_eq, Nat.cast_one, inv_one]
    linarith [norm_le_norm_add_norm_sub' (point 1 σ.1) (vertexVector σ.1), hσ.1]
  have : Fintype I := hI.fintype
  have : Fintype Plane := ⟨planes, mem_planes⟩
  choose G hG hGon μ hμ hvert Z ρ k hball hline using
    fun σ : I => h.exists_sectorMargins hN σ.2.2
  obtain ⟨δ₀, ⟨hδμ₀, hδμ, hδ4⟩, hδ₀⟩ : ∃ d, (3 * d ≤ μ₀ ∧ (∀ σ, 3 * d ≤ μ σ) ∧ d ≤ 1 / 4) ∧
      d ∈ Ioi (0 : ℝ) := by
    have hev : ∀ a : ℝ, 0 < a → ∀ᶠ d in 𝓝[>] (0 : ℝ), d ≤ a := fun a ha =>
      (eventually_le_nhds ha).filter_mono nhdsWithin_le_nhds
    exact (((hev (μ₀ / 3) (by positivity)).and ((eventually_all.2 fun σ => hev (μ σ / 3)
      (by have := hμ σ; positivity)).and (hev (1 / 4) (by norm_num)))).mono
        fun d hd => ⟨by linarith [hd.1], fun σ => by linarith [hd.2.1 σ], hd.2.2⟩).and
          self_mem_nhdsWithin |>.exists
  refine ⟨δ₀, hδ₀, fun δ hδ ε hε => ?_⟩
  obtain ⟨hδ0, hδlt⟩ := hδ
  -- the functions of the family
  let ψ : I → ℝ × ℝ × ℝ → ℝ := fun σ x => (G σ (latticeSpace N x)).im
  let sh : Bool → ℝ := fun b => if b then δ else -δ
  obtain ⟨ε₀, hε₀, hgood⟩ := Sampling.exists_goodTilt_family (ι := I × Bool)
    (κι := Σ j : (I × Plane) × Bool, (Z j.1.1 j.1.2 : Set (ℝ × ℝ × ℝ)))
    (f := fun j x => ψ j.1 x + sh j.2) (U := fun _ => univ) (K := fun _ => closedBall 0 R)
    (fun _ => isOpen_univ)
    (fun j => (((Complex.imCLM.contDiff.comp ((hG j.1).comp contDiff_latticeSpace)).add
      contDiff_const).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn)
    (fun _ => isCompact_closedBall _ _) (fun _ => subset_univ _)
    (g := fun j x => ψ j.1.1.1 x + sh j.1.2)
    (W := fun j => ball (j.2 : ℝ × ℝ × ℝ) (ρ j.1.1.1 j.1.1.2 j.2))
    (i := fun j => Sampling.axisIndex j.1.1.2) (κ := fun j => k j.1.1.1 j.1.1.2 j.2)
    (fun _ => isBounded_ball) (fun j => (hball _ _ _ j.2.2).2.1)
    (fun j x hx y hy hxy => by simp only [ψ, ((hball _ _ _ j.2.2).2.2 x hx y hy).1 hxy])
    fun j x hx y hy => by
      rw [add_sub_add_right_eq_sub]
      exact ((hball _ _ _ j.2.2).2.2 x hx y hy).2
  set ε₁ := min ε (min (ε₀ / 2) (δ / (8 * (1 + 3 * R))))
  have hε₁ : ε₁ ∈ Ioo 0 ε₀ :=
    ⟨lt_min hε (lt_min (by linarith) (by positivity)),
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)⟩
  obtain ⟨h₀, hh₀, hgood⟩ := hgood ε₁ hε₁
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℝ × ℝ × ℝ) R).uniformContinuousOn_of_continuous
      (f := fun x σ => G σ (latticeSpace N x))
      (continuous_pi fun σ => (hG σ).continuous.comp contDiff_latticeSpace.continuous).continuousOn)
    (δ / 8) (by positivity)
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < h₀ ∧ t < η ∧ t ≤ 1 ∧
      ∀ j : Σ j : (I × Plane) × Bool, (Z j.1.1 j.1.2 : Set (ℝ × ℝ × ℝ)),
        t < ρ j.1.1.1 j.1.1.2 j.2 / 2 := by
    have hev : ∀ a : ℝ, 0 < a → ∀ᶠ d in 𝓝[>] (0 : ℝ), d < a := fun a ha =>
      (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds
    exact (hev _ hh₀).and ((hev _ hη).and (((hev 1 one_pos).mono fun _ => le_of_lt).and
      (eventually_all.2 fun j => hev _ (half_pos (hball _ _ _ j.2.2).1))))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (((tendsto_inv_atTop_nhdsGT_zero.comp
    tendsto_natCast_atTop_atTop).eventually hsmall).and (eventually_gt_atTop 0))
  refine ⟨M₀, fun M hMM => ?_⟩
  obtain ⟨⟨hhh₀, hhη, hh1, hhρ⟩, hM⟩ := hM₀ M hMM
  simp only [Function.comp_apply] at hhh₀ hhη hh1 hhρ
  have hh : (0 : ℝ) < (M : ℝ)⁻¹ := by positivity
  obtain ⟨l, hl₁, hl₂, hbad, hcross⟩ := hgood (M : ℝ)⁻¹ ⟨hh, hhh₀⟩
    fun j => ⟨M * j.1.1.1.1.1.x, M * j.1.1.1.1.1.y, M * j.1.1.1.1.1.z⟩
  refine ⟨l, hl₁.trans (min_le_left _ _), fun m => (hl₂ m).trans (min_le_left _ _), ?_⟩
  have htilt : ∀ x, ‖x‖ ≤ R → |tilt l x| ≤ δ / 8 := fun x hx =>
    calc |tilt l x| ≤ ε₁ * (1 + 3 * ‖x‖) := abs_tilt_le hl₁ hl₂ x
      _ ≤ δ / (8 * (1 + 3 * R)) * (1 + 3 * R) := by
          gcongr
          exact (min_le_right _ _).trans (min_le_right _ _)
      _ = δ / 8 := by
          have : 1 + 3 * R ≠ 0 := by positivity
          field_simp
  have hnz : ∀ (σ : I) b c, ‖point (M : ℝ)⁻¹ c‖ ≤ R →
      ψ σ (point (M : ℝ)⁻¹ c) + sh b + tilt l (point (M : ℝ)⁻¹ c) ≠ 0 := fun σ b c hc e =>
    hbad (σ, b) (.inr ⟨c, by simpa using hc, e⟩)
  -- no threshold over the region
  have hne : ∀ c, SameRegion L.sheets c₀ (coarseCube M c) → ‖point (M : ℝ)⁻¹ c‖ ≤ R →
      |sheetValue N M g l c| ≠ δ := by
    intro c hc hcR e
    have hw : octantCube (coarseCube M c) (true, true, true) = coarseCube M c := by
      simp [octantCube]
    have hX := point_mem_closedCube hM c
    rw [← hw] at hX
    let σ : I := ⟨(coarseCube M c, (true, true, true)),
      by linarith [norm_le_norm_add_norm_sub' (vertexVector (coarseCube M c)) (point (M : ℝ)⁻¹ c),
        norm_sub_vertexVector_le hX,
        norm_sub_rev (point (M : ℝ)⁻¹ c) (vertexVector (coarseCube M c))],
      by rwa [hw]⟩
    have heq := (hGon σ _ _ .refl hX).2 (latticeSpace_point_mem_openRegion hN hM hc)
    rcases eq_or_eq_neg_of_abs_eq e with e | e <;> simp only [sheetValue, centrePoint, ← heq] at e
    · exact hnz σ false c hcR (by simp only [ψ, sh]; simp; linarith)
    · exact hnz σ true c hcR (by simp only [ψ, sh]; simp; linarith)
  -- the slab is away from the radius
  have hnorm : ∀ c, IsSlabCube N M L c₀ g R δ l c → ‖point (M : ℝ)⁻¹ c‖ + 6 ≤ R := by
    rintro c ⟨hc, hcR, hv, hre⟩
    refine le_of_not_gt fun hlt => ?_
    have hop := latticeSpace_point_mem_openRegion hN hM hc
    rcases hfar _ hop (by linarith [le_max_left R₀ 0]) with hi | hr
    · have hi' : μ₀ ≤ |(g (centrePoint N M c)).im| := hi
      have := abs_sub (sheetValue N M g l c) (tilt l (point (M : ℝ)⁻¹ c))
      rw [sheetValue, add_sub_cancel_right] at this
      rw [sheetValue] at hv
      linarith [htilt _ hcR]
    · exact lt_asymm hre hr
  -- what a slab cube says of its vertex and sector
  have key : ∀ v o a₀, SameSector (L.refined M).sheets v o a₀ →
      IsSlabCube N M L c₀ g R δ l (octantCube v a₀) → ∃ σ : I,
        σ.1 = (coarseCube M v, coarseOctant M v o) ∧
        (∀ x, ‖x - point (M : ℝ)⁻¹ (octantCube v a₀)‖ ≤ (M : ℝ)⁻¹ → ‖x‖ ≤ R ∧
          |ψ σ x - ψ σ (point (M : ℝ)⁻¹ (octantCube v a₀))| ≤ δ / 8 ∧
          1 / 4 ≤ (G σ (latticeSpace N x)).re) ∧
        |ψ σ (point (M : ℝ)⁻¹ (octantCube v a₀))| < 2 * δ ∧
        ∀ a, SameSector (L.refined M).sheets v o a →
          SameRegion L.sheets c₀ (coarseCube M (octantCube v a)) ∧
            G σ (centrePoint N M (octantCube v a)) = g (centrePoint N M (octantCube v a)) := by
    intro v o a₀ ha₀ hslab
    have hX₀ := point_mem_closedCube_octantCube hM v a₀
    have hco : ∀ a, SameSector (L.refined M).sheets v o a →
        SameSector L.sheets (coarseCube M v) (coarseOctant M v o) (coarseOctant M v a) :=
      fun a ha => ha.coarseOctant hM (Layout.mem_refined hM)
    have hreg₀ : SameRegion L.sheets c₀ (octantCube (coarseCube M v) (coarseOctant M v o)) := by
      refine Relation.ReflTransGen.trans ?_ (hco a₀ ha₀).sameRegion.symm
      rw [← coarseCube_octantCube hM]
      exact hslab.1
    let σ : I := ⟨(coarseCube M v, coarseOctant M v o), by
      linarith [hnorm _ hslab, norm_sub_vertexVector_le hX₀, norm_le_norm_add_norm_sub'
        (vertexVector (coarseCube M v)) (point (M : ℝ)⁻¹ (octantCube v a₀)),
        norm_sub_rev (point (M : ℝ)⁻¹ (octantCube v a₀)) (vertexVector (coarseCube M v))], hreg₀⟩
    have hreg' : ∀ a, SameSector (L.refined M).sheets v o a →
        SameRegion L.sheets c₀ (coarseCube M (octantCube v a)) := fun a ha => by
      rw [coarseCube_octantCube hM]
      exact hreg₀.trans (hco a ha).sameRegion
    have heq : ∀ a, SameSector (L.refined M).sheets v o a →
        ‖G σ (centrePoint N M (octantCube v a))‖ = 1 ∧
          G σ (centrePoint N M (octantCube v a)) = g (centrePoint N M (octantCube v a)) :=
      fun a ha => ⟨(hGon σ _ _ (hco a ha) (point_mem_closedCube_octantCube hM v a)).1,
        (hGon σ _ _ (hco a ha) (point_mem_closedCube_octantCube hM v a)).2
          (latticeSpace_point_mem_openRegion hN hM (hreg' a ha))⟩
    obtain ⟨hn₀, he₀⟩ := heq a₀ ha₀
    have hsmall₀ : |ψ σ (point (M : ℝ)⁻¹ (octantCube v a₀))| < 2 * δ := by
      have hv := hslab.2.2.1
      have := abs_sub (sheetValue N M g l (octantCube v a₀))
        (tilt l (point (M : ℝ)⁻¹ (octantCube v a₀)))
      rw [sheetValue, add_sub_cancel_right, ← he₀] at this
      rw [sheetValue, ← he₀] at hv
      calc |ψ σ (point (M : ℝ)⁻¹ (octantCube v a₀))| ≤ _ := this
        _ < 2 * δ := by linarith [htilt _ hslab.2.1]
    refine ⟨σ, rfl, fun x hx => ?_, hsmall₀, fun a ha => ⟨hreg' a ha, (heq a ha).2⟩⟩
    have hxR : ‖x‖ ≤ R := by
      linarith [hnorm _ hslab, norm_le_norm_add_norm_sub' x (point (M : ℝ)⁻¹ (octantCube v a₀))]
    have hd : dist (G σ (latticeSpace N x)) (G σ (centrePoint N M (octantCube v a₀))) < δ / 8 :=
      (dist_le_pi_dist (fun τ => G τ (latticeSpace N x))
        (fun τ => G τ (latticeSpace N (point (M : ℝ)⁻¹ (octantCube v a₀)))) σ).trans_lt
        (huc x (mem_closedBall_zero_iff.2 hxR) _ (mem_closedBall_zero_iff.2 hslab.2.1)
          (by rw [dist_eq_norm]; exact hx.trans_lt hhη))
    rw [dist_eq_norm] at hd
    refine ⟨hxR, ((Complex.abs_im_le_norm _).trans hd.le : _), ?_⟩
    have hr₀ : 1 / 2 < (G σ (centrePoint N M (octantCube v a₀))).re :=
      half_lt_re hn₀ (hsmall₀.le.trans (by linarith)) (he₀ ▸ hslab.2.2.2)
    have := (Complex.abs_re_le_norm _).trans hd.le
    rw [Complex.sub_re, abs_le] at this
    linarith
  have hcorner : ∀ {v : Vertex} {a₀ : Octant} {c : Vertex}, HasCorner c v →
      ‖point (M : ℝ)⁻¹ c - point (M : ℝ)⁻¹ (octantCube v a₀)‖ ≤ (M : ℝ)⁻¹ :=
    fun hc => Sampling.norm_point_sub_le hh.le (hasCorner_octantCube _ _) hc
  have hvertex : ∀ (v : Vertex) (a₀ : Octant),
      ‖(M : ℝ)⁻¹ • vertexVector v - point (M : ℝ)⁻¹ (octantCube v a₀)‖ ≤ (M : ℝ)⁻¹ := fun v a₀ => by
    rw [norm_sub_rev]
    exact Sampling.norm_point_sub_vertex_le hh.le (hasCorner_octantCube _ _)
  refine ⟨hM, fun c hc => by linarith [hnorm c hc], htilt, hne, fun v a b hab hslab => ?_,
    fun v o => ?_, fun v o ex a p q he ha hpq hp hq hn => ?_⟩
  · -- values in a sector are close
    obtain ⟨σ, -, hx, -, hsec⟩ := key v a a .refl hslab
    obtain ⟨hbR, hbv, hbre⟩ := hx _ (hcorner (hasCorner_octantCube v b))
    obtain ⟨hb, hbg⟩ := hsec b hab
    obtain ⟨-, hag⟩ := hsec a .refl
    refine ⟨hb, hbR, ?_, ?_⟩
    · rw [← hbg]
      exact lt_of_lt_of_le (by norm_num) hbre
    · rw [sheetValue, sheetValue, ← hbg, ← hag]
      have h₁ := abs_le.1 hbv
      have h₂ := abs_le.1 (htilt _ hbR)
      have h₃ := abs_le.1 (htilt _ hslab.2.1)
      simp only [ψ, centrePoint] at h₁ ⊢
      rw [abs_le]
      constructor <;> linarith
  · -- the slab is unate
    by_cases hex : ∃ a₀, SameSector (L.refined M).sheets v o a₀ ∧
        IsSlabCube N M L c₀ g R δ l (octantCube v a₀)
    swap
    · exact ⟨∅, fun _ _ _ _ _ _ _ h₁ _ _ _ => h₁, fun a ha =>
        iff_of_false (fun hc => hex ⟨a, ha, (mem_slabCubes hM).1 hc⟩) (notMem_empty _)⟩
    obtain ⟨a₀, ha₀, hslab⟩ := hex
    obtain ⟨σ, -, hx, -, hsec⟩ := key v o a₀ ha₀ hslab
    have hun : ∀ b, IsUnateAt
        (sampled (fun x => ψ σ x + sh b + tilt l x) (M : ℝ)⁻¹) v := fun b =>
      not_not.1 fun hu => hbad (σ, b) (.inl ⟨v, by simpa using (hx _ (hvertex v a₀)).1, hu⟩)
    refine ⟨Sampling.band (fun x => ψ σ x + tilt l x) (fun _ => 1) δ (M : ℝ)⁻¹,
      Sampling.isUnateAt_band ?_ ?_ (fun c hc e => ?_) (fun c d hc hd => ?_)
        (fun _ _ _ _ _ => one_pos), fun a ha => ?_⟩
    · convert hun true using 3
      simp [sh]
      ring
    · convert hun false using 3
      simp [sh]
      ring
    · refine hnz σ false c (hx _ (hcorner hc)).1 ?_
      simp only [sh, Bool.false_eq_true, if_false]
      linarith
    · obtain ⟨hcR, hcv, -⟩ := hx _ (hcorner hc)
      obtain ⟨hdR, hdv, -⟩ := hx _ (hcorner hd)
      have := abs_le.1 hcv
      have := abs_le.1 hdv
      have := abs_le.1 (htilt _ hcR)
      have := abs_le.1 (htilt _ hdR)
      rw [abs_lt]
      constructor <;> linarith
    · obtain ⟨haR, -, hare⟩ := hx _ (hcorner (hasCorner_octantCube v a))
      obtain ⟨har, hag⟩ := hsec a ha
      rw [mem_slabCubes hM]
      simp only [IsSlabCube, Sampling.band, mem_ofPred_eq, sheetValue, ← hag]
      exact ⟨fun hs => ⟨hs.2.2.1, one_pos⟩, fun hs => ⟨har, haR, hs.1,
        lt_of_lt_of_le (by norm_num) hare⟩⟩
  -- free steps where old sheets cross coarse lines
  suffices hstep : ∀ a, SameSector (L.refined M).sheets v o a →
      ¬IsExposed (L.refined M).sheets v a p → IsSlabCube N M L c₀ g R δ l (octantCube v a) →
        IsSlabCube N M L c₀ g R δ l (octantCube v (a.flip p)) by
    simp only [mem_slabCubes hM]
    refine ⟨fun hs => ?_, hstep a ha hn⟩
    simpa using hstep _ (ha.trans (SameSector.flip hn)) (fun hf => hn (isExposed_flip_iff.1 hf)) hs
  intro a ha hn hslab
  obtain ⟨σ, hσ, hx, hsmall₀, hsec⟩ := key v o a ha hslab
  obtain ⟨hse, hse'⟩ := (isExposed_refine_iff hM (Layout.mem_refined hM)).1 he
  obtain ⟨r, hpr, hqr⟩ := exists_plane_ne p q
  have hcoarse : ∀ s, s ≠ r → OnCoarse M v s := fun s hs => by
    rcases plane_cases hpq hpr hqr s with rfl | rfl | rfl
    exacts [hp, hq, absurd rfl hs]
  have hw : σ.1.1 = coarseCube M v := by rw [hσ]
  have ho : σ.1.2 = coarseOctant M v o := by rw [hσ]
  obtain ⟨-, hvv, hvre⟩ := hx _ (hvertex v a)
  have hvsmall : |(G σ (latticeSpace N ((M : ℝ)⁻¹ • vertexVector v))).im| < μ σ := by
    have := abs_le.1 hvv
    have := abs_lt.1 hsmall₀
    simp only [ψ] at *
    rw [abs_lt]
    constructor <;> linarith [hδμ σ]
  by_cases hr : OnCoarse M v r
  · exfalso
    have hall : ∀ s, OnCoarse M v s := fun s => (eq_or_ne s r).elim (· ▸ hr) (hcoarse s)
    have hvw : (M : ℝ)⁻¹ • vertexVector v = vertexVector σ.1.1 := by
      rw [hw]
      exact Prod.ext (pointCoord_smul_vertexVector_of_on hM (hall .yz))
        (Prod.ext (pointCoord_smul_vertexVector_of_on hM (hall .xz))
          (pointCoord_smul_vertexVector_of_on hM (hall .xy)))
    rw [hvw] at hvsmall hvre
    rcases hvert σ ⟨σ.1.2, ex, .refl, by rw [hw, ho]; exact hse'⟩ with hi | hi <;> linarith
  have her : ex ≠ r := fun e' => hr (e' ▸ hse)
  rcases hline σ r ex her (by rw [hw, ho]; exact hse') ((M : ℝ)⁻¹ • vertexVector v)
      (by rw [hw, ho]; exact vertexVector_mem_closedCube hM v o)
      (fun s hs => by rw [hw]; exact pointCoord_smul_vertexVector_of_on hM (hcoarse s hs))
    with hi | hi | ⟨z, hz, hzx⟩
  · linarith
  · linarith
  have hball' : ∀ b, point (M : ℝ)⁻¹ (octantCube v b) ∈ ball z (ρ σ r z) := fun b => by
    have h₁ : dist (point (M : ℝ)⁻¹ (octantCube v b)) ((M : ℝ)⁻¹ • vertexVector v) ≤ (M : ℝ)⁻¹ := by
      rw [dist_eq_norm]
      exact Sampling.norm_point_sub_vertex_le hh.le (hasCorner_octantCube v b)
    have h₂ := hhρ ⟨((σ, r), true), z, hz⟩
    rw [mem_ball] at hzx ⊢
    dsimp only at h₂
    linarith [dist_triangle (point (M : ℝ)⁻¹ (octantCube v b)) ((M : ℝ)⁻¹ • vertexVector v) z]
  have hcol : ∀ b, Sampling.InColumn ⟨M * σ.1.1.x, M * σ.1.1.y, M * σ.1.1.z⟩ (Sampling.axisIndex r)
      (octantCube v b) := by
    intro b m hm
    obtain ⟨s, rfl⟩ : ∃ s, Sampling.axisIndex s = m := by
      fin_cases m <;> [exact ⟨.yz, rfl⟩; exact ⟨.xz, rfl⟩; exact ⟨.xy, rfl⟩]
    obtain ⟨t, ht⟩ : (M : ℤ) ∣ normalCoord s v := by
      have := hcoarse s fun e' => hm (e' ▸ rfl)
      cases s <;> exact this
    have hv' : normalCoord s (⟨M * σ.1.1.x, M * σ.1.1.y, M * σ.1.1.z⟩ : Vertex) =
        normalCoord s v := by
      rw [ht, show normalCoord s (⟨M * σ.1.1.x, M * σ.1.1.y, M * σ.1.1.z⟩ : Vertex) =
        M * normalCoord s σ.1.1 by cases s <;> rfl, hw, normalCoord_coarseCube, ht,
        Int.mul_ediv_cancel_left _ (by exact_mod_cast hM.ne')]
    rw [intCoords_axisIndex, intCoords_axisIndex, normalCoord_octantCube, hv']
    cases b.side s <;> simp
  have hlayer : intCoords (octantCube v a) (Sampling.axisIndex r) =
      intCoords (octantCube v (a.flip p)) (Sampling.axisIndex r) := by
    simp only [intCoords_axisIndex, normalCoord_octantCube, a.side_flip_of_ne hpr.symm]
  obtain ⟨har, hag⟩ := hsec a ha
  obtain ⟨hbr, hbg⟩ := hsec (a.flip p) (ha.trans (SameSector.flip hn))
  obtain ⟨hbR, -, hbre⟩ := hx _ (hcorner (hasCorner_octantCube v (a.flip p)))
  refine ⟨hbr, hbR, ?_, by rw [← hbg]; exact lt_of_lt_of_le (by norm_num) hbre⟩
  have hiff : ∀ b, 0 < sheetValue N M g l (octantCube v a) + sh b →
      0 < sheetValue N M g l (octantCube v (a.flip p)) + sh b := fun b hb => by
    by_contra hno
    refine hcross ⟨((σ, r), b), z, hz⟩ ⟨octantCube v a, octantCube v (a.flip p), hcol a,
      hcol _, hlayer, hball' a, hball' _, ?_, ?_⟩ <;>
      simp only [sampled, mem_ofPred_eq, ψ]
    · rw [sheetValue, ← hag] at hb
      simp only [centrePoint] at hb
      linarith
    · rw [sheetValue, ← hbg] at hno
      simp only [centrePoint] at hno
      linarith
  have hiff' : ∀ b, 0 < sheetValue N M g l (octantCube v (a.flip p)) + sh b →
      0 < sheetValue N M g l (octantCube v a) + sh b := fun b hb => by
    by_contra hno
    refine hcross ⟨((σ, r), b), z, hz⟩ ⟨octantCube v (a.flip p), octantCube v a, hcol _,
      hcol a, hlayer.symm, hball' _, hball' a, ?_, ?_⟩ <;>
      simp only [sampled, mem_ofPred_eq, ψ]
    · rw [sheetValue, ← hbg] at hb
      simp only [centrePoint] at hb
      linarith
    · rw [sheetValue, ← hag] at hno
      simp only [centrePoint] at hno
      linarith
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hslab.2.2.1
  have hb₁ := hiff true (by simp [sh]; linarith)
  simp only [sh, if_true] at hb₁
  refine abs_lt.2 ⟨by linarith, lt_of_le_of_ne (not_lt.1 fun hlt => ?_) fun e' => hne _ hbr hbR (by
    rw [e', abs_of_pos hδ0])⟩
  have := hiff' false (by simp [sh]; linarith)
  simp only [sh, Bool.false_eq_true, if_false] at this
  linarith

end FloerLinks.Lattice

end
