/-
The flat discs spanned by the trivial link: their orientation and their fundamental groups.
-/
import Canon.Lemmas.Knot.LatticeDiscs
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.Knot.SeifertMatrixAnnulus
import Canon.Lemmas.FundamentalGroup.Abelianization
import Canon.Lemmas.FundamentalGroup.LoopBasis

/-!
# The discs of the trivial link as an oriented surface

The union `Knot.latticeDiscs n` of the flat discs spanned by the components of the trivial link
`Knot.trivialLink n` lies in the plane `z = 0`, and each component of the link runs
counterclockwise around its disc.  So the upward unit vector is the positive normal of this
surface.  Each disc is an open and closed part of the union and is contractible, so the
fundamental group of the union is trivial at every base point.

* `Knot.latticeDiscs_velocity`: the velocity at time `0` of a curve that stays in the discs is
  horizontal, and at a point of the link it does not point out of the disc.
* `Knot.isClopen_latticeDisc`: each disc is open and closed in the union.
* `Knot.subsingleton_abelianization_latticeDiscs`: the abelianised fundamental group of the
  union is trivial at every base point.
* `Knot.not_joined_latticeDiscs`: points of different discs are not joined in the union.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

/-- The velocity of the `i`-th component of the trivial link at `t` is
`(-sin t / 4, cos t / 4, 0)`. -/
theorem deriv_trivialLink (n : ℕ) (i : Fin n) (t : ℝ) :
    deriv (trivialLink n i) t =
      (1 / 4 : ℝ) • (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) :=
  (hasDerivAt_latticeCircle i t).deriv

/-- The determinant of a vector `w`, the vertical vector `(0, 0, c)` and the velocity of the
`i`-th component of the trivial link at time `t` is `-c / 4` times the inner product of `w` with
the vector `(cos t, sin t, 0)`, which points out of the `i`-th disc. -/
theorem det_single_two_deriv_trivialLink (n : ℕ) (w : EuclideanSpace ℝ (Fin 3)) (c t : ℝ)
    (i : Fin n) :
    (Matrix.of ![w.ofLp, (EuclideanSpace.single (2 : Fin 3) c).ofLp,
      (deriv (trivialLink n i) t).ofLp]).det =
        -c / 4 * (Real.cos t * w 0 + Real.sin t * w 1) := by
  rw [deriv_trivialLink, Matrix.det_fin_three]
  simp
  ring

/-- A curve that stays in the union of the lattice discs from time `0` on has a horizontal
velocity at `0`. -/
theorem velocity_two_eq_zero_of_mem_latticeDiscs {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} (hγ : ∀ s, 0 ≤ s → γ s ∈ latticeDiscs n)
    (hw : HasDerivWithinAt γ w (Set.Ici 0) 0) : w 2 = 0 := by
  have h1 : HasDerivWithinAt (fun s => γ s 2) (w 2) (Set.Ici 0) 0 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivWithinAt (0 : ℝ) hw
  have h2 : HasDerivWithinAt (fun s => γ s 2) 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ)).congr
      (fun s hs => (hγ s hs).1) (hγ 0 le_rfl).1
  exact (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici).eq_deriv _ h1 h2

/-- A curve that starts on the boundary circle of the `i`-th lattice disc and stays in the union
of the discs has, at the start, a velocity that does not point out of the `i`-th disc. -/
theorem velocity_inner_nonpos_of_mem_latticeDiscs {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} (hγ : ∀ s, 0 ≤ s → γ s ∈ latticeDiscs n)
    (hw : HasDerivWithinAt γ w (Set.Ici 0) 0) (i : Fin n)
    (h0 : (γ 0 0 - (i : ℝ)) ^ 2 + γ 0 1 ^ 2 = 1 / 16) :
    (γ 0 0 - (i : ℝ)) * w 0 + γ 0 1 * w 1 ≤ 0 := by
  have hc : ∀ j : Fin 3, HasDerivWithinAt (fun s => γ s j) (w j) (Set.Ici 0) 0 := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivWithinAt (0 : ℝ) hw
  have h1 : HasDerivWithinAt (fun s => (γ s 0 - (i : ℝ)) ^ 2 + γ s 1 ^ 2)
      (2 * (γ 0 0 - (i : ℝ)) ^ 1 * w 0 + 2 * γ 0 1 ^ 1 * w 1) (Set.Ici 0) 0 :=
    (((hc 0).sub_const (i : ℝ)).pow 2).add ((hc 1).pow 2)
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' (Set.self_notMem_Ioi)).mp h1.Ioi_of_Ici
  -- near time `0` the curve stays in the `i`-th disc
  have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), (γ s 0 - (i : ℝ)) ^ 2 + γ s 1 ^ 2 ≤ 1 / 16 := by
    have hU : {x : EuclideanSpace ℝ (Fin 3) | (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2 < 1 / 4} ∈
        𝓝 (γ 0) := (isOpen_near i).mem_nhds (by
      show (γ 0 0 - (i : ℝ)) ^ 2 + γ 0 1 ^ 2 < 1 / 4
      rw [h0]
      norm_num)
    have hev : ∀ᶠ s in 𝓝[Set.Ici 0] (0 : ℝ),
        γ s ∈ {x : EuclideanSpace ℝ (Fin 3) | (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2 < 1 / 4} :=
      hw.continuousWithinAt hU
    filter_upwards [nhdsWithin_mono _ Set.Ioi_subset_Ici_self hev, self_mem_nhdsWithin]
      with s hs hpos
    have hs' : (0 : ℝ) < s := hpos
    obtain ⟨-, j, hj⟩ := hγ s hs'.le
    have hji : (j : ℕ) = i := eq_of_near_of_mem hs hj
    rw [hji] at hj
    exact hj
  have h3 : 2 * (γ 0 0 - (i : ℝ)) ^ 1 * w 0 + 2 * γ 0 1 ^ 1 * w 1 ≤ 0 := by
    refine le_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin, hnear] with s hs hle
    have hs' : (0 : ℝ) < s := hs
    rw [slope_def_field]
    apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
    linarith
  linarith

/-- For a curve that stays in the union of the lattice discs from time `0` on, with velocity `w`
at time `0`: the velocity is orthogonal to the upward unit vector, and if the curve starts at the
point `trivialLink n i t` of the link then the determinant of `w`, the upward unit vector and
the velocity of the link is not negative. -/
theorem latticeDiscs_velocity {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} (hγ : ∀ s, 0 ≤ s → γ s ∈ latticeDiscs n)
    (hw : HasDerivWithinAt γ w (Set.Ici 0) 0) :
    inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) w = 0 ∧
      ∀ (i : Fin n) (t : ℝ), γ 0 = trivialLink n i t →
        0 ≤ (Matrix.of ![w.ofLp, (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp,
          (deriv (trivialLink n i) t).ofLp]).det := by
  refine ⟨?_, fun i t h0 => ?_⟩
  · rw [inner_single_two, velocity_two_eq_zero_of_mem_latticeDiscs hγ hw, mul_zero]
  · have e0 : γ 0 0 = (i : ℝ) + Real.cos t / 4 := by rw [h0]; rfl
    have e1 : γ 0 1 = Real.sin t / 4 := by rw [h0]; rfl
    have h1 : (γ 0 0 - (i : ℝ)) ^ 2 + γ 0 1 ^ 2 = 1 / 16 := by
      rw [e0, e1]
      nlinarith [Real.cos_sq_add_sin_sq t]
    have h2 := velocity_inner_nonpos_of_mem_latticeDiscs hγ hw i h1
    rw [e0, e1] at h2
    rw [det_single_two_deriv_trivialLink]
    nlinarith

/-- Each lattice disc is an open and closed part of the union of the discs. -/
theorem isClopen_latticeDisc {n : ℕ} (i : Fin n) :
    IsClopen {x : latticeDiscs n | (x : EuclideanSpace ℝ (Fin 3)) ∈ latticeDisc i} := by
  constructor
  · exact (isCompact_latticeDisc i).isClosed.preimage continuous_subtype_val
  · have h : {x : latticeDiscs n | (x : EuclideanSpace ℝ (Fin 3)) ∈ latticeDisc i} =
        Subtype.val ⁻¹' {x : EuclideanSpace ℝ (Fin 3) |
          (x 0 - ((i : ℕ) : ℝ)) ^ 2 + x 1 ^ 2 < 1 / 4} := by
      ext x
      constructor
      · intro hx
        show ((x : EuclideanSpace ℝ (Fin 3)) 0 - ((i : ℕ) : ℝ)) ^ 2 +
          (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 < 1 / 4
        linarith [hx.2]
      · intro hx
        obtain ⟨h2, j, hj⟩ := x.2
        have hji : (j : ℕ) = i := eq_of_near_of_mem hx hj
        rw [hji] at hj
        exact ⟨h2, hj⟩
    rw [h]
    exact (isOpen_near i).preimage continuous_subtype_val

/-- Each lattice disc is a convex set. -/
theorem convex_latticeDisc (i : ℕ) : Convex ℝ (latticeDisc i) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx2, hx1⟩ := hx
  obtain ⟨hy2, hy1⟩ := hy
  have hb' : b = 1 - a := by linarith
  refine ⟨?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx2, hy2, mul_zero, add_zero]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : (a * x 0 + b * y 0 - (i : ℝ)) ^ 2 + (a * x 1 + b * y 1) ^ 2 =
        a * ((x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2) + b * ((y 0 - (i : ℝ)) ^ 2 + y 1 ^ 2) -
          a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
      rw [hb']; ring
    have h2 : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by positivity
    have h3 : a * ((x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2) ≤ a * (1 / 16) :=
      mul_le_mul_of_nonneg_left hx1 ha
    have h4 : b * ((y 0 - (i : ℝ)) ^ 2 + y 1 ^ 2) ≤ b * (1 / 16) :=
      mul_le_mul_of_nonneg_left hy1 hb
    have h5 : a * (1 / 16) + b * (1 / 16) = 1 / 16 := by rw [hb']; ring
    linarith

/-- The inclusion of a lattice disc in the union of the discs. -/
def latticeDiscInclusion {n : ℕ} (i : Fin n) : C(latticeDisc i, latticeDiscs n) :=
  ⟨fun x => ⟨x, latticeDisc_subset_latticeDiscs i x.2⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The inclusion of a lattice disc in the union of the discs induces a bijection of fundamental
groups. -/
theorem map_latticeDiscInclusion_bijective {n : ℕ} (i : Fin n) (y₀ : latticeDisc i) :
    Function.Bijective (FundamentalGroup.map (latticeDiscInclusion i) y₀) := by
  refine FundamentalGroup.map_bijective_of_isClopen_range _ ?_ ?_ y₀
  · exact Topology.IsEmbedding.of_comp (latticeDiscInclusion i).continuous
      continuous_subtype_val Topology.IsEmbedding.subtypeVal
  · have h : range (latticeDiscInclusion i) =
        {x : latticeDiscs n | (x : EuclideanSpace ℝ (Fin 3)) ∈ latticeDisc i} := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.2
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [h]
    exact isClopen_latticeDisc i

/-- The abelianised fundamental group of the union of the lattice discs is trivial at every base
point: the component of the base point is a disc. -/
theorem subsingleton_abelianization_latticeDiscs {n : ℕ} (x₀ : latticeDiscs n) :
    Subsingleton (Additive (Abelianization (FundamentalGroup (latticeDiscs n) x₀))) := by
  obtain ⟨h2, i, hi⟩ := x₀.2
  have hx : (x₀ : EuclideanSpace ℝ (Fin 3)) ∈ latticeDisc i := ⟨h2, hi⟩
  have : ContractibleSpace (latticeDisc i) := (convex_latticeDisc i).contractibleSpace ⟨_, hx⟩
  exact FundamentalGroup.subsingleton_abelianization_of_bijective (latticeDiscInclusion i)
    (y₀ := ⟨x₀, hx⟩) (map_latticeDiscInclusion_bijective i _)

/-- Points of different lattice discs are not joined by a path in the union of the discs. -/
theorem not_joined_latticeDiscs {n : ℕ} {i j : Fin n} (hij : i ≠ j) {x y : latticeDiscs n}
    (hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ latticeDisc i)
    (hy : (y : EuclideanSpace ℝ (Fin 3)) ∈ latticeDisc j) : ¬ Joined x y := by
  intro h
  have hy' : (y : EuclideanSpace ℝ (Fin 3)) ∈ latticeDisc i :=
    FundamentalGroup.joined_mem_of_isClopen (isClopen_latticeDisc i) h hx
  have h1 : ((y : EuclideanSpace ℝ (Fin 3)) 0 - ((i : ℕ) : ℝ)) ^ 2 +
      (y : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 < 1 / 4 := by
    linarith [hy'.2]
  exact hij (Fin.ext (eq_of_near_of_mem h1 hy.2)).symm

end Knot
