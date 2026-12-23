/-
The flat discs bounded by the components of the trivial link.
-/
import Canon.Knot.Seifert
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Knot.SeifertMatrixDisc
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.SphereStereo
import Canon.Lemmas.Surface.TypeCompact

/-!
# The discs spanned by the trivial link

The components of the trivial link `Knot.trivialLink n` are the circles of radius `1/4` of the
plane `z = 0` about the lattice points `(i, 0, 0)`, `i < n`.  Each of them bounds a flat disc, and
these discs are pairwise disjoint.  Their union is a compact smooth surface of `ℝ³` with boundary
the link, whose connected components are the discs.

* `Knot.latticeDisc i`, `Knot.latticeDiscs n`: the disc about `(i, 0, 0)` and the union of the
  first `n` discs.
* `Knot.carrier_trivialLink_eq`: the image of the trivial link.
* `Knot.isSurfaceAt_latticeDiscs`, `Knot.isSurfaceWithEdgeAt_latticeDiscs`: the union of the discs
  is a smooth surface with boundary curve the link.
* `Knot.isCompact_latticeDiscs`, `Knot.isOfType_latticeDisc`,
  `Knot.connectedComponentIn_latticeDiscs`, `Knot.not_isPreconnected_latticeDiscs_two`.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

/-- The flat disc of radius `1/4` of the plane `z = 0` about the lattice point `(i, 0, 0)`. -/
def latticeDisc (i : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 2 = 0 ∧ (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2 ≤ 1 / 16}

/-- The union of the flat discs of radius `1/4` of the plane `z = 0` about the lattice points
`(i, 0, 0)` with `i < n`. -/
def latticeDiscs (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 2 = 0 ∧ ∃ i : Fin n, (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2 ≤ 1 / 16}

/-- Each flat disc `latticeDisc i` with `i < n` is contained in the union `latticeDiscs n`. -/
theorem latticeDisc_subset_latticeDiscs {n : ℕ} (i : Fin n) : latticeDisc i ⊆ latticeDiscs n :=
  fun _ hx => ⟨hx.1, i, hx.2⟩

/-- The image of the trivial link with `n` components is the union of the `n` circles of radius
`1/4` of the plane `z = 0` with centres `(i, 0, 0)`, `i < n`. -/
theorem carrier_trivialLink_eq (n : ℕ) :
    (trivialLink n).carrier =
      {p | p 2 = 0 ∧ ∃ i : Fin n, (p 0 - (i : ℝ)) ^ 2 + p 1 ^ 2 = 1 / 16} := by
  ext p
  rw [Link.mem_carrier]
  constructor
  · rintro ⟨i, t, rfl⟩
    refine ⟨rfl, i, ?_⟩
    show ((i : ℝ) + Real.cos t / 4 - (i : ℝ)) ^ 2 + (Real.sin t / 4) ^ 2 = 1 / 16
    nlinarith [Real.sin_sq_add_cos_sq t]
  · rintro ⟨h2, i, h1⟩
    obtain ⟨t, hc, hs⟩ := exists_cos_eq_sin_eq
      (x := 4 * (p 0 - (i : ℝ))) (y := 4 * p 1) (by nlinarith)
    refine ⟨i, t, ?_⟩
    ext j
    fin_cases j
    · show (i : ℝ) + Real.cos t / 4 = p 0
      rw [hc]
      ring
    · show Real.sin t / 4 = p 1
      rw [hs]
      ring
    · exact h2.symm

/-- A point within distance `1/2` of the centre of one disc and in another disc: the two discs
are the same. -/
theorem eq_of_near_of_mem {x : EuclideanSpace ℝ (Fin 3)} {i j : ℕ}
    (hi : (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2 < 1 / 4)
    (hj : (x 0 - (j : ℝ)) ^ 2 + x 1 ^ 2 ≤ 1 / 16) : j = i := by
  have h1 : |x 0 - (i : ℝ)| < 1 / 2 := by
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (x 1)]
  have h2 : |x 0 - (j : ℝ)| ≤ 1 / 4 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x 1)]
  have h3 : |(j : ℝ) - (i : ℝ)| < 1 := by
    have := abs_sub_le (j : ℝ) (x 0) (i : ℝ)
    rw [abs_sub_comm (j : ℝ) (x 0)] at this
    linarith
  have h4 : |((j : ℤ) - (i : ℤ) : ℤ)| < 1 := by
    have : ((|((j : ℤ) - (i : ℤ) : ℤ)| : ℤ) : ℝ) < 1 := by
      push_cast
      exact h3
    exact_mod_cast this
  have h5 : (j : ℤ) - (i : ℤ) = 0 := by
    rw [← abs_eq_zero]
    have := abs_nonneg ((j : ℤ) - (i : ℤ))
    omega
  omega

/-- The open neighbourhood of the `i`-th disc used to separate it from the others. -/
theorem isOpen_near (i : ℕ) :
    IsOpen {x : EuclideanSpace ℝ (Fin 3) | (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2 < 1 / 4} := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) => (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2 := by
    fun_prop
  exact isOpen_lt h0 continuous_const

/-- The function `1/16 - (x - i)² - y²` is smooth on `ℝ³`. -/
theorem contMDiff_latticeEdge (i : ℕ) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x : EuclideanSpace ℝ (Fin 3) =>
      1 / 16 - (x 0 - (i : ℝ)) ^ 2 - x 1 ^ 2 := by
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact ((contDiff_const.sub ((h0.sub contDiff_const).pow 2)).sub (h1.pow 2)).contMDiff

/-- The differential of the function `1/16 - (x - i)² - y²`. -/
theorem mfderiv_latticeEdge (i : ℕ) (p v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ) (fun x : EuclideanSpace ℝ (Fin 3) =>
      1 / 16 - (x 0 - (i : ℝ)) ^ 2 - x 1 ^ 2) p v =
      -(2 * (p 0 - (i : ℝ)) * v 0) - 2 * p 1 * v 1 := by
  have h0 := (((EuclideanSpace.proj (0 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)).sub_const (i : ℝ)).pow 2
  have h1 := ((EuclideanSpace.proj (1 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)).pow 2
  have h := ((hasFDerivAt_const (1 / 16 : ℝ) p).sub h0).sub h1
  rw [mfderiv_eq_fderiv]
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h.fderiv).trans ?_
  simp

/-- Near a point off the link, the union of the lattice discs is a smooth surface. -/
theorem isSurfaceAt_latticeDiscs {n : ℕ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ latticeDiscs n \ (trivialLink n).carrier) : IsSurfaceAt (latticeDiscs n) p := by
  rw [carrier_trivialLink_eq] at hp
  obtain ⟨⟨hp2, i, hpi⟩, hpc⟩ := hp
  have hlt : (p 0 - (i : ℝ)) ^ 2 + p 1 ^ 2 < 1 / 16 :=
    lt_of_le_of_ne hpi fun h => hpc ⟨hp2, i, h⟩
  refine isSurfaceAt_of_levelSet
    (U := {x : EuclideanSpace ℝ (Fin 3) | (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2 < 1 / 16})
    (f := fun x : EuclideanSpace ℝ (Fin 3) => x 2) ?_
    (show p ∈ {x : EuclideanSpace ℝ (Fin 3) | (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2 < 1 / 16} from hlt)
    contMDiff_coord_two.contMDiffOn ?_ ?_
  · have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) => (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2 := by
      fun_prop
    exact isOpen_lt h0 continuous_const
  · intro h
    have h2 := mfderiv_coord_two p (EuclideanSpace.single 2 1)
    have h3 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
      simp
    rw [h, h3] at h2
    have h4 : (0 : ℝ) = 1 := h2
    exact zero_ne_one h4
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq, latticeDiscs]
    constructor
    · rintro ⟨⟨h2, -⟩, h1⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩
      exact ⟨⟨h2, i, h1.le⟩, h1⟩

/-- Near a point of the link, the union of the lattice discs is a smooth surface with the link as
boundary curve. -/
theorem isSurfaceWithEdgeAt_latticeDiscs {n : ℕ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ (trivialLink n).carrier) :
    IsSurfaceWithEdgeAt (latticeDiscs n) (trivialLink n).carrier p := by
  rw [carrier_trivialLink_eq] at hp ⊢
  obtain ⟨-, i, hpi⟩ := hp
  have hpU : p ∈ {x : EuclideanSpace ℝ (Fin 3) | (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2 < 1 / 4} := by
    show (p 0 - (i : ℝ)) ^ 2 + p 1 ^ 2 < 1 / 4
    rw [hpi]
    norm_num
  refine isSurfaceWithEdgeAt_of_levelSet
    (U := {x : EuclideanSpace ℝ (Fin 3) | (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2 < 1 / 4})
    (f := fun x : EuclideanSpace ℝ (Fin 3) => x 2)
    (h := fun x : EuclideanSpace ℝ (Fin 3) => 1 / 16 - (x 0 - (i : ℝ)) ^ 2 - x 1 ^ 2)
    (v := (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)))
    (w := (!₂[p 0 - (i : ℝ), p 1, 0] : EuclideanSpace ℝ (Fin 3)))
    (isOpen_near i) hpU contMDiff_coord_two.contMDiffOn (contMDiff_latticeEdge i).contMDiffOn
    ?_ ?_ ?_ ?_ ?_
  · have h3 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
      simp
    rw [mfderiv_coord_two, h3]
    exact one_ne_zero (α := ℝ)
  · rw [mfderiv_coord_two]
    rfl
  · rw [mfderiv_latticeEdge]
    have e0 : (!₂[p 0 - (i : ℝ), p 1, 0] : EuclideanSpace ℝ (Fin 3)) 0 = p 0 - (i : ℝ) := rfl
    have e1 : (!₂[p 0 - (i : ℝ), p 1, 0] : EuclideanSpace ℝ (Fin 3)) 1 = p 1 := rfl
    rw [e0, e1]
    intro h
    have h'' : -(2 * (p 0 - (i : ℝ)) * (p 0 - (i : ℝ))) - 2 * p 1 * p 1 = (0 : ℝ) := h
    have h3 : (1 / 16 : ℝ) = 0 := by linear_combination (-1 / 2 : ℝ) * h'' - hpi
    norm_num at h3
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq, latticeDiscs]
    constructor
    · rintro ⟨⟨h2, j, hj⟩, hU⟩
      have hji : (j : ℕ) = i := eq_of_near_of_mem hU hj
      rw [hji] at hj
      exact ⟨⟨h2, by linarith⟩, hU⟩
    · rintro ⟨⟨h2, h1⟩, hU⟩
      exact ⟨⟨h2, i, by linarith⟩, hU⟩
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h2, j, hj⟩, hU⟩
      have hji : (j : ℕ) = i := eq_of_near_of_mem hU hj.le
      rw [hji] at hj
      exact ⟨⟨h2, by linarith⟩, hU⟩
    · rintro ⟨⟨h2, h1⟩, hU⟩
      exact ⟨⟨h2, i, by linarith⟩, hU⟩

/-- The lattice disc about `(i, 0, 0)` is homeomorphic to the closed unit disc of the plane, by
`(x, y, 0) ↦ (4 (x - i), 4 y)`. -/
noncomputable def latticeDiscHomeomorph (i : ℕ) :
    ↥(latticeDisc i) ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun x := ⟨!₂[4 * ((x : EuclideanSpace ℝ (Fin 3)) 0 - (i : ℝ)),
      4 * (x : EuclideanSpace ℝ (Fin 3)) 1], by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Surface.norm_sq_fin_two]
    have h := x.2.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith⟩
  invFun y := ⟨!₂[(i : ℝ) + (y : EuclideanSpace ℝ (Fin 2)) 0 / 4,
      (y : EuclideanSpace ℝ (Fin 2)) 1 / 4, 0], by
    have hy := y.2
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Surface.norm_sq_fin_two] at hy
    refine ⟨rfl, ?_⟩
    show ((i : ℝ) + (y : EuclideanSpace ℝ (Fin 2)) 0 / 4 - (i : ℝ)) ^ 2 +
      ((y : EuclideanSpace ℝ (Fin 2)) 1 / 4) ^ 2 ≤ 1 / 16
    nlinarith⟩
  left_inv x := by
    apply Subtype.ext
    ext k
    fin_cases k
    · show (i : ℝ) + 4 * ((x : EuclideanSpace ℝ (Fin 3)) 0 - (i : ℝ)) / 4 =
        (x : EuclideanSpace ℝ (Fin 3)) 0
      ring
    · show 4 * (x : EuclideanSpace ℝ (Fin 3)) 1 / 4 = (x : EuclideanSpace ℝ (Fin 3)) 1
      ring
    · exact x.2.1.symm
  right_inv y := by
    apply Subtype.ext
    ext k
    fin_cases k
    · show 4 * ((i : ℝ) + (y : EuclideanSpace ℝ (Fin 2)) 0 / 4 - (i : ℝ)) =
        (y : EuclideanSpace ℝ (Fin 2)) 0
      ring
    · show 4 * ((y : EuclideanSpace ℝ (Fin 2)) 1 / 4) = (y : EuclideanSpace ℝ (Fin 2)) 1
      ring
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k
    · exact continuous_const.mul (((EuclideanSpace.proj (0 : Fin 3)).continuous.comp
        continuous_subtype_val).sub continuous_const)
    · exact continuous_const.mul
        ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k
    · exact continuous_const.add (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
        continuous_subtype_val).div_const 4)
    · exact ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
        continuous_subtype_val).div_const 4
    · exact continuous_const

/-- Each lattice disc is a surface of genus zero with one boundary circle and no puncture. -/
theorem isOfType_latticeDisc (i : ℕ) : Surface.IsOfType (latticeDisc i) 0 1 0 :=
  Surface.isOfType_closedBall_euclidean.of_homeomorph (latticeDiscHomeomorph i).symm

/-- Each lattice disc is compact. -/
theorem isCompact_latticeDisc (i : ℕ) : IsCompact (latticeDisc i) :=
  isCompact_iff_compactSpace.2 (isOfType_latticeDisc i).compactSpace

/-- Each lattice disc is connected. -/
theorem isConnected_latticeDisc (i : ℕ) : IsConnected (latticeDisc i) :=
  isConnected_iff_connectedSpace.2 (isOfType_latticeDisc i).connectedSpace

/-- The union of the first `n` lattice discs, as a union. -/
theorem latticeDiscs_eq_iUnion (n : ℕ) : latticeDiscs n = ⋃ i : Fin n, latticeDisc i := by
  ext x
  simp only [latticeDiscs, latticeDisc, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨h2, i, hi⟩
    exact ⟨i, h2, hi⟩
  · rintro ⟨i, h2, hi⟩
    exact ⟨h2, i, hi⟩

/-- The union of the first `n` lattice discs is compact. -/
theorem isCompact_latticeDiscs (n : ℕ) : IsCompact (latticeDiscs n) := by
  rw [latticeDiscs_eq_iUnion]
  exact isCompact_iUnion fun i => isCompact_latticeDisc i

/-- The connected components of the union of the lattice discs are the discs. -/
theorem connectedComponentIn_latticeDiscs {n : ℕ} (i : Fin n) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ latticeDisc i) : connectedComponentIn (latticeDiscs n) p = latticeDisc i := by
  have hpF : p ∈ latticeDiscs n := latticeDisc_subset_latticeDiscs i hp
  apply Subset.antisymm
  · have hu : IsOpen {x : EuclideanSpace ℝ (Fin 3) | (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2 < 1 / 4} :=
      isOpen_near i
    have hv : IsOpen {x : EuclideanSpace ℝ (Fin 3) | 1 / 16 < (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2} := by
      have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
          (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2 := by
        fun_prop
      exact isOpen_lt continuous_const h0
    have hsub : connectedComponentIn (latticeDiscs n) p ⊆
        {x : EuclideanSpace ℝ (Fin 3) | (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2 ≤ 1 / 16} := by
      by_contra hcon
      obtain ⟨q, hqC, hq⟩ := not_subset.1 hcon
      have hq' : (1 / 16 : ℝ) < (q 0 - (i : ℝ)) ^ 2 + q 1 ^ 2 := not_le.1 hq
      have hcov : connectedComponentIn (latticeDiscs n) p ⊆
          {x : EuclideanSpace ℝ (Fin 3) | (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2 < 1 / 4} ∪
            {x : EuclideanSpace ℝ (Fin 3) | 1 / 16 < (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2} := by
        intro x _
        by_cases hx1 : (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2 < 1 / 4
        · exact Or.inl hx1
        · refine Or.inr ?_
          show (1 / 16 : ℝ) < (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2
          linarith [not_lt.1 hx1]
      have hpu : (p 0 - (i : ℝ)) ^ 2 + p 1 ^ 2 < 1 / 4 := by
        linarith [hp.2]
      obtain ⟨z, hzC, hzu, hzv⟩ := isPreconnected_connectedComponentIn _ _ hu hv hcov
        ⟨p, mem_connectedComponentIn hpF, hpu⟩ ⟨q, hqC, hq'⟩
      obtain ⟨-, j, hj⟩ := connectedComponentIn_subset _ _ hzC
      have hji : (j : ℕ) = i := eq_of_near_of_mem hzu hj
      rw [hji] at hj
      exact absurd hj (not_le.2 hzv)
    intro x hx
    exact ⟨(connectedComponentIn_subset _ _ hx).1, hsub hx⟩
  · exact (isConnected_latticeDisc i).isPreconnected.subset_connectedComponentIn hp
      (latticeDisc_subset_latticeDiscs i)

/-- The union of two lattice discs is not connected. -/
theorem not_isPreconnected_latticeDiscs_two : ¬ IsPreconnected (latticeDiscs 2) := by
  intro h
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ latticeDisc (0 : Fin 2) := by
    refine ⟨rfl, ?_⟩
    show ((0 : ℝ) - ((0 : Fin 2) : ℕ)) ^ 2 + (0 : ℝ) ^ 2 ≤ 1 / 16
    norm_num
  have h1 : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ latticeDiscs 2 := by
    refine ⟨rfl, 1, ?_⟩
    show ((1 : ℝ) - ((1 : Fin 2) : ℕ)) ^ 2 + (0 : ℝ) ^ 2 ≤ 1 / 16
    norm_num
  have hc := connectedComponentIn_latticeDiscs (0 : Fin 2) h0
  rw [h.connectedComponentIn (latticeDisc_subset_latticeDiscs (0 : Fin 2) h0)] at hc
  rw [hc] at h1
  have h2 : ((1 : ℝ) - ((0 : Fin 2) : ℕ)) ^ 2 + (0 : ℝ) ^ 2 ≤ 1 / 16 := h1.2
  norm_num at h2

end Knot
