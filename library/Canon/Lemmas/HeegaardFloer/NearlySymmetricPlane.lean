/-
The plane with two vertical lines and three marked points, as a model for the data of nearly
symmetric almost complex structures.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Mathlib.Analysis.Complex.Convex
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Tactic

/-!
# The plane with two lines and nearly symmetric structures

The plane is its own first symmetric product.  Take for the two curves the vertical lines of
real part `1` and `-1`: they cut the plane into three regions, which contain the marked points
`2`, `0` and `-2`.  The three open disks of radius `1 / 2` about the marked points, with the
standard area form, are data for nearly symmetric almost complex structures, and their closure
stays away from the lines; the open strip between the lines, in place of the middle disk, gives
data whose closure reaches the lines.  The ordered pairs of points of the plane, without curves,
give an open set that contains the pairs with a marked point and not the diagonal.
-/

namespace HeegaardFloer
namespace NearlySymmetricPlane

open scoped Manifold ContDiff

/-- The vertical line of real part `1`, as a family of one curve. -/
def lineA : Fin 1 → Set ℂ := fun _ => {z | z.re = 1}

/-- The vertical line of real part `-1`, as a family of one curve. -/
def lineB : Fin 1 → Set ℂ := fun _ => {z | z.re = -1}

/-- The three marked points `-2`, `0`, `2`, one in each region that the two lines cut out. -/
def marked : Set ℂ := {-2, 0, 2}

/-- The three open disks of radius `1 / 2` about the marked points. -/
def disks : Set (Fin 1 → ℂ) :=
  {x | ‖x 0‖ < 1 / 2} ∪ {x | ‖x 0 - 2‖ < 1 / 2} ∪ {x | ‖x 0 + 2‖ < 1 / 2}

/-- The open strip between the two lines and the open disks of radius `1 / 2` about the marked
points `2` and `-2`. -/
def stripDisks : Set (Fin 1 → ℂ) :=
  {x | |(x 0).re| < 1} ∪ {x | ‖x 0 - 2‖ < 1 / 2} ∪ {x | ‖x 0 + 2‖ < 1 / 2}

/-- The flat metric of the plane, the real part of `conj u * v` on every tangent space: the
metric of its standard area form. -/
noncomputable def planeMetric :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : ℂ => TangentSpace 𝓘(ℝ, ℂ) x :=
  { riemannianMetricVectorSpace ℂ with
    contMDiff := (riemannianMetricVectorSpace ℂ).contMDiff.of_le le_top }

/-- The flat metric of the plane is the real inner product on every tangent space. -/
theorem planeMetric_inner (x u v : ℂ) : planeMetric.inner x u v = inner ℝ u v :=
  rfl

/-- Multiplication by `i` is an isometry of the flat metric of the plane. -/
theorem planeMetric_mul_I (x u v : ℂ) :
    planeMetric.inner x (Complex.I * u) (Complex.I * v) = planeMetric.inner x u v := by
  simp only [planeMetric_inner, Complex.inner, map_mul, Complex.conj_I]
  congr 1
  linear_combination (-(starRingEnd ℂ) u * v) * Complex.I_mul_I

/-- The area form of the flat metric of the plane: the pairing of `i u` with `v` is the
imaginary part of `conj u * v`. -/
theorem planeMetric_inner_I_mul (x u v : ℂ) :
    planeMetric.inner x (Complex.I * u) v = ((starRingEnd ℂ) u * v).im := by
  simp only [planeMetric_inner, Complex.inner, map_mul, Complex.conj_I]
  rw [show v * (-Complex.I * (starRingEnd ℂ) u) = -(Complex.I * ((starRingEnd ℂ) u * v)) by ring,
    Complex.neg_re, Complex.I_mul_re, neg_neg]

/-- The union of the two lines. -/
theorem iUnion_lines : (⋃ k, lineA k ∪ lineB k) = {z : ℂ | z.re = 1 ∨ z.re = -1} := by
  ext z
  simp only [Set.mem_iUnion, lineA, lineB]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

/-- The two tori of the plane with the two lines are the lines. -/
theorem torus_lines :
    torus.model (fun p : Fin 1 → ℂ => p) lineA ∪ torus.model (fun p : Fin 1 → ℂ => p) lineB =
      {x | (x 0).re = 1 ∨ (x 0).re = -1} := by
  ext x
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact Or.inl (hp 0)
    · exact Or.inr (hp 0)
  · rintro (h | h)
    · exact Or.inl ⟨x, fun k => by rw [Subsingleton.elim k 0]; exact h, rfl⟩
    · exact Or.inr ⟨x, fun k => by rw [Subsingleton.elim k 0]; exact h, rfl⟩

/-- The two lines form a closed subset of the plane. -/
theorem isClosed_torus_lines :
    IsClosed (torus.model (fun p : Fin 1 → ℂ => p) lineA ∪ torus.model (fun p : Fin 1 → ℂ => p) lineB) := by
  rw [torus_lines]
  have hre : Continuous fun x : Fin 1 → ℂ => (x 0).re :=
    Complex.continuous_re.comp (continuous_apply 0)
  exact (isClosed_eq hre continuous_const).union (isClosed_eq hre continuous_const)

/-- Every point off the two lines lies in the same component of their complement as one of the
three marked points. -/
theorem exists_marked_mem_connectedComponentIn {x : ℂ} (hx : x ∉ ⋃ k, lineA k ∪ lineB k) :
    ∃ z ∈ marked, z ∈ connectedComponentIn (⋃ k, lineA k ∪ lineB k)ᶜ x := by
  rw [iUnion_lines] at hx ⊢
  have hx1 : x.re ≠ 1 := fun h => hx (Or.inl h)
  have hx2 : x.re ≠ -1 := fun h => hx (Or.inr h)
  rcases lt_or_gt_of_ne hx2 with h | h
  · refine ⟨-2, by simp [marked], ?_⟩
    refine (convex_halfSpace_re_lt (-1)).isPreconnected.subset_connectedComponentIn
      (show x ∈ {c : ℂ | c.re < -1} from h) (fun y (hy : y.re < -1) => ?_)
      (show (-2 : ℂ) ∈ {c : ℂ | c.re < -1} by simp)
    rintro (h1 | h1) <;> linarith
  · rcases lt_or_gt_of_ne hx1 with h' | h'
    · refine ⟨0, by simp [marked], ?_⟩
      refine ((convex_halfSpace_re_gt (-1)).inter
        (convex_halfSpace_re_lt 1)).isPreconnected.subset_connectedComponentIn
        (show x ∈ {c : ℂ | -1 < c.re} ∩ {c : ℂ | c.re < 1} from ⟨h, h'⟩) (fun y hy => ?_)
        (show (0 : ℂ) ∈ {c : ℂ | -1 < c.re} ∩ {c : ℂ | c.re < 1} by simp)
      have hy1 : -1 < y.re := hy.1
      have hy2 : y.re < 1 := hy.2
      rintro (h1 | h1) <;> linarith
    · refine ⟨2, by simp [marked], ?_⟩
      refine (convex_halfSpace_re_gt 1).isPreconnected.subset_connectedComponentIn
        (show x ∈ {c : ℂ | 1 < c.re} from h') (fun y (hy : 1 < y.re) => ?_)
        (show (2 : ℂ) ∈ {c : ℂ | 1 < c.re} by simp)
      rintro (h1 | h1) <;> linarith

/-- The marked point `0` does not lie in the component of `2` in the complement of the two
lines: the line of real part `1` separates them. -/
theorem zero_notMem_connectedComponentIn_two :
    (0 : ℂ) ∉ connectedComponentIn (⋃ k, lineA k ∪ lineB k)ᶜ 2 := by
  rw [iUnion_lines]
  intro h0
  have h2 : (2 : ℂ) ∈ ({z : ℂ | z.re = 1 ∨ z.re = -1}ᶜ : Set ℂ) := by
    rintro (h | h) <;> norm_num at h
  have hsub : connectedComponentIn ({z : ℂ | z.re = 1 ∨ z.re = -1}ᶜ) 2 ⊆ {z : ℂ | 1 < z.re} := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_lt continuous_const Complex.continuous_re)
      (show IsOpen {z : ℂ | z.re < 1} from isOpen_lt Complex.continuous_re continuous_const)
      ?_ ?_ ⟨2, mem_connectedComponentIn h2, by simp⟩
    · exact Set.disjoint_left.mpr fun z (hz : 1 < z.re) (hz' : z.re < 1) => by linarith
    · intro z hz
      have hzF := connectedComponentIn_subset _ _ hz
      rcases lt_or_gt_of_ne (fun h : z.re = 1 => hzF (Or.inl h)) with h | h
      · exact Or.inr h
      · exact Or.inl h
  have h10 := hsub h0
  rw [Set.mem_ofPred_eq, Complex.zero_re] at h10
  linarith

/-- With the three marked points and the two lines, the three disks and the standard area form
are data for nearly symmetric structures on the plane. -/
theorem isNearlySymmetricData_disks :
    IsNearlySymmetricData (fun p : Fin 1 → ℂ => p) marked
      (torus.model (fun p : Fin 1 → ℂ => p) lineA ∪ torus.model (fun p : Fin 1 → ℂ => p) lineB) disks
      planeMetric := by
  rw [torus_lines]
  refine ⟨((isOpen_lt (by fun_prop) continuous_const).union
    (isOpen_lt (by fun_prop) continuous_const)).union
    (isOpen_lt (by fun_prop) continuous_const), ?_, ?_, ?_, planeMetric_mul_I⟩
  · rintro x ⟨p, hp, rfl⟩
    exact absurd (Function.injective_of_subsingleton p) hp
  · rintro x ⟨p, ⟨k, hk⟩, rfl⟩
    rw [Subsingleton.elim k 0] at hk
    simp only [marked, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with hk | hk | hk
    · exact Or.inr (show ‖p 0 + 2‖ < 1 / 2 by rw [hk]; norm_num)
    · exact Or.inl (Or.inl (show ‖p 0‖ < 1 / 2 by rw [hk]; norm_num))
    · exact Or.inl (Or.inr (show ‖p 0 - 2‖ < 1 / 2 by rw [hk]; norm_num))
  · rw [Set.disjoint_left]
    rintro x ((hx | hx) | hx) hT
    · have h1 := Complex.abs_re_le_norm (x 0)
      rw [Set.mem_ofPred_eq] at hx
      rcases hT with h | h <;> rw [h] at h1 <;> norm_num at h1 <;> linarith
    · have h1 := Complex.abs_re_le_norm (x 0 - 2)
      rw [Set.mem_ofPred_eq] at hx
      rw [Complex.sub_re] at h1
      rcases hT with h | h <;> rw [h] at h1 <;> norm_num at h1 <;> linarith
    · have h1 := Complex.abs_re_le_norm (x 0 + 2)
      rw [Set.mem_ofPred_eq] at hx
      rw [Complex.add_re] at h1
      rcases hT with h | h <;> rw [h] at h1 <;> norm_num at h1 <;> linarith

/-- The closure of the three disks does not meet the two lines. -/
theorem disjoint_closure_disks :
    Disjoint (closure disks)
      (torus.model (fun p : Fin 1 → ℂ => p) lineA ∪ torus.model (fun p : Fin 1 → ℂ => p) lineB) := by
  rw [torus_lines]
  have hcl : closure disks ⊆
      {x | ‖x 0‖ ≤ 1 / 2} ∪ {x | ‖x 0 - 2‖ ≤ 1 / 2} ∪ {x | ‖x 0 + 2‖ ≤ 1 / 2} :=
    closure_minimal
      (Set.union_subset_union
        (Set.union_subset_union (fun x (h : ‖x 0‖ < 1 / 2) => le_of_lt h)
          fun x (h : ‖x 0 - 2‖ < 1 / 2) => le_of_lt h)
        fun x (h : ‖x 0 + 2‖ < 1 / 2) => le_of_lt h)
      (((isClosed_le (by fun_prop) continuous_const).union
        (isClosed_le (by fun_prop) continuous_const)).union
        (isClosed_le (by fun_prop) continuous_const))
  rw [Set.disjoint_left]
  intro x hx hT
  rcases hcl hx with (h | h) | h
  · have h1 := Complex.abs_re_le_norm (x 0)
    rw [Set.mem_ofPred_eq] at h
    rcases hT with h' | h' <;> rw [h'] at h1 <;> norm_num at h1 <;> linarith
  · have h1 := Complex.abs_re_le_norm (x 0 - 2)
    rw [Set.mem_ofPred_eq] at h
    rw [Complex.sub_re] at h1
    rcases hT with h' | h' <;> rw [h'] at h1 <;> norm_num at h1 <;> linarith
  · have h1 := Complex.abs_re_le_norm (x 0 + 2)
    rw [Set.mem_ofPred_eq] at h
    rw [Complex.add_re] at h1
    rcases hT with h' | h' <;> rw [h'] at h1 <;> norm_num at h1 <;> linarith

/-- With the three marked points and the two lines, the open strip between the lines with the
two outer disks, and the standard area form, are data for nearly symmetric structures on the
plane: the strip does not meet the lines. -/
theorem isNearlySymmetricData_stripDisks :
    IsNearlySymmetricData (fun p : Fin 1 → ℂ => p) marked
      (torus.model (fun p : Fin 1 → ℂ => p) lineA ∪ torus.model (fun p : Fin 1 → ℂ => p) lineB) stripDisks
      planeMetric := by
  rw [torus_lines]
  have hre : Continuous fun x : Fin 1 → ℂ => |(x 0).re| :=
    (Complex.continuous_re.comp (continuous_apply 0)).abs
  refine ⟨((isOpen_lt hre continuous_const).union
    (isOpen_lt (by fun_prop) continuous_const)).union
    (isOpen_lt (by fun_prop) continuous_const), ?_, ?_, ?_, planeMetric_mul_I⟩
  · rintro x ⟨p, hp, rfl⟩
    exact absurd (Function.injective_of_subsingleton p) hp
  · rintro x ⟨p, ⟨k, hk⟩, rfl⟩
    rw [Subsingleton.elim k 0] at hk
    simp only [marked, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with hk | hk | hk
    · exact Or.inr (show ‖p 0 + 2‖ < 1 / 2 by rw [hk]; norm_num)
    · exact Or.inl (Or.inl (show |(p 0).re| < 1 by rw [hk]; norm_num))
    · exact Or.inl (Or.inr (show ‖p 0 - 2‖ < 1 / 2 by rw [hk]; norm_num))
  · rw [Set.disjoint_left]
    rintro x ((hx | hx) | hx) hT
    · rw [Set.mem_ofPred_eq] at hx
      rcases hT with h | h <;> rw [h] at hx <;> norm_num at hx
    · have h1 := Complex.abs_re_le_norm (x 0 - 2)
      rw [Set.mem_ofPred_eq] at hx
      rw [Complex.sub_re] at h1
      rcases hT with h | h <;> rw [h] at h1 <;> norm_num at h1 <;> linarith
    · have h1 := Complex.abs_re_le_norm (x 0 + 2)
      rw [Set.mem_ofPred_eq] at hx
      rw [Complex.add_re] at h1
      rcases hT with h | h <;> rw [h] at h1 <;> norm_num at h1 <;> linarith

/-- The closure of the strip reaches the line of real part `1`. -/
theorem not_disjoint_closure_stripDisks :
    ¬ Disjoint (closure stripDisks)
      (torus.model (fun p : Fin 1 → ℂ => p) lineA ∪ torus.model (fun p : Fin 1 → ℂ => p) lineB) := by
  rw [torus_lines]
  intro hd
  have hmem : (fun _ => 1 : Fin 1 → ℂ) ∈ closure stripDisks := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have h1 : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    have h2 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have h3 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
    refine ⟨fun _ => ((1 - min (ε / 2) (1 / 2) : ℝ) : ℂ), Or.inl (Or.inl ?_), ?_⟩
    · rw [Set.mem_ofPred_eq, Complex.ofReal_re, abs_of_nonneg (by linarith)]
      linarith
    · rw [dist_pi_lt_iff hε]
      intro k
      rw [Complex.dist_eq]
      have : (1 : ℂ) - ((1 - min (ε / 2) (1 / 2) : ℝ) : ℂ) =
          ((min (ε / 2) (1 / 2) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]
      linarith
  exact Set.disjoint_left.mp hd hmem (Or.inl (by simp))

/-- With the marked point `0` alone and the two lines, the disk of radius `1 / 2` about `0` and
the standard area form are data for nearly symmetric structures on the plane. -/
theorem isNearlySymmetricData_disk :
    IsNearlySymmetricData (fun p : Fin 1 → ℂ => p) {0}
      (torus.model (fun p : Fin 1 → ℂ => p) lineA ∪ torus.model (fun p : Fin 1 → ℂ => p) lineB)
      {x | ‖x 0‖ < 1 / 2} planeMetric := by
  rw [torus_lines]
  refine ⟨isOpen_lt (by fun_prop) continuous_const, ?_, ?_, ?_, planeMetric_mul_I⟩
  · rintro x ⟨p, hp, rfl⟩
    exact absurd (Function.injective_of_subsingleton p) hp
  · rintro x ⟨p, ⟨k, hk⟩, rfl⟩
    rw [Subsingleton.elim k 0, Set.mem_singleton_iff] at hk
    simp [hk]
  · rw [Set.disjoint_left]
    intro x hx hT
    have h1 := Complex.abs_re_le_norm (x 0)
    rw [Set.mem_ofPred_eq] at hx
    rcases hT with h | h <;> rw [h] at h1 <;> norm_num at h1 <;> linarith

/-- The closure of the disk of radius `1 / 2` about `0` does not meet the two lines. -/
theorem disjoint_closure_disk :
    Disjoint (closure {x : Fin 1 → ℂ | ‖x 0‖ < 1 / 2})
      (torus.model (fun p : Fin 1 → ℂ => p) lineA ∪ torus.model (fun p : Fin 1 → ℂ => p) lineB) := by
  rw [torus_lines]
  have hcl : closure {x : Fin 1 → ℂ | ‖x 0‖ < 1 / 2} ⊆ {x | ‖x 0‖ ≤ 1 / 2} :=
    closure_minimal (fun x (h : ‖x 0‖ < 1 / 2) => le_of_lt h)
      (isClosed_le (by fun_prop) continuous_const)
  rw [Set.disjoint_left]
  intro x hx hT
  have h := hcl hx
  have h1 := Complex.abs_re_le_norm (x 0)
  rw [Set.mem_ofPred_eq] at h
  rcases hT with h' | h' <;> rw [h'] at h1 <;> norm_num at h1 <;> linarith

/-! ### Ordered pairs of points of the plane, without curves -/

/-- The empty family of two curves. -/
def noCurves : Fin 2 → Set ℂ := fun _ => ∅

/-- The ordered pairs of points of the plane with a point of norm less than `1`: an open set
that contains the pairs with the point `0`, and not the diagonal. -/
def axes : Set (Fin 2 → ℂ) := {p | ‖p 0‖ < 1} ∪ {p | ‖p 1‖ < 1}

/-- Without curves the plane is one region, which contains the marked point `0`. -/
theorem exists_zero_mem_connectedComponentIn {x : ℂ} :
    ∃ z ∈ ({0} : Set ℂ), z ∈ connectedComponentIn (⋃ k, noCurves k ∪ noCurves k)ᶜ x := by
  have h : (⋃ k, noCurves k ∪ noCurves k) = (∅ : Set ℂ) := by simp [noCurves]
  refine ⟨0, rfl, ?_⟩
  rw [h, Set.compl_empty, connectedComponentIn_univ,
    PreconnectedSpace.connectedComponent_eq_univ]
  exact Set.mem_univ 0

/-- Without curves the two tori are empty. -/
theorem torus_noCurves :
    torus.model (fun p : Fin 2 → ℂ => p) noCurves ∪ torus.model (fun p : Fin 2 → ℂ => p) noCurves = ∅ := by
  rw [Set.union_self, Set.eq_empty_iff_forall_notMem]
  rintro x ⟨p, hp, rfl⟩
  exact hp 0

/-- The set of the pairs with a point of norm less than `1` is open. -/
theorem isOpen_axes : IsOpen axes :=
  (isOpen_lt (by fun_prop) continuous_const).union (isOpen_lt (by fun_prop) continuous_const)

/-- The pairs with the point `0` have a point of norm less than `1`. -/
theorem marked_subset_axes :
    (fun p : Fin 2 → ℂ => p) '' {p | ∃ k, p k ∈ ({0} : Set ℂ)} ⊆ axes := by
  rintro x ⟨p, ⟨k, hk⟩, rfl⟩
  rw [Set.mem_singleton_iff] at hk
  fin_cases k
  · exact Or.inl (show ‖p 0‖ < 1 by rw [show p 0 = 0 from hk]; simp)
  · exact Or.inr (show ‖p 1‖ < 1 by rw [show p 1 = 0 from hk]; simp)

/-- The pair `(2, 2)` of the diagonal has no point of norm less than `1`. -/
theorem two_notMem_axes : (fun _ => 2 : Fin 2 → ℂ) ∉ axes := by
  rintro (h | h) <;> · rw [Set.mem_ofPred_eq] at h; norm_num at h

end NearlySymmetricPlane
end HeegaardFloer
