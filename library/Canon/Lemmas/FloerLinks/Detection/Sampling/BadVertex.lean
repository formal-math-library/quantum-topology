/-
Lemmas only: what a sampled function is like at a vertex that is not unate.
-/
import Canon.Lemmas.FloerLinks.Detection.Sampling.Unate
import Canon.Lemmas.Grid.CubicalTiles.RegionExactness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Vertices spoilt by sampling

Cubes are labelled by the sign of a function at their centres, on the mesh `h`.  If the function is
within `M r²` of its affine approximation at distance `r`, a vertex that is not unate has a cube
where the value is at most `8 M h²` and the derivative is at most `8 M h` on two independent lattice
directions: an axis and a short offset orthogonal to it, possibly a diagonal
(`FloerLinks.Sampling.exists_small_jet_of_not_isUnateAt`).  Such bounds hold near a compact set
for a function of class `C²` (`FloerLinks.Sampling.exists_taylorBound`).
-/

open Grid.Cubical Set Metric

namespace FloerLinks.Sampling

/-- A lattice vertex in space, as a vector. -/
def vertexVector (v : Vertex) : ℝ × ℝ × ℝ := (v.x, v.y, v.z)

/-- The centre of a cube at mesh `h`. -/
noncomputable def point (h : ℝ) (c : Vertex) : ℝ × ℝ × ℝ := h • centre c

/-- The cubes of mesh `h` with positive centres. -/
def sampled (g : ℝ × ℝ × ℝ → ℝ) (h : ℝ) : Set Vertex := {c | 0 < g (point h c)}

/-- A short nonzero offset orthogonal to the normal of the plane. -/
def IsOffset (p : Plane) (o : Vertex) : Prop :=
  (o.x ∈ Icc (-1 : ℤ) 1 ∧ o.y ∈ Icc (-1 : ℤ) 1 ∧ o.z ∈ Icc (-1 : ℤ) 1) ∧ o ≠ ⟨0, 0, 0⟩ ∧
    o.x * p.normal.x + o.y * p.normal.y + o.z * p.normal.z = 0

/-- The next centre along an axis. -/
theorem point_shift (h : ℝ) (p : Plane) (c : Vertex) :
    point h (p.shift c) - point h c = h • vertexVector p.normal := by
  rw [point, point, ← smul_sub]
  congr 1
  cases p <;> simp [centre, vertexVector, Plane.shift, Plane.normal, Vertex.translate,
    Prod.ext_iff]

/-- Two centres differ by their offset. -/
theorem point_sub (h : ℝ) (c d : Vertex) :
    point h d - point h c = h • vertexVector ⟨d.x - c.x, d.y - c.y, d.z - c.z⟩ := by
  rw [point, point, ← smul_sub]
  congr 1
  simp [centre, vertexVector]

/-- The sup norm of a lattice vector with short coordinates. -/
theorem norm_vertexVector_le {o : Vertex} (hx : o.x ∈ Icc (-1 : ℤ) 1) (hy : o.y ∈ Icc (-1 : ℤ) 1)
    (hz : o.z ∈ Icc (-1 : ℤ) 1) : ‖vertexVector o‖ ≤ 1 := by
  have key : ∀ n : ℤ, n ∈ Icc (-1 : ℤ) 1 → ‖(n : ℝ)‖ ≤ 1 := fun n hn => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩
  simp only [vertexVector, Prod.norm_def]
  exact max_le (key _ hx) (max_le (key _ hy) (key _ hz))

/-- The centres of two cubes at one vertex are at most `h` apart in every coordinate. -/
theorem norm_point_sub_le {h : ℝ} (hh : 0 ≤ h) {v c d : Vertex} (hc : HasCorner c v)
    (hd : HasCorner d v) : ‖point h d - point h c‖ ≤ h := by
  rw [point_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
  refine mul_le_of_le_one_right hh (norm_vertexVector_le ?_ ?_ ?_) <;>
    simp only [HasCorner, mem_Icc] at * <;> omega

/-- A vertex at mesh `h` is at most `h` from the centre of each of its cubes. -/
theorem norm_point_sub_vertex_le {h : ℝ} (hh : 0 ≤ h) {v c : Vertex} (hc : HasCorner c v) :
    ‖point h c - h • vertexVector v‖ ≤ h := by
  rw [point, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
  refine mul_le_of_le_one_right hh ?_
  obtain ⟨h₁, h₂, h₃⟩ := hc
  simp only [centre, vertexVector, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  refine max_le ?_ (max_le ?_ ?_) <;> rw [abs_le]
  · rcases h₁ with e | e <;> rw [← e] <;> push_cast <;> constructor <;> linarith
  · rcases h₂ with e | e <;> rw [← e] <;> push_cast <;> constructor <;> linarith
  · rcases h₃ with e | e <;> rw [← e] <;> push_cast <;> constructor <;> linarith

/-- Two numbers that are `v` or `v - 1` differ by at most one. -/
theorem abs_sub_le_one_of_corner {a b v : ℤ} (ha : a = v ∨ a + 1 = v) (hb : b = v ∨ b + 1 = v) :
    |b - a| ≤ 1 := by
  rw [abs_le]
  omega

/-- Cubes that both have their next one along the axis at `v` differ orthogonally to it. -/
theorem offset_orth {v c d : Vertex} {p : Plane} (hc : HasCorner c v)
    (hc' : HasCorner (p.shift c) v) (hd : HasCorner d v) (hd' : HasCorner (p.shift d) v) :
    (d.x - c.x) * p.normal.x + (d.y - c.y) * p.normal.y + (d.z - c.z) * p.normal.z = 0 := by
  have key : ∀ a b w : ℤ, (a = w ∨ a + 1 = w) → (a + 1 = w ∨ a + 1 + 1 = w) →
      (b = w ∨ b + 1 = w) → (b + 1 = w ∨ b + 1 + 1 = w) → b - a = 0 := fun a b w _ _ _ _ => by omega
  cases p <;> simp only [Plane.normal, mul_zero, mul_one, zero_add, add_zero]
  · exact key _ _ _ hc.2.2 hc'.2.2 hd.2.2 hd'.2.2
  · exact key _ _ _ hc.2.1 hc'.2.1 hd.2.1 hd'.2.1
  · exact key _ _ _ hc.1 hc'.1 hd.1 hd'.1

variable {g : ℝ × ℝ × ℝ → ℝ} {L : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ} {M h : ℝ} {v : Vertex}

/-- **A vertex that is not unate has a small value and two small derivatives.** -/
theorem exists_small_jet_of_not_isUnateAt (hh : 0 < h) (hM : 0 ≤ M)
    (hg : ∀ c, HasCorner c v → ∀ y, ‖y - point h c‖ ≤ h →
      |g y - g (point h c) - L (point h c) (y - point h c)| ≤ M * ‖y - point h c‖ ^ 2)
    (hv : ¬ IsUnateAt (sampled g h) v) :
    ∃ c p o, HasCorner c v ∧ IsOffset p o ∧ |g (point h c)| ≤ 8 * M * h ^ 2 ∧
      |L (point h c) (vertexVector p.normal)| ≤ 8 * M * h ∧
      |L (point h c) (vertexVector o)| ≤ 8 * M * h := by
  simp only [IsUnateAt, not_forall] at hv
  obtain ⟨p, c, d, hc, hc', hd, hd', h₁, h₂, h₃, h₄, -⟩ := hv
  simp only [sampled, mem_ofPred_eq, not_lt] at h₁ h₂ h₃ h₄
  set X := point h c
  have bd : ∀ e, HasCorner e v → |g (point h e) - g X - L X (point h e - X)| ≤ M * h ^ 2 :=
    fun e he => (hg c hc _ (norm_point_sub_le hh.le hc he)).trans
      (by gcongr; exact norm_point_sub_le hh.le hc he)
  have e₁ := bd _ hc'
  have e₂ := bd _ hd
  have e₃ := bd _ hd'
  rw [point_shift] at e₁
  rw [show point h (p.shift d) - X = h • vertexVector p.normal + (point h d - X) by
    rw [← point_shift h p d]; abel, map_add] at e₃
  rw [point_sub, map_smul] at e₂ e₃
  rw [map_smul] at e₁ e₃
  simp only [smul_eq_mul, abs_le] at e₁ e₂ e₃
  have mh := mul_nonneg hM (sq_nonneg h)
  have k₁ : |h * L X (vertexVector p.normal)| ≤ 2 * M * h ^ 2 := by
    rw [abs_le]; constructor <;> linarith [e₁.1, e₁.2, e₂.1, e₂.2, e₃.1, e₃.2]
  have k₂ : |g X| ≤ 3 * M * h ^ 2 := by
    rw [abs_le] at k₁ ⊢; constructor <;> linarith [e₁.1, e₁.2, k₁.1, k₁.2]
  have k₃ : |h * L X (vertexVector ⟨d.x - c.x, d.y - c.y, d.z - c.z⟩)| ≤ 8 * M * h ^ 2 := by
    rw [abs_le] at k₁ k₂ ⊢
    constructor <;> linarith [e₂.1, e₂.2, e₃.1, e₃.2, k₁.1, k₁.2, k₂.1, k₂.2]
  refine ⟨c, p, ⟨d.x - c.x, d.y - c.y, d.z - c.z⟩, hc, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨a₁, a₂, a₃⟩ := hc
    obtain ⟨b₁, b₂, b₃⟩ := hd
    simp only [mem_Icc]
    refine ⟨?_, ?_, ?_⟩
    exacts [abs_le.1 (abs_sub_le_one_of_corner a₁ b₁), abs_le.1 (abs_sub_le_one_of_corner a₂ b₂),
      abs_le.1 (abs_sub_le_one_of_corner a₃ b₃)]
  · intro e
    simp only [Vertex.mk.injEq, sub_eq_zero] at e
    have : d = c := by ext <;> simp [e]
    subst this
    linarith
  · exact offset_orth hc hc' hd hd'
  · linarith
  · rw [abs_mul, abs_of_pos hh] at k₁
    exact le_of_mul_le_mul_left (by nlinarith) hh
  · rw [abs_mul, abs_of_pos hh] at k₃
    exact le_of_mul_le_mul_left (by linarith) hh

/-- Near a compact set a function of class `C²` is within `M r²` of its affine approximations. -/
theorem exists_taylorBound {f : ℝ × ℝ × ℝ → ℝ} {U K : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ r M, 0 < r ∧ 0 ≤ M ∧ ∀ x ∈ cthickening r K, ∀ y, ‖y - x‖ ≤ r →
      |f y - f x - fderiv ℝ f x (y - x)| ≤ M * ‖y - x‖ ^ 2 := by
  obtain ⟨R, hR, hRU⟩ := hK.exists_cthickening_subset_open hU hKU
  set K₂ := cthickening R K
  have hK₂ : IsCompact K₂ := hK.cthickening
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  obtain ⟨C, hC⟩ := hK₂.exists_bound_of_continuousOn
    ((h1.continuousOn_fderiv_of_isOpen hU le_rfl).mono hRU)
  refine ⟨R / 2, max C 0, by positivity, le_max_right _ _, fun x hx y hy => ?_⟩
  have hball : closedBall x (R / 2) ⊆ K₂ := by
    refine (closedBall_subset_cthickening hx _).trans ?_
    refine (cthickening_cthickening_subset (by positivity) (by positivity) K).trans ?_
    exact cthickening_mono (by linarith) K
  have hxy : y ∈ closedBall x (R / 2) := by rwa [mem_closedBall, dist_eq_norm]
  have hlip : ∀ z ∈ closedBall x (R / 2), ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ max C 0 * ‖z - x‖ :=
    fun z hz => (convex_closedBall x _).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (h1.differentiableOn (by norm_num)).differentiableAt
        (hU.mem_nhds (hRU (hball hw))))
      (fun w hw => (hC w (hball hw)).trans (le_max_left _ _))
      (mem_closedBall_self (by positivity)) hz
  have hsub : closedBall x ‖y - x‖ ⊆ closedBall x (R / 2) :=
    closedBall_subset_closedBall hy
  have := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le' (f := f)
    (φ := fderiv ℝ f x) (C := max C 0 * ‖y - x‖)
    (fun w hw => (hf.differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds (hRU (hball (hsub hw)))))
    (fun w hw => (hlip w (hsub hw)).trans (by
      gcongr
      rwa [mem_closedBall, dist_eq_norm] at hw))
    (mem_closedBall_self (norm_nonneg _)) (by simp [mem_closedBall, dist_eq_norm] : y ∈ _)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_of_eq (by ring))

end FloerLinks.Sampling
