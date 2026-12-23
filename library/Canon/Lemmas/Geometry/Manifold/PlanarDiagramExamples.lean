import Canon.Geometry.Manifold.Bordism.PlanarDiagram
import Canon.Lemmas.GenericMap.CompactChambering
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Two planar diagrams of the square

* The fold (`FoldLine.diagram`): the planar diagram of the square `I²` whose graphic is the
  vertical segment `x = 1/2`, a fold of index `+1`, with no chambering graph and the square as
  its one chart. A finite set `S` of sheets lies over the left half of the square, and over the
  right half the sheets `S` together with a pair of sheets folded together along the segment.
  On the way: the fold normal form `(σx₀², x₁, x₂)`, its derivative, its graphic `y₀ = 0` and
  the index of its fold points (`fderiv_foldF`, `graphic_foldF`, `foldGraphic_foldF`), and the
  two components of the square without the segment (`sideEquiv`).
* Two charts with exchanged sheets (`SwapCharts.diagram`): the planar diagram of the square with
  the empty graphic, two sheets, and the square taken twice as a chart, the two charts naming
  the two sheets in opposite orders.

For each diagram, a family of signs on its sheets (`FoldLine.sign`, `SwapCharts.sign`) and the
laws that they satisfy.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace GenericMap

/-- The chambering graph without vertices or edges. -/
def emptyChambering {X : Set (Fin 2 → ℝ)} (Ψ : Graphic2D X) : ChamberingGraph Ψ where
  skeleton := fun _ => ∅
  monotone_skeleton := monotone_const
  skeleton_succ := fun _ => rfl
  subset := empty_subset _
  locallyConical := fun _ hx => hx.1.elim
  edge_isLocalGraph := fun _ hp => hp.1.elim
  disjoint_vertex := empty_disjoint _
  disjoint_edge := empty_disjoint _
  disjoint_crossing := fun _ _ _ => empty_disjoint _
  transverse := fun _ _ hp => hp.1.1.elim
  disjoint_vertex_frontier := empty_disjoint _
  transverse_frontier := fun _ hp => hp.1.1.elim
  trivalent := fun _ ⟨_, _, e, _, _⟩ => (e.symm (Stratified.ConeProduct.origin _)).2.2.elim
  isCompact_skeleton := fun _ => isCompact_empty

end GenericMap

namespace GenericMap.FoldLine

/-! ### The fold normal form -/

/-- The fold normal form `(σx₀², x₁, x₂)` with a real coefficient `σ`. -/
def foldF (σ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![σ * x 0 ^ 2, x 1, x 2]

/-- The library's fold normal form of index `ε` is `foldF ε`. -/
theorem normalForm_fold (ε : ℤˣ) : SingularityType.fold.normalForm ε = foldF ((ε : ℤ) : ℝ) := rfl

/-- The derivative of the fold normal form along the line `t ↦ a + t • v`. -/
theorem hasDerivAt_foldF_line (σ : ℝ) (a v : Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => foldF σ (a + t • v))
      ![2 * σ * (a 0 + s * v 0) * v 0, v 1, v 2] s := by
  have hl : ∀ i, HasDerivAt (fun t : ℝ => a i + t * v i) (v i) s := fun i => by
    simpa using HasDerivAt.const_add (a i) (HasDerivAt.mul_const (hasDerivAt_id s) (v i))
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun t : ℝ => σ * (a 0 + t * v 0) ^ 2) _ s
    refine HasDerivAt.congr_deriv (HasDerivAt.const_mul σ (HasDerivAt.fun_pow (hl 0) 2)) ?_
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    push_cast
    ring
  · exact hl 1
  · exact hl 2

/-- The fold normal form is differentiable. -/
theorem differentiable_foldF (σ : ℝ) : Differentiable ℝ (foldF σ) := by
  intro x
  rw [differentiableAt_pi]
  intro i
  fin_cases i
  · show DifferentiableAt ℝ (fun x : Fin 3 → ℝ => σ * x 0 ^ 2) x
    fun_prop
  · show DifferentiableAt ℝ (fun x : Fin 3 → ℝ => x 1) x
    fun_prop
  · show DifferentiableAt ℝ (fun x : Fin 3 → ℝ => x 2) x
    fun_prop

/-- The derivative of the fold normal form at `a`. -/
theorem fderiv_foldF (σ : ℝ) (a u : Fin 3 → ℝ) :
    fderiv ℝ (foldF σ) a u = ![2 * σ * a 0 * u 0, u 1, u 2] := by
  have hl : HasDerivAt (fun t : ℝ => a + t • u) u 0 := by
    simpa using HasDerivAt.const_add a (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) u)
  have hF : HasFDerivAt (foldF σ) (fderiv ℝ (foldF σ) a) ((fun t : ℝ => a + t • u) 0) := by
    simpa using (differentiable_foldF σ a).hasFDerivAt
  have h : HasDerivAt (foldF σ ∘ fun t : ℝ => a + t • u) (fderiv ℝ (foldF σ) a u) 0 :=
    hF.comp_hasDerivAt (0 : ℝ) hl
  rw [h.unique (hasDerivAt_foldF_line σ a u 0)]
  simp

/-- The derivative of the fold normal form at `a` is onto exactly off the plane `a₀ = 0`. -/
theorem surjective_fderiv_foldF_iff {σ : ℝ} (hσ : σ ≠ 0) (a : Fin 3 → ℝ) :
    Function.Surjective (fderiv ℝ (foldF σ) a) ↔ a 0 ≠ 0 := by
  constructor
  · intro h h0
    obtain ⟨u, hu⟩ := h ![1, 0, 0]
    rw [fderiv_foldF] at hu
    have := congrFun hu 0
    simp [h0] at this
  · intro h0 w
    refine ⟨![w 0 / (2 * σ * a 0), w 1, w 2], ?_⟩
    rw [fderiv_foldF]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
    · rfl
    · rfl

/-- The second derivative of the fold normal form along the line `t ↦ a + t • v`, at `0`. -/
theorem iteratedDeriv_two_foldF_line (σ : ℝ) (a v : Fin 3 → ℝ) :
    iteratedDeriv 2 (fun t : ℝ => foldF σ (a + t • v)) 0 = ![2 * σ * v 0 ^ 2, 0, 0] := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd : deriv (fun t : ℝ => foldF σ (a + t • v)) = fun s =>
      ![2 * σ * (a 0 + s * v 0) * v 0, v 1, v 2] := by
    funext s
    exact (hasDerivAt_foldF_line σ a v s).deriv
  rw [hd]
  have hl : HasDerivAt (fun t : ℝ => a 0 + t * v 0) (v 0) 0 := by
    simpa using HasDerivAt.const_add (a 0) (HasDerivAt.mul_const (hasDerivAt_id (0 : ℝ)) (v 0))
  have h2 : HasDerivAt (fun s : ℝ => ![2 * σ * (a 0 + s * v 0) * v 0, v 1, v 2])
      ![2 * σ * v 0 ^ 2, 0, 0] 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · refine HasDerivAt.congr_deriv
        (HasDerivAt.mul_const (HasDerivAt.const_mul (2 * σ) hl) (v 0)) ?_
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      ring
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  exact h2.deriv

/-- A point `a` is a fold point of index `ε` of the fold normal form with coefficient `σ ≠ 0`
exactly when `a₀ = 0` and `ε` is the sign of `σ`. -/
theorem isFoldOfIndexAt_foldF_iff {σ : ℝ} (hσ : σ ≠ 0) (a : Fin 3 → ℝ) (ε : ℤˣ) :
    IsFoldOfIndexAt (foldF σ) a ε ↔ a 0 = 0 ∧ 0 < ((ε : ℤ) : ℝ) * σ := by
  constructor
  · rintro ⟨hns, -, v, hv, hker, c, hc, u, hu⟩
    have h0 : a 0 = 0 := by
      by_contra h
      exact hns ((surjective_fderiv_foldF_iff hσ a).2 h)
    refine ⟨h0, ?_⟩
    rw [fderiv_foldF] at hker
    have hv1 : v 1 = 0 := by simpa using congrFun hker 1
    have hv2 : v 2 = 0 := by simpa using congrFun hker 2
    have hv0 : v 0 ≠ 0 := by
      intro h
      apply hv
      ext i
      fin_cases i
      · exact h
      · exact hv1
      · exact hv2
    rw [iteratedDeriv_two_foldF_line, fderiv_foldF] at hu
    have hu0 := congrFun hu 0
    simp only [Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero,
      zero_mul, add_zero, Pi.single_eq_same, mul_one] at hu0
    have hpos : 0 < v 0 ^ 2 := by positivity
    rw [← hu0] at hc
    have : 0 < ((ε : ℤ) : ℝ) * σ * (2 * v 0 ^ 2) := by linarith
    exact pos_of_mul_pos_left this (by positivity)
  · rintro ⟨h0, hε⟩
    refine ⟨fun h => (surjective_fderiv_foldF_iff hσ a).1 h h0, fun w => ⟨![0, w 1, w 2], ?_, ?_⟩,
      Pi.single 0 1, ?_, ?_, 2 * σ, ?_, 0, ?_⟩
    · rw [fderiv_foldF]
      rfl
    · rw [fderiv_foldF]
      rfl
    · intro h
      have := congrFun h 0
      simp at this
    · rw [fderiv_foldF]
      ext i
      fin_cases i
      · simp [h0]
      · simp
      · simp
    · linarith
    · rw [iteratedDeriv_two_foldF_line]
      ext i
      fin_cases i
      · simp
      · simp
      · simp

/-- The graphic of the fold normal form with coefficient `σ ≠ 0`: the plane `y₀ = 0`. -/
theorem graphic_foldF {σ : ℝ} (hσ : σ ≠ 0) :
    Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (foldF σ) = {z | z 0 = 0} := by
  ext z
  simp only [Manifold.graphic, Manifold.criticalSet, mfderiv_eq_fderiv, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have h0 : a 0 = 0 := by
      by_contra h
      exact ha ((surjective_fderiv_foldF_iff hσ a).2 h)
    show σ * a 0 ^ 2 = 0
    rw [h0]
    ring
  · intro hz
    refine ⟨z, fun h => (surjective_fderiv_foldF_iff hσ z).1 h hz, ?_⟩
    ext i
    fin_cases i
    · show σ * z 0 ^ 2 = z 0
      rw [hz]
      ring
    · rfl
    · rfl

/-- The fold graphic of index `ε` of the fold normal form with coefficient `σ ≠ 0`: the plane
`y₀ = 0` when `ε` is the sign of `σ`, and empty otherwise. -/
theorem foldGraphic_foldF {σ : ℝ} (hσ : σ ≠ 0) (ε : ℤˣ) :
    foldGraphic (foldF σ) ε = {z | z 0 = 0 ∧ 0 < ((ε : ℤ) : ℝ) * σ} := by
  ext z
  simp only [foldGraphic, mem_image, mem_ofPred_eq, isFoldOfIndexAt_foldF_iff hσ]
  constructor
  · rintro ⟨a, ⟨h0, hε⟩, rfl⟩
    refine ⟨?_, hε⟩
    show σ * a 0 ^ 2 = 0
    rw [h0]
    ring
  · rintro ⟨hz, hε⟩
    refine ⟨z, ⟨hz, hε⟩, ?_⟩
    ext i
    fin_cases i
    · show σ * z 0 ^ 2 = z 0
      rw [hz]
      ring
    · rfl
    · rfl

/-! ### The square and the fold segment -/

/-- The vertical segment `x = 1/2` of the square `I²`. -/
def line : Set (Fin 2 → ℝ) := {q | q 0 = 1 / 2} ∩ Icc 0 1

theorem isClosed_line : IsClosed line :=
  (isClosed_eq (continuous_apply 0) continuous_const).inter isClosed_Icc

theorem convex_line : Convex ℝ line :=
  (convex_hyperplane ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _).inter (convex_Icc 0 1)

/-- The point `(x, 1/2)` of the plane. -/
def point (x : ℝ) : Fin 2 → ℝ := ![x, 1 / 2]

theorem point_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : point x ∈ Icc (0 : Fin 2 → ℝ) 1 := by
  constructor <;> intro i <;> fin_cases i
  · exact h0
  · show (0 : ℝ) ≤ 1 / 2
    norm_num
  · exact h1
  · show (1 / 2 : ℝ) ≤ 1
    norm_num

theorem point_mem_line : point (1 / 2) ∈ line :=
  ⟨rfl, point_mem_Icc (by norm_num) (by norm_num)⟩

/-- The graphic in the square with one fold curve of index `+1`, the segment `x = 1/2`, and no
points. -/
def graphic : Graphic2D (Icc (0 : Fin 2 → ℝ) 1) where
  Curve := Unit
  curve := fun _ => line
  foldIndex := fun _ => 1
  morse := ∅
  morseIndex := fun p => (Finset.notMem_empty _ p.2).elim
  cusp := ∅
  cuspIndex := fun p => (Finset.notMem_empty _ p.2).elim
  subset := by
    simp only [Finset.coe_empty, union_empty, iUnion_const]
    exact inter_subset_right
  isPreconnected := fun _ => convex_line.isPreconnected
  isLocalGraph := fun _ p _ => ⟨fun _ => 1 / 2, contDiffAt_const, univ, Filter.univ_mem, by
    simp only [inter_univ]; rfl⟩
  closure_subset := fun _ => by
    rw [isClosed_line.closure_eq]
    exact inter_subset_left.trans (subset_union_left.trans subset_union_left)
  disjoint := fun _ => by simp
  disjoint_morse_cusp := by simp
  transverse := fun c c' h => (h (Subsingleton.elim c c')).elim
  no_triple := fun c p _ => by
    have := c.injective (Subsingleton.elim (c 0) (c 1))
    exact absurd this (by decide)
  morse_model := fun p => (Finset.notMem_empty _ p.2).elim
  cusp_model := fun p => (Finset.notMem_empty _ p.2).elim

theorem graphic_locus : graphic.locus = line := by
  show (⋃ _ : Unit, line) ∪ ↑(∅ : Finset (Fin 2 → ℝ)) ∪ ↑(∅ : Finset (Fin 2 → ℝ)) = line
  rw [iUnion_const, Finset.coe_empty, union_empty, union_empty]

theorem graphic_smoothFold (c : graphic.Curve) : graphic.smoothFold c = line := by
  have h : (⋃ (c' : graphic.Curve) (_ : c' ≠ c), graphic.curve c') = ∅ := by
    simp only [iUnion_eq_empty]
    exact fun c' h => absurd (Subsingleton.elim (α := Unit) c' c) h
  rw [Graphic2D.smoothFold, h, sdiff_empty]
  rfl

theorem graphic_foldLocus (ε : ℤˣ) : graphic.foldLocus ε = {q | q ∈ line ∧ ε = 1} := by
  ext q
  simp only [Graphic2D.foldLocus, mem_iUnion, exists_prop, mem_ofPred_eq]
  exact ⟨fun ⟨_, h, hq⟩ => ⟨hq, h.symm⟩, fun ⟨hq, h⟩ => ⟨(), h.symm, hq⟩⟩

/-- The square is a chart of fold type of the graphic. -/
theorem graphic_kindIn : graphic.kindIn (Icc 0 1) = .folds 1 := by
  classical
  unfold Graphic2D.kindIn
  rw [if_neg, if_neg, if_pos]
  · exact ⟨point (1 / 2), point_mem_line.2, by rw [graphic_locus]; exact point_mem_line⟩
  · rintro ⟨c, c', h, -⟩
    exact h (Subsingleton.elim (α := Unit) c c')
  · simp [graphic]

/-! ### The two sides of the segment -/

/-- The part of the square on the right of the segment (`b = true`) or on its left. -/
def half (b : Bool) : Set (Fin 2 → ℝ) :=
  Icc 0 1 ∩ if b then {q | 1 / 2 < q 0} else {q | q 0 < 1 / 2}

theorem convex_half (b : Bool) : Convex ℝ (half b) := by
  refine (convex_Icc 0 1).inter ?_
  cases b
  · exact convex_halfSpace_lt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _
  · exact convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _

theorem half_subset (b : Bool) : half b ⊆ Icc 0 1 \ graphic.locus := by
  rw [graphic_locus]
  rintro q ⟨hq, hb⟩
  refine ⟨hq, fun hl => ?_⟩
  have h0 : q 0 = 1 / 2 := hl.1
  cases b
  · exact absurd (show q 0 < 1 / 2 from hb) (by rw [h0]; exact lt_irrefl _)
  · exact absurd (show 1 / 2 < q 0 from hb) (by rw [h0]; exact lt_irrefl _)

/-- A point of the square off the segment has first coordinate other than `1/2`. -/
theorem coord_ne (q : ↥(Icc (0 : Fin 2 → ℝ) 1 \ graphic.locus)) : q.1 0 ≠ 1 / 2 := fun h =>
  q.2.2 (graphic_locus.symm.subset ⟨h, q.2.1⟩)

/-- The side of the segment on which a point of the square off the segment lies: `true` on the
right. -/
def side (q : ↥(Icc (0 : Fin 2 → ℝ) 1 \ graphic.locus)) : Bool := decide (1 / 2 < q.1 0)

theorem mem_half_side (q : ↥(Icc (0 : Fin 2 → ℝ) 1 \ graphic.locus)) : q.1 ∈ half (side q) := by
  refine ⟨q.2.1, ?_⟩
  by_cases h : 1 / 2 < q.1 0
  · rw [side, decide_eq_true h]
    exact h
  · rw [side, decide_eq_false h]
    exact lt_of_le_of_ne (not_lt.1 h) (coord_ne q)

theorem side_eq_of_mem_half {b : Bool} {q : ↥(Icc (0 : Fin 2 → ℝ) 1 \ graphic.locus)}
    (h : q.1 ∈ half b) : side q = b := by
  cases b
  · exact decide_eq_false (not_lt.2 (le_of_lt (show q.1 0 < 1 / 2 from h.2)))
  · exact decide_eq_true (show 1 / 2 < q.1 0 from h.2)

theorem continuous_side : Continuous side := by
  have hc : Continuous fun q : ↥(Icc (0 : Fin 2 → ℝ) 1 \ graphic.locus) => q.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  refine (continuous_bool_rng true).2 ⟨?_, ?_⟩
  · have h : side ⁻¹' {true} = {q | 1 / 2 ≤ q.1 0} := by
      ext q
      simp only [side, mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (coord_ne q).symm⟩
    rw [h]
    exact isClosed_le continuous_const hc
  · have h : side ⁻¹' {true} = {q | 1 / 2 < q.1 0} := by
      ext q
      simp [side]
    rw [h]
    exact isOpen_lt continuous_const hc

/-- Two points of a subspace `K` lying in one preconnected subset of `K` are in one component. -/
theorem mk_eq_mk_of_mem {K A : Set (Fin 2 → ℝ)} (hA : IsPreconnected A) (hAK : A ⊆ K) {x y : ↥K}
    (hx : x.1 ∈ A) (hy : y.1 ∈ A) : ConnectedComponents.mk x = ConnectedComponents.mk y := by
  rw [ConnectedComponents.coe_eq_coe']
  have h : IsPreconnected (Subtype.val ⁻¹' A : Set ↥K) := by
    refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hAK]
  exact h.subset_connectedComponent hy hx

/-- The base point `(3/4, 1/2)` of the right half, `(1/4, 1/2)` of the left half. -/
def base (b : Bool) : ↥(Icc (0 : Fin 2 → ℝ) 1 \ graphic.locus) :=
  ⟨point (if b then 3 / 4 else 1 / 4), half_subset b ⟨by
    cases b <;> exact point_mem_Icc (by norm_num) (by norm_num), by
    cases b <;> simp [point] <;> norm_num⟩⟩

theorem base_mem_half (b : Bool) : (base b).1 ∈ half b := by
  refine ⟨(base b).2.1, ?_⟩
  cases b <;> simp [base, point] <;> norm_num

/-- The components of the square without the segment are its two halves: the left half is
`false` and the right half `true`. -/
def sideEquiv : ConnectedComponents ↥(Icc (0 : Fin 2 → ℝ) 1 \ graphic.locus) ≃ (Fin 1 → Bool) where
  toFun := fun C _ => continuous_side.connectedComponentsLift C
  invFun := fun r => .mk (base (r 0))
  left_inv := fun C => by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe C
    exact mk_eq_mk_of_mem (convex_half (side q)).isPreconnected (half_subset _)
      (base_mem_half _) (mem_half_side q)
  right_inv := fun r => by
    funext k
    rw [Subsingleton.elim k 0]
    exact side_eq_of_mem_half (base_mem_half (r 0))

theorem sideEquiv_mk (q : ↥(Icc (0 : Fin 2 → ℝ) 1 \ graphic.locus)) :
    sideEquiv (.mk q) = fun _ => side q := rfl

/-- The component on the side `σ` of a point of the segment is the right half for `σ = 1` and the
left half for `σ = -1`. -/
theorem sideEquiv_of_isSideAt {C : ConnectedComponents ↥(Icc (0 : Fin 2 → ℝ) 1 \ graphic.locus)}
    {p : Fin 2 → ℝ} (hp : p ∈ line) {σ : ℤˣ} (hC : IsSideAt C p σ) :
    sideEquiv C = fun _ => decide (σ = 1) := by
  obtain ⟨s, ⟨h, rfl⟩, hs⟩ := (hC.and self_mem_nhdsWithin).exists
  have hs' : (0 : ℝ) < s := hs
  have hp0 : p 0 = 1 / 2 := hp.1
  rw [sideEquiv_mk]
  funext _
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp [side, hp0, hs']
  · simp [side, hp0, hs'.le]

/-! ### The sheets -/

/-- Fold sheet data `(S, T)`, the folded pair `T` being `Bool`. -/
def foldSheets (S : Type) [Finite S] : FoldsSheetData 1 :=
  { S := S, T := fun _ => Bool, card_T := fun _ => by simp }

/-- The sheet datum of the square as one chart of fold type: the sheets `S` over the left half,
and `S` with the folded pair over the right half. -/
def sheetData (S : Type) [Finite S] :
    SheetData graphic.locus graphic.kindIn (fun _ : Unit => Icc (0 : Fin 2 → ℝ) 1) where
  loc := fun _ => .folds (foldSheets S)
  kind_loc := fun _ => graphic_kindIn.symm
  region := fun _ => sideEquiv
  glue := fun _ _ _ => Equiv.refl _
  cocycle := by intros; exact Equiv.ext fun _ => rfl

/-- Two maps that are the inclusion of one wall between the same regions are equal. -/
theorem isInclAt_unique {L : LocalSheetData} {w : L.Wall} {r r' : L.Region}
    {e e' : L.Sheets r → L.Sheets r'} (h : L.IsInclAt w e) (h' : L.IsInclAt w e') : e = e' := by
  obtain ⟨h1, h2, he⟩ := h
  obtain ⟨_, _, he'⟩ := h'
  subst h1 h2
  funext s
  exact (he s).trans (he' s).symm

/-- The arcs of the chart: the segment is its one wall, with the sheets `S` on its left. -/
def arcData (S : Type) [Finite S] :
    (sheetData S).ArcData graphic.smoothFold graphic.foldIndex where
  wall := fun _ _ _ => ⟨0, fun _ => false, rfl⟩
  lower_side := fun _ a p hp C hC => by
    have hpl : p ∈ line := graphic_smoothFold a ▸ hp.2
    show sideEquiv C = fun _ => false
    rw [sideEquiv_of_isSideAt hpl hC]
    rfl
  upper_side := fun _ a p hp C hC => by
    have hpl : p ∈ line := graphic_smoothFold a ▸ hp.2
    show sideEquiv C = fun k => false || decide (k = 0)
    rw [sideEquiv_of_isSideAt hpl hC]
    funext k
    rw [Subsingleton.elim k 0]
    rfl
  glue_incl := fun _ _ _ _ _ _ _ _ _ _ e e' he he' s => congrFun (isInclAt_unique he he') s
  wall_injOn := fun _ x hx => hx.elim

/-! ### The chart -/

/-- Over the square, the prism of the graphic is the plane `y₀ = 1/2`. -/
theorem mem_prism_locus {y : Fin 3 → ℝ} (hy : y ∈ prism (Icc (0 : Fin 2 → ℝ) 1) univ) :
    y ∈ prism graphic.locus univ ↔ y 0 = 1 / 2 := by
  rw [graphic_locus]
  exact ⟨fun h => h.1.1, fun h => ⟨⟨h, hy.1⟩, mem_univ _⟩⟩

/-- The index `ε` is the sign of the coefficient `1` exactly when `ε = 1`. -/
theorem pos_iff_eq_one (ε : ℤˣ) : 0 < ((ε : ℤ) : ℝ) * (((1 : ℤˣ) : ℤ) : ℝ) ↔ ε = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, mul_one]
    exact iff_of_false (by norm_num) (by decide)

/-- The union over a one-element list. -/
theorem iUnion_mem_singleton {α β : Type*} (a : α) (f : α → Set β) : (⋃ x ∈ [a], f x) = f a := by
  simp

/-- The prism over the square is a normal-coordinate neighbourhood of the fold normal form of
index `+1`: the translation to the centre of the square takes the graphic to the plane `y₀ = 0`. -/
theorem isModelNbhd :
    IsModelNbhd (prism graphic.locus univ) (fun ε => prism (graphic.foldLocus ε) univ)
      (prism (Icc 0 1) univ) [SingularityType.fold.normalForm 1] := by
  have hσ : (((1 : ℤˣ) : ℤ) : ℝ) ≠ 0 := by norm_num
  let p : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  have hp0 : p 0 = 1 / 2 := rfl
  have hpV : p ∈ prism (Icc (0 : Fin 2 → ℝ) 1) univ := ⟨point_mem_line.2, mem_univ _⟩
  have hd : HasFDerivAt (fun y : Fin 3 → ℝ => y - p) (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) p :=
    (hasFDerivAt_id p).sub_const p
  refine ⟨p, hpV, fun y => y - p, ?_, sub_self p, (contDiff_id.sub contDiff_const).contDiffOn,
    fun y _ y' _ h => sub_left_injective h, ?_, fun ε => ?_⟩
  · exact
      { contDiffOn := ⟨univ, Filter.univ_mem, (contDiff_id.sub contDiff_const).contDiffOn⟩
        hasFDerivAt := ⟨ContinuousLinearEquiv.refl ℝ _, hd⟩
        comp_two := fun y y' h => by simp [h]
        comp_one := fun y y' h _ => by simp [h]
        pos := fun i => by
          rw [hd.fderiv]
          simp }
  · rw [iUnion_mem_singleton, normalForm_fold, graphic_foldF hσ]
    ext z
    constructor
    · rintro ⟨y, ⟨hyL, hyV⟩, rfl⟩
      refine ⟨?_, y, hyV, rfl⟩
      show y 0 - p 0 = 0
      rw [(mem_prism_locus hyV).1 hyL, hp0, sub_self]
    · rintro ⟨hz, y, hyV, rfl⟩
      refine ⟨y, ⟨(mem_prism_locus hyV).2 ?_, hyV⟩, rfl⟩
      have h : y 0 - p 0 = 0 := hz
      rw [hp0] at h
      linarith
  · beta_reduce
    rw [iUnion_mem_singleton, normalForm_fold, foldGraphic_foldF hσ, graphic_foldLocus]
    ext z
    constructor
    · rintro ⟨y, ⟨⟨⟨hyL, hε⟩, -⟩, hyV⟩, rfl⟩
      refine ⟨⟨?_, (pos_iff_eq_one ε).2 hε⟩, y, hyV, rfl⟩
      show y 0 - p 0 = 0
      rw [show y 0 = 1 / 2 from hyL.1, hp0, sub_self]
    · rintro ⟨⟨hz, hε⟩, y, hyV, rfl⟩
      refine ⟨y, ⟨⟨⟨⟨?_, hyV.1⟩, (pos_iff_eq_one ε).1 hε⟩, mem_univ _⟩, hyV⟩, rfl⟩
      have h : y 0 - p 0 = 0 := hz
      rw [hp0] at h
      show y 0 = 1 / 2
      linarith

/-- The sheet data of the graphic for the cover of the square by itself. -/
def sheetData2D (S : Type) [Finite S] :
    SheetData2D graphic (fun _ : Unit => Icc (0 : Fin 2 → ℝ) 1) :=
  { toSheetData := sheetData S
    isOpen := fun _ => ⟨univ, isOpen_univ, by simp⟩
    iUnion_eq := iUnion_const _
    no_quadruple := by
      intro e; exact absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    triple := fun _ => by simp [graphic]
    double := fun i j h => absurd (Subsingleton.elim i j) h
    contractible := fun _ => (convex_Icc 0 1).contractibleSpace ⟨_, point_mem_line.2⟩
    model := fun _ => ⟨[SingularityType.fold.normalForm 1], by
      rw [graphic_kindIn]; exact Or.inl ⟨1, rfl⟩, isModelNbhd⟩
    arcs := arcData S }

/-- The planar diagram of the square with one fold line: the segment `x = 1/2` of index `+1`, no
chambering graph, the square as its one chart, the sheets `S` on the left of the segment, and `S`
with a folded pair on its right. -/
def diagram (S : Type) [Finite S] : PlanarDiagram (Icc (0 : Fin 2 → ℝ) 1) where
  graphic := graphic
  chambering := emptyChambering graphic
  ι := Unit
  cover := fun _ => Icc 0 1
  sheetData := sheetData2D S
  isConstantOn := ChamberingGraph.IsSubordinate.isConstantOn (Γ := emptyChambering graphic) (by
    rintro C ⟨x, -, rfl⟩
    exact ⟨(), (connectedComponentIn_subset _ _).trans sdiff_subset⟩)
    (sheetData2D S).toSheetData
  isBounded := by
    rw [graphic_locus]
    exact (Metric.isBounded_Icc 0 1).subset inter_subset_right

/-! ### Signs of the sheets -/

/-- The wall of the chart: the segment. -/
def wall (S : Type) [Finite S] : ((diagram S).sheetData.loc ()).Wall := ⟨0, fun _ => false, rfl⟩

/-- The sheet `s ∈ S` over the left half of the square. -/
def left (S : Type) [Finite S] (s : S) :
    ((diagram S).sheetData.loc ()).Sheets (((diagram S).sheetData.loc ()).lower (wall S)) :=
  .inl s

/-- The sheet `s ∈ S` over the right half of the square. -/
def right (S : Type) [Finite S] (s : S) :
    ((diagram S).sheetData.loc ()).Sheets (((diagram S).sheetData.loc ()).upper (wall S)) :=
  .inl s

/-- The two sheets of the folded pair, over the right half of the square. -/
def folded (S : Type) [Finite S] (b : Bool) :
    ((diagram S).sheetData.loc ()).Sheets (((diagram S).sheetData.loc ()).upper (wall S)) :=
  .inr ⟨⟨0, rfl⟩, b⟩

/-- The signs `σ` on the sheets `S` over the left half of the square, `σ'` on the sheets `S` over
its right half, and `τ`, `τ'` on the two sheets of the folded pair. -/
def sign (S : Type) [Finite S] (σ σ' : S → ℤˣ) (τ τ' : ℤˣ) (i : (diagram S).ι)
    (r : ((diagram S).sheetData.loc i).Region) : ((diagram S).sheetData.loc i).Sheets r → ℤˣ :=
  Sum.elim (fun s => cond (r 0) (σ' s) (σ s))
    fun t : Σ _ : {k : Fin 1 // r k = true}, Bool => cond t.2 τ τ'

variable {S : Type} [Finite S]

/-- Across the segment, the sheet `s` on the left continues as the sheet `s` on the right. -/
theorem incl_left (s : S) : ((diagram S).sheetData.loc ()).incl (wall S) (left S s) = right S s :=
  rfl

/-- The folded sheets continue no sheet on the left of the segment. -/
theorem folded_notMem_range (b : Bool) :
    folded S b ∉ range (((diagram S).sheetData.loc ()).incl (wall S)) := by
  rintro ⟨s | ⟨⟨k, h⟩, t⟩, hs⟩
  · exact Sum.inl_ne_inr hs
  · exact Bool.false_ne_true h

theorem folded_true_ne_false : folded S true ≠ folded S false := fun h => by
  have h' := congrArg Sigma.snd (Sum.inr.inj h)
  exact Bool.false_ne_true h'.symm

/-- The sheets over the two halves are the sheets `S` over the left half, and the sheets `S` and
the folded pair over the right half: what holds of these holds of every sheet. -/
theorem sheets_induction
    {motive : ∀ r, ((diagram S).sheetData.loc ()).Sheets r → Prop}
    (hl : ∀ s, motive _ (left S s)) (hr : ∀ s, motive _ (right S s))
    (hf : ∀ b, motive _ (folded S b)) (r : ((diagram S).sheetData.loc ()).Region)
    (x : ((diagram S).sheetData.loc ()).Sheets r) : motive r x := by
  cases hr0 : r 0
  · obtain rfl : r = ((diagram S).sheetData.loc ()).lower (wall S) :=
      funext fun k => by rw [Subsingleton.elim k 0]; exact hr0
    rcases x with s | ⟨⟨k, h⟩, t⟩
    · exact hl s
    · exact absurd h Bool.false_ne_true
  · obtain rfl : r = ((diagram S).sheetData.loc ()).upper (wall S) :=
      funext fun k => by rw [Subsingleton.elim k 0]; exact hr0
    rcases x with s | ⟨⟨k, h⟩, t⟩
    · exact hr s
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      exact hf t

variable (σ σ' : S → ℤˣ) (τ τ' : ℤˣ)

theorem sign_left (s : S) : sign S σ σ' τ τ' () _ (left S s) = σ s := rfl

theorem sign_right (s : S) : sign S σ σ' τ τ' () _ (right S s) = σ' s := rfl

theorem sign_folded (b : Bool) : sign S σ σ' τ τ' () _ (folded S b) = cond b τ τ' := rfl

/-- The gluing of the chart with itself keeps the signs. -/
theorem sign_glue (i j : (diagram S).ι) (c) (s) :
    sign S σ σ' τ τ' j _ ((diagram S).sheetData.glue i j c s) = sign S σ σ' τ τ' i _ s := rfl

/-- With the same signs on the sheets `S` over the two halves, a sheet on the left of the segment
and its continuation on the right have the same sign. -/
theorem sign_incl (i : (diagram S).ι) (w : ((diagram S).sheetData.loc i).Wall)
    (s : ((diagram S).sheetData.loc i).Sheets (((diagram S).sheetData.loc i).lower w)) :
    sign S σ σ τ τ' i _ (((diagram S).sheetData.loc i).incl w s) = sign S σ σ τ τ' i _ s := by
  obtain ⟨k, b, hb⟩ := w
  rcases s with s | ⟨⟨k', h⟩, t⟩
  · show cond _ (σ s) (σ s) = cond _ (σ s) (σ s)
    rw [Bool.cond_self, Bool.cond_self]
  · rfl

/-- Two distinct sheets on the right of the segment that continue no sheet on its left are the
two sheets of the folded pair; their signs are `τ` and `τ'`. -/
theorem sign_fold (h : τ ≠ τ') (i : (diagram S).ι) (w : ((diagram S).sheetData.loc i).Wall)
    (t t' : ((diagram S).sheetData.loc i).Sheets (((diagram S).sheetData.loc i).upper w))
    (ht : t ∉ range (((diagram S).sheetData.loc i).incl w))
    (ht' : t' ∉ range (((diagram S).sheetData.loc i).incl w)) (hne : t ≠ t') :
    sign S σ σ' τ τ' i _ t ≠ sign S σ σ' τ τ' i _ t' := by
  obtain ⟨k, b, hb⟩ := w
  rcases t with s | ⟨⟨k₁, h₁⟩, b₁⟩
  · exact absurd ⟨.inl s, rfl⟩ ht
  rcases t' with s | ⟨⟨k₂, h₂⟩, b₂⟩
  · exact absurd ⟨.inl s, rfl⟩ ht'
  obtain rfl : k₁ = k₂ := Subsingleton.elim _ _
  have hb : b₁ ≠ b₂ := fun hb => hne (by subst hb; rfl)
  show cond b₁ τ τ' ≠ cond b₂ τ τ'
  cases b₁ <;> cases b₂
  · exact absurd rfl hb
  · exact h.symm
  · exact h
  · exact absurd rfl hb

/-! ### The boundary of the square -/

/-- The boundary of the square: its points with a coordinate equal to `0` or `1`. -/
theorem mem_frontier_square {q : Fin 2 → ℝ} :
    q ∈ frontier (Icc (0 : Fin 2 → ℝ) 1) ↔
      q ∈ Icc (0 : Fin 2 → ℝ) 1 ∧ ∃ i, q i = 0 ∨ q i = 1 := by
  have hi : interior (Icc (0 : Fin 2 → ℝ) 1) = univ.pi fun _ => Ioo (0 : ℝ) 1 := by
    rw [← pi_univ_Icc, interior_pi_set finite_univ]
    simp only [Pi.zero_apply, Pi.one_apply, interior_Icc]
  rw [frontier, isClosed_Icc.closure_eq, hi]
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨h, ?_⟩
    by_contra hne
    exact hn fun i _ => ⟨lt_of_le_of_ne (h.1 i) fun h0 => hne ⟨i, Or.inl h0.symm⟩,
      lt_of_le_of_ne (h.2 i) fun h1 => hne ⟨i, Or.inr h1⟩⟩
  · rintro ⟨h, i, hi | hi⟩
    · exact ⟨h, fun hh => (lt_irrefl (0 : ℝ)) (by simpa [hi] using (hh i (mem_univ i)).1)⟩
    · exact ⟨h, fun hh => (lt_irrefl (1 : ℝ)) (by simpa [hi] using (hh i (mem_univ i)).2)⟩

/-- The tangent cone of a horizontal line of the plane is spanned by the first coordinate
vector. -/
theorem tangentConeAt_horizontal (p : Fin 2 → ℝ) :
    tangentConeAt ℝ {y : Fin 2 → ℝ | y 1 = p 1} p = ↑(ℝ ∙ (Pi.single 0 1 : Fin 2 → ℝ)) := by
  refine Subset.antisymm (fun v hv => ?_) fun v hv => ?_
  · have h1 : v 1 = 0 := tangentConeAt_subset_ker
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)
      (eventually_nhdsWithin_of_forall fun y hy => hy) hv
    refine Submodule.mem_span_singleton.2 ⟨v 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp [h1]
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have hs : segment ℝ p (p + t • Pi.single 0 1) ⊆ {y : Fin 2 → ℝ | y 1 = p 1} :=
      (convex_hyperplane ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _).segment_subset rfl (by simp)
    simpa using mem_tangentConeAt_of_segment_subset hs

/-- At a point of the bottom or of the top edge of the square, off the corners, the tangent
cone of the boundary of the square is the horizontal line. -/
theorem tangentConeAt_frontier_square {p : Fin 2 → ℝ} (h0 : 0 < p 0) (h1 : p 0 < 1)
    (hp : p 1 = 0 ∨ p 1 = 1) :
    tangentConeAt ℝ (frontier (Icc (0 : Fin 2 → ℝ) 1)) p =
      ↑(ℝ ∙ (Pi.single 0 1 : Fin 2 → ℝ)) := by
  let U : Set (Fin 2 → ℝ) :=
    {y | 0 < y 0} ∩ ({y | y 0 < 1} ∩ ({y | p 1 - 1 / 2 < y 1} ∩ {y | y 1 < p 1 + 1 / 2}))
  have hU : U ∈ 𝓝 p :=
    ((isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (continuous_apply 0) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_apply 1)).inter
          (isOpen_lt (continuous_apply 1) continuous_const)))).mem_nhds
      ⟨h0, h1, by show p 1 - 1 / 2 < p 1; linarith, by show p 1 < p 1 + 1 / 2; linarith⟩
  have hF : frontier (Icc (0 : Fin 2 → ℝ) 1) ∩ U = {y : Fin 2 → ℝ | y 1 = p 1} ∩ U := by
    ext y
    constructor
    · rintro ⟨hy, hyU⟩
      refine ⟨?_, hyU⟩
      obtain ⟨-, i, hi⟩ := mem_frontier_square.1 hy
      obtain ⟨hy0, hy1, hy2, hy3⟩ := hyU
      have hy0' : 0 < y 0 := hy0
      have hy1' : y 0 < 1 := hy1
      have hy2' : p 1 - 1 / 2 < y 1 := hy2
      have hy3' : y 1 < p 1 + 1 / 2 := hy3
      show y 1 = p 1
      fin_cases i
      · rcases hi with hi | hi
        · exact absurd hy0' (by rw [show y 0 = 0 from hi]; exact lt_irrefl _)
        · exact absurd hy1' (by rw [show y 0 = 1 from hi]; exact lt_irrefl _)
      · have hi' : y 1 = 0 ∨ y 1 = 1 := hi
        rcases hi' with hi' | hi' <;> rcases hp with hp | hp
        · rw [hi', hp]
        · rw [hi', hp] at hy2'
          norm_num at hy2'
        · rw [hi', hp] at hy3'
          norm_num at hy3'
        · rw [hi', hp]
    · rintro ⟨hy, hyU⟩
      have hy' : y 1 = p 1 := hy
      have hy0 : 0 < y 0 := hyU.1
      have hy1 : y 0 < 1 := hyU.2.1
      have hc : y 1 = 0 ∨ y 1 = 1 := by rw [hy']; exact hp
      refine ⟨mem_frontier_square.2 ⟨⟨fun i => ?_, fun i => ?_⟩, 1, hc⟩, hyU⟩
      · fin_cases i
        · exact hy0.le
        · show (0 : ℝ) ≤ y 1
          rcases hc with hc | hc <;> linarith
      · fin_cases i
        · exact hy1.le
        · show y 1 ≤ (1 : ℝ)
          rcases hc with hc | hc <;> linarith
  rw [← tangentConeAt_inter_nhds hU, hF, tangentConeAt_inter_nhds hU, tangentConeAt_horizontal]

/-- A point of the segment on the boundary of the square lies on its bottom or on its top
edge. -/
theorem apply_one_of_mem_line_inter_frontier {p : Fin 2 → ℝ}
    (hp : p ∈ line ∩ frontier (Icc (0 : Fin 2 → ℝ) 1)) : p 1 = 0 ∨ p 1 = 1 := by
  obtain ⟨-, i, hi⟩ := mem_frontier_square.1 hp.2
  have h0 : p 0 = 1 / 2 := hp.1.1
  fin_cases i
  · rcases hi with hi | hi
    · exact absurd (h0.symm.trans hi) (by norm_num)
    · exact absurd (h0.symm.trans hi) (by norm_num)
  · exact hi

/-- The two points at which the segment meets the boundary of the square. -/
def ends : Finset (Fin 2 → ℝ) := {![1 / 2, 0], ![1 / 2, 1]}

theorem line_inter_frontier : line ∩ frontier (Icc (0 : Fin 2 → ℝ) 1) = ↑ends := by
  ext q
  rw [ends, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hq
    have h0 : q 0 = 1 / 2 := hq.1.1
    rcases apply_one_of_mem_line_inter_frontier hq with h1 | h1
    · left
      ext i
      fin_cases i
      · exact h0
      · exact h1
    · right
      ext i
      fin_cases i
      · exact h0
      · exact h1
  · have hmem : ∀ c : ℝ, c = 0 ∨ c = 1 → (![1 / 2, c] : Fin 2 → ℝ) ∈ Icc (0 : Fin 2 → ℝ) 1 := by
      intro c hc
      constructor <;> intro i <;> fin_cases i
      · show (0 : ℝ) ≤ 1 / 2
        norm_num
      · show (0 : ℝ) ≤ c
        rcases hc with rfl | rfl <;> norm_num
      · show (1 / 2 : ℝ) ≤ 1
        norm_num
      · show c ≤ (1 : ℝ)
        rcases hc with rfl | rfl <;> norm_num
    rintro (rfl | rfl)
    · exact ⟨⟨rfl, hmem 0 (Or.inl rfl)⟩,
        mem_frontier_square.2 ⟨hmem 0 (Or.inl rfl), 1, Or.inl rfl⟩⟩
    · exact ⟨⟨rfl, hmem 1 (Or.inr rfl)⟩,
        mem_frontier_square.2 ⟨hmem 1 (Or.inr rfl), 1, Or.inr rfl⟩⟩

/-- The graphic of the fold is a graphic relative to the boundary of the square: the segment
ends at `(1/2, 0)` and `(1/2, 1)`, on the bottom and the top edge of the square, and is not
tangent to them. -/
def relativeGraphic :
    RelativeGraphic2D (Icc (0 : Fin 2 → ℝ) 1) (fun ε => if ε = 1 then ends else ∅) :=
  Subtype.mk graphic (by
    have hcone : ∀ p ∈ line ∩ frontier (Icc (0 : Fin 2 → ℝ) 1),
        tangentConeAt ℝ (frontier (Icc (0 : Fin 2 → ℝ) 1)) p =
          ↑(ℝ ∙ (Pi.single 0 1 : Fin 2 → ℝ)) := fun p hp =>
      tangentConeAt_frontier_square (by rw [show p 0 = 1 / 2 from hp.1.1]; norm_num)
        (by rw [show p 0 = 1 / 2 from hp.1.1]; norm_num) (apply_one_of_mem_line_inter_frontier hp)
    refine ⟨fun ε => ?_, by simp [graphic], fun c p hp hsub => ?_,
      fun c c' h => absurd (Subsingleton.elim (α := Unit) c c') h, fun ε p hp => ?_⟩
    · beta_reduce
      rw [graphic_foldLocus]
      rcases Int.units_eq_one_or ε with rfl | rfl
      · rw [if_pos rfl, ← line_inter_frontier]
        congr 1
        ext q
        exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
      · rw [if_neg (by decide : ¬ (-1 : ℤˣ) = 1), Finset.coe_empty, eq_empty_iff_forall_notMem]
        rintro q ⟨⟨-, h⟩, -⟩
        exact absurd h (by decide)
    · have hp' : p ∈ line ∩ frontier (Icc (0 : Fin 2 → ℝ) 1) := hp
      have hw := hsub (mem_tangentConeAt_of_segment_subset
        (convex_line.segment_subset hp'.1 point_mem_line))
      rw [hcone p hp'] at hw
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hw
      have h1 := congrFun ht 1
      simp only [Pi.smul_apply, Pi.single_apply, Fin.isValue, one_ne_zero, if_false, smul_eq_mul,
        mul_zero, Pi.sub_apply] at h1
      have h2 : point (1 / 2) 1 = 1 / 2 := rfl
      rcases apply_one_of_mem_line_inter_frontier hp' with h | h <;> rw [h, h2] at h1 <;>
        norm_num at h1
    · have hp' : p ∈ line ∩ frontier (Icc (0 : Fin 2 → ℝ) 1) := by
        rw [line_inter_frontier]
        beta_reduce at hp
        rcases Int.units_eq_one_or ε with rfl | rfl
        · rwa [if_pos rfl] at hp
        · rw [if_neg (by decide : ¬ (-1 : ℤˣ) = 1)] at hp
          exact absurd hp (Finset.notMem_empty p)
      refine ⟨Pi.single 0 1, fun h => ?_, hcone p hp'⟩
      have := congrFun h 0
      simp at this)

/-- The fold is adapted to the boundary of the square: its graphic is a graphic relative to the
boundary, and the segment and the chambering graph miss the two vertical edges. -/
theorem isBoundaryAdapted (S : Type) [Finite S] : (diagram S).IsBoundaryAdapted := by
  refine ⟨⟨_, relativeGraphic, rfl⟩, disjoint_left.2 ?_⟩
  rintro y (hy | hy) hy'
  · obtain ⟨c, hc⟩ := mem_iUnion.1 hy
    have h0 : y 0 = 1 / 2 := hc.1
    have hy'' : y 0 = 0 ∨ y 0 = 1 := hy'
    rw [h0] at hy''
    norm_num at hy''
  · exact hy

end GenericMap.FoldLine

namespace GenericMap.SwapCharts

open FoldLine

/-! ### Two charts with exchanged sheets -/

/-- The graphic of the square without curves or points. -/
def graphic : Graphic2D (Icc (0 : Fin 2 → ℝ) 1) where
  Curve := Empty
  curve := fun c => c.elim
  foldIndex := fun c => c.elim
  morse := ∅
  morseIndex := fun p => (Finset.notMem_empty _ p.2).elim
  cusp := ∅
  cuspIndex := fun p => (Finset.notMem_empty _ p.2).elim
  subset := by simp
  isPreconnected := fun c => c.elim
  isLocalGraph := fun c => c.elim
  closure_subset := fun c => c.elim
  disjoint := fun c => c.elim
  disjoint_morse_cusp := by simp
  transverse := fun c => c.elim
  no_triple := fun c => (c 0).elim
  morse_model := fun p => (Finset.notMem_empty _ p.2).elim
  cusp_model := fun p => (Finset.notMem_empty _ p.2).elim

theorem graphic_locus : graphic.locus = ∅ := by
  simp [Graphic2D.locus, graphic]

theorem graphic_kindIn (V : Set (Fin 2 → ℝ)) : graphic.kindIn V = .folds 0 := by
  rw [Graphic2D.kindIn, graphic_locus]
  simp [graphic]

/-- The two sheets of a chart, with no fold. -/
def sheets : FoldsSheetData 0 := { S := Bool, T := Fin.elim0, card_T := fun k => k.elim0 }

/-- The exchange of the two sheets. -/
def swap : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩

/-- The sheet data of the square taken twice as a chart: two sheets in each chart, the gluing
of a chart with itself being the identity and the gluing of the two charts exchanging the two
sheets. -/
def sheetData :
    SheetData graphic.locus graphic.kindIn (fun _ : Bool => Icc (0 : Fin 2 → ℝ) 1) :=
  have : PreconnectedSpace ↥(Icc (0 : Fin 2 → ℝ) 1 \ graphic.locus) :=
    Subtype.preconnectedSpace (by
      rw [graphic_locus, sdiff_empty]
      exact (convex_Icc 0 1).isPreconnected)
  { loc := fun _ => .folds sheets
    kind_loc := fun _ => (graphic_kindIn _).symm
    region := fun _ =>
      { toFun := fun _ => Fin.elim0
        invFun := fun _ => .mk ⟨point (1 / 2), point_mem_line.2, by
          rw [graphic_locus]
          exact notMem_empty _⟩
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => funext fun k => k.elim0 }
    glue := fun i j _ => Equiv.sumCongr (cond (xor i j) swap (Equiv.refl Bool))
      (Equiv.refl _)
    cocycle := fun i j k _ _ => Equiv.ext fun x => by
      rcases x with b | t
      · cases i <;> cases j <;> cases k <;> cases b <;> rfl
      · exact t.1.1.elim0 }

/-- The identity is a flag chart at every point. -/
theorem isFlagChartAt_id (b : Fin 3 → ℝ) : IsFlagChartAt id b :=
  { contDiffOn := ⟨univ, Filter.univ_mem, contDiffOn_id⟩
    hasFDerivAt := ⟨ContinuousLinearEquiv.refl ℝ _, hasFDerivAt_id b⟩
    comp_two := fun _ _ h => h
    comp_one := fun _ _ h _ => h
    pos := fun i => by rw [fderiv_id]; simp }

/-- The sheet data of the empty graphic for the cover of the square by itself, twice. -/
def sheetData2D : SheetData2D graphic (fun _ : Bool => Icc (0 : Fin 2 → ℝ) 1) :=
  { toSheetData := sheetData
    isOpen := fun _ => ⟨univ, isOpen_univ, by simp⟩
    iUnion_eq := iUnion_const _
    no_quadruple := fun e => absurd (Fintype.card_le_of_embedding e) (by simp)
    triple := fun e => absurd (Fintype.card_le_of_embedding e) (by simp)
    double := fun i j _ => ⟨by simp [graphic], by
      rw [graphic_locus, inter_empty]
      exact isPreconnected_empty, fun c => c.elim⟩
    contractible := fun _ => (convex_Icc 0 1).contractibleSpace ⟨_, point_mem_line.2⟩
    model := fun _ => ⟨[], by rw [graphic_kindIn]; rfl, 0,
      ⟨⟨fun i => by fin_cases i <;> exact le_rfl, fun i => by fin_cases i <;> exact zero_le_one⟩,
        mem_univ _⟩, id, isFlagChartAt_id 0,
      rfl, contDiffOn_id, injOn_id _, by simp [graphic_locus, prism], fun _ => by
        simp [Graphic2D.foldLocus, graphic, prism]⟩
    arcs := { wall := fun _ a => Empty.elim a, lower_side := fun _ a => Empty.elim a,
              upper_side := fun _ a => Empty.elim a, glue_incl := fun _ _ a => Empty.elim a
              wall_injOn := fun _ x => x.1.elim } }

/-- The planar diagram of the square with the empty graphic, no chambering graph, two sheets,
and the square taken twice as a chart, the two charts naming the two sheets in opposite
orders. -/
def diagram : PlanarDiagram (Icc (0 : Fin 2 → ℝ) 1) where
  graphic := graphic
  chambering := emptyChambering graphic
  ι := Bool
  cover := fun _ => Icc 0 1
  sheetData := sheetData2D
  isConstantOn := ChamberingGraph.IsSubordinate.isConstantOn (Γ := emptyChambering graphic) (by
    rintro C ⟨x, -, rfl⟩
    exact ⟨true, (connectedComponentIn_subset _ _).trans sdiff_subset⟩)
    sheetData2D.toSheetData
  isBounded := by
    rw [graphic_locus]
    exact Bornology.isBounded_empty

/-- The overlap of the two charts, the square: its one component. -/
def overlap (i j : Bool) :
    ConnectedComponents ↥((diagram.cover i ∩ diagram.cover j) \ diagram.graphic.locus) :=
  .mk ⟨point (1 / 2), ⟨point_mem_line.2, point_mem_line.2⟩, by
    rw [show diagram.graphic.locus = ∅ from graphic_locus]
    exact notMem_empty _⟩

/-- The sheet `b` of the chart `i`, over the overlap with the chart `j`. -/
def sheet (i j : Bool) (b : Bool) :
    (diagram.sheetData.loc i).Sheets (diagram.sheetData.region i
      (componentsIncl (sdiff_subset_sdiff_left inter_subset_left) (overlap i j))) :=
  .inl b

/-- The sign `ρ i b` on the sheet `b` of the chart `i`. -/
def sign (ρ : Bool → Bool → ℤˣ) (i : diagram.ι) (r : (diagram.sheetData.loc i).Region) :
    (diagram.sheetData.loc i).Sheets r → ℤˣ :=
  Sum.elim (ρ i) fun t => t.1.1.elim0

variable (ρ : Bool → Bool → ℤˣ)

/-- The gluing keeps the signs, when the sheet `b` of the first chart and the sheet `!b` of the
second one have the same sign. -/
theorem sign_glue (h : ∀ b, ρ true (!b) = ρ false b) (i j : diagram.ι) (c) (s) :
    sign ρ j _ (diagram.sheetData.glue i j c s) = sign ρ i _ s := by
  rcases s with b | t
  · cases i <;> cases j
    · rfl
    · exact h b
    · exact (h (!(b : Bool))).symm.trans (congrArg (ρ true) (Bool.not_not b))
    · rfl
  · exact t.1.1.elim0

/-- The charts have no wall. -/
theorem sign_incl (i : diagram.ι) (w : (diagram.sheetData.loc i).Wall)
    (s : (diagram.sheetData.loc i).Sheets ((diagram.sheetData.loc i).lower w)) :
    sign ρ i _ ((diagram.sheetData.loc i).incl w s) = sign ρ i _ s := by
  obtain ⟨k, -⟩ := w
  exact k.elim0

/-- The charts have no wall. -/
theorem sign_fold (i : diagram.ι) (w : (diagram.sheetData.loc i).Wall)
    (t t' : (diagram.sheetData.loc i).Sheets ((diagram.sheetData.loc i).upper w))
    (_ : t ∉ range ((diagram.sheetData.loc i).incl w))
    (_ : t' ∉ range ((diagram.sheetData.loc i).incl w)) (_ : t ≠ t') :
    sign ρ i _ t ≠ sign ρ i _ t' := by
  obtain ⟨k, -⟩ := w
  exact k.elim0

end GenericMap.SwapCharts

end
