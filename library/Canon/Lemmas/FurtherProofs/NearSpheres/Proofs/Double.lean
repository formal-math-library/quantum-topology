/-
Two copies of a space without a ball, glued along its sphere.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# The double along the sphere of a ball

In a space with an open copy of three-space, two copies of the complement of the open unit ball are
glued along the unit sphere.  The double is the set of the points of the product with the line whose
height is, up to its sign, the distance from the ball, cut off at one; so it is Hausdorff, and it is
compact, connected and locally homeomorphic to three-space when the given space is.

## Main definitions

* `FurtherProofs.NearSpheres.Double β`: the double.
* `FurtherProofs.NearSpheres.sheet β hσ`: its two halves.

## Main results

* `FurtherProofs.NearSpheres.exists_chart_double`, `compactSpace_double`, `connectedSpace_double`
-/

open Set Metric Function Topology

noncomputable section

namespace FurtherProofs.NearSpheres

variable {X : Type*} [TopologicalSpace X] {β : EuclideanSpace ℝ (Fin 3) → X}

/-- The distance from the unit ball in an open copy of space, cut off at one, and one elsewhere. -/
def rim (β : EuclideanSpace ℝ (Fin 3) → X) (x : X) : ℝ := by
  classical exact if x ∈ range β then min (‖invFun β x‖ - 1) 1 else 1

omit [TopologicalSpace X] in
/-- The function in the copy of space. -/
theorem rim_apply (hβ : Injective β) (y : EuclideanSpace ℝ (Fin 3)) :
    rim β (β y) = min (‖y‖ - 1) 1 := by
  rw [rim, if_pos (mem_range_self y), leftInverse_invFun hβ]

omit [TopologicalSpace X] in
/-- The function is one off the copy of space. -/
theorem rim_of_notMem {x : X} (hx : x ∉ range β) : rim β x = 1 :=
  if_neg hx

omit [TopologicalSpace X] in
/-- The function is at most one. -/
theorem rim_le_one (x : X) : rim β x ≤ 1 := by
  unfold rim
  split_ifs
  exacts [min_le_right _ _, le_rfl]

/-- The function is continuous. -/
theorem continuous_rim [T2Space X] (hβ : IsOpenEmbedding β) : Continuous (rim β) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range β
  · obtain ⟨y, rfl⟩ := hx
    rw [← hβ.continuousAt_iff, show rim β ∘ β = fun y => min (‖y‖ - 1) 1 from
      funext (rim_apply hβ.injective)]
    fun_prop
  · have hc : IsClosed (β '' closedBall 0 2) :=
      ((isCompact_closedBall _ _).image hβ.continuous).isClosed
    refine continuousAt_const.congr (Filter.eventually_of_mem (hc.isOpen_compl.mem_nhds
      fun h => hx (image_subset_range _ _ h)) fun z hz => (?_ : 1 = rim β z))
    by_cases hz' : z ∈ range β
    · obtain ⟨y, rfl⟩ := hz'
      rw [rim_apply hβ.injective, min_eq_right]
      have : 2 < ‖y‖ := not_le.1 fun h => hz (mem_image_of_mem β (mem_closedBall_zero_iff.2 h))
      linarith
    · rw [rim_of_notMem hz']

/-- Two copies of the space without the unit ball, glued along its sphere. -/
abbrev Double (β : EuclideanSpace ℝ (Fin 3) → X) : Type _ := {q : X × ℝ // |q.2| = rim β q.1}

/-- The double of a compact space is compact. -/
theorem compactSpace_double [T2Space X] [CompactSpace X] (hβ : IsOpenEmbedding β) :
    CompactSpace (Double β) := by
  refine isCompact_iff_compactSpace.1 ((isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ))
    (b := 1))).of_isClosed_subset (isClosed_eq continuous_snd.abs
      ((continuous_rim hβ).comp continuous_fst)) fun q hq => ⟨mem_univ _, abs_le.1 ?_⟩)
  exact (hq : |q.2| = _) ▸ rim_le_one _

/-- A copy of the space without the ball in the double. -/
def sheet (β : EuclideanSpace ℝ (Fin 3) → X) {σ : ℝ} (hσ : |σ| = 1) (x : {x // 0 ≤ rim β x}) :
    Double β :=
  ⟨(x, σ * rim β x), by rw [abs_mul, hσ, one_mul, abs_of_nonneg x.2]⟩

omit [TopologicalSpace X] in
/-- Every point of the double lies in a copy. -/
theorem exists_sheet_eq (q : Double β) :
    ∃ (σ : ℝ) (hσ : |σ| = 1) (x : {x // 0 ≤ rim β x}), sheet β hσ x = q := by
  have h : 0 ≤ rim β q.1.1 := q.2 ▸ abs_nonneg _
  rcases le_total 0 q.1.2 with h0 | h0
  · refine ⟨1, abs_one, ⟨q.1.1, h⟩, Subtype.ext (Prod.ext rfl ?_)⟩
    simp [sheet, ← q.2, abs_of_nonneg h0]
  · refine ⟨-1, by simp, ⟨q.1.1, h⟩, Subtype.ext (Prod.ext rfl ?_)⟩
    simp [sheet, ← q.2, abs_of_nonpos h0]

/-- A copy is continuous. -/
theorem continuous_sheet [T2Space X] (hβ : IsOpenEmbedding β) {σ : ℝ} (hσ : |σ| = 1) :
    Continuous (sheet β hσ) :=
  (continuous_subtype_val.prodMk (continuous_const.mul
    ((continuous_rim hβ).comp continuous_subtype_val))).subtype_mk _

/-- A copy without its sphere is open in the double. -/
theorem isOpenEmbedding_sheet [T2Space X] (hβ : IsOpenEmbedding β) {σ : ℝ} (hσ : |σ| = 1) :
    IsOpenEmbedding fun x : {x // 0 < rim β x} => sheet β hσ ⟨x, x.2.le⟩ := by
  have hc : Continuous fun x : {x // 0 < rim β x} => sheet β hσ ⟨x, x.2.le⟩ :=
    (continuous_sheet hβ hσ).comp (continuous_subtype_val.subtype_mk _)
  refine ⟨IsEmbedding.of_comp hc (continuous_fst.comp continuous_subtype_val)
    (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : {x // 0 < rim β x} → X)), ?_⟩
  have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have : range (fun x : {x // 0 < rim β x} => sheet β hσ ⟨x, x.2.le⟩) = {q | 0 < σ * q.1.2} := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      show 0 < σ * (σ * rim β x)
      rw [← mul_assoc, hσσ, one_mul]
      exact x.2
    · intro (hq : 0 < σ * q.1.2)
      have h : rim β q.1.1 = σ * q.1.2 := by
        rw [← q.2, ← one_mul |q.1.2|, ← hσ, ← abs_mul, abs_of_pos hq]
      refine ⟨⟨q.1.1, h ▸ hq⟩, Subtype.ext (Prod.ext rfl ?_)⟩
      show σ * rim β q.1.1 = _
      rw [h, ← mul_assoc, hσσ, one_mul]
  rw [this]
  exact isOpen_lt continuous_const
    (continuous_const.mul (continuous_snd.comp continuous_subtype_val))

/-- The band about the sphere of the double, with its edges. -/
private def band (hβ : Injective β) (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
    Icc (-(1 / 2) : ℝ) (1 / 2)) : Double β :=
  ⟨(β ((1 + |(p.2 : ℝ)|) • (p.1 : EuclideanSpace ℝ (Fin 3))), p.2), by
    have h : |(p.2 : ℝ)| ≤ 1 / 2 := abs_le.2 p.2.2
    rw [rim_apply hβ, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (by positivity), add_sub_cancel_left, min_eq_left (by linarith)]⟩

/-- The open band is a neighbourhood of the sphere. -/
private theorem range_band (hβ : IsOpenEmbedding β) :
    (range fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioo (-(1 / 2) : ℝ) (1 / 2) =>
      band hβ.injective (p.1, inclusion Ioo_subset_Icc_self p.2)) = {q | |q.1.2| < 1 / 2} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact abs_lt.2 p.2.2
  · intro (hq : |q.1.2| < 1 / 2)
    have hr : rim β q.1.1 < 1 := q.2 ▸ hq.trans (by norm_num)
    obtain ⟨y, hy⟩ : q.1.1 ∈ range β := by
      by_contra h
      exact hr.ne (rim_of_notMem h)
    have hn : ‖y‖ = 1 + |q.1.2| := by
      rw [q.2]
      rw [← hy, rim_apply hβ.injective] at hr ⊢
      rw [min_eq_left ((min_lt_iff.1 hr).resolve_right (lt_irrefl _)).le]
      ring
    have hn0 : 0 < 1 + |q.1.2| := by positivity
    refine ⟨(⟨(1 + |q.1.2|)⁻¹ • y, ?_⟩, ⟨q.1.2, abs_lt.1 hq⟩), Subtype.ext (Prod.ext ?_ rfl)⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hn0.le, hn,
        inv_mul_cancel₀ hn0.ne']
    · show β ((1 + |q.1.2|) • (1 + |q.1.2|)⁻¹ • y) = _
      rw [smul_inv_smul₀ hn0.ne', hy]

/-- The open band is openly embedded. -/
private theorem isOpenEmbedding_band [T2Space X] (hβ : IsOpenEmbedding β) :
    IsOpenEmbedding fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioo (-(1 / 2) : ℝ) (1 / 2) =>
      band hβ.injective (p.1, inclusion Ioo_subset_Icc_self p.2) := by
  have hc : Continuous (band hβ.injective) := by
    refine ((hβ.continuous.comp ?_).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    fun_prop
  have hi : Injective (band hβ.injective) := fun p p' h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
    have h2 : (p.2 : ℝ) = p'.2 := h2
    have h1 := hβ.injective h1
    rw [h2] at h1
    exact Prod.ext (Subtype.ext (smul_right_injective _ (by positivity) h1)) (Subtype.ext h2)
  refine ⟨(hc.isClosedEmbedding hi).isEmbedding.comp
    (IsEmbedding.id.prodMap (IsEmbedding.inclusion Ioo_subset_Icc_self)), ?_⟩
  rw [range_band hβ]
  exact isOpen_lt (continuous_snd.comp continuous_subtype_val).abs continuous_const

/-- Polar coordinates of space, with an open copy of the line in the half-line. -/
theorem isOpenEmbedding_polar {f : ℝ → ℝ} (hf : IsOpenEmbedding f) (h0 : ∀ t, 0 < f t) :
    IsOpenEmbedding fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
      f p.2 • (p.1 : EuclideanSpace ℝ (Fin 3)) :=
  isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm.isOpenEmbedding.comp
      (IsOpenEmbedding.id.prodMap (IsOpenEmbedding.of_comp (fun t => (⟨f t, h0 t⟩ : Ioi (0 : ℝ)))
        isOpen_Ioi.isOpenEmbedding_subtypeVal hf)))

/-- The exponential function is an open embedding. -/
theorem isOpenEmbedding_exp : IsOpenEmbedding Real.exp :=
  isOpen_Ioi.isOpenEmbedding_subtypeVal.comp Real.expOrderIso.toHomeomorph.isOpenEmbedding

/-- An openly embedded space with charts gives charts. -/
private theorem exists_chart_of_isOpenEmbedding {V N E : Type*} [TopologicalSpace V]
    [TopologicalSpace N] [TopologicalSpace E] {i : V → N} (hi : IsOpenEmbedding i) {v : V}
    {φ : OpenPartialHomeomorph V E} (hv : v ∈ φ.source) :
    ∃ ψ : OpenPartialHomeomorph N E, i v ∈ ψ.source := by
  have : Nonempty V := ⟨v⟩
  refine ⟨(hi.toOpenPartialHomeomorph i).symm.trans φ, ?_, ?_⟩
  · exact (hi.toOpenPartialHomeomorph_target i).ge (mem_range_self v)
  · show (hi.toOpenPartialHomeomorph i).symm (i v) ∈ φ.source
    rwa [hi.toOpenPartialHomeomorph_left_inv]

/-- **The double is a manifold.** -/
theorem exists_chart_double [T2Space X] (hβ : IsOpenEmbedding β)
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), x ∈ φ.source)
    (q : Double β) :
    ∃ φ : OpenPartialHomeomorph (Double β) (EuclideanSpace ℝ (Fin 3)), q ∈ φ.source := by
  by_cases h0 : q.1.2 = 0
  · obtain ⟨p, rfl⟩ := (range_band hβ).ge (show |q.1.2| < 1 / 2 by rw [h0]; norm_num)
    have hP : IsOpenEmbedding fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Ioo (-(1 / 2) : ℝ) (1 / 2) => Real.exp p.2 • (p.1 : EuclideanSpace ℝ (Fin 3)) :=
      (isOpenEmbedding_polar isOpenEmbedding_exp Real.exp_pos).comp
        (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
    have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioo (-(1 / 2) : ℝ) (1 / 2)) := ⟨p⟩
    exact exists_chart_of_isOpenEmbedding (isOpenEmbedding_band hβ)
      (φ := hP.toOpenPartialHomeomorph _) (mem_univ p)
  · obtain ⟨σ, hσ, x, rfl⟩ := exists_sheet_eq q
    have hx : 0 < rim β x := x.2.lt_of_ne fun h => h0 (by simp [sheet, ← h])
    obtain ⟨φ, hφ⟩ := hX x
    have : Nonempty {x // 0 < rim β x} := ⟨⟨x, hx⟩⟩
    have hV : IsOpenEmbedding (Subtype.val : {x // 0 < rim β x} → X) :=
      (isOpen_lt continuous_const (continuous_rim hβ)).isOpenEmbedding_subtypeVal
    exact exists_chart_of_isOpenEmbedding (isOpenEmbedding_sheet hβ hσ) (v := ⟨x, hx⟩)
      (φ := (hV.toOpenPartialHomeomorph _).trans φ) ⟨mem_univ _, hφ⟩

/-- **The double of a connected space is connected.** -/
theorem connectedSpace_double [T2Space X] [ConnectedSpace X] (hβ : IsOpenEmbedding β) :
    ConnectedSpace (Double β) := by
  have hs : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  obtain ⟨u₀⟩ := hs.toNonempty
  let s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Double β := fun u =>
    band hβ.injective (u, inclusion Ioo_subset_Icc_self ⟨0, by norm_num⟩)
  have hsc : Continuous s :=
    (isOpenEmbedding_band hβ).continuous.comp (continuous_id.prodMk continuous_const)
  have hs0 : ∀ u, (s u).1.2 = 0 := fun u => rfl
  have : Nonempty (Double β) := ⟨s u₀⟩
  refine { preconnectedSpace_of_forall_constant fun f hf => ?_ with toNonempty := this }
  have key : ∀ q, f q = f (s u₀) := by
    intro q
    obtain ⟨σ, hσ, x₀, rfl⟩ := exists_sheet_eq q
    -- points of the sphere
    have hz : ∀ x : {x // 0 ≤ rim β x}, rim β x = 0 → f (sheet β hσ x) = f (s u₀) := fun x hx => by
      obtain ⟨y, hy⟩ : (x : X) ∈ range β := by
        by_contra h
        exact one_ne_zero ((rim_of_notMem h).symm.trans hx)
      have hn : ‖y‖ = 1 := by
        rw [← hy, rim_apply hβ.injective] at hx
        rcases min_choice (‖y‖ - 1) 1 with h | h <;> linarith
      have : sheet β hσ x = s ⟨y, mem_sphere_zero_iff_norm.2 hn⟩ :=
        Subtype.ext (Prod.ext (by simp [sheet, s, band, hy]) (by simp [sheet, s, band, hx]))
      rw [this]
      exact PreconnectedSpace.constant inferInstance (hf.comp hsc)
    let T : Set {x // 0 ≤ rim β x} := {x | f (sheet β hσ x) ≠ f (s u₀)}
    have hT : IsClopen (Subtype.val '' T) := by
      have hfs := hf.comp (continuous_sheet hβ hσ)
      refine ⟨(isClosed_le continuous_const (continuous_rim hβ)).isClosedEmbedding_subtypeVal
        |>.isClosedMap _ ((isClosed_discrete {f (s u₀)}ᶜ).preimage hfs), ?_⟩
      have : Subtype.val '' T = Subtype.val ''
          {x : {x // 0 < rim β x} | f (sheet β hσ ⟨x, x.2.le⟩) ≠ f (s u₀)} := by
        ext x
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨⟨x, x.2.lt_of_ne fun h => hx (hz x h.symm)⟩, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨⟨x, x.2.le⟩, hx, rfl⟩
      rw [this]
      exact (isOpen_lt continuous_const (continuous_rim hβ)).isOpenEmbedding_subtypeVal.isOpenMap _
        ((isOpen_discrete {f (s u₀)}ᶜ).preimage
          (hf.comp (isOpenEmbedding_sheet hβ hσ).continuous))
    rcases isClopen_iff.1 hT with h' | h'
    · by_contra hq
      exact (h'.subset ⟨_, hq, rfl⟩).elim
    · obtain ⟨x, hx, hxs⟩ := h'.ge (mem_univ (s u₀).1.1)
      exact absurd (hz x (by rw [hxs, ← (s u₀).2, hs0, abs_zero])) hx
  exact fun x y => (key x).trans (key y).symm

end FurtherProofs.NearSpheres

end
