/-
The change between two side patches at a common sheet.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.SheetChart

/-!
# Changes of side patches

On the overlap of two side patches the change of coordinates preserves the models, and near a
common point of two sheet charts it carries the closed sheet onto the closed sheet.

## Main definitions

* `FurtherTheory.RegionGleam.sideTransition`: the change of coordinates.
* `FurtherTheory.RegionGleam.overlap`: where it is used.

## Main results

* `FurtherTheory.RegionGleam.IsSidePatch.transition_spec`: the models and the inverse.
* `FurtherTheory.RegionGleam.IsSheetChart.eventually_inSheet`: the sheet goes to the sheet.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

/-- The point of four-space lies in the model. -/
def InModel (κ : Fin 3) (q : Fin 4 → ℝ) : Prop :=
  q 3 = 0 ∧ spacePart q ∈ sideModel κ

/-- The point of four-space lies in the closed sheet of the model. -/
def InSheet (κ : Fin 3) (q : Fin 4 → ℝ) : Prop :=
  q 2 = 0 ∧ q 3 = 0 ∧ sideFun κ (planeCoord q) = 0

/-- A point of the sheet is the point over its plane point. -/
theorem InSheet.eq_sheetPoint {κ : Fin 3} {q : Fin 4 → ℝ} (h : InSheet κ q) :
    q = sheetPoint (planeCoord q) := by
  ext i
  fin_cases i <;> simp [sheetPoint, planeCoord, h.1, h.2.1]

/-- The points over the closed sheet are in it. -/
theorem inSheet_sheetPoint {κ : Fin 3} {u : ℂ} (h : sideFun κ u = 0) :
    InSheet κ (sheetPoint u) :=
  ⟨rfl, rfl, h⟩

/-- A point of the model lies in its sheet exactly when its function vanishes, unless it is off
the centre on the sheet between the others. -/
theorem InModel.inSheet {κ : Fin 3} {q : Fin 4 → ℝ} (h : InModel κ q)
    (hφ : sideFun κ (planeCoord q) = 0) : InSheet κ q := by
  obtain ⟨h3, h | ⟨hκ, -, h⟩⟩ := h
  · rw [planePart_spacePart, hφ, neg_zero] at h
    exact ⟨abs_eq_zero.1 h, h3, hφ⟩
  · have h0 : |q 2| ≤ -2 * q 0 := h
    rcases (sideFun_eq_zero_iff _ _).1 hφ with e | ⟨e, -⟩ | ⟨-, h1, -⟩
    · exact absurd (hκ.symm.trans e) (by decide)
    · exact absurd (hκ.symm.trans e) (by decide)
    · have h1' : 0 ≤ q 0 := h1
      exact ⟨abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _)), h3, hφ⟩

/-- The change of coordinates from one cube to another. -/
def sideTransition {E : Type*} (g g' : (Fin 4 → ℝ) → E) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  cubeCoord g' (g q)

/-- The coordinates of the overlap of two patches. -/
def overlap {E : Type*} (g : (Fin 4 → ℝ) → E) (O O' : Set E) : Set (Fin 4 → ℝ) :=
  ball 0 1 ∩ g ⁻¹' (O ∩ O')

/-- A point of the open cube is in the cube. -/
theorem mem_cube_of_mem_overlap {E : Type*} {g : (Fin 4 → ℝ) → E} {O O' : Set E}
    {q : Fin 4 → ℝ} (hq : q ∈ overlap g O O') : q ∈ Icc (-1 : Fin 4 → ℝ) 1 :=
  closedBall_zero_one_eq ▸ ball_subset_closedBall hq.1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E}
  {g g' : (Fin 4 → ℝ) → E} {κ κ' : Fin 3} {O O' : Set E} {q : Fin 4 → ℝ}

namespace IsSidePatch

/-- The overlap is open. -/
theorem isOpen_overlap (h : IsSidePatch ω X g κ O) (h' : IsSidePatch ω X g' κ' O') :
    IsOpen (overlap g O O') :=
  (h.isPositive.1.continuousOn.mono (closedBall_zero_one_eq ▸ ball_subset_closedBall))
    |>.isOpen_inter_preimage isOpen_ball (h.isOpen.inter h'.isOpen)

/-- The change of coordinates: inverse, models and range. -/
theorem transition_spec (h : IsSidePatch ω X g κ O) (h' : IsSidePatch ω X g' κ' O')
    (hq : q ∈ overlap g O O') :
    g' (sideTransition g g' q) = g q ∧ sideTransition g g' q ∈ overlap g' O' O ∧
      sideTransition g' g (sideTransition g g' q) = q ∧
        (InModel κ q ↔ InModel κ' (sideTransition g g' q)) := by
  have hqc := mem_cube_of_mem_overlap hq
  obtain ⟨h1, h2, h3⟩ :=
    h'.coord_spec ⟨hq.2.2, h.image_subset (mem_image_of_mem g hqc)⟩
  refine ⟨h1, ⟨mem_ball_zero_iff.2 (h2.trans_lt (by norm_num)), ?_⟩, ?_, ?_⟩
  · show g' (sideTransition g g' q) ∈ O' ∩ O
    rw [sideTransition, h1]
    exact ⟨hq.2.2, hq.2.1⟩
  · rw [sideTransition, sideTransition, h1, h.coord_apply hqc]
  · exact (h.mem_iff q hqc).symm.trans ((Iff.of_eq (by rw [sideTransition, h1])).trans
      (h'.mem_iff _ h3))

/-- The change of coordinates is continuous. -/
theorem continuousOn_transition (h : IsSidePatch ω X g κ O) (h' : IsSidePatch ω X g' κ' O') :
    ContinuousOn (sideTransition g g') (overlap g O O') :=
  h'.continuousOn_coord.comp
    (h.isPositive.1.continuousOn.mono fun _ hq => mem_cube_of_mem_overlap hq) fun _ hq =>
      h'.inter_subset_image ⟨hq.2.2,
        h.image_subset (mem_image_of_mem g (mem_cube_of_mem_overlap hq))⟩

/-- A property that holds near the image holds near the point. -/
theorem eventually_comp (h : IsSidePatch ω X g κ O) (h' : IsSidePatch ω X g' κ' O')
    (hq : q ∈ overlap g O O') {p : (Fin 4 → ℝ) → Prop}
    (hp : ∀ᶠ x in 𝓝 (sideTransition g g' q), p x) :
    ∀ᶠ x in 𝓝 q, p (sideTransition g g' x) :=
  ((h.continuousOn_transition h').continuousAt ((h.isOpen_overlap h').mem_nhds hq)).eventually hp

end IsSidePatch

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x₀ : E}
  {C : SimplicialComplex ℝ V} {f : V → E} {N N' : Set V} {z : V}

namespace IsSheetChart

/-- At a common point of two sheet charts the change takes the one coordinate to the other. -/
theorem transition_param (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N') (hz : z ∈ N) (hz' : z ∈ N') :
    sheetPoint (sheetParam g f z) ∈ overlap g O O' ∧
      sideTransition g g' (sheetPoint (sheetParam g f z)) = sheetPoint (sheetParam g' f z) := by
  obtain ⟨-, hg, -, hn⟩ := hc.param_spec hz
  refine ⟨⟨mem_ball_zero_iff.2 (hn.trans_lt (by norm_num)), ?_⟩, ?_⟩
  · show g _ ∈ O ∩ O'
    rw [hg]
    exact ⟨(hc.mem z hz).1.1, (hc'.mem z hz').1.1⟩
  · rw [sideTransition, hg, (hc'.param_spec hz').1]

/-- Near a common point the change carries the closed sheet into the closed sheet. -/
theorem eventually_inSheet [DecidableEq V] [FiniteDimensional ℝ V]
    (hc : IsSheetChart ω X C f g κ O N) (hc' : IsSheetChart ω X C f g' κ' O' N')
    (h : IsCutSurface X (regionAt X x₀) C f) (hz : z ∈ N) (hz' : z ∈ N') :
    ∀ᶠ q in 𝓝 (sheetPoint (sheetParam g f z)),
      InSheet κ q → InSheet κ' (sideTransition g g' q) := by
  obtain ⟨r, hr, hcov⟩ := hc.exists_preimage h hz (hc'.mem_nhds z hz')
  filter_upwards [continuous_planeCoord.continuousAt.preimage_mem_nhds
    (ball_mem_nhds (planeCoord (sheetPoint (sheetParam g f z))) hr)] with q hq hS
  obtain ⟨w, ⟨hwN, hwN'⟩, hw⟩ := hcov _ hq hS.2.2
  rw [hS.eq_sheetPoint, ← hw, (hc.transition_param hc' hwN hwN').2]
  exact inSheet_sheetPoint (hc'.param_spec hwN').2.2.1

/-- Near a common point the closed sheets correspond. -/
theorem eventually_inSheet_iff [DecidableEq V] [FiniteDimensional ℝ V]
    (hc : IsSheetChart ω X C f g κ O N) (hc' : IsSheetChart ω X C f g' κ' O' N')
    (h : IsCutSurface X (regionAt X x₀) C f) (hz : z ∈ N) (hz' : z ∈ N') :
    ∀ᶠ q in 𝓝 (sheetPoint (sheetParam g f z)), q ∈ overlap g O O' ∧
      (InSheet κ q ↔ InSheet κ' (sideTransition g g' q)) := by
  obtain ⟨hm, he⟩ := hc.transition_param hc' hz hz'
  filter_upwards [(hc.patch.isOpen_overlap hc'.patch).mem_nhds hm,
    hc.eventually_inSheet hc' h hz hz',
    hc.patch.eventually_comp hc'.patch hm (he ▸ hc'.eventually_inSheet hc h hz' hz :
      ∀ᶠ x in 𝓝 (sideTransition g g' (sheetPoint (sheetParam g f z))),
        InSheet κ' x → InSheet κ (sideTransition g' g x))] with q hq h1 h2
  exact ⟨hq, h1, fun hS => (hc.patch.transition_spec hc'.patch hq).2.2.1 ▸ h2 hS⟩

end IsSheetChart

end FurtherTheory.RegionGleam

end
