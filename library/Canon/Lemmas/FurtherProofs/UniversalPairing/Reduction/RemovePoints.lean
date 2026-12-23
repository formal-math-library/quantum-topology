/-
Removing finitely many points of a three-manifold with boundary.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.PathValue
import Canon.Lemmas.Topology.ConvexPuncture
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Closed paths off finitely many points

A closed path in a three-manifold which is contractible there is contractible off any finite set
that it misses.  The points may lie on the boundary.  A point is called removable if it has small
neighbourhoods which are simply connected, also without the point; the points of a half-space of
dimension three are removable.

## Main results

* `UniversalPairing.isRemovable`: the points of a three-manifold are removable.
* `UniversalPairing.homotopic_refl_of_compl_finite`: contractible paths off finitely many points.
-/

open Set Topology Metric Function
open scoped Manifold

noncomputable section

namespace UniversalPairing

/-- A continuous map carries contractible closed paths to contractible ones. -/
theorem homotopic_refl_of_apply_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X → Y} (hg : Continuous g) {x : X} {γ : Path x x} (h : γ.Homotopic (Path.refl x)) {y : Y}
    {δ : Path y y} (hδ : ∀ t, δ t = g (γ t)) : δ.Homotopic (Path.refl y) := by
  obtain rfl : y = g x := by simpa using hδ 0
  rw [show δ = γ.map hg from Path.ext (funext hδ)]
  exact h.map ⟨g, hg⟩

/-- The point has small neighbourhoods which are simply connected, also without the point. -/
def IsRemovable {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsSimplyConnected V ∧ IsSimplyConnected (V \ {x})

/-- Being removable is a property of small neighbourhoods. -/
theorem isRemovable_apply_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {e : X → Y}
    (he : IsOpenEmbedding e) {x : X} : IsRemovable (e x) ↔ IsRemovable x := by
  constructor
  · intro h U hU
    obtain ⟨V, hVU, hV, hxV, h1, h2⟩ := h (e '' U) (he.image_mem_nhds.2 hU)
    have hi : e '' (e ⁻¹' V) = V :=
      image_preimage_eq_of_subset (hVU.trans (image_subset_range e U))
    refine ⟨e ⁻¹' V, fun y hy => ?_, hV.preimage he.continuous, hxV, ?_, ?_⟩
    · obtain ⟨z, hz, h⟩ := hVU hy
      exact he.injective h ▸ hz
    · rwa [← he.isEmbedding.isSimplyConnected_image, hi]
    · rwa [← he.isEmbedding.isSimplyConnected_image, image_sdiff he.injective, hi, image_singleton]
  · intro h U hU
    obtain ⟨V, hVU, hV, hxV, h1, h2⟩ := h (e ⁻¹' U) (he.continuous.continuousAt hU)
    refine ⟨e '' V, image_subset_iff.2 hVU, he.isOpenMap V hV, mem_image_of_mem e hxV, ?_, ?_⟩
    · rwa [he.isEmbedding.isSimplyConnected_image]
    · rwa [← image_singleton, ← image_sdiff he.injective, he.isEmbedding.isSimplyConnected_image]

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem isRemovable_halfSpace (x : EuclideanHalfSpace 3) : IsRemovable x := by
  intro U hU
  have hv : IsEmbedding (Subtype.val : EuclideanHalfSpace 3 → E3) := .subtypeVal
  rw [hv.nhds_eq_comap] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
  have himg : ∀ B : Set E3, Subtype.val '' (Subtype.val ⁻¹' B : Set (EuclideanHalfSpace 3)) =
      B ∩ {y | 0 ≤ y 0} := fun B => by
    rw [image_preimage_eq_inter_range]
    exact congrArg _ (range_euclideanHalfSpace 3)
  have hsimp : ∀ {B : Set E3}, Convex ℝ B → B.Nonempty → IsSimplyConnected B := fun hB hne => by
    have := hB.contractibleSpace hne
    exact SimplyConnectedSpace.ofContractible _
  rcases (show 0 ≤ x.1 0 from x.2).eq_or_lt' with h0 | h0
  · -- a boundary point
    have hmem : x.1 ∈ ball x.1 ε ∩ {y | 0 ≤ y 0} := ⟨mem_ball_self hε, x.2⟩
    have hconv : Convex ℝ (ball x.1 ε ∩ {y : E3 | 0 ≤ y 0}) :=
      (convex_ball _ _).inter EuclideanHalfSpace.convex
    refine ⟨Subtype.val ⁻¹' ball x.1 ε, (preimage_mono hεW).trans hWU,
      isOpen_ball.preimage hv.continuous, mem_ball_self hε, ?_, ?_⟩
    · rw [← hv.isSimplyConnected_image, himg]
      exact hsimp hconv ⟨_, hmem⟩
    · rw [← hv.isSimplyConnected_image, image_sdiff hv.injective, himg, image_singleton]
      let c : E3 := x.1 + (ε / 2) • EuclideanSpace.single 0 1
      have hc0 : c 0 = ε / 2 := by simp [c, h0]
      have hc : c ∈ ball x.1 ε ∩ {y : E3 | 0 ≤ y 0} := by
        refine ⟨?_, show 0 ≤ c 0 by rw [hc0]; positivity⟩
        rw [mem_ball_iff_norm, show c - x.1 = (ε / 2) • EuclideanSpace.single 0 1 from
          add_sub_cancel_left _ _, norm_smul, PiLp.norm_single, norm_one, mul_one,
          Real.norm_of_nonneg (half_pos hε).le]
        exact half_lt_self hε
      have hstar : StarConvex ℝ c ((ball x.1 ε ∩ {y : E3 | 0 ≤ y 0}) \ {x.1}) := by
        rintro y ⟨hy, hyx⟩ a b ha hb hab
        refine ⟨hconv hc hy ha hb hab, fun h => hyx ?_⟩
        have h1 : a * (ε / 2) + b * y 0 = 0 := by
          have := congrArg (fun z : E3 => z 0) (mem_singleton_iff.1 h)
          simpa [hc0, h0] using this
        have h2 : 0 ≤ b * y 0 := mul_nonneg hb hy.2
        obtain rfl : a = 0 := by
          by_contra hne
          have := mul_pos (ha.lt_of_ne' hne) (half_pos hε)
          linarith
        obtain rfl : b = 1 := by linarith
        simpa using h
      have := hstar.contractibleSpace ⟨c, hc, fun h => by
        have := congrArg (fun z : E3 => z 0) (mem_singleton_iff.1 h)
        simp only [hc0, h0] at this
        linarith⟩
      exact SimplyConnectedSpace.ofContractible _
  · -- an interior point
    set δ := min ε (x.1 0) with hδ
    have hδ0 : 0 < δ := lt_min hε h0
    have hsub : ball x.1 δ ∩ {y : E3 | 0 ≤ y 0} = ball x.1 δ := by
      refine inter_eq_left.2 fun y hy => ?_
      have h1 : |y 0 - x.1 0| ≤ ‖y - x.1‖ := by
        simpa using PiLp.norm_apply_le (y - x.1) 0
      have h2 := (h1.trans_lt (mem_ball_iff_norm.1 hy)).trans_le (min_le_right ε (x.1 0))
      show 0 ≤ y 0
      linarith [neg_abs_le (y 0 - x.1 0)]
    refine ⟨Subtype.val ⁻¹' ball x.1 δ,
      (preimage_mono ((ball_subset_ball (min_le_left _ _)).trans hεW)).trans hWU,
      isOpen_ball.preimage hv.continuous, mem_ball_self hδ0, ?_, ?_⟩
    · rw [← hv.isSimplyConnected_image, himg, hsub]
      exact hsimp (convex_ball _ _) ⟨_, mem_ball_self hδ0⟩
    · rw [← hv.isSimplyConnected_image, image_sdiff hv.injective, himg, hsub, image_singleton]
      exact (convex_ball _ _).isSimplyConnected_diff_singleton (by simp) isOpen_ball
        (mem_ball_self hδ0)

variable {Y : Type*} [TopologicalSpace Y]

/-- The points of a three-manifold with boundary are removable. -/
theorem isRemovable [ChartedSpace (EuclideanHalfSpace 3) Y] (y : Y) : IsRemovable y := by
  let φ := chartAt (EuclideanHalfSpace 3) y
  have hy : y ∈ φ.source := mem_chart_source _ y
  have h1 : IsOpenEmbedding (Subtype.val : φ.source → Y) := φ.open_source.isOpenEmbedding_subtypeVal
  have h2 : IsOpenEmbedding (φ.source.domRestrict φ) := φ.isOpenEmbedding_restrict
  exact (isRemovable_apply_iff h1 (x := ⟨y, hy⟩)).2
    ((isRemovable_apply_iff h2 (x := ⟨y, hy⟩)).1 (isRemovable_halfSpace _))

/-- A space retracts onto a part which is open and closed, with the rest going to one point. -/
theorem exists_retraction_of_isClopen {C : Set Y} (hC : IsClopen C) {x : Y} (hx : x ∈ C) :
    ∃ ρ : Y → C, Continuous ρ ∧ (∀ y : C, ρ y = y) ∧ ∀ y ∉ C, ρ y = ⟨x, hx⟩ := by
  classical
  refine ⟨fun y => if h : y ∈ C then ⟨y, h⟩ else ⟨x, hx⟩, ?_, fun y => dif_pos y.2,
    fun y hy => dif_neg hy⟩
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ C
  · refine IsEmbedding.subtypeVal.continuousAt_iff.2 (continuousAt_id.congr ?_)
    filter_upwards [hC.isOpen.mem_nhds hy] with z hz
    simp [hz]
  · refine (continuousAt_const (y := (⟨x, hx⟩ : C))).congr ?_
    filter_upwards [hC.compl.isOpen.mem_nhds hy] with z hz
    rw [dif_neg hz]

private theorem homotopic_refl_aux (n : ℕ) : ∀ {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    [PathConnectedSpace Y] {P : Set Y}, P.Finite → P.ncard = n → (∀ p ∈ P, IsRemovable p) →
    ∀ {x : Y} {γ : Path x x}, γ.Homotopic (Path.refl x) → ∀ {x' : ↥Pᶜ} (δ : Path x' x'),
      (∀ t, (δ t : Y) = γ t) → δ.Homotopic (Path.refl x') := by
  induction n with
  | zero =>
    intro Y _ _ _ P hP hn _ x γ h x' δ hδ
    obtain rfl : P = ∅ := (ncard_eq_zero hP).1 hn
    exact homotopic_refl_of_apply_eq (g := fun y => (⟨y, notMem_empty y⟩ : ↥(∅ᶜ : Set Y)))
      (continuous_id.subtype_mk _) h fun t => Subtype.ext (hδ t)
  | succ n ih =>
    intro Y _ _ _ P hP hn hrem x γ h x' δ hδ
    obtain ⟨p, hp⟩ : P.Nonempty := (ncard_pos hP).1 (by omega)
    obtain ⟨V, -, hV, hpV, h1, h2⟩ := hrem p hp univ Filter.univ_mem
    have hpc : IsPathConnected ({p}ᶜ : Set Y) :=
      isPathConnected_of_isOpen_union_of_inter isOpen_compl_singleton hV
        (eq_univ_of_forall fun y => (em (y = p)).elim (fun h => .inr (h ▸ hpV)) .inl)
        (by rw [inter_comm]; exact h2.isPathConnected)
    have := isPathConnected_iff_pathConnectedSpace.1 hpc
    let P' : Set ↥({p}ᶜ : Set Y) := Subtype.val ⁻¹' P
    have hP' : Subtype.val '' P' = P \ {p} := by
      rw [Subtype.image_preimage_coe, inter_comm]
      rfl
    let i : ↥Pᶜ → ↥({p}ᶜ : Set Y) := fun y => ⟨y, fun h => y.2 (h ▸ hp)⟩
    have hi : Continuous i := continuous_subtype_val.subtype_mk _
    have hδ' : (δ.map hi).Homotopic (Path.refl (i x')) := by
      have hinj := (FundamentalGroup.map_subtypeVal_bijective_of_compl_singleton
        isClosed_singleton hV hpV h1 h2 (i x')).1
      have := hinj (a₁ := FundamentalGroup.fromPath (.mk (δ.map hi))) (a₂ := 1) (by
        rw [map_one]
        exact Quotient.sound (homotopic_refl_of_apply_eq continuous_id h hδ))
      exact Path.Homotopic.Quotient.exact this
    let j : ↥Pᶜ → ↥P'ᶜ := fun y => ⟨i y, y.2⟩
    have hj : Continuous j := hi.subtype_mk _
    refine homotopic_refl_of_apply_eq (g := fun y : ↥P'ᶜ => (⟨y.1.1, y.2⟩ : ↥Pᶜ))
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      (ih (hP.preimage Subtype.val_injective.injOn) ?_ (fun q hq => ?_) hδ' (δ.map hj)
        fun _ => rfl) fun t => rfl
    · rw [← ncard_image_of_injective _ Subtype.val_injective, hP', ncard_sdiff_singleton_of_mem hp]
      omega
    · exact (isRemovable_apply_iff isOpen_compl_singleton.isOpenEmbedding_subtypeVal).1
        (hrem q hq)

/-- **A closed path of a three-manifold that is contractible there is contractible off a finite
set that it misses.** -/
theorem homotopic_refl_of_compl_finite [T1Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
    {P : Set Y} (hP : P.Finite) {x : Y} {γ : Path x x} (h : γ.Homotopic (Path.refl x)) {x' : ↥Pᶜ}
    (δ : Path x' x') (hδ : ∀ t, (δ t : Y) = γ t) : δ.Homotopic (Path.refl x') := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) Y
  set C := connectedComponent x with hC
  have hCo : IsClopen C := isClopen_connectedComponent
  have hCp : IsPathConnected C := hCo.isOpen.isConnected_iff_isPathConnected.1
    isConnected_connectedComponent
  have := isPathConnected_iff_pathConnectedSpace.1 hCp
  have hx : x ∉ P := fun h => (δ 0).2 (by rw [hδ, γ.source]; exact h)
  obtain ⟨ρ, hρ, hρC, hρx⟩ := exists_retraction_of_isClopen hCo (mem_connectedComponent (x := x))
  have hρP : ∀ y ∉ P, (ρ y : Y) ∉ P := fun y hy => by
    by_cases h : y ∈ C
    · rwa [hρC ⟨y, h⟩]
    · rwa [hρx y h]
  have hδC : ∀ t, (δ t : Y) ∈ C := fun t => by
    rw [hδ]
    exact (isPreconnected_range γ.continuous).subset_connectedComponent ⟨0, γ.source⟩ ⟨t, rfl⟩
  let k : ↥Pᶜ → ↥((Subtype.val : C → Y) ⁻¹' P)ᶜ := fun y => ⟨ρ y, hρP y y.2⟩
  have hk : Continuous k := (hρ.comp continuous_subtype_val).subtype_mk _
  refine homotopic_refl_of_apply_eq
    (g := fun y : ↥((Subtype.val : C → Y) ⁻¹' P)ᶜ => (⟨y.1.1, y.2⟩ : ↥Pᶜ))
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    (homotopic_refl_aux _ (hP.preimage Subtype.val_injective.injOn) rfl (fun q _ =>
      (isRemovable_apply_iff hCo.isOpen.isOpenEmbedding_subtypeVal).1 (isRemovable q.1))
      (h.map ⟨ρ, hρ⟩) (δ.map hk) fun t => congrArg ρ (hδ t)) fun t => Subtype.ext ?_
  exact (congrArg Subtype.val (hρC ⟨δ t, hδC t⟩)).symm

end UniversalPairing
