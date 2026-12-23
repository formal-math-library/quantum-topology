/-
The collapse of a surface to a piece of it, with the rest at the centre of a disc.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Witness
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckCollapse

/-!
# Collapse to a piece

A piece of a surface that comes from a closed surface with a small disc removed gives a map back to
the closed surface: the rest of the surface goes to the centre of the disc.  Cut functions of curves
off the disc are pulled back, and real lifts on the surface give real lifts on the closed surface.

## Main definitions

* `FurtherProofs.FloerNaturality.pieceCollapse`: the map.

## Main results

* `FurtherProofs.FloerNaturality.isCutFunction_pieceCollapse`: cut functions are pulled back.
* `FurtherProofs.FloerNaturality.exists_lift_of_piece`: real lifts.
-/

open Set Function Metric Topology FloerAnalysis FloerAnalysis.Stab FloerAnalysis.Isotopy

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A cut function pulled back by a map that is a homeomorphism over a neighbourhood of the cut. -/
theorem isCutFunction_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {C : Set X}
    {g : X → ℝ} (h : IsCutFunction C g) {π : Y → X} (hπ : Continuous π) {e : X → Y} {O : Set X}
    (hO : IsOpen O) (he : ContinuousOn e O) (hC : C ⊆ O) (heq : ∀ x ∈ O, ∀ y, π y = x ↔ y = e x) :
    IsCutFunction (π ⁻¹' C) (g ∘ π) where
  isClosed := h.isClosed.preimage hπ
  continuousOn := h.continuousOn.comp hπ.continuousOn fun _ hx => hx
  sides p hp N hN := by
    have hpe := (heq _ (hC hp) p).1 rfl
    have hea : ContinuousAt e (π p) := he.continuousAt (hO.mem_nhds (hC hp))
    obtain ⟨U, Up, Um, k, hU, hpU, hUN, hUp, hUm, hcp, hcm, hd, hun, hclp, hclm, hk, hkp, hkm⟩ :=
      h.sides (π p) hp (e ⁻¹' N ∩ O)
        (Filter.inter_mem (hea.preimage_mem_nhds (hpe ▸ hN)) (hO.mem_nhds (hC hp)))
    have hsub : ∀ {V}, V ⊆ U → π ⁻¹' V = e '' V := fun {V} hV => by
      ext y
      refine ⟨fun hy => ⟨π y, hy, ((heq _ (hUN (hV hy)).2 y).1 rfl).symm⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      exact show π (e x) ∈ V from ((heq x (hUN (hV hx)).2 (e x)).2 rfl).symm ▸ hx
    have hp' : Up ⊆ U := fun x hx => (hun.subset (.inl hx)).1
    have hm' : Um ⊆ U := fun x hx => (hun.subset (.inr hx)).1
    have heU : ∀ {V}, V ⊆ U → ContinuousOn e V := fun hV => he.mono fun x hx => (hUN (hV hx)).2
    refine ⟨π ⁻¹' U, π ⁻¹' Up, π ⁻¹' Um, k ∘ π, hU.preimage hπ, hpU, fun y hy => ?_,
      hUp.preimage hπ, hUm.preimage hπ, ?_, ?_, hd.preimage π, congrArg (π ⁻¹' ·) hun, ?_, ?_,
      hk.comp hπ.continuousOn fun _ hx => hx, fun y hy => hkp _ hy, fun y hy => hkm _ hy⟩
    · have := (hUN hy).1
      rwa [mem_preimage, ← (heq _ (hUN hy).2 y).1 rfl] at this
    · exact hsub hp' ▸ hcp.image e (heU hp')
    · exact hsub hm' ▸ hcm.image e (heU hm')
    · rw [hsub hp', hpe]
      exact hea.continuousWithinAt.mem_closure_image hclp
    · rw [hsub hm', hpe]
      exact hea.continuousWithinAt.mem_closure_image hclm

section Piece

variable {S Y : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace Y] (c : BoundaryCoordinates S 1) (j : OpenPartialHomeomorph S Y)

/-- The points that are not in the open disc of radius `r`. -/
def farSet (r : ℝ) : Set S := {x | x ∈ (c.coord 0).source → r ≤ ‖c.coord 0 x‖}

open Classical in
/-- The collapse of all but a piece to the centre of a disc. -/
def pieceCollapse (y : Y) : S :=
  if y ∈ j.target then squashDisc c (j.symm y) else c.point 0

variable {c j}

omit [RiemannSurface S] in
/-- Points far from the centre are a closed set. -/
theorem isClosed_farSet (r : ℝ) : IsClosed (farSet c r) := by
  have h : (farSet c r)ᶜ = (c.coord 0).source ∩ c.coord 0 ⁻¹' ball 0 r := by
    ext x
    simp [farSet]
  rw [← isOpen_compl_iff, h]
  exact (c.coord 0).isOpen_inter_preimage isOpen_ball

omit [RiemannSurface S] in
/-- On the piece it squashes the disc. -/
theorem pieceCollapse_map {x : S} (hx : x ∈ j.source) :
    pieceCollapse c j (j x) = squashDisc c x := by
  rw [pieceCollapse, if_pos (j.map_source hx), j.left_inv hx]

omit [RiemannSurface S] in
/-- What is not the image of a point outside the disc goes to the centre. -/
theorem pieceCollapse_eq_point {y : Y} (h : ∀ x ∈ farSet c 1, 1 < ‖c.coord 0 x‖ ∨
    x ∉ (c.coord 0).source → j x ≠ y) : pieceCollapse c j y = c.point 0 := by
  by_cases hy : y ∈ j.target
  · rw [pieceCollapse, if_pos hy]
    by_contra hne
    have hx := fun hs hle => hne (squashDisc_of_le (c₀ := c) (x := j.symm y) hs hle)
    refine h (j.symm y) (fun hs => (not_le.1 (hx hs)).le) ?_ (j.right_inv hy)
    by_cases hs : j.symm y ∈ (c.coord 0).source
    · exact .inl (not_le.1 (hx hs))
    · exact .inr hs
  · rw [pieceCollapse, if_neg hy]

variable (hc : (c.coord 0).target = ball 0 4) (hj : farSet c 1 ⊆ j.source)

include hc hj in
/-- The collapse is continuous. -/
theorem continuous_pieceCollapse [CompactSpace S] [T2Space Y] : Continuous (pieceCollapse c j) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ j.target
  · refine ((continuous_squashDisc hc).continuousAt.comp (j.continuousAt_symm hy)).congr ?_
    filter_upwards [j.open_target.mem_nhds hy] with y' hy'
    rw [pieceCollapse, if_pos hy']
    rfl
  · have hK : IsClosed (j '' farSet c 1) :=
      ((isClosed_farSet 1).isCompact.image_of_continuousOn (j.continuousOn.mono hj)).isClosed
    refine (continuousAt_const (y := c.point 0)).congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds (show y ∈ (j '' farSet c 1)ᶜ from by
      rintro ⟨x, hx, rfl⟩
      exact hy (j.map_source (hj hx)))] with y' hy'
    exact (pieceCollapse_eq_point fun x hx _ he => hy' ⟨x, hx, he⟩).symm

omit [RiemannSurface S] in
include hj in
/-- Outside the closed disc of radius two the collapse has one preimage. -/
theorem pieceCollapse_eq_iff {q : S} (hq : q ∉ (c.coord 0).symm '' closedBall 0 2) {y : Y} :
    pieceCollapse c j y = q ↔ y = j q := by
  have hqf : q ∈ farSet c 1 := fun hs => not_lt.1 fun hlt =>
    hq ⟨_, mem_closedBall_zero_iff.2 (by linarith), (c.coord 0).left_inv hs⟩
  have hne : c.point 0 ≠ q := fun h => by
    have := hqf (h ▸ c.point_mem 0)
    rw [← h, c.coord_point 0, norm_zero] at this
    linarith
  constructor
  · intro h
    by_cases hy : y ∈ j.target
    · rw [pieceCollapse, if_pos hy, squashDisc_eq_iff hq] at h
      rw [← h, j.right_inv hy]
    · rw [pieceCollapse, if_neg hy] at h
      exact absurd h hne
  · rintro rfl
    rw [pieceCollapse_map (hj hqf), squashDisc_eq_iff hq]

include hc hj in
/-- **Cuts off the disc** are pulled back by the collapse. -/
theorem isCutFunction_pieceCollapse [CompactSpace S] [T2Space Y] {C : Set S} {g : S → ℝ}
    (h : IsCutFunction C g) (hC : Disjoint (c.coord 0).source C) :
    IsCutFunction (pieceCollapse c j ⁻¹' C) (g ∘ pieceCollapse c j) := by
  have hsub : ((c.coord 0).symm '' closedBall 0 2)ᶜ ⊆ farSet c 1 := fun q hq hs =>
    not_lt.1 fun hlt => hq ⟨_, mem_closedBall_zero_iff.2 (by linarith), (c.coord 0).left_inv hs⟩
  refine isCutFunction_preimage h (continuous_pieceCollapse hc hj)
    (isClosed_disc hc (r := 2) (by norm_num)).isOpen_compl (j.continuousOn.mono (hsub.trans hj))
    (fun x hx => ?_) fun q hq y => pieceCollapse_eq_iff hj hq
  exact notMem_disc hc (by norm_num) fun hs => disjoint_left.1 hC hs hx

include hc hj in
/-- **Lifts on a piece**: a real function that is continuous on the disc has a continuous real lift
of its class if there is one on the piece, up to a constant. -/
theorem exists_lift_of_piece [CompactSpace S] {A : S → ℝ} (hA : ContinuousOn A (c.coord 0).source)
    (L : C(Y, ℝ)) (b : ℝ) (h : ∀ x ∈ farSet c 1, (L (j x) : AddCircle (1 : ℝ)) =
      ((A (squashDisc c x) + b : ℝ) : AddCircle (1 : ℝ))) :
    ∃ L₀ : C(S, ℝ), (∀ x, (L₀ x : AddCircle (1 : ℝ)) = (A x : AddCircle (1 : ℝ))) ∧
      (∀ x ∉ (c.coord 0).source, L₀ x = L (j x) - b) ∧
      ∀ x ∈ (c.coord 0).source, ∀ y ∈ (c.coord 0).source, ‖c.coord 0 y‖ = 1 →
        L₀ x - A x = L (j y) - b - A (c.point 0) := by
  classical
  set φ := c.coord 0 with hφ
  have hball : ∀ {r : ℝ}, r < 4 → closedBall (0 : ℂ) r ⊆ φ.target := fun h =>
    hc ▸ closedBall_subset_ball h
  -- the values on the rim
  have hrim : ∀ x ∈ φ.source, ‖φ x‖ = 1 → x ∈ farSet c 1 ∧ squashDisc c x = c.point 0 :=
    fun x hx h1 => ⟨fun _ => h1.ge, squashDisc_of_le hx h1.le⟩
  have hmem : ∀ z : Circle, φ.symm z ∈ φ.source ∧ ‖φ (φ.symm z)‖ = 1 := fun z => by
    have hz : (z : ℂ) ∈ φ.target := hball (r := 1) (by norm_num)
      (mem_closedBall_zero_iff.2 z.norm_coe.le)
    exact ⟨φ.map_target hz, by rw [φ.right_inv hz, Circle.norm_coe]⟩
  have hint : ∀ x ∈ φ.source, ‖φ x‖ = 1 → ∃ k : ℤ, L (j x) - (A (c.point 0) + b) = k :=
    fun x hx h1 => by
      have h2 := h x (hrim x hx h1).1
      rw [(hrim x hx h1).2] at h2
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1
        (show ((L (j x) - (A (c.point 0) + b) : ℝ) : AddCircle (1 : ℝ)) = 0 by
          rw [AddCircle.coe_sub, h2, sub_self])
      exact ⟨k, by simpa using hk.symm⟩
  have hconst : ∀ x ∈ φ.source, ‖φ x‖ = 1 → L (j x) = L (j (φ.symm (1 : Circle))) := by
    intro x hx h1
    have hcont : Continuous fun z : Circle => L (j (φ.symm z)) - (A (c.point 0) + b) := by
      refine (L.continuous.comp ?_).sub continuous_const
      refine j.continuousOn.comp_continuous (φ.continuousOn_symm.comp_continuous
        continuous_subtype_val fun z => hball (r := 1) (by norm_num)
          (mem_closedBall_zero_iff.2 z.norm_coe.le)) fun z => hj ?_
      exact (hrim _ (hmem z).1 (hmem z).2).1
    have h2 := eq_of_forall_exists_int hcont (fun z => hint _ (hmem z).1 (hmem z).2)
      ⟨φ x, mem_sphere_zero_iff_norm.2 h1⟩ 1
    simpa [φ.left_inv hx] using h2
  set k := L (j (φ.symm (1 : Circle))) - b with hk
  let L₁ : S → ℝ := fun x => if x ∈ farSet c 1 then L (j x) - b else k
  let D : S → ℝ := fun x => A x - A (squashDisc c x)
  have hL₁ : Continuous L₁ := by
    have hu : farSet c 1 ∪ φ.symm '' closedBall 0 1 = univ := eq_univ_of_forall fun x => by
      by_cases hx : x ∈ farSet c 1
      · exact .inl hx
      · have hx' : ¬ (x ∈ φ.source → 1 ≤ ‖φ x‖) := hx
        push Not at hx'
        exact .inr ⟨φ x, mem_closedBall_zero_iff.2 hx'.2.le, φ.left_inv hx'.1⟩
    rw [← continuousOn_univ, ← hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_farSet 1) (isClosed_disc hc (by norm_num))
    · refine ((L.continuous.comp_continuousOn (j.continuousOn.mono hj)).sub
        (continuousOn_const (c := b))).congr fun x hx => if_pos hx
    · refine (continuousOn_const (c := k)).congr ?_
      rintro _ ⟨v, hv, rfl⟩
      have hvt : v ∈ φ.target := hball (by norm_num) hv
      by_cases hx : φ.symm v ∈ farSet c 1
      · have h1 : ‖φ (φ.symm v)‖ = 1 := le_antisymm (by
          rw [φ.right_inv hvt]
          exact mem_closedBall_zero_iff.1 hv) (hx (φ.map_target hvt))
        exact (if_pos hx).trans (congrArg (· - b) (hconst _ (φ.map_target hvt) h1))
      · exact if_neg hx
  have hD₂ : ∀ x ∈ farSet c 2, D x = 0 := fun x hx => by
    simp only [D, squashDisc_of_ge hx, sub_self]
  have hD : Continuous D := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ φ.source
    · have hs : MapsTo (squashDisc c) φ.source φ.source := fun y hy => by
        rw [squashDisc, if_pos hy]
        refine φ.map_target ?_
        have h4 : ‖φ y‖ < 4 := mem_ball_zero_iff.1 (hc ▸ φ.map_source hy)
        rw [hc, mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (squashFactor_mem _).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (squashFactor_mem _).2).trans_lt h4
      exact (hA.sub (hA.comp (continuous_squashDisc hc).continuousOn hs)).continuousAt
        (φ.open_source.mem_nhds hx)
    · have hq : x ∉ φ.symm '' closedBall 0 2 := notMem_disc hc (by norm_num) hx
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_disc hc (r := 2) (by norm_num)).isOpen_compl.mem_nhds hq] with y hy
      exact (hD₂ y fun hs => not_lt.1 fun hlt =>
        hy ⟨_, mem_closedBall_zero_iff.2 hlt.le, φ.left_inv hs⟩).symm
  have hcls : ∀ x, (L₁ x : AddCircle (1 : ℝ)) = (A (squashDisc c x) : AddCircle (1 : ℝ)) := by
    intro x
    by_cases hx : x ∈ farSet c 1
    · simp only [L₁, if_pos hx, AddCircle.coe_sub, h x hx, AddCircle.coe_add, add_sub_cancel_right]
    · have hx' : ¬ (x ∈ φ.source → 1 ≤ ‖φ x‖) := hx
      push Not at hx'
      have h2 := h _ (hrim _ (hmem 1).1 (hmem 1).2).1
      rw [(hrim _ (hmem 1).1 (hmem 1).2).2] at h2
      simp only [L₁, if_neg hx, hk, AddCircle.coe_sub, h2, squashDisc_of_le hx'.1 hx'.2.le,
        AddCircle.coe_add, add_sub_cancel_right]
  have hpt : c.point 0 ∉ farSet c 1 := fun h => by
    have := h (c.point_mem 0)
    rw [c.coord_point 0, norm_zero] at this
    linarith
  have hL : ∀ x, ((L₁ x + D x : ℝ) : AddCircle (1 : ℝ)) = (A x : AddCircle (1 : ℝ)) := fun x => by
    show ((L₁ x + (A x - A (squashDisc c x)) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.coe_add, AddCircle.coe_sub, hcls, add_sub_cancel]
  refine ⟨⟨fun x => L₁ x + D x, hL₁.add hD⟩, hL, fun x hx => ?_, fun x hx y hy h1 => ?_⟩
  · show L₁ x + D x = _
    rw [hD₂ x fun hs => absurd hs hx, add_zero]
    exact if_pos fun hs => absurd hs hx
  · have hpc : PreconnectedSpace φ.source := Subtype.preconnectedSpace <| by
      rw [← φ.symm_image_target_eq_source, hφ, hc]
      exact (convex_ball _ _).isPreconnected.image _ (φ.continuousOn_symm.mono hc.ge)
    have h2 := eq_of_forall_exists_int (A := φ.source)
      (((hL₁.add hD).comp continuous_subtype_val).sub hA.domRestrict) (fun x => by
        obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1
          (show ((L₁ x + D x - A x : ℝ) : AddCircle (1 : ℝ)) = 0 by
            rw [AddCircle.coe_sub, hL, sub_self])
        exact ⟨k, by simpa using hk.symm⟩) ⟨x, hx⟩ ⟨_, c.point_mem 0⟩
    refine Eq.trans h2 ?_
    show L₁ (c.point 0) + (A (c.point 0) - A (squashDisc c (c.point 0))) - A (c.point 0) = _
    rw [squashDisc_of_le (c.point_mem 0) (by rw [c.coord_point 0, norm_zero]; exact zero_le_one),
      sub_self, add_zero, hconst y hy h1]
    exact congrArg (· - A (c.point 0)) (if_neg hpt)

end Piece

end FurtherProofs.FloerNaturality

end
