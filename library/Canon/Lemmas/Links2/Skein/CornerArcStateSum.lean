/-
The state sums of a corner arc at a boundary puncture.
-/
import Canon.Lemmas.Skein.PuncturedStateSum
import Canon.Lemmas.Skein.StateGrading
import Canon.Lemmas.Skein.ThreeEdgesCorner

/-!
# The state sums of a corner arc

A corner arc at a boundary puncture has one end on the edge that leaves the puncture and one end on
the edge that arrives at it.  Over a set of boundary points that contains only one of the two end
points the sum of its states is the state of this end.

## Main statements

* `Published2.Links.Skein.stateSum_eq_of_ends`: the state sums.
* `Published2.Links.Skein.eq_of_class_cornerTangle`: the arc around the origin of the half-plane
  determines its two states.
-/

namespace Published2.Links.Skein

open _root_.Skein PuncturedHalfPlane Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- **The state sums of a corner arc.** A tangle whose ends are the ends of the standard corner arc
in a chart `ψ`, with the states `μ` and `ν`, has the state sum `μ` over a set that contains
`ψ (0, -1)` and not `ψ (0, 1)`, and the state sum `ν` over a set that contains `ψ (0, 1)` and not
`ψ (0, -1)`. -/
theorem stateSum_eq_of_ends {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} (hf : Continuous f)
    {μ ν : ℤˣ} {T : StatedSurfaceTangle I S}
    (he : T.1.2 =
      addEnds (fun _ => ∅) (Prod.map ψ f '' cornerStart) (Prod.map ψ f '' cornerEnd) μ ν)
    (C : Set S) :
    (ψ (bd (-1)) ∈ C → ψ (bd 1) ∉ C → T.stateSum C = μ) ∧
      (ψ (bd 1) ∈ C → ψ (bd (-1)) ∉ C → T.stateSum C = ν) := by
  classical
  have hcard : ∀ (b c : ℝ), ψ (bd b) ∈ C →
      Nat.card (ConnectedComponents ↥(Prod.map ψ f ''
        {p : EuclideanHalfSpace 2 × ℝ | p.1.1 0 = 0 ∧ p.1.1 1 = b ∧ |p.2 - c| ≤ 1 / 4} ∩
          Prod.fst ⁻¹' C)) = 1 := fun b c h => by
    rw [natCard_connectedComponents_image_segment ψ hf b c C, if_pos h]
  have hemp : ∀ (b c : ℝ), ψ (bd b) ∉ C → Prod.map ψ f ''
      {p : EuclideanHalfSpace 2 × ℝ | p.1.1 0 = 0 ∧ p.1.1 1 = b ∧ |p.2 - c| ≤ 1 / 4} ∩
        Prod.fst ⁻¹' C = ∅ := by
    intro b c h
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨p, ⟨h0, h1, -⟩, rfl⟩, hp⟩
    refine h ?_
    rwa [show bd b = p.1 from ext_val (by rw [bd, pt_val_zero, h0]) (by rw [bd, pt_val_one, h1])]
  have hempty : Nat.card (ConnectedComponents ↥(∅ : Set (S × ℝ))) = 0 := by
    have : IsEmpty (ConnectedComponents ↥(∅ : Set (S × ℝ))) := ⟨fun z => by
      obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe z
      exact x.2⟩
    exact Nat.card_of_isEmpty
  have hs : cornerStart = {p : EuclideanHalfSpace 2 × ℝ |
      p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2 - 0| ≤ 1 / 4} := by simp only [cornerStart, sub_zero]
  have hends : ∀ l, T.1.2 l ∩ Prod.fst ⁻¹' C =
      (if μ = l then Prod.map ψ f '' cornerStart ∩ Prod.fst ⁻¹' C else ∅) ∪
        (if ν = l then Prod.map ψ f '' cornerEnd ∩ Prod.fst ⁻¹' C else ∅) := by
    intro l
    rw [he]
    ext p
    by_cases h1 : μ = l <;> by_cases h2 : ν = l <;> simp [addEnds, h1, h2, or_and_right]
  have hfin : ∀ (ε : ℤˣ) (A : Set (S × ℝ)), Nat.card (ConnectedComponents ↥A) = 1 →
      (Nat.card (ConnectedComponents ↥(if ε = 1 then A else ∅)) : ℤ) -
        Nat.card (ConnectedComponents ↥(if ε = -1 then A else ∅)) = ε := by
    intro ε A hA
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [if_pos rfl, if_neg (by decide), hA, hempty]
      rfl
    · rw [if_pos rfl, if_neg (by decide), hA, hempty]
      rfl
  constructor
  · intro h0 h1
    rw [← T.card_sub_card_eq_stateSum C, hends, hends, hemp 1 1 h1]
    rw [ite_self, union_empty, ite_self, union_empty]
    exact hfin μ _ (hs ▸ hcard (-1) 0 h0)
  · intro h1 h0
    rw [← T.card_sub_card_eq_stateSum C, hends, hends, hs, hemp (-1) 0 h0]
    rw [ite_self, empty_union, ite_self, empty_union]
    exact hfin ν _ (hcard 1 1 h1)

/-- **The arc around the origin determines its states.** If a tangle of the half-plane without the
origin has the ends of the standard corner arc, with the states `μ'` and `ν'`, and is isotopic to
the arc around the origin with the states `μ` and `ν`, then the states agree. -/
theorem eq_of_class_cornerTangle {f : ℝ → ℝ} (hf : Continuous f) {μ ν μ' ν' : ℤˣ}
    {T : StatedSurfaceTangle (𝓡∂ 2) puncturedHalfPlane}
    (he : T.1.2 = addEnds (fun _ => ∅) (Prod.map incl f '' cornerStart)
      (Prod.map incl f '' cornerEnd) μ' ν')
    (hq : (Quot.mk _ T : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) ℤˣ) =
      Quot.mk _ (cornerTangle μ ν)) : μ' = μ ∧ ν' = ν := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  let C : Bool → Set puncturedHalfPlane := fun b =>
    {x | x ∈ (𝓡∂ 2).boundary puncturedHalfPlane ∧
      (0 < (x : EuclideanHalfSpace 2).val 1 ↔ b = true)}
  have hC : ∀ b, ∀ x ∈ (𝓡∂ 2).boundary puncturedHalfPlane, x ∈ C b →
      connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) x ⊆ C b := by
    intro b x hx hxb y hy
    have hy' := connectedComponentIn_subset _ _ hy
    exact ⟨hy', ((connectedComponentIn_eq_iff hx hy').1 (connectedComponentIn_eq hy)).symm.trans
      hxb.2⟩
  have hsum : ∀ b, T.stateSum (C b) = (cornerTangle μ ν).stateSum (C b) := fun b =>
    congrFun (congrArg (StatedTangle.Class.stateDegree C hC) hq) b
  have hv : ∀ b : ℝ, b ≠ 0 → (incl (bd b) : EuclideanHalfSpace 2).val 1 = b := fun b hb => by
    rw [coe_incl (bd_ne_zero hb), bd, pt_val_one]
  have hb : ∀ b : ℝ, b ≠ 0 → incl (bd b) ∈ (𝓡∂ 2).boundary puncturedHalfPlane := fun b hb =>
    (incl_mem_boundary_iff (bd_ne_zero hb)).2 (by rw [bd, pt_val_zero])
  have hm : incl (bd (-1)) ∈ C false ∧ incl (bd (-1)) ∉ C true ∧ incl (bd 1) ∈ C true ∧
      incl (bd 1) ∉ C false := by
    refine ⟨⟨hb _ (by norm_num), ?_⟩, fun h => ?_, ⟨hb _ one_ne_zero, ?_⟩, fun h => ?_⟩
    · rw [hv _ (by norm_num)]
      norm_num
    · have := h.2
      rw [hv _ (by norm_num)] at this
      norm_num at this
    · rw [hv _ one_ne_zero]
      norm_num
    · have := h.2
      rw [hv _ one_ne_zero] at this
      norm_num at this
  have hcurve : curve 0 ∈ C false ∧ curve 0 ∉ C true ∧ curve 1 ∈ C true ∧ curve 1 ∉ C false := by
    refine ⟨⟨curve_mem_boundary.1, ?_⟩, fun h => ?_, ⟨curve_mem_boundary.2, ?_⟩, fun h => ?_⟩
    · rw [curve_zero_val_one]
      norm_num
    · have := h.2
      rw [curve_zero_val_one] at this
      norm_num at this
    · rw [curve_one_val_one]
      norm_num
    · have := h.2
      rw [curve_one_val_one] at this
      norm_num at this
  classical
  have h0 := hsum false
  have h1 := hsum true
  rw [(stateSum_eq_of_ends hf he _).1 hm.1 hm.2.2.2, stateSum_cornerTangle, if_pos hcurve.1,
    if_neg hcurve.2.2.2, add_zero] at h0
  rw [(stateSum_eq_of_ends hf he _).2 hm.2.2.1 hm.2.1, stateSum_cornerTangle, if_neg hcurve.2.1,
    if_pos hcurve.2.2.1, zero_add] at h1
  exact ⟨Units.ext h0, Units.ext h1⟩

end Published2.Links.Skein
