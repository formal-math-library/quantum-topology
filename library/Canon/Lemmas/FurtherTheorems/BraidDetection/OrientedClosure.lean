/-
Every balanced tangle is isotopic to one with an oriented closure and an annular diagram of it.
-/
import Canon.Lemmas.FurtherTheory.TangleClosure.OrientedExists
import Canon.Lemmas.FurtherTheorems.BraidDetection.ClosedLink
import Canon.Lemmas.FurtherTheorems.BraidDetection.Deformation
import Canon.Lemmas.FurtherTheorems.BraidDetection.MatchedEnds
import Canon.Lemmas.FurtherTheorems.BraidDetection.Reverse
import Canon.Lemmas.FurtherTheorems.BraidDetection.VerticalEnds

/-!
# Oriented closures of balanced tangles

A link through the points of a closed tangle runs along each arc and each circle of the tangle
everywhere in the direction of its parameter or everywhere against it.  Turning some components
makes the tangle agree with the link, which becomes its oriented closure.

## Main results

* `FurtherTheorems.BraidDetection.exists_direction`: one sign along a curve of the link.
* `FurtherTheorems.BraidDetection.exists_isOrientedClosure`: the orientation of the tangle.
* `FurtherTheorems.BraidDetection.exists_isotopic_isOrientedClosureDiagram`: the diagram.
-/

open Set Filter Topology Function Knot Diagram FurtherTheory.TangleClosure
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.BraidDetection

variable {n c m : ℕ} {T : BalancedTangle n c} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- **A curve in a link keeps its direction.**  A curve through the points of a link runs along the
link everywhere in the same direction. -/
theorem exists_direction {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ' : ∀ x, 0 < deriv ψ x) (hmem : ∀ x, γ (ψ x) ∈ L.carrier)
    (hne : ∀ x, deriv γ (ψ x) ≠ 0) :
    ∃ b : Bool, ∀ x k s, L k s = γ (ψ x) → SameRay ℝ (deriv (L k) s) (sign b • deriv γ (ψ x)) := by
  have hγψ : ContDiff ℝ ∞ fun x => γ (ψ x) := hγ.comp hψ
  obtain ⟨j, hj⟩ := L.exists_subset_range_of_subset_carrier (isPreconnected_range hγψ.continuous)
    (range_nonempty _) (range_subset_iff.2 hmem)
  obtain ⟨φ, hφ, hφL⟩ := Link.exists_contDiff_lift_of_range_subset (L.contDiff j) (L.periodic j)
    (L.deriv_ne_zero j) (fun _ _ he => (L.injective he).2) hγψ hj
  have hd : ∀ x, deriv ψ x • deriv γ (ψ x) = deriv φ x • deriv (L j) (φ x) := fun x => by
    have h1 := (hγ.differentiable (by simp) (ψ x)).hasDerivAt.scomp x
      (hψ.differentiable (by simp) x).hasDerivAt
    have h2 := ((L.contDiff j).differentiable (by simp) (φ x)).hasDerivAt.scomp x
      (hφ.differentiable (by simp) x).hasDerivAt
    rw [show γ ∘ ψ = L j ∘ φ from funext hφL] at h1
    exact h1.unique h2
  have hφ0 : ∀ x, deriv φ x ≠ 0 := fun x h => smul_ne_zero (hψ' x).ne' (hne x) (by
    rw [hd, h, zero_smul])
  have hsign : (∀ x, 0 < deriv φ x) ∨ ∀ x, deriv φ x < 0 := by
    by_contra hc
    rw [not_or, not_forall, not_forall] at hc
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hc
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge (hφ.continuous_deriv (by simp))
      ⟨a, not_lt.1 ha⟩ ⟨b, not_lt.1 hb⟩
    exact hφ0 x hx
  have key : ∀ x k s, L k s = γ (ψ x) → deriv (L k) s = deriv (L j) (φ x) := fun x k s h => by
    obtain ⟨rfl, l, hl⟩ := L.injective (h.trans (hφL x))
    rw [← sub_add_cancel s (φ x), hl, add_comm]
    exact (Link.deriv_periodic_of_periodic (L.periodic k)).int_mul l (φ x)
  rcases hsign with h | h
  · refine ⟨false, fun x k s hks => ?_⟩
    rw [key x k s hks]
    refine Or.inr (Or.inr ⟨deriv φ x, deriv ψ x, h x, hψ' x, ?_⟩)
    rw [← hd, show sign false = 1 from rfl, one_smul]
  · refine ⟨true, fun x k s hks => ?_⟩
    rw [key x k s hks]
    refine Or.inr (Or.inr ⟨-deriv φ x, deriv ψ x, neg_pos.2 (h x), hψ' x, ?_⟩)
    rw [neg_smul, ← hd, show sign true = -1 from rfl, smul_smul, mul_neg_one, neg_smul]

/-- The open unit interval is run through by a smooth parameter. -/
theorem exists_parameter : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, 0 < deriv ψ x) ∧
    range ψ = Ioo 0 1 := by
  have hπ := Real.pi_pos
  refine ⟨fun x => 1 / 2 + Real.arctan x / Real.pi,
    contDiff_const.add (Real.contDiff_arctan.div_const _), fun x => ?_, ?_⟩
  · rw [(((Real.hasDerivAt_arctan x).div_const Real.pi).const_add (1 / 2)).deriv]
    positivity
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      have h1 := Real.neg_pi_div_two_lt_arctan x
      have h2 := Real.arctan_lt_pi_div_two x
      constructor
      · have : -(1 / 2) < Real.arctan x / Real.pi := by rw [lt_div_iff₀ hπ]; linarith
        simp only
        linarith
      · have : Real.arctan x / Real.pi < 1 / 2 := by rw [div_lt_iff₀ hπ]; linarith
        simp only
        linarith
    · rintro ⟨h1, h2⟩
      refine ⟨Real.tan ((y - 1 / 2) * Real.pi), ?_⟩
      simp only
      rw [Real.arctan_tan (by nlinarith) (by nlinarith), mul_div_cancel_right₀ _ hπ.ne']
      ring

/-- **A link through the points of a closed tangle orients the tangle.** -/
theorem exists_isOrientedClosure (h : L.carrier = closureMap '' T.carrier) :
    ∃ S : BalancedTangle n c, S.carrier = T.carrier ∧ S.IsOrientedClosure L := by
  obtain ⟨ψ, hψ, hψ', hψr⟩ := exists_parameter
  have hψm : ∀ x, ψ x ∈ Ioo (0 : ℝ) 1 := fun x => hψr ▸ mem_range_self x
  choose ρ hρ using fun i => exists_direction (L := L)
    (contDiff_closureMap.comp (T.arc_contDiff i)) hψ hψ'
    (fun x => h ▸ mem_image_of_mem _ (Or.inl (mem_iUnion.2
      ⟨i, ψ x, Ioo_subset_Icc_self (hψm x), rfl⟩)))
    (fun x => deriv_closureMap_comp_ne_zero ((T.arc_contDiff i).differentiable (by simp) _)
      (T.norm_arc_lt i (Ioo_subset_Icc_self (hψm x)))
      (T.arc_deriv_ne_zero i _ (Ioo_subset_Icc_self (hψm x))))
  choose κ hκ using fun j => exists_direction (L := L)
    (contDiff_closureMap.comp (T.circle_contDiff j)) contDiff_id (fun x => by simp)
    (fun x => h ▸ mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨j, x, rfl⟩)))
    (fun x => deriv_closureMap_comp_ne_zero ((T.circle_contDiff j).differentiable (by simp) _)
      (mem_ball_zero_iff.1 (T.circle_mem_openCylinder j x).1) (T.circle_deriv_ne_zero j x))
  obtain ⟨S, hSa, hSc, hST⟩ := exists_reversed T ρ κ
  refine ⟨S, hST, S, ?_, by rw [hST, h], fun i t ht k s hks => ?_, fun j t _ k s hks => ?_⟩
  · exact ⟨fun q => q.1, ⟨contDiff_fst.contDiffOn, fun u _ => ⟨contDiffOn_id, mapsTo_id _, id,
      contDiffOn_id, mapsTo_id _, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl,
      fun _ _ _ _ => rfl⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · rw [hSa] at hks ⊢
    obtain ⟨x, hx⟩ : turn (ρ i) t ∈ range ψ := hψr ▸ turn_mem_Ioo _ ht
    have := hρ i x k s (by rw [hx]; exact hks)
    rw [hx] at this
    exact (deriv_comp_turn (closureMap ∘ T.arc i) (ρ i) t).symm ▸ this
  · rw [hSc] at hks ⊢
    have := hκ j (back (κ j) t) k s hks
    exact (deriv_comp_back (closureMap ∘ T.circle j) (κ j) t).symm ▸ this

/-- **Every balanced tangle is isotopic to one with an oriented closure that has an annular
diagram.** -/
theorem exists_isotopic_isOrientedClosureDiagram (T : BalancedTangle n c) :
    ∃ (S : BalancedTangle n c) (A : AnnularPD) (o : A.toPD.Orientation),
      T.Isotopic S ∧ S.IsOrientedClosureDiagram A o := by
  obtain ⟨T₁, hT₁, hP⟩ := exists_isotopic_matched T
  obtain ⟨T₂, hT₂, hend, hV⟩ := exists_vertical_ends T₁
  have hP₂ : T₂.HasMatchedEnds := fun z => by
    have := hP z
    rw [mem_carrier_iff_endPoint T₁ (Or.inl rfl), mem_carrier_iff_endPoint T₁ (Or.inr rfl)] at this
    rw [mem_carrier_iff_endPoint T₂ (Or.inl rfl), mem_carrier_iff_endPoint T₂ (Or.inr rfl)]
    simpa only [hend] using this
  obtain ⟨m, L, hL⟩ := exists_link_of_vertical_ends hP₂ hV
  obtain ⟨S, hS, hSL⟩ := exists_isOrientedClosure hL
  obtain ⟨e, he⟩ := exists_isTubeLift_of_subset hL.le
  obtain ⟨A, o, hA⟩ := AnnularPD.exists_isDiagramOf L he.isAnnular
  exact ⟨S, A, o, (hT₁.trans _ _ _ (isotopic_of_isotopicRelBoundary hT₂)).trans _ _ _
    (isotopic_of_carrier_eq hS.symm), m, L, hSL, hA⟩

end FurtherTheorems.BraidDetection

end
