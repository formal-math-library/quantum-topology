/-
The sum principle along a presented sphere: changes of parameter and framed charts.
-/
import Canon.Lemmas.Knot.SumPrinciple.Transport

/-!
# The sum principle along a presented sphere, for framed charts

Let `S` be a presented sphere of `ℝ³` and `j` a knot with a framed chart at `S`.

* `Knot.isotopic_closures_of_reparam_of_isPresentedSphere`: the isotopy classes of the two
  closures of `j` along a closing circle do not change when `j` is reparametrised by a change of
  parameter that keeps the first crossing parameter, whatever the closing circles.
* `Knot.exists_closures_of_isFramedChart`: the closures of `j` along the circle of a framed chart
  are knots.
* `Knot.exists_isConnectedSum_forall_closure_of_isFramedChart`: `j` is a connected sum of two
  knots `K₁`, `K₂` to which the closures along every framed chart, of every such
  reparametrisation of `j`, are isotopic.

The first statement is read off the flat model (`Knot.IsPresentedSphere.exists_flat_copies`,
`Knot.exists_isConnectedSum_forall_closure_of_transverse`); the circle of a framed chart is a
trivial knot by the cone trick.
-/

open scoped Manifold ContDiff Topology

namespace Knot

variable {S : Set (EuclideanSpace ℝ (Fin 3))}
  {j j' w w' κ₁ κ₂ κ₁' κ₂' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ε ε' : ℝ}

/-- **Closures and changes of parameter.**  Let `j` be a knot with a framed chart at a presented
sphere `S`, and `j' = j ∘ φ` a reparametrisation of `j` by a change of parameter `φ` that keeps
the parameter `π / 2` up to a multiple of the period, such that `j'` meets `S` exactly at the
parameters with `cos t = 0`.  Then the closures of `j'` along any closing circle of `j'` are
isotopic to the closures of `j` along any closing circle of `j`. -/
theorem isotopic_closures_of_reparam_of_isPresentedSphere (hS : IsPresentedSphere S)
    (hτ : IsFramedChart S (j 0) τ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφd : ∀ t, 0 < deriv φ t)
    (hφper : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi)
    (hm : ∃ m : ℤ, φ (Real.pi / 2) = Real.pi / 2 + m * (2 * Real.pi))
    (hj' : ∀ t, j' 0 t = j 0 (φ t)) (hj'S : ∀ t, j' 0 t ∈ S ↔ Real.cos t = 0) (hε : 0 < ε)
    (hjw : ∀ t, |Real.cos t| < ε → j 0 t = w 0 t) (hwS : ∀ t, w 0 t ∈ S → Real.cos t = 0)
    (hwu : w.IsotopicB unknot)
    (hκ₁ : ∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then j 0 t else w 0 t)
    (hκ₂ : ∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then w 0 t else j 0 t) (hε' : 0 < ε')
    (hj'w' : ∀ t, |Real.cos t| < ε' → j' 0 t = w' 0 t)
    (hw'S : ∀ t, w' 0 t ∈ S → Real.cos t = 0) (hw'u : w'.IsotopicB unknot)
    (hκ₁' : ∀ t, κ₁' 0 t = if Real.cos t ≤ 0 then j' 0 t else w' 0 t)
    (hκ₂' : ∀ t, κ₂' 0 t = if Real.cos t ≤ 0 then w' 0 t else j' 0 t) :
    κ₁'.IsotopicB κ₁ ∧ κ₂'.IsotopicB κ₂ := by
  have hjS := hτ.mem_iff
  have hwS' : ∀ t, w 0 t ∈ S ↔ Real.cos t = 0 := fun t => ⟨hwS t, fun h => by
    rw [← hjw t (by rw [h, abs_zero]; exact hε)]
    exact (hjS t).2 h⟩
  have hw'S' : ∀ t, w' 0 t ∈ S ↔ Real.cos t = 0 := fun t => ⟨hw'S t, fun h => by
    rw [← hj'w' t (by rw [h, abs_zero]; exact hε')]
    exact (hj'S t).2 h⟩
  obtain ⟨G, a, b, hGs, hGi, hGS, hcopy, -⟩ := hS.exists_flat_copies ![j, j', w, w']
    (fun i t => by
      fin_cases i
      · exact (hjS t).1
      · exact (hj'S t).1
      · exact hwS t
      · exact hw'S t)
  obtain ⟨k, hka, hkG, -, hkS⟩ := hcopy j fun t => ⟨0, t, rfl⟩
  obtain ⟨k', hk'a, hk'G, -, hk'S⟩ := hcopy j' fun t => ⟨1, t, rfl⟩
  obtain ⟨v, hva, hvG, hwv, hvS⟩ := hcopy w fun t => ⟨2, t, rfl⟩
  obtain ⟨v', hv'a, hv'G, hw'v', hv'S⟩ := hcopy w' fun t => ⟨3, t, rfl⟩
  obtain ⟨c₁, hc₁a, hc₁G, hκc₁, -⟩ := hcopy κ₁ fun t => by
    rw [hκ₁ t]
    split_ifs
    · exact ⟨0, t, rfl⟩
    · exact ⟨2, t, rfl⟩
  obtain ⟨c₂, hc₂a, hc₂G, hκc₂, -⟩ := hcopy κ₂ fun t => by
    rw [hκ₂ t]
    split_ifs
    · exact ⟨2, t, rfl⟩
    · exact ⟨0, t, rfl⟩
  obtain ⟨c₁', hc₁'a, hc₁'G, hκc₁', -⟩ := hcopy κ₁' fun t => by
    rw [hκ₁' t]
    split_ifs
    · exact ⟨1, t, rfl⟩
    · exact ⟨3, t, rfl⟩
  obtain ⟨c₂', hc₂'a, hc₂'G, hκc₂', -⟩ := hcopy κ₂' fun t => by
    rw [hκ₂' t]
    split_ifs
    · exact ⟨3, t, rfl⟩
    · exact ⟨1, t, rfl⟩
  have hc₁ : ∀ t, c₁ 0 t = if Real.cos t ≤ 0 then k 0 t else v 0 t := by
    intro t
    split_ifs with h
    · exact hGi (hc₁a t) (hka t) (by rw [hc₁G, hκ₁ t, if_pos h, hkG])
    · exact hGi (hc₁a t) (hva t) (by rw [hc₁G, hκ₁ t, if_neg h, hvG])
  have hc₂ : ∀ t, c₂ 0 t = if Real.cos t ≤ 0 then v 0 t else k 0 t := by
    intro t
    split_ifs with h
    · exact hGi (hc₂a t) (hva t) (by rw [hc₂G, hκ₂ t, if_pos h, hvG])
    · exact hGi (hc₂a t) (hka t) (by rw [hc₂G, hκ₂ t, if_neg h, hkG])
  have hc₁' : ∀ t, c₁' 0 t = if Real.cos t ≤ 0 then k' 0 t else v' 0 t := by
    intro t
    split_ifs with h
    · exact hGi (hc₁'a t) (hk'a t) (by rw [hc₁'G, hκ₁' t, if_pos h, hk'G])
    · exact hGi (hc₁'a t) (hv'a t) (by rw [hc₁'G, hκ₁' t, if_neg h, hv'G])
  have hc₂' : ∀ t, c₂' 0 t = if Real.cos t ≤ 0 then v' 0 t else k' 0 t := by
    intro t
    split_ifs with h
    · exact hGi (hc₂'a t) (hv'a t) (by rw [hc₂'G, hκ₂' t, if_pos h, hv'G])
    · exact hGi (hc₂'a t) (hk'a t) (by rw [hc₂'G, hκ₂' t, if_neg h, hk'G])
  have hk0 : ∀ t, (k 0 t) 0 = 0 ↔ Real.cos t = 0 := fun t => (hkS t).trans (hjS t)
  obtain ⟨k₁, k₂, -, hcl⟩ := exists_isConnectedSum_forall_closure_of_transverse k hk0
    (deriv_apply_zero_ne_zero_of_isFramedChart hGs hGS hτ hka hkG)
  have h1 := hcl id k v c₁ c₂ ε contDiff_id (fun t => by rw [deriv_id]; exact one_pos)
    (fun t => rfl) ⟨0, by simp⟩ (fun t => rfl) hk0 hε
    (fun t ht => hGi (hka t) (hva t) (by rw [hkG, hvG, hjw t ht]))
    (fun t => (hvS t).trans (hwS' t)) (hwv.symm.trans hwu) hc₁ hc₂
  have h2 := hcl φ k' v' c₁' c₂' ε' hφ hφd hφper hm
    (fun t => hGi (hk'a t) (hka (φ t)) (by rw [hk'G, hkG, hj' t]))
    (fun t => (hk'S t).trans (hj'S t)) hε'
    (fun t ht => hGi (hk'a t) (hv'a t) (by rw [hk'G, hv'G, hj'w' t ht]))
    (fun t => (hv'S t).trans (hw'S' t)) (hw'v'.symm.trans hw'u) hc₁' hc₂'
  exact ⟨hκc₁'.trans ((h2.1.trans h1.1.symm).trans hκc₁.symm),
    hκc₂'.trans ((h2.2.trans h1.2.symm).trans hκc₂.symm)⟩

/-- The circle of a framed chart: a trivial knot that runs along the image of the unit circle
under the chart, meets the set exactly at the parameters with `cos t = 0`, and agrees with the
curve of the chart near them. -/
theorem IsFramedChart.exists_closing_circle {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hτ : IsFramedChart S γ τ) :
    ∃ w : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, (∀ t, w 0 t = τ (unknotCurve t)) ∧
      w.IsotopicB unknot ∧ (∀ t, w 0 t ∈ S ↔ Real.cos t = 0) ∧
      ∃ η > 0, ∀ t, |Real.cos t| < η → γ t = w 0 t := by
  obtain ⟨hτc, hτi, hτd, hτS, ⟨η, hη, hτj⟩, -⟩ := hτ
  obtain ⟨w, hw, hwu⟩ := Link.exists_comp_isotopic_of_det_pos hτc hτi hτd unknot
  have hw0 : ∀ t, w 0 t = τ (unknotCurve t) := fun t => hw 0 t
  refine ⟨w, hw0, hwu, fun t => ?_, η, hη, fun t ht => ?_⟩
  · rw [hw0, hτS, unknotCurve_apply_zero]
  · rw [hw0, hτj t ht]

/-- **Closures along a framed chart exist.**  For a knot `j` with a framed chart `τ` at a
presented sphere, the left half of `j` closed by the right half of the circle of the chart, and
the right half of `j` closed by the left half of the circle, are knots. -/
theorem exists_closures_of_isFramedChart (hS : IsPresentedSphere S)
    (j : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hτ : IsFramedChart S (j 0) τ) :
    ∃ κ₁ κ₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then j 0 t else τ (unknotCurve t)) ∧
      ∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then τ (unknotCurve t) else j 0 t := by
  obtain ⟨w, hw, -, hwS, η, hη, hjw⟩ := hτ.exists_closing_circle
  obtain ⟨κ₁, κ₂, hκ₁, hκ₂⟩ := exists_closures_of_isPresentedSphere hS hτ hη hjw
    fun t => (hwS t).1
  exact ⟨κ₁, κ₂, fun t => by rw [hκ₁ t, hw t], fun t => by rw [hκ₂ t, hw t]⟩

/-- **The sum principle for framed charts.**  A knot `j` with a framed chart at a presented
sphere `S` is a connected sum of two knots `K₁` and `K₂` such that, for every reparametrisation
`j' = j ∘ φ` of `j` by a change of parameter that keeps the parameter `π / 2` up to a multiple of
the period, and every framed chart `τ` of `j'` at `S`, the left half of `j'` closed by the right
half of the circle of `τ` is isotopic to `K₁`, and the right half of `j'` closed by the left half
of the circle is isotopic to `K₂`. -/
theorem exists_isConnectedSum_forall_closure_of_isFramedChart (hS : IsPresentedSphere S)
    (j : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    {τ₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h₀ : IsFramedChart S (j 0) τ₀) :
    ∃ K₁ K₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, IsConnectedSum K₁ K₂ j ∧
      ∀ (φ : ℝ → ℝ) (j' κ₁ κ₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
        (τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        ContDiff ℝ ∞ φ → (∀ t, 0 < deriv φ t) →
        (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) →
        (∃ m : ℤ, φ (Real.pi / 2) = Real.pi / 2 + m * (2 * Real.pi)) →
        (∀ t, j' 0 t = j 0 (φ t)) → IsFramedChart S (j' 0) τ →
        (∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then j' 0 t else τ (unknotCurve t)) →
        (∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then τ (unknotCurve t) else j' 0 t) →
        κ₁.IsotopicB K₁ ∧ κ₂.IsotopicB K₂ := by
  obtain ⟨w₀, -, hw₀u, hw₀S, η₀, hη₀, hjw₀⟩ := h₀.exists_closing_circle
  obtain ⟨K₁, K₂, hK₁, hK₂⟩ := exists_closures_of_isPresentedSphere hS h₀ hη₀ hjw₀
    fun t => (hw₀S t).1
  refine ⟨K₁, K₂, isConnectedSum_of_isPresentedSphere hS h₀ hη₀ hjw₀ (fun t => (hw₀S t).1) hw₀u
    hK₁ hK₂, ?_⟩
  intro φ j' κ₁ κ₂ τ hφ hφd hφper hm hj' hτ hκ₁ hκ₂
  obtain ⟨w, hw, hwu, hwS, η, hη, hj'w⟩ := hτ.exists_closing_circle
  exact isotopic_closures_of_reparam_of_isPresentedSphere hS h₀ hφ hφd hφper hm hj' hτ.mem_iff
    hη₀ hjw₀ (fun t => (hw₀S t).1) hw₀u hK₁ hK₂ hη hj'w (fun t => (hwS t).1) hwu
    (fun t => by rw [hκ₁ t, hw t]) (fun t => by rw [hκ₂ t, hw t])

end Knot
