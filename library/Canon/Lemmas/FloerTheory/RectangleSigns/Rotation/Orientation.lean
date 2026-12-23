/-
Orientations of the operators on the triangle under the rotation.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.SquareSigns

/-!
# The rotation of orientations

Scaling to `i` commutes with the rotation up to a segment of potentials near the corners, so the
orientation of a rotated operator is that of the operator times the sign by which the rotation
changes the orientations of the normal forms.  Only the rotated pair need be tamed: a family
rotated twice need not be static at the ends.

## Main results

* `FloerTheory.RectangleSigns.triangleOrientationSign_rotatedRep`: the law.
-/

open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open FloerAnalysis (cornerCoord EndomorphismFamily TriangleClass)
open FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip IsOverTriangle triangleOperator frameStructure
  triangleSections triangleTargets triangleForms scaleBy)
open ContinuousLinearMap (IsFredholm)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {F : FramedTriple (d := d) Tα Tβ Tγ} {ψ : TriangleClass Tα Tβ Tγ x y v}
  {ψ' : TriangleClass Tγ Tα Tβ v x y} {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {r : StripRep d X}

variable [Fact ((1 : ℝ≥0∞) ≤ 4)] {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} {ρ : ℤ} {b : StripBorder d}

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Changes by structures that move continuously carry transported signs. -/
theorem transportSign_of_structureChanges {A : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {D D' : ℝ → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ} (hh : ∀ τ, HasStructureEnds (A τ))
    (hA : IsSupContinuous A (Icc 0 1)) (hD : IsTriangleFredholmFamily D (Icc 0 1))
    (hD' : IsTriangleFredholmFamily D' (Icc 0 1))
    (hint : ∀ τ ∈ Icc (0 : ℝ) 1, (structureChange (A τ) (hh τ)).Intertwines (D τ) (D' τ))
    {f₀ f₁ : StripBorder d} {σ : ℤ}
    (hf₀ : f₀.IsFraming (D 0) (triangleSections d) (triangleTargets d) (triangleForms d))
    (hf₁ : f₁.IsFraming (D 1) (triangleSections d) (triangleTargets d) (triangleForms d))
    (hσ : TransportSign D (triangleSections d) (triangleTargets d) (triangleForms d) f₀ f₁ σ) :
    (f₀.transport (structureTarget (A 0)) (rotateChange d).back).IsFraming (D' 0)
      (triangleSections d) (triangleTargets d) (triangleForms d) ∧
    (f₁.transport (structureTarget (A 1)) (rotateChange d).back).IsFraming (D' 1)
      (triangleSections d) (triangleTargets d) (triangleForms d) ∧
    TransportSign D' (triangleSections d) (triangleTargets d) (triangleForms d)
      (f₀.transport (structureTarget (A 0)) (rotateChange d).back)
      (f₁.transport (structureTarget (A 1)) (rotateChange d).back) σ := by
  have m0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have m1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  obtain ⟨L, hc, hL⟩ := hD
  obtain ⟨L', hc', hL'⟩ := hD'
  exact ⟨(structureChange (A 0) (hh 0)).isFraming (hint 0 m0) hf₀,
    (structureChange (A 1) (hh 1)).isFraming (hint 1 m1) hf₁,
    transportSign_of_changes (triangleSpaces d) (C := fun τ => structureChange (A τ) (hh τ)) hint
      (fun _ => rfl) (fun w hw => exists_continuous_structureTarget hh hA hw)
      (fun τ hτ => (hL τ hτ).1) (fun τ hτ => (hL τ hτ).2) hc (fun τ hτ => (hL' τ hτ).1)
      (fun τ hτ => (hL' τ hτ).2) hc' hf₀ hf₁ hσ⟩

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [Fact ((1 : ℝ≥0∞) ≤ 4)] in
/-- The change by a structure depends on its values on the triangle. -/
theorem structureTarget_congr {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : ∀ p ∈ triangleStrip, A p = B p) (g : ℝ × ℝ → Fin d → ℂ) :
    structureTarget A g = structureTarget B g := by
  funext p
  by_cases hp : p ∈ triangleStrip
  · rw [structureTarget_apply _ hp, structureTarget_apply _ hp, h _ (mapsTo_cornerCoord hp)]
  · rw [structureTarget_of_notMem _ hp, structureTarget_of_notMem _ hp]

/-- **The moving change** carries the transported sign to the side of the square at zero. -/
theorem transportSign_rotationHomotopy_left
    (hK' : IsTamedTriangleFamily Tγ Tα Tβ K') (hKK' : IsRotatedFamily K K')
    (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle (rotatedRep r K) K' ψ')
    (hF : F.ExtendsLocally)
    (hSc : IsTriangleFredholmFamily (triangleScalingOperator r K) (Icc 0 1))
    {f : StripBorder d} {σ : ℤ}
    (hf : f.IsFraming (triangleScalingOperator r K 0) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hσ : TransportSign (triangleScalingOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d) f b σ) :
    (f.transport (structureTarget (frameStructure r (scaledFamily 0 K)))
        (rotateChange d).back).IsFraming
      (triangleOperator (rotationHomotopy r K K' (0, 0)) (scaledFamily 0 K')) (triangleSections d)
      (triangleTargets d) (triangleForms d) ∧
    (b.transport (structureTarget (frameStructure r K)) (rotateChange d).back).IsFraming
      (triangleOperator (rotationHomotopy r K K' (0, 1)) (scaledFamily 1 K')) (triangleSections d)
      (triangleTargets d) (triangleForms d) ∧
    TransportSign (fun τ => triangleOperator (rotationHomotopy r K K' (0, τ)) (scaledFamily τ K'))
      (triangleSections d) (triangleTargets d) (triangleForms d)
      (f.transport (structureTarget (frameStructure r (scaledFamily 0 K))) (rotateChange d).back)
      (b.transport (structureTarget (frameStructure r K)) (rotateChange d).back) σ := by
  have m0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have m1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  obtain ⟨hA, -⟩ := eventually_scaled_of_rotated hK' hKK' hr' hF
  -- the scaling, extended to the line
  obtain ⟨t, ht, htI⟩ : ∃ t : ℝ → ℝ, (∀ τ ∈ Icc (0 : ℝ) 1, t τ = τ) ∧ ∀ τ, t τ ∈ Icc (0 : ℝ) 1 :=
    ⟨fun τ => (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ), fun τ hτ => by simp [projIcc_of_mem _ hτ],
      fun τ => (projIcc (0 : ℝ) 1 zero_le_one τ).2⟩
  have hint : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ c, c = τ →
      ∀ hc : HasStructureEnds (frameStructure r (scaledFamily c K)),
        (structureChange _ hc).Intertwines (triangleScalingOperator r K τ)
          (triangleOperator (rotationHomotopy r K K' (0, τ)) (scaledFamily τ K')) := by
    rintro τ hτ c rfl hc
    exact structureChange_intertwines_scaled hKK' hSc hτ hc
  have h1 : triangleScalingOperator r K 1 = triangleOperator r K :=
    triangleOperator_scaled_one_of_rotated hK' hKK' hr'
  have key := transportSign_of_structureChanges
    (A := fun τ => frameStructure r (scaledFamily (t τ) K))
    (fun τ => hasStructureEnds_of_rotated hK' hKK' hr' (htI τ))
    (fun τ₀ hτ₀ ε hε => by
      beta_reduce
      rw [ht τ₀ hτ₀]
      filter_upwards [hA τ₀ hτ₀ ε hε, self_mem_nhdsWithin] with τ hτ hmem p hp
      rw [ht τ hmem]
      exact hτ p hp)
    (D := triangleScalingOperator r K)
    (D' := fun τ => triangleOperator (rotationHomotopy r K K' (0, τ)) (scaledFamily τ K'))
    hSc
    ((isTriangleFredholmFamily_rotationHomotopy hK' hKK' hr hr' hF).comp
      (γ := fun τ => ((0 : ℝ), τ)) (continuousOn_const.prodMk continuousOn_id)
      fun τ hτ => ⟨m0, hτ⟩)
    (fun τ hτ => hint τ hτ _ (ht τ hτ) _) hf (by rw [h1]; exact hb) hσ
  have eb : b.transport (structureTarget (frameStructure r (scaledFamily 1 K)))
      (rotateChange d).back =
        b.transport (structureTarget (frameStructure r K)) (rotateChange d).back := by
    obtain ⟨n, n', ψb, Q, M⟩ := b
    exact congrArg (fun a => (⟨n, n', a, fun u => Q ((rotateChange d).back u), M⟩ : StripBorder d))
      (funext fun j => structureTarget_congr
        (fun p hp => frameStructure_scaled_one_of_rotated hK' hKK' hp) (ψb j))
  rw [ht 0 m0, ht 1 m1, eb] at key
  exact key

omit [Fact ((1 : ℝ≥0∞) ≤ 4)] in
/-- A constant path transports a framing to itself with the sign one. -/
theorem transportSign_self_of_eq [Fact ((1 : ℝ≥0∞) ≤ 4)]
    {D : ℝ → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ} (h : IsTriangleFredholmFamily D (Icc 0 1))
    (hD : ∀ u, D u = D 0)
    (hb : b.IsFraming (D 0) (triangleSections d) (triangleTargets d) (triangleForms d)) :
    TransportSign D (triangleSections d) (triangleTargets d) (triangleForms d) b b 1 := by
  obtain ⟨L, -, hL⟩ := h
  have m0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  refine transportSign_congr (D := fun _ => D 0) (fun u _ w _ => (congrFun (hD u) w).symm) ?_
  obtain ⟨n, n', ψb, Q, M⟩ := b
  obtain ⟨ℓ, hℓ⟩ := (triangleSpaces d).exists_borderForms hb.2.1
  exact (triangleSpaces d).transportSign_of_varying (Dt := fun _ => D 0) (Lt := fun _ => L 0)
    (ψ := fun _ => ψb) (Q := fun _ => Q) (M := fun _ => M)
    (eψ := fun _ j => (triangleSpaces d).tgt ⟨ψb j, hb.1 j⟩) (ℓ := fun _ => ℓ)
    (fun _ _ => (hL 0 m0).1) (fun _ _ => (hL 0 m0).2) continuousOn_const (fun _ _ => hb)
    (fun _ _ _ _ => rfl) continuousOn_const (fun _ _ => hℓ) continuousOn_const continuousOn_const

omit [Fact ((1 : ℝ≥0∞) ≤ 4)] in
/-- **Orientations under the rotation.** -/
theorem triangleOrientationSign_rotatedRep (hsgn : IsTriangleSignSystem s sgn)
    (hF : F.ExtendsLocally) (hK' : IsTamedTriangleFamily Tγ Tα Tβ K')
    (hKK' : IsRotatedFamily K K')
    (hSc : IsTriangleFredholmFamily (triangleScalingOperator r K) (Icc 0 1))
    (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle (rotatedRep r K) K' ψ')
    (hρ : ∀ (k : ℤ) (S) (f : StripBorder d),
      IsTrianglePotential (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v)) S →
      IsTriangleFraming f S →
        sgn (-(shiftEnd k (F.ac.angle v))) (F.ab.angle x) (-(F.bc.angle y)) (rotatePotential S)
            (f.transport (rotateChange d).out (rotateChange d).back) =
          ρ * sgn (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v)) S f)
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    triangleOrientationSign sgn (rotatedTriple F) v x y K' (rotatedRep r K)
        (b.transport (structureTarget (frameStructure r K)) (rotateChange d).back) =
      ρ * triangleOrientationSign sgn F x y v K r b := by
  have m0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have m1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have hR₀ := isOverTriangle_scaled_of_rotated hK' hKK' hr' hr m0
  have hR₀' := hK'.isOverTriangle_scaled hr' m0
  have hc₀ := isComplexFamily_scaledFamily_zero K
  have hc₀' := isComplexFamily_scaledFamily_zero K'
  have hrot₀ := isOverTriangle_rotatedRep_scaled hK' hKK' hr hr' m0
  have hH := isTriangleFredholmFamily_rotationHomotopy hK' hKK' hr hr' hF
  obtain ⟨k, G, hG, -⟩ := exists_triangle_gauge (Jab := fun _ => K 0) (Jbc := fun _ => K 0)
    (Jac := fun _ => K 0) hF hR₀ hc₀
  obtain ⟨f, hf⟩ := hSc.exists_framing m0
  obtain ⟨σ, hσ⟩ := hSc.exists_transportSign f b
  rw [triangleOrientationSign_eq hR₀ hSc hsgn.isModelSign hG hf hσ]
  obtain ⟨hf', hb', hσE⟩ :=
    transportSign_rotationHomotopy_left hK' hKK' hr hr' hF hSc hf hb hσ
  have hS' : IsTriangleFredholmFamily (triangleScalingOperator (rotatedRep r K) K') (Icc 0 1) := by
    rw [← triangleScalingOperator_eq_rotationHomotopy]
    exact hH.comp (γ := fun τ => ((1 : ℝ), τ)) (continuousOn_const.prodMk continuousOn_id)
      fun τ hτ => ⟨m1, hτ⟩
  obtain ⟨g, hg⟩ := hS'.exists_framing m0
  obtain ⟨σ', hσ'⟩ := hS'.exists_transportSign g
    (b.transport (structureTarget (frameStructure r K)) (rotateChange d).back)
  have hbot := hH.comp (γ := fun u => (u, (0 : ℝ))) (continuousOn_id.prodMk continuousOn_const)
    fun u hu => ⟨hu, m0⟩
  have htop := transportSign_self_of_eq
    (hH.comp (γ := fun u => (u, (1 : ℝ))) (continuousOn_id.prodMk continuousOn_const)
      fun u hu => ⟨hu, m1⟩)
    (fun u => (triangleOperator_rotationHomotopy_one hK' hKK' hr' u).trans
      (triangleOperator_rotationHomotopy_one hK' hKK' hr' 0).symm) hb'
  obtain ⟨τi, hτi⟩ := hbot.exists_transportSign
    (f.transport (structureTarget (frameStructure r (scaledFamily 0 K))) (rotateChange d).back) g
  have e1 := triangleScalingOperator_eq_rotationHomotopy (r := r) (K := K) (K' := K')
  have hg' : g.IsFraming (triangleOperator (rotationHomotopy r K K' (1, 0)) (scaledFamily 0 K'))
      (triangleSections d) (triangleTargets d) (triangleForms d) := by
    rw [← congrFun e1 0] at hg
    exact hg
  have hb'' := hb'
  rw [triangleOperator_rotationHomotopy_one hK' hKK' hr' 0,
    ← triangleOperator_rotationHomotopy_one hK' hKK' hr' 1] at hb''
  have hσ'' := hσ'
  rw [← e1] at hσ''
  have hsq := hH.transportSign_square hf' hg' hb' hb'' hσE htop hτi hσ''
  have hf₀ := hf'
  rw [triangleOperator_rotationHomotopy_zero,
    ← frameStructure_scaledTriangleRep r K (scaledFamily 0 K) 0] at hf₀
  obtain ⟨H, hH₂, hgs⟩ := triangleGaugeSign_rotated hsgn hR₀ hc₀ hrot₀ hc₀' hG (hρ k) hf hf₀
  rw [frameStructure_scaledTriangleRep] at hgs
  have hend := triangleGaugeSign_rotationHomotopy hsgn.isModelSign hK' hKK' hr hr' hH₂ hf' hg'
    hτi
  have hm : (scaledTriangleRep (rotatedRep r K) K' 0).map =
      (rotatedRep (scaledTriangleRep r K 0) (scaledFamily 0 K)).map :=
    (stripRep_map_mk _ _ _ _).trans ((map_rotatedRep r K).trans
      ((map_rotatedRep _ _).trans (congrArg (· ∘ cornerCoord) (stripRep_map_mk _ _ _ _))).symm)
  have hm' : (scaledTriangleRep (rotatedRep r K) K' 0).frame =
      (rotatedRep (scaledTriangleRep r K 0) (scaledFamily 0 K)).frame :=
    (stripRep_frame_mk _ _ _ _).trans ((frame_rotatedRep r K).trans
      ((frame_rotatedRep _ _).trans (congrArg (· ∘ cornerCoord) (stripRep_frame_mk _ _ _ _))).symm)
  rw [triangleOrientationSign_eq hR₀' hS' hsgn.isModelSign (isTriangleGauge_of_eq hH₂ hm hm') hg
    hσ', hend, hgs]
  linear_combination (-(ρ * triangleGaugeSign sgn F (scaledTriangleRep r K 0) x y v k G f)) * hsq

end FloerTheory.RectangleSigns

end
