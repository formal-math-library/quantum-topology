/-
The height column between the readings of a rectangle and of the turned one.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Space
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Column
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Points
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Velocity

/-!
# The correspondence of the linearisations under the turn

For readings of a rectangle of the dual height and of its turn, isomorphisms that conjugate the
parts in the sections and act on right-hand sides as the change between the readings make the
derivatives in the height and the section correspond with minus the inverse rate as factor.

## Main results

* `FloerTheory.RectangleSigns.exists_heightLinearization_turn`: **the correspondence**.
-/

open Set Filter Metric MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

/-- A column and conjugate parts in the sections give the correspondence. -/
theorem correspondence_of_column {W W' E E' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {D : ℝ × W →L[ℝ] E} {D' : ℝ × W' →L[ℝ] E'}
    {P : W →L[ℝ] W'} {Q : E →L[ℝ] E'} {κ : ℝ} {w : W'} (hcol : Q (D (1, 0)) = D' (κ, w))
    (h : ∀ η, Q (D.comp (ContinuousLinearMap.inr ℝ ℝ W) η) =
      D'.comp (ContinuousLinearMap.inr ℝ ℝ W') (P η)) (t : ℝ) (η : W) :
    Q (D (t, η)) = D' (κ * t, P η + t • w) := by
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h
  have e : (t, η) = t • ((1 : ℝ), (0 : W)) + ((0 : ℝ), η) := by simp
  have e' : (κ * t, P η + t • w) = t • (κ, w) + ((0 : ℝ), P η) := by
    simp [mul_comm, add_comm]
  rw [e, e', map_add, map_smul, map_add, map_smul, map_add, map_smul, hcol, h]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d} {k : ℝ}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ}
  {x y z v x' y' z' v' : SymmetricProductSpace S d}
  {M M' : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}

/-- **The correspondence.**  The derivatives in the height and the section at the readings of a
rectangle and of its turn correspond with factor minus the inverse rate. -/
theorem exists_heightLinearization_turn (hk : 1 / 5 ≤ k) (hk' : 1 / 5 ≤ dualHeight k)
    (hS : IsRectangleSpace a b c e J x y z v M)
    (hS' : IsRectangleSpace b c e a (turnedFamily J) x' y' z' v' M')
    {ξ : RectangleW d hk'} {ξ' : RectangleW d hk}
    (hr : IsRectangleReading a b c e J q hk' Φ Ψ 0 ξ)
    (hr' : IsRectangleReading b c e a (turnedFamily J) (turnPair q) hk Φ' Ψ' 0 ξ')
    (hclosed : IsClosed (range (sliceLinearization (turnedFamily J) hk Φ' 0 ξ')))
    (P : RectangleW d hk' →L[ℝ] RectangleW d hk)
    (Q : RectangleE d (dualHeight k) →L[ℝ] RectangleE d k)
    (hPQ : ∀ η, Q (sliceLinearization J hk' Φ 0 ξ η) =
      sliceLinearization (turnedFamily J) hk Φ' 0 ξ' (P η))
    (hQ : ∀ f : RectangleE d (dualHeight k), ⇑(Q f) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)]
      fun p => turnField Φ Ψ'
        ((p, holoMap (turnStrip k) p), Punctured.rep ξ (holoMap (turnStrip k) p))
        (conjAction (rectangleLead (dualHeight k) Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
            (holoMap (turnStrip k) p) ((0, 0), Punctured.rep ξ (holoMap (turnStrip k) p)))
          (changeFactor ({0, k} : Finset ℝ) ({0, dualHeight k} : Finset ℝ) (turnStrip k)
            (turnDeriv k) p) (f (holoMap (turnStrip k) p)))) :
    ∃ w : RectangleW d hk, ∀ t η, Q (heightLinearization J hk' Φ 0 ξ (t, η)) =
      heightLinearization (turnedFamily J) hk Φ' 0 ξ'
        (-(turnRate k)⁻¹ * t, P η + t • w) := by
  have hk0 := pos_of_fifth_le hk
  obtain ⟨x₁, y₁, z₁, v₁, V, W, ρ, R, hsm, hc, hq, -, hs, h0⟩ := hr
  obtain ⟨x₂, y₂, z₂, v₂, V', W', ρ', R', hsm', hc', hq', -, hs', -⟩ := hr'
  obtain ⟨_, hab⟩ := hS.coeff _ _ _ _ _ hk' Φ Ψ V W ρ R hc
  obtain ⟨_, hab'⟩ := hS'.coeff _ _ _ _ _ hk Φ' Ψ' V' W' ρ' R' hc'
  rw [add_zero] at hq hq'
  rw [hq] at hsm
  rw [hq'] at hsm'
  have hU : ∀ {h : ℝ}, 1 / 5 ≤ h → ((0, 0) : EuclideanSpace ℝ (Fin 0) × ℝ) ∈
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h) := fun hh =>
    have h := bandRadius_pos (pos_of_fifth_le hh)
    ⟨mem_univ _, neg_neg_iff_pos.2 h, h⟩
  have hξ := contDiffOn_section hc hs hsm
  have hξ' := contDiffOn_section hc' hs' hsm'
  have hV := fun p hp => (sectionPoint_mem hc hs (x := p) hp).1
  have hV' := fun p hp => (sectionPoint_mem hc' hs' (x := p) hp).1
  have hsub : ∀ {h : ℝ}, openStrip ⊆ rectangleStrip h := fun {h} p hp => by
    rw [rectangleStrip_eq]
    exact Punctured.openStrip_subset_puncturedStrip hp
  have heq : ∀ p ∈ openStrip, Φ' (p, Punctured.rep ξ' p) =
      Φ (holoMap (turnStrip k) p, Punctured.rep ξ (holoMap (turnStrip k) p)) := fun p hp => by
    rw [← (isBandSection_zero.1 hs').2 p (hsub hp),
      stripForm_turnPair hk0 hq (Punctured.openStrip_subset_puncturedStrip hp)]
    exact (isBandSection_zero.1 hs).2 _ (hsub (holoMap_turnStrip_mem hp))
  obtain ⟨g, hg, N₀, htail⟩ := exists_tail_readVelocity hc' hs' hξ'
  have hμ : ContDiffOn ℝ ∞ (turnShift k) (Punctured.puncturedStrip ({0, k} : Finset ℝ)) :=
    fun p hp => (contDiffAt_turnShift (cornerExp_ne_one_of_mem hp (by simp))).contDiffWithinAt
  have hvel : EqOn (readVelocity Φ' Ψ' (Punctured.rep ξ') (turnShift k)) (fun p => fderiv ℝ
      (fun p' => turnTransition Φ' Ψ' ((p, p'), Punctured.rep ξ' p')) p (turnShift k p))
      openStrip := fun p hp => by
    rw [readVelocity, fderivWithin_of_mem_nhds
      (mem_of_superset (isOpen_openStrip.mem_nhds hp) fun r hr =>
        Punctured.puncturedStrip_subset (Punctured.openStrip_subset_puncturedStrip (C := ({0, k} : Finset ℝ)) hr))]
    rfl
  obtain ⟨w, hw⟩ := exists_column_turn hk hk' hc.isChartFamily hc'.isChartFamily hab hab' (hU hk')
    (hU hk) hs.exists_norm_le hs'.exists_norm_le
    (hξ.mono Punctured.openStrip_subset_puncturedStrip)
    (hξ'.mono Punctured.openStrip_subset_puncturedStrip) (fun p hp => hV p (hsub hp))
    (fun p hp => hV' p (hsub hp)) heq h0 hclosed Q hQ
    (contDiffOn_readVelocity hc'.isChartFamily hξ' hμ
      fun p hp => hV' p (rectangleStrip_eq k ▸ hp))
    (fun p hp he => readVelocity_mem_realSubspace hc' hs' hξ'
      (fun r hr => Punctured.rep_mem_edge ξ' hr) hp he (turnShift_fst_eq_zero he))
    hvel hg htail
  refine ⟨w, fun t η => ?_⟩
  exact correspondence_of_column hw hPQ t η

end FloerTheory.RectangleSigns

end
