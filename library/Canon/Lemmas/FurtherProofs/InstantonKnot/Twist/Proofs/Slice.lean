/-
Floer data whose critical connections are twisted along a knot.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Datum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Data
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.Proofs.Perturbation

/-!
# Slices with a twist

For each knot off the curve there are Floer data for which the perturbation vanishes in a solid
torus about the knot and the parallel sections of all critical connections over the solid torus
commute.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.exists_mem_criticalSet`: the critical connections of a
  slice.
* `FurtherProofs.InstantonKnot.exists_floerData_hasTwist`: the data.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold InstantonWeb InstantonFloer.Admissible GaugeAnalysis

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The critical connections of a slice are those of its data. -/
theorem FloerSlice.exists_mem_criticalSet (N : FloerSlice)
    {B : N.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : N.datum.term.IsCritical B) :
    ∃ B' ∈ criticalForms N.data.metric N.data.perturbation N.reference.spin,
      Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented (fun i => (N.data.isPositive i).1)
        (B' - N.reference.form) = B := by
  let := borel N.Space
  have : BorelSpace N.Space := ⟨rfl⟩
  exact ⟨_, (Official.ofCritical N.data.toWebData (fun i => (N.data.isPositive i).1) N.reference
    N.exists_term.choose_spec.2 ⟨B, hB⟩).2, Official.toForm_add_ofForm_sub N.data.toWebData _
      N.reference hB.1.2⟩

/-- **Slices with a twist.**  For each solid torus off the curve there are Floer data for which the
perturbation vanishes in a thinner one and the critical connections are twisted there. -/
theorem exists_floerData_hasTwist (A : Marked) {τ : Circle × ℂ → A.Y} (hτ : IsTube τ) {r : ℝ}
    (hr : 0 < r) (hτA : ∀ p, ‖p.2‖ ≤ r → τ p ∉ A.curve) :
    ∃ (a : FloerData A.orientation A.curve) (c : MarkedConnection a.atlas univ A.curve), ∃ b > 0,
      ∀ (d : OrientationData a) {ε : a.CriticalClass → ZMod 2} (hε : d.IsParity ε),
        let N : FloerSlice := ⟨A, a, d, ε, hε, c, SurgeryFrame.nonempty_orientedFrame _⟩
        (∀ B, N.datum.term.IsCritical B → N.datum.bundle.HasTwist (τ '' {p | ‖p.2‖ < b}) B) ∧
        (∀ B p, N.datum.bundle.IsConnection B → ‖p.2‖ ≤ b → N.datum.term.toFun B (τ p) = 0) ∧
        DependsOn N.datum.term.majorant.toFun (τ '' {p | ‖p.2‖ ≤ b})ᶜ := by
  obtain ⟨e⟩ := SurgeryFrame.nonempty_orientedFrame A.orientation
  obtain ⟨𝒜, g, hA, ho⟩ := exists_geometry e
  have hA' i := (hA i).1
  obtain ⟨c⟩ := Official.nonempty_markedConnection (A := 𝒜) A.orientation A.isTransverseCurve hA'
  obtain ⟨π₀, b₀, hb₀, hπ₀, hnd, htw⟩ := exists_isNondegenerate_hasTwist g hA ho A.isTransverseCurve
    (A.hasNoParallel ho g) hτ hr hτA c
  have hC := isTransverseCurve_union (isTransverseCurve_neg_one A.isTransverseCurve)
    hτ.isTransverseCurve_core (disjoint_left.2 fun x hx ⟨a, ha⟩ => hτA (a, 0) (by simpa using hr.le)
      (by rwa [show τ (a, 0) = x from ha]))
  have hcore : (range fun a : Circle => τ (a, 0)) ⊆ τ '' {p | ‖p.2‖ ≤ b₀} := by
    rintro _ ⟨a, rfl⟩
    exact ⟨(a, 0), by simpa using hb₀.le, rfl⟩
  obtain ⟨π₁, hπ₁, hcrit, hgood⟩ := Official.exists_isGoodUpTo_append e ho hA' A.isTransverseCurve
    hC (hπ₀.mono hcore) c (fun B hB => hnd ⟨c.bundle, B, hB.1, c.spin, c.isMarking⟩ hB) 5
  obtain ⟨b₁, hb₁, hπ₁⟩ := hτ.exists_allAvoid hπ₁
  -- the perturbation vanishes in a thin solid torus
  have hint {b b' : ℝ} (h : b < b') : τ '' {p | ‖p.2‖ ≤ b} ⊆ interior (τ '' {p | ‖p.2‖ ≤ b'}) :=
    (image_mono fun p hp => (show ‖p.2‖ ≤ b from hp).trans_lt h).trans (interior_maximal
      (image_mono fun p hp => (show ‖p.2‖ < b' from hp).le) (hτ.isOpen_image _))
  set b₂ := min b₀ b₁
  have hb₂ : 0 < b₂ := lt_min hb₀ hb₁
  have hall : AllAvoid (List.append π₀ π₁) (τ '' {p | ‖p.2‖ ≤ b₂}) := List.forall_append.2
    ⟨hπ₀.mono (image_mono fun p hp => le_trans (show ‖p.2‖ ≤ b₂ from hp) (min_le_left _ _)),
      hπ₁.mono (image_mono fun p hp => le_trans (show ‖p.2‖ ≤ b₂ from hp) (min_le_right _ _))⟩
  refine ⟨A.floerData hA ho g hgood, c, b₂ / 2, half_pos hb₂, fun d ε hε => ?_⟩
  intro N
  refine ⟨fun B hB => ?_, fun B p hB hp => ?_, ?_⟩
  · obtain ⟨B', hB', hcB⟩ : ∃ B' ∈ criticalForms g (List.append π₀ π₁) c.spin,
        Official.toForm (I := 𝓡 3) g ho hA' (B' - c.form) = B := N.exists_mem_criticalSet hB
    have hc' : B' ∈ criticalForms g π₀ c.spin := hcrit ▸ hB'
    borelize A.Y
    obtain ⟨S, ⟨-, hSK⟩, hS⟩ := Official.exists_isSmoothTerm (I := 𝓡 3) g ho hA' π₀ c.spin
      c.isConnection
    have hBS := (Official.isCritical_toForm_iff g ho hA' c.isConnection hS hc'.1).2 hc'
    have h1 := htw _ hc'
    rw [hcB] at h1 hBS
    refine h1.anti hτ (half_pos hb₂) (by linarith [min_le_left b₀ b₁]) hB.1 fun p hp i j => ?_
    exact hBS.curvature_eq_zero (S.toFun_eq_zero_of_dependsOn (hSK _ hπ₀) hB.1 (interior_maximal
      (image_mono fun p hp => (show ‖p.2‖ < b₀ from hp).le) (hτ.isOpen_image _) ⟨p, hp, rfl⟩)) i j
  · exact N.datum.term.toFun_eq_zero_of_dependsOn (N.dependsOn_majorant_term hall) hB
      (hint (half_lt_self hb₂) ⟨p, hp, rfl⟩)
  · exact N.dependsOn_majorant_term (hall.mono (image_mono fun p hp =>
      (show ‖p.2‖ ≤ b₂ / 2 from hp).trans (half_le_self hb₂.le)))

end FurtherProofs.InstantonKnot
