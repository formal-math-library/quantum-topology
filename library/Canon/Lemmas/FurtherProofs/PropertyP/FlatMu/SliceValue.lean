/-
Smooth values of twisted jets on a slice.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.BasePoint
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Basic

/-!
# Values of twisted jets on a slice

## Main result

* `FurtherProofs.PropertyP.IsProductPart.isConnection_sliceForm`: the smooth value on a slice is a
  twisted form.
-/

open scoped ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {G : Type*} [Group G] [MulAction G M] [Countable G] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {O : Set M}
  {w : M → FormSpace} {K : TwistedJets (twistForm q) imaginaryForms he}

omit [SigmaCompactSpace M] [Countable G] in
theorem HasValueOn.zero (O : Set M) :
    HasValueOn (0 : TwistedJets (twistForm q) imaginaryForms he) O 0 := by
  refine ⟨continuousOn_const, ae_restrict_of_ae ?_⟩
  filter_upwards [(IsSmoothJet.zero (twistForm q) imaginaryForms he).ae_eq] with x hx
  exact congrArg Prod.fst hx

/-- The continuous values of twisted jets are imaginary. -/
theorem HasValueOn.re_eq_zero (h : HasValueOn K O w) (ht : IsTwist e q) (hO : IsOpen O) {x : M}
    (hx : x ∈ O) (i : Fin 4) : (w x i).re = 0 := by
  have := isOpenPosMeasure_frameVolume he
  have h2 := ((mem_twistedLp_iff fun g => (ht.measurePreserving g).quasiMeasurePreserving).1
    K.2).1
  have h3 : (fun x => realPart (w x i)) =ᵐ[(frameVolume e).restrict O] fun _ => 0 := by
    filter_upwards [h.2, ae_restrict_of_ae h2] with x h3 h4
    rw [← h3]
    exact (mem_jetSubspace.1 h4).1 i
  exact Measure.eqOn_open_of_ae_eq h3 hO (realPart.continuous.comp_continuousOn
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).continuous.comp_continuousOn h.1))
      continuousOn_const hx

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction G N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **The smooth value of a twisted jet on a slice** is a twisted form. -/
theorem IsProductPart.isConnection_sliceForm (h : IsProductPart G f e univ τ R j)
    (ht : IsTwist e q) (ht' : IsTwist f q) (hO : IsOpen O) (hOG : ∀ (g : G), ∀ x ∈ O, g • x ∈ O)
    (hw : ContMDiffOn I 𝓘(ℝ, FormSpace) ∞ w O) (hK : HasValueOn K O w) {t : ℝ}
    (hj : ∀ y, j (t, y) ∈ O) : IsConnection J q (sliceForm R j (components w) t) := by
  refine fun i => ⟨?_, fun y => ?_, fun g y => ?_⟩
  · have h1 : ∀ k, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => components w k (j (t, y)) := fun k y =>
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k).contMDiff.comp_contMDiffOn hw).contMDiffAt
        (hO.mem_nhds (hj y))).comp y ((h.contMDiffAt (p := (t, y)) (mem_univ t)).comp y
          (contMDiff_const.prodMk contMDiff_id).contMDiffAt)
    have h2 : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => ∑ k, R y i.succ k • components w k (j (t, y)) :=
      contMDiff_finsetSum fun k _ => (h.contMDiff_turn i.succ k).smul (h1 k)
    exact h2
  · exact Finset.sum_induction _ (fun z : ℍ[ℝ] => z.re = 0) (fun a b ha hb => by simp [ha, hb]) rfl
      fun k _ => by
        rw [Quaternion.re_smul, components, hK.re_eq_zero ht hO (hj y), smul_zero]
  · have h1 : ∀ k, components w k (g • j (t, y)) = q g * components w k (j (t, y)) * (q g)⁻¹ :=
      fun k => congrArg (fun a : FormSpace => a k) (hK.apply_smul ht hO hOG g (hj y))
    simp only [sliceForm, productForm, h.turn_smul he ht ht' g (mem_univ t),
      h.smul g t y (mem_univ t), h1, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

end FurtherProofs.PropertyP
