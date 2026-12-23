/-
The index of real one-forms once round a surgery triangle is odd.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.FormIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.EndFraming
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeRegular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.LatitudeLevel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Proofs.Slices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Round

/-!
# The index of real one-forms of a surgery triangle

The three bordisms of a surgery triangle, one after another, are a sum of a cylinder and the
projective plane along a circle.  On this sum there is one solution of low energy from a critical
class to itself for one circle of latitude.  So the linearised equation for a fixed circle has the
index `-1`, and modulo two this is the index of real one-forms.

## Main result

* `FurtherProofs.InstantonKnot.IsTriangle.IsTrace.odd_sum`: the sum of the three indices is odd.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold GaugeAnalysis
open Kirby (ProjectivePlane)

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit Join

namespace IsTriangle

variable {N : Fin 3 → FloerSlice} {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space}
  {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
  {hτ : IsTube (unroll κ)}
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
  {τ' : ∀ k, Circle × ℂ → (N k).Space} {h : IsTriangle N κ f ν f' ν' hτ ψ τ'} {b : Fin 3 → ℝ}
  {T : MetricFrame (𝓡 4) (Circuit hτ) 4} {F : QuaternionBundle T}
  {W : ∀ i, Bordism (fun _ : Unit => N i) fun _ : Unit => N (i + 1)}

/-- **The sum of the indices of real one-forms** on the three bordisms of a surgery triangle is odd,
if there are critical connections. -/
theorem IsTrace.odd_sum (hW : h.IsTrace F W) (hF : h.IsBundle F) (hb : h.IsTwisted b) {i : Fin 3}
    (hi : Nonempty (N i).data.CriticalClass) {k : Fin 3 → ℤ} (hk : ∀ j, (W j).HasFormIndex (k j)) :
    Odd (∑ j, k j) := by
  let _ := borel ProjectivePlane
  have : BorelSpace ProjectivePlane := ⟨rfl⟩
  obtain ⟨X₀, a, ha, hX₀⟩ := hW.hasFormIndex_sum hF.agreesAlong hk i
  obtain ⟨X, j, U, m, W', c, hX, -, hWi, hWo, hD⟩ :=
    hF.exists_latitudeSum (hb.pos i) (hb.dependsOn i) ha
  have hX' := hX.hasFormIndex hX₀
  -- a section of imaginary units
  obtain ⟨Q, -, -, hQ⟩ := hF.exists_isOfLine
  obtain ⟨s, hs⟩ := hQ.exists_isUnitSection
  have hu := ha.isUnitSection hs
  have hu' : X.bundle.IsUnitSection fun y => U (j.symm y) ((s ∘ a) (j.symm y)) :=
    ⟨MetricBundle.isSmooth_iff.2 fun y => MetricBundle.IsCovered.isSmoothAt hX.isCovered
      hX.isPositive.contMDiffOn_symm (hX.target_eq ▸ mem_univ y) (hu.isSmooth.isSmoothAt _),
      fun y => ((U _).norm_map _).trans (hu.norm_eq_one _),
      fun y => (re_apply_of_map_mul (hX.map_mul _) _).trans (hu.re_eq_zero _)⟩
  -- the solution of low energy
  let _ := borel X.Space
  have : BorelSpace X.Space := ⟨rfl⟩
  obtain ⟨D, hDτ, hDb, hD, -, -⟩ := hD
  obtain ⟨x⟩ := hi
  let B := ((N i).classEquiv.symm x).out
  have hB : (N i).datum.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B.1 := by
    rw [hDτ]
    exact (hb.hasTwist i B.2).anti (h.isFilling i).right
      (D.sum.size_pos.trans (D.sum.strictMono_size (by decide))) hDb.le B.2.1 fun p hp =>
        B.2.curvature_eq_zero (hb.toFun_eq_zero i B.2.1 hp.le)
  obtain ⟨t, ht⟩ := hD.exists_parameter B hB
  obtain ⟨r, hr, hrt⟩ := exists_between <| half_pos <| Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos t.sigmoid_pos) (mul_lt_of_lt_one_right Real.pi_pos t.sigmoid_lt_one)
  obtain ⟨A, hA, hAr, -⟩ := (ht r hr).1 hrt.le
  obtain ⟨L, hL, -, hL0⟩ := Problem.IsRegular.hasDimension <| hD.isRegular (N i).isRegular B
    (fun f hf hf0 h => (N i).isRegular.eq_zero_of_covForm B.2 ⟨hf, .of_compactSpace f, hf0⟩ h)
      hr hAr hrt hA
  -- the index of the linearised equation
  obtain ⟨A₀, R, hA₀, hn, hR⟩ := hA
  obtain ⟨C, hC⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  have hC' := m.bundle.imaginaryForms.isEmbedded hC
  have hb₀ := W'.exists_norm_le hA₀ hR
  have hN (k : Fin 1 ⊕ Fin 1) : (Sum.elim (fun _ => (N i).datum) (fun _ => (N i).datum) k :
      SliceDatum (𝓡 3)).term.IsRegular := by
    rcases k with k | k <;> exact (N i).isRegular
  obtain ⟨L', hL', -, h1⟩ := W'.hasDimension (D.isOver r).isAdapted hN hA₀ hR hb₀ hC'
    hAr.isSolution.isField hn ((D.isOver r).posDef t)
      (m.bundle.theory.isCondition_of_subsingleton fun _ _ => ()) ⟨L, hL⟩
  rw [hL'.eq hL, hL0, Module.finrank_self, Module.finrank_zero_of_subsingleton] at h1
  -- the ends of the model
  obtain ⟨R', hR'⟩ := (D.isOver r).isAdapted
  have key {σ : ℝ} (hσ : σ * σ = 1) {e e' : m.bundle.EndAt (N i).datum σ} (he : e.map = e'.map)
      (h1 : (e.toEnd hσ).IsSliceTermAfter (D.family r).fixedTerm.toFun R')
      (h2 : (e.toEnd hσ).IsConstantAfter A₀ (⟦B⟧ : (N i).datum.CriticalClass) R) :
      (e'.toEnd hσ).IsSliceTermAfter (D.family r).fixedTerm.toFun (max R R') ∧
        (e'.toEnd hσ).IsConstantAfter A₀ (⟦B⟧ : (N i).datum.CriticalClass) (max R R') := by
    obtain rfl : e = e' := by
      cases e
      cases e'
      cases he
      rfl
    exact ⟨fun A hA t y ht => h1 A hA t y ((le_max_right _ _).trans_lt ht), h2.imp fun b hb =>
      ⟨hb.1, fun t y ht => hb.2 t y ((le_max_left _ _).trans_lt ht)⟩⟩
  have h2 := key (by norm_num) hWi (hR' (.inl 0)) (hR (.inl 0))
  have h3 := key (by norm_num) hWo (hR' (.inr 0)) (hR (.inr 0))
  obtain ⟨ε, hε⟩ := exists_isCanonicalParity (N i).orientation
  have h4 := hX'.hasShiftFor hu' (ε := Sum.rec (fun _ => ε) fun _ => ε)
    (Sum.rec (fun _ => hε) fun _ => hε) m (D.family r).fixedTerm A₀ _ (max R R') hA₀ hb₀ hC'
      (Sum.rec (fun _ => (⟦B⟧ : (N i).datum.CriticalClass)) fun _ => ⟦B⟧)
      (Sum.rec (fun _ => h2.1) fun _ => h3.1) (Sum.rec (fun _ => h2.2) fun _ => h3.2)
  have h5 : ((Fintype.card (Unit ⊕ Unit) : ℕ) : ZMod 2) = 0 := rfl
  have h6 : ((D.family r).fixedTerm.sliceDeriv hA₀ hb₀ hC' 0).toLinearMap.index = -1 := by
    push_cast at h1
    linarith
  rw [h6, Fintype.sum_sum_type, h5, add_zero, Fintype.sum_unique, Fintype.sum_unique] at h4
  refine ZMod.intCast_eq_one_iff_odd.1 (Eq.trans ?_ (h4.symm.trans rfl))
  exact ((congrArg (· + _) (CharTwo.add_self_eq_zero _)).trans (zero_add _)).symm

end IsTriangle

end FurtherProofs.InstantonKnot
