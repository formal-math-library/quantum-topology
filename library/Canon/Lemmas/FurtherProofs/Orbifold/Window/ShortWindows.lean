/-
Perturbations in short windows of the ends of a four-orbifold detect all obstructions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Window.HiddenForms

/-!
# Short windows of ends

On some ends of a four-orbifold, at least one for each component, the equation is perturbed by twin
traces in a short window.  Before the window the slices of a solution run along the gradient of the
Chern-Simons function, for a time in which a line of short period has more energy than the solution.
So the solution has no short periods, and the twin traces in the window detect all obstructions.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreWindowTerms.isOntoWith_of_lt_integral`
-/

open scoped Manifold ContDiff Quaternion
open Set Filter MeasureTheory TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.InstantonKnot (pathForm pathVelocity)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open OrbifoldSpace RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  [Finite κ] {N : κ → SliceDatum (𝓡 3)} [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ}
  {W : F.Ends N ε} {𝒟 : Type*} {S : (𝒟 →₀ ℝ) → ∀ k, SliceTerm (N k).bundle} {φ b : ℝ → ℝ}
  {α β t₀ L r : ℝ} {P : Perturbation F} {Q : (𝒟 →₀ ℝ) → Perturbation F} {A : M → FormSpace}
  {J : Type*} {k : J → κ} {U : ∀ j, Opens (RegularPart (𝓡 3) (N (k j)).Slice)}
  {o : ∀ j, Manifold.Orientation (𝓡 3) (U j)} {e : ∀ j, OrientedFrame (o j)}
  {R : ∀ j, Set (N (k j)).Slice} {χ : ∀ j, (ℝ → U j) → ℝ} {x₀ : ∀ j, U j}

/-- **Detection in short windows** of the ends `k j`, between the times `t₀` and `t₀ + L`. -/
theorem AreWindowTerms.isOntoWith_of_lt_integral
    (h : W.AreWindowTerms S φ (fun t => b (t - t₀)) α β P Q) (hN : ∀ k, (N k).term.IsRegular)
    (hφ0 : ∀ t ≤ t₀ + L + r, φ t = 0) (hφ1 : ∀ t, β ≤ t → φ t = 1) (hb : IsWindow L b) (hL : 0 < L)
    (hr : 0 < r) (ht₀ : r + 1 / 4 < t₀)
    (hM : ∀ Z : Set M, IsClopen Z → Z.Nonempty → ∃ j, ∃ y ∈ Z, y ∈ (W.endAt (k j)).map.target)
    (V : ∀ j, (N (k j)).bundle.Trivialization (e j))
    (hχ : ∀ j, IsSign {y : U j | y.1.1 ∈ R j} (χ j)) (hU : ∀ j, IsFull (U j))
    (hR : ∀ j, IsOpen (R j)) (hR' : ∀ j, IsPreconnected (R j)) (hx₀ : ∀ j, (x₀ j).1.1 ∈ R j)
    (hD : ∀ j (D : TwinData {y : U j | y.1.1 ∈ R j}), ∃ d, (∀ a, (N (k j)).bundle.IsConnection a →
      (S (Finsupp.single d 1) (k j)).function a = D.eval (e j) (χ j) ((V j).connection a)) ∧
        ∀ l ≠ k j, ∀ a, (N l).bundle.IsConnection a → (S (Finsupp.single d 1) l).function a = 0)
    {c : 𝒟 →₀ ℝ}
    (hS : ∀ j, TwinBundle.DependsOnTwins ⟨(N (k j)).bundle, V j, χ j, hχ j⟩ (S c (k j)))
    (hS0 : ∀ j a, (0 : SliceTerm (N (k j)).bundle).IsCritical a → (S c (k j)).toFun a ≠ 0)
    (hSO : ∀ j, ∃ O : Set (N (k j)).Slice, IsOpen O ∧ O.Nonempty ∧
      ∀ a, (N (k j)).bundle.IsConnection a → ∀ y ∈ O, (S c (k j)).toFun a y = 0) {K : ℝ}
    (hK0 : 0 ≤ K)
    (hK : ∀ j a, (N (k j)).bundle.IsConnectionPath a → (∀ s ∈ Ioo (-r) (L + r), ∀ x,
      pathVelocity a s x = -(0 : SliceTerm (N (k j)).bundle).gradient (a s) x) →
        ¬(0 : SliceTerm (N (k j)).bundle).IsCritical (a 0) → ∀ t ∈ Icc 0 L, ∀ t' ∈ Icc 0 L,
          t ≠ t' → (N (k j)).bundle.IsIrreducibleOver (R j) (a t) →
            IsTwin (e j) {y : U j | y.1.1 ∈ R j} (x₀ j) 1 ((V j).connection (a t))
              ((V j).connection (a t')) →
                K < ∫ s in (-r)..0, (N (k j)).bundle.sliceEnergy (pathForm a) s)
    (hA : F.IsSolution (P + Q c).toFun A) {x : ∀ k, (N k).CriticalClass} (hx : A ∈ W.withLimits x)
    (hirr : ∀ j t, ε (k j) * t - t₀ ∈ Ioo 0 L →
      (N (k j)).bundle.IsIrreducibleOver (R j) ((W.toEnd (k j)).slice A t))
    (hE : ∫⁻ y in {y | W.time y ≤ β}, ENNReal.ofReal (F.energyDensity A y) ∂T.volume ≤
      ENNReal.ofReal K) :
    (P + Q c).IsOntoWith (range fun d => Q (Finsupp.single d 1)) A := by
  refine h.isOntoWith_of_forall_exists hφ0 hφ1 hb hr ht₀ hL hN (fun Z hZ hne => ?_) hA hx
    fun ψ hψ hψ0 hψQ Z hZ hne => ?_
  · obtain ⟨j, y, hyZ, hy⟩ := hM Z hZ hne
    obtain ⟨p, hp, rfl⟩ := (W.endAt (k j)).map.image_source_eq_target ▸ hy
    exact ⟨_, hyZ, (((W.endAt (k j)).mem_source_map p).1 hp).trans_eq
      (W.isEndSystem.apply_map (k j) p hp).symm⟩
  obtain ⟨j, hj⟩ := hM Z hZ hne
  refine ⟨k j, hj, ?_⟩
  have : SecondCountableTopology (N (k j)).Slice :=
    OrbifoldSpace.secondCountableTopology_quotient (𝓡 3) (N (k j)).Slice
  obtain ⟨a, w, hw, hirr', haK, hwψ⟩ :=
    h.exists_isHidden hφ0 hφ1 hb hr ht₀ (V j) (hχ j) (hD j) hA hK0 hE hψ hψ0 hψQ
  obtain ⟨O, hO, hO', hSO⟩ := hSO j
  have ha := hw.isConnectionPath
  have hi (t : ℝ) (ht : t ∈ Ioo 0 L) : (N (k j)).bundle.IsIrreducibleOver (R j) (a t) := by
    obtain ⟨s, hs, h1⟩ := hirr' t ht
    obtain ⟨g, hg, h1⟩ := h1.symm
    exact .of_gaugeTransform hg (h1 ▸ hirr j s hs)
  refine hwψ fun t ht => hw.eq_zero hL hr hb (hU j) (hR j) (hR' j) (hx₀ j) (hS j)
    (fun t ht => ((isOpen_Ioo.eventually_mem ht).mono hi).frequently) (hS0 j) hO hO' hSO
      (fun h0 t ht t' ht' hne hit htw => (hK j a ha (fun s hs x => ?_) (fun hc => ?_) t ht t' ht'
        hne hit htw).not_ge ?_) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · refine (hw.velocity_eq s x hs).trans (congrArg (-·) (PiLp.ext fun i =>
      congrArg ((N (k j)).bundle.curvature (a s) (i + 1) (i + 2) x + ·) ?_))
    show b s • (S c (k j)).toFun (a s) x i = 0
    by_cases hs' : s ∈ Ioo 0 L
    · rw [h0 s (Ioo_subset_Icc_self hs'), Pi.zero_apply, PiLp.zero_apply, smul_zero]
    · rw [hb.eq_zero s hs', zero_smul]
  · exact hS0 j _ hc (h0 0 ⟨le_rfl, hL.le⟩)
  · rw [intervalIntegral.integral_of_le (neg_nonpos.2 hr.le), integral_Ioc_eq_integral_Ioo]
    refine (integral_congr_ae (ae_of_all _ fun s => integral_congr_ae (ae_of_all _
      fun y => ?_))).trans_le (haK (-r) 0 le_rfl (by linarith))
    simp only [ha.curvature_pathForm_zero, PiLp.norm_sq_eq_of_L2]

end FurtherProofs.Orbifold.QuaternionBundle.Ends
