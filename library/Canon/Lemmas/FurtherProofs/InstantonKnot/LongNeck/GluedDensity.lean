/-
The density of the volume near glued solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.DensityLimit

/-!
# The density of the volume near glued solutions

Families of solutions near glued ones have derivatives which tend to glued derivatives.  Then the
density of the volume in these families tends to the product of the densities on the halves.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.tendsto_abs_det`.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Limits of determinants of coordinates in terms of pairs. -/
private theorem tendsto_abs_det_of_inner {ι : Type*} {l : Filter ι} {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] {k k' n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k'))
    (he : ∀ v w, ⟪(e v).1, (e w).1⟫ + ⟪(e v).2, (e w).2⟫ = ⟪v, w⟫) {f : ∀ i, Fin n → V i}
    {u : ∀ i, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k') →L[ℝ] V i}
    {d : ∀ i, EuclideanSpace ℝ (Fin n) →L[ℝ] V i}
    (h : ∀ᶠ i in l, Orthonormal ℝ (f i) ∧ ∀ w, u i w ∈ Submodule.span ℝ (range (f i)))
    (hu : ∀ v w, Tendsto (fun i => ⟪u i v, u i w⟫) l (𝓝 (⟪v.1, w.1⟫ + ⟪v.2, w.2⟫)))
    {C' : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {C'' : EuclideanSpace ℝ (Fin k') →L[ℝ] EuclideanSpace ℝ (Fin k')}
    (hd : ∀ v w, Tendsto (fun i => ⟪u i v, d i w⟫) l
      (𝓝 (⟪v.1, C' (e w).1⟫ + ⟪v.2, C'' (e w).2⟫))) :
    Tendsto (fun i => |(innerCoordinates (f i) ∘L d i).det|) l (𝓝 (|C'.det| * |C''.det|)) := by
  have h1 (m : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
      ⟪EuclideanSpace.single m (1 : ℝ), v⟫ = v m := by
    simp [EuclideanSpace.inner_single_left]
  have h2 : ((e.symm : _ →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘L C'.prodMap C'' ∘L
      (e : EuclideanSpace ℝ (Fin n) →L[ℝ] _)).det = C'.det * C''.det :=
    (LinearMap.det_conj (C'.prodMap C'').toLinearMap e.symm.toLinearEquiv).trans
      (LinearMap.det_prodMap _ _)
  rw [← abs_mul, ← h2]
  refine tendsto_abs_det_innerCoordinates (u := fun i => u i ∘L (e : _ →L[ℝ] _))
    (h.mono fun i hi => ⟨hi.1, fun w => hi.2 (e w)⟩) (fun m n => ?_) fun m n => ?_
  · have h3 := hu (e (EuclideanSpace.single m 1)) (e (EuclideanSpace.single n 1))
    rw [he, h1] at h3
    simpa [eq_comm] using h3
  · have h3 := hd (e (EuclideanSpace.single m 1)) (EuclideanSpace.single n 1)
    have h4 := he (EuclideanSpace.single m 1)
      (e.symm (C'.prodMap C'' (e (EuclideanSpace.single n 1))))
    rw [e.apply_symm_apply, h1] at h4
    exact h4 ▸ h3

/-- The inner product with a tangent vector in terms of coordinates. -/
theorem Perturbation.inner_frameJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} (P : Perturbation F) {k : ℕ} (A : M → FormSpace)
    (w : EuclideanSpace ℝ (Fin k)) (v : F.imaginaryForms.jets) :
    ⟪F.imaginaryForms.jetValue (P.frameJet k A w), F.imaginaryForms.jetValue v⟫ =
      ⟪w, P.frameCoordinates k A v⟫ := by
  rw [frameJet_apply, map_sum, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, real_inner_smul_left]
  exact (mul_comm _ _).trans (congrArg (· * _) (congrFun (congrArg WithLp.ofLp
    (innerCoordinates_apply (P.frameValue k A) (F.imaginaryForms.jetValue v))) i).symm)

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')}
  {P' : Perturbation F'} {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}

/-- **The density of the volume near glued solutions** tends to the product of the densities on the
halves. -/
theorem IsStretching.tendsto_abs_det
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    {a : L → FormSpace} {b : R → FormSpace} (ha : P'.problem.IsSolution ((), a))
    (hb : P''.problem.IsSolution ((), b)) (hab : W'.AreMatched W'' a b)
    {k k' n : ℕ} (hk : P'.IsRegularPoint k a) (hk' : P''.IsRegularPoint k' b)
    {A : ∀ i, M i → FormSpace} {x : ∀ i, (F i).imaginaryForms.jets}
    (hx : Tendsto (fun i => ‖x i‖) l (𝓝 0))
    (hA : ∀ᶠ i in l, (F i).theory.IsTranslate ((), (X i).glue a b) ((), x i) ((), A i) ∧
      (F i).theory.IsField (A i))
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k'))
    (he : ∀ v w, ⟪(e v).1, (e w).1⟫ + ⟪(e v).2, (e w).2⟫ = ⟪v, w⟫)
    {d : ∀ i, EuclideanSpace ℝ (Fin n) →L[ℝ] (F i).imaginaryForms.jets}
    {d' : EuclideanSpace ℝ (Fin k) →L[ℝ] F'.imaginaryForms.jets}
    {d'' : EuclideanSpace ℝ (Fin k') →L[ℝ] F''.imaginaryForms.jets}
    (hd : ∀ v, Tendsto (fun i => ((X i).pieces (ImaginaryForm 4)
      (h.isGluedProblem i).left.isIdentification_imaginaryForms
      (h.isGluedProblem i).right.isIdentification_imaginaryForms).cut (d i v)) l
        (𝓝 (d' (e v).1, d'' (e v).2))) :
    Tendsto (fun i => |((P i).frameCoordinates n (A i) ∘L d i).det|) l
      (𝓝 (|(P'.frameCoordinates k a ∘L d').det| * |(P''.frameCoordinates k' b ∘L d'').det|)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have i₀ := l.nonempty_of_neBot.some
  obtain rfl : n = k + k' := by simpa using e.toLinearEquiv.finrank_eq
  have hs := (X i₀).isNeckTime_left.contMDiff.continuous.measurable
  have hs' := (X i₀).isNeckTime_right.contMDiff.continuous.measurable
  obtain ⟨C', hC'⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨C'', hC''⟩ := W''.isEndSystem.exists_isSobolevPiece_univ
  have hC' := F'.imaginaryForms.isEmbedded hC'
  have hC'' := F''.imaginaryForms.isEmbedded hC''
  obtain ⟨u, hu, hu'⟩ := h.exists_tangentBasis ha hb hab hx hA hk hk' hs hs' hC' hC''
  have hr := h.eventually_isRegularPoint ha hb hab hx hA hk hk' hs hs' hC' hC''
  refine tendsto_abs_det_of_inner e he (f := fun i => (P i).frameValue (k + k') (A i))
    (u := fun i => (F i).imaginaryForms.jetValue ∘L u i)
    (d := fun i => (F i).imaginaryForms.jetValue ∘L d i) ?_ (fun v w => ?_) fun v w => ?_
  · filter_upwards [hu, hr, hA] with i h1 h2 h3
    obtain ⟨C, hC⟩ := (W i).isEndSystem.exists_isSobolevPiece_univ
    have hC := (F i).imaginaryForms.isEmbedded hC
    exact ⟨h2.orthonormal h3.2 hC, fun w => h2.jetValue_mem_span h3.2 hC (h1.2 w).1⟩
  · have h1 := tendsto_inner_jetValue (hu' v) (hu' w)
    simp only [Perturbation.inner_frameJet, hk.frameCoordinates_frameJet ha.isField hC',
      hk'.frameCoordinates_frameJet hb.isField hC''] at h1
    exact h1
  · have h1 := tendsto_inner_jetValue (hu' v) (hd w)
    simp only [Perturbation.inner_frameJet] at h1
    exact h1

end LongNeck

end FurtherProofs.InstantonKnot
