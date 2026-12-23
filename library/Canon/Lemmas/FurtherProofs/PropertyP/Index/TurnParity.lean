/-
The parity of the index and complex structures on a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndComplex
import Canon.Lemmas.FurtherProofs.PropertyP.Index.FieldFlow

/-!
# The parity of the index

On a framed four-manifold with a product end consider the deformation operator with a term whose
limit on the slices is a given operator.  If left multiplication of the form part by a field of
imaginary unit quaternions is a complex structure which does not depend on the time on the end, then
the parity of the index depends only on the slices and on the degree of this field there.

## Main results

* `FurtherProofs.PropertyP.exists_index_parity`: the parity of the index.
-/

open scoped Manifold ContDiff ENNReal Matrix Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow InstantonFloer.Closed

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  {G : Type*} [Group G] [Fintype G] [MulAction G N] {q : G → ℍ[ℝ]}
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {u : N → ℍ[ℝ]}

/-- **A term on the slices** with which left multiplication by the conjugates of a constant by `u`
commutes with the operator.  The flow from it to that of `u = 1` is given by the degree. -/
theorem exists_leftField (ht' : IsTwist f.toFun q) {a b : G} {w w' : N → ℍ[ℝ]}
    (hw : IsOddPair a b w w') (hu : u ∈ InstantonFloer.Closed.gaugeGroup N)
    (huG : ∀ (g : G) y, u (g • y) = u y) (p : ℍ[ℝ]) {ε : ℝ}
    (hk₀ : MemLp (leftField f.isFrame ε 0) ∞ (frameVolume f.toFun))
    (hr₀ : IsTwistedField (leftField f.isFrame ε 0) (twistForm q) imaginaryForms (twistForm q)
      imaginaryForms)
    (hε : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
        (sliceOperator ht' f.isFrame) (twistedField (frameVolume f.toFun) _ hk₀ hr₀))) :
    ∃ (k : N → FormSpace →L[ℝ] FormSpace) (hkm : MemLp k ∞ (frameVolume f.toFun))
      (hkr : IsTwistedField k (twistForm q) imaginaryForms (twistForm q) imaginaryForms),
      Continuous k ∧ (∀ y v w, ⟪k y v, w⟫ = ⟪v, k y w⟫) ∧
      (∀ y v, ∑ l, sliceSymbol l (formLeft (frameDeriv f.toFun l (fun y => u y * p * star (u y)) y)
        v) + (sliceField f.isFrame y (formLeft (u y * p * star (u y)) v) -
          formLeft (u y * p * star (u y)) (sliceField f.isFrame y v)) +
            (k y (formLeft (u y * p * star (u y)) v) - formLeft (u y * p * star (u y)) (k y v)) =
              0) ∧
      Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
        (sliceOperator ht' f.isFrame) (twistedField (frameVolume f.toFun) k hkm hkr)) ∧
      (boundedFlow (twistedValue (twistForm q) imaginaryForms f.isFrame)
        (sliceOperator ht' f.isFrame) (twistedField (frameVolume f.toFun) k hkm hkr)
          (twistedField (frameVolume f.toFun) _ hk₀ hr₀) : ℝ) = 3 / 4 * gaugeDegree f u := by
  have ht1 : IsTwist f.toFun (1 : G → ℍ[ℝ]) :=
    { ht' with
      norm_eq_one := fun _ => norm_one
      mul := fun _ _ => Or.inl (one_mul _).symm }
  have hu' := star_mem_gaugeGroup hu
  have hα := (isConnection_zero (𝓡 3) (ι := Fin 3)).gaugeTransform ht1 f.isFrame
    ⟨hu'.1, hu'.2, fun g y => by rw [huG, Pi.one_apply, mul_one, one_mul]⟩
  set α := gaugeTransform f.toFun (fun y => star (u y)) 0
  have hk : Continuous (leftField f.isFrame ε α) := continuous_leftField fun l =>
    (hα l).1.continuous
  have hkm : MemLp (leftField f.isFrame ε α) ∞ (frameVolume f.toFun) :=
    Continuous.memLp_top_of_hasCompactSupport (f := leftField f.isFrame ε α) hk
      (.of_compactSpace _) _
  have hkr := isTwistedField_leftField (hf := f.isFrame) (ε := ε) (α := α) ht' fun l g y => by
    rw [(hα l).2.2 g y, Pi.one_apply, one_mul, inv_one, mul_one]
  have hks := inner_leftField (hf := f.isFrame) (ε := ε) fun l => (hα l).2.1
  obtain ⟨U, hU, hi⟩ := exists_intertwines_leftField ht' hu huG ε hk₀ hr₀ hkm hkr
  exact ⟨_, hkm, hkr, hk, hks, leftField_formLeft (frameDeriv_mul_const_mul_star hu _),
    injective_of_intertwines (compactResolvent_sliceOperator ht' f.isFrame).injective hi hε,
    boundedFlow_formLeft ht' hw hu huG (twistedField_mem_symmOps hk₀ hr₀ (inner_leftField
      fun _ _ => rfl)) (twistedField_mem_symmOps hkm hkr hks) hU hi⟩

omit [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N] in
/-- The conjugates of a constant are smooth. -/
theorem contMDiff_mul_const_mul_star (hu : u ∈ InstantonFloer.Closed.gaugeGroup N) (p : ℍ[ℝ]) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => u y * p * star (u y) :=
  contDiff_mul.comp_contMDiff (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip p |>.contMDiff.comp
    hu.1).prodMk_space (star_mem_gaugeGroup hu).1)

section Piece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- The index and the flow on the slices from the operator without terms of the frame. -/
theorem IsProductEnd.exists_index_eq (h : IsProductEnd G f.toFun e τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
    {a b : G} {w w' : N → ℍ[ℝ]} (hw : IsOddPair a b w w') (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) {C : ℝ}
    (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C)
    {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
    {hm : MemLp (deformationPotential he 0) ∞ (frameVolume e)}
    {K : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun))} (hK : K ∈ symmOps _)
    (hinj : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht' f.isFrame) K))
    {B : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hB : h.HasSliceLimit f.isFrame he ht ht' B K)
    {s : M → ℍ[ℝ]} (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs2 : ∀ x, s x * s x = -1)
    (hsG : ∀ (g : G) x, s (g • x) = s x) (hu : u ∈ InstantonFloer.Closed.gaugeGroup N)
    (huG : ∀ (g : G) y, u (g • y) = u y)
    (hsu : ∀ t y, 0 < t → quaternionTurn (R y) (s (j (t, y))) = u y * ⟨0, 1, 0, 0⟩ * star (u y))
    {ε : ℝ} (hk₀ : MemLp (leftField f.isFrame ε 0) ∞ (frameVolume f.toFun))
    (hr₀ : IsTwistedField (leftField f.isFrame ε 0) (twistForm q) imaginaryForms (twistForm q)
      imaginaryForms)
    (hε : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
        (sliceOperator ht' f.isFrame) (twistedField (frameVolume f.toFun) _ hk₀ hr₀))) :
    ∃ k : ℤ, ((deformationOperator ht h0 hm +
      B ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index : ℝ) =
        boundedFlow (twistedValue (twistForm q) imaginaryForms f.isFrame)
          (sliceOperator ht' f.isFrame) (twistedField (frameVolume f.toFun) _ hk₀ hr₀) K +
            3 / 4 * gaugeDegree f u + 2 * k := by
  obtain ⟨k, hkm, hkr, hk, hks, hkc, hinj', h2⟩ := exists_leftField ht' hw hu huG ⟨0, 1, 0, 0⟩ hk₀
    hr₀ hε
  obtain ⟨B', hB', hB2⟩ := h.exists_hasSliceLimit_even_index f.isFrame he ht ht' (h0 := h0)
    (hm := hm) hτ hτG hs hs2 hsG (contMDiff_mul_const_mul_star hu _) hsu hk hkm hkr hks hkc
  obtain ⟨k, hk2⟩ := hB2 (h.isFredholm_of_hasSliceLimit f.isFrame he ht ht' hτ hτG hC hB' hinj')
  have h1 := h.index_sub_index_eq_boundedFlow f.isFrame he ht ht' (h0 := h0) (hm := hm) hτ hτG hC
    hB' hB hinj' hinj
  have := completeSpace_frameSobolevJets (V := FormSpace) f.isFrame
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms f.isFrame) :=
    (isClosed_twistedJets f.isFrame imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  rw [hk2, ← boundedFlow_add (compactResolvent_sliceOperator ht' f.isFrame)
    (twistedField_mem_symmOps hkm hkr hks) (twistedField_mem_symmOps hk₀ hr₀ (inner_leftField
      fun _ _ => rfl)) hK, sub_eq_iff_eq_add] at h1
  refine ⟨k, ?_⟩
  rw [h1, ← h2]
  push_cast
  ring

end Piece

/-- **The parity of the index** depends only on the slices of a product end and on the degree of the
field of complex structures there. -/
theorem exists_index_parity (ht' : IsTwist f.toFun q) {a b : G} {w w' : N → ℍ[ℝ]}
    (hw : IsOddPair a b w w')
    {K : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun))} (hK : K ∈ symmOps _)
    (hinj : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht' f.isFrame) K)) :
    ∃ m : ℤ, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
      [MulAction G M] (e : Fin 4 → (x : M) → TangentSpace (𝓡 4) x)
      (he : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e univ) (ht : IsTwist e q)
      (τ : M → ℝ) (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : OpenPartialHomeomorph (ℝ × N) M)
      (h : IsProductEnd G f.toFun e τ R j) (_ : IsExhaustion e τ)
      (_ : ∀ (g : G) (x : M), τ (g • x) = τ x) (C : ℝ)
      (_ : ∀ x i j k, |structureFunction he i j k x| ≤ C)
      (h0 : IsConnection (𝓡 4) q (0 : Fin 4 → M → ℍ[ℝ]))
      (hm : MemLp (deformationPotential he 0) ∞ (frameVolume e))
      (B : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e))
      (_ : h.HasSliceLimit f.isFrame he ht ht' B K)
      (s : M → ℍ[ℝ]) (_ : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ s) (_ : ∀ x, s x * s x = -1)
      (_ : ∀ (g : G) x, s (g • x) = s x)
      (u : N → ℍ[ℝ]) (_ : u ∈ InstantonFloer.Closed.gaugeGroup N) (_ : ∀ (g : G) y, u (g • y) = u y)
      (_ : ∀ t y, 0 < t → quaternionTurn (R y) (s (j (t, y))) = u y * ⟨0, 1, 0, 0⟩ * star (u y)),
      ∃ k : ℤ, ((deformationOperator ht h0 hm +
        B ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index : ℝ) =
          m + 3 / 4 * gaugeDegree f u + 2 * k := by
  obtain ⟨ε, hε⟩ := exists_injective_leftField ht'
  have hk₀ : Continuous (leftField f.isFrame ε 0) := continuous_leftField fun _ => continuous_const
  have hm₀ : MemLp (leftField f.isFrame ε 0) ∞ (frameVolume f.toFun) :=
    Continuous.memLp_top_of_hasCompactSupport (f := leftField f.isFrame ε 0) hk₀
      (.of_compactSpace _) _
  have hr₀ := isTwistedField_leftField (hf := f.isFrame) (ε := ε) (α := 0) ht' fun _ _ _ => rfl
  exact ⟨_, fun M _ _ _ _ _ _ _ _ e he ht τ R j h hτ hτG C hC h0 hm B hB s hs hs2 hsG u hu huG
    hsu => h.exists_index_eq he ht ht' hw hτ hτG hC hK hinj hB hs hs2 hsG hu huG hsu hm₀ hr₀
      (hε hm₀ hr₀)⟩

end FurtherProofs.PropertyP
