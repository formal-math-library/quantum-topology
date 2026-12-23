/-
Canonical values of frames.
-/
import Canon.Lemmas.FurtherNotions.OrientationTransport.Frame

/-!
# Canonical values of frames

A frame `w` of the kernel of a stabilised self-adjoint Fredholm operator `T` has a canonical value:
that of the element of the determinant line of `T` which corresponds to `w ⊗ v^*`.  For an operator
without kernel it is the determinant of the projections of `w` to the stabiliser, up to a sign which
depends only on the number of vectors.

## Main results

* `FurtherNotions.OrientationTransport.IsFrame.exists_hasFrameValue`: the canonical value exists.
* `FurtherNotions.OrientationTransport.HasFrameValue.unique`: it is unique.
* `FurtherNotions.OrientationTransport.HasFrameValue.eq_frameDet`: operators without kernel.
-/

open Module Set Filter Topology
open scoped TensorProduct

noncomputable section

namespace FurtherNotions.OrientationTransport

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}
  {V : Submodule ℝ 𝓗} {n : ℕ} {v : Basis (Fin n) ℝ V}

/-- The element of the determinant line of the self-adjoint operator `T` which corresponds to
`w ⊗ v^*`, for a basis `w` of the kernel of the stabilised operator, has the canonical value `r`. -/
def HasFrameValue (j T : X →L[ℝ] 𝓗) (v : Basis (Fin n) ℝ V) (w : Fin n → X × V) (r : ℝ) : Prop :=
  ∃ (b : Basis (Fin n) ℝ (stabilisedKer T V)) (s : OperatorLine T), (∀ i, (b i : X × V) = w i) ∧
    IsStabilised T V s (gen b v) ∧ HasCanonicalValue j T s r

/-- The determinant of the second parts of the frame `w` of a kernel. -/
def frameDet (v : Basis (Fin n) ℝ V) (w : Fin n → X × V) : ℝ :=
  v.det fun i => (w i).2

omit [NormedSpace ℝ X] [CompleteSpace 𝓗] in
/-- The determinant of a frame depends continuously on it. -/
theorem continuous_frameDet : Continuous (frameDet v : (Fin n → X × V) → ℝ) := by
  have hfin : FiniteDimensional ℝ V := Module.Finite.of_basis v
  refine Continuous.matrix_det (continuous_matrix fun r c => ?_)
  exact ((v.coord r).continuous_of_finiteDimensional).comp
    (continuous_snd.comp (continuous_apply c))

/-- The canonical value of a frame as the leading coefficient of the determinants of nearby
frames. -/
theorem HasFrameValue.tendsto {E : (X →L[ℝ] 𝓗) → Fin n → X × V} {r : ℝ}
    (h : HasFrameValue j T v (E T) r) (hc : ContinuousAt E T)
    (hE : ∀ᶠ S in 𝓝 T, IsFrame S V (E S)) :
    Tendsto (fun δ : ℝ => frameDet v (E (T + δ • j)) /
      δ ^ finrank ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗))) (𝓝[≠] 0)
      (𝓝 ((-1) ^ (n * (n + 1) / 2) * r)) := by
  obtain ⟨b, s, hb, hs, hr⟩ := h
  have h1 : Tendsto (fun δ : ℝ => T + δ • j) (𝓝[≠] 0) (𝓝 T) := by
    have h2 : Continuous fun δ : ℝ => T + δ • j := by fun_prop
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_det hs hr (w := fun δ => E (T + δ • j)) ?_ fun i => ?_
  · filter_upwards [h1.eventually hE] with δ ⟨b', hb'⟩ i
    rw [← hb']
    exact (b' i).2
  · rw [hb]
    exact (tendsto_pi_nhds.1 hc.tendsto i).comp h1

/-- Multiples in the isomorphism with the line of the stabilised operator. -/
theorem IsStabilised.smul {s : OperatorLine T} {s' : detLine ℝ (stabilisedKer T V) ⊗[ℝ]
    Dual ℝ (detLine ℝ V)} (h : IsStabilised T V s s') (a : ℝ) :
    IsStabilised T V (a • s) (a • s') := by
  obtain ⟨p, q, m, ξ, f, b, v, c, had, rfl, rfl⟩ := h
  exact ⟨p, q, m, ξ, f, b, v, a * c, had, smul_smul _ _ _, by rw [smul_smul, mul_assoc]⟩

omit [CompleteSpace 𝓗] in
/-- Multiples in the isomorphism with the real numbers. -/
theorem HasCanonicalValue.smul {s : OperatorLine T} {r : ℝ} (h : HasCanonicalValue j T s r)
    (a : ℝ) : HasCanonicalValue j T (a • s) (a * r) := by
  obtain ⟨p, ξ, f, c, hf, rfl, rfl⟩ := h
  exact ⟨p, ξ, f, a * c, hf, smul_smul _ _ _, (mul_assoc _ _ _).symm⟩

/-- Change of the basis of the stabiliser in a canonical value. -/
theorem HasFrameValue.change_basis {w : Fin n → X × V} {r : ℝ} (h : HasFrameValue j T v w r)
    (v' : Basis (Fin n) ℝ V) : HasFrameValue j T v' w (v'.det v * r) := by
  obtain ⟨b, s, hb, hs, hr⟩ := h
  refine ⟨b, v'.det v • s, hb, ?_, hr.smul _⟩
  have h1 := gen_eq_smul b b v v'
  rw [b.det_self, one_mul] at h1
  rw [h1]
  exact hs.smul _

/-- Change of the frame in a canonical value. -/
theorem HasFrameValue.change {w w' : Fin n → X × V} {r : ℝ} (h : HasFrameValue j T v w' r)
    (hw : IsFrame T V w) {l : X × V →L[ℝ] (Fin n → ℝ)} (hl : ∀ i, l (w' i) = Pi.single i 1) :
    HasFrameValue j T v w ((Matrix.of fun i k => l (w k) i).det * r) := by
  obtain ⟨b', s, hb', ⟨p, q, m, ξ, f, c, v', k, had, hs, hs'⟩, p', ξ', f', k', hf', hsk, hrk⟩ := h
  obtain ⟨b, hb⟩ := hw
  have h1 : b'.det b = (Matrix.of fun i k => l (w k) i).det := by
    rw [Basis.det_apply]
    congr 1
    ext i k
    have h2 := congrArg (fun a => l ((stabilisedKer T V).subtype a) i) (b'.sum_repr (b k))
    simp only [map_sum, map_smul, Submodule.subtype_apply, hb', hl, hb, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h2
    rw [Matrix.of_apply, ← h2, Basis.toMatrix_apply]
  rw [← h1]
  set d := b'.det b
  refine ⟨b, d • s, hb, ⟨p, q, m, ξ, f, c, v', d * k, had, by rw [hs, smul_smul], ?_⟩,
    p', ξ', f', d * k', hf', by rw [hsk, smul_smul], by rw [hrk, mul_assoc]⟩
  rw [gen_eq_smul b' b v v, Basis.det_self, mul_one, hs', smul_smul, mul_assoc]

variable [CompleteSpace X]

omit [CompleteSpace X] in
/-- A frame has a canonical value, which is not zero. -/
theorem IsFrame.exists_hasFrameValue {w : Fin n → X × V} (hw : IsFrame T V w)
    (h : IsSelfAdjointFredholm j T) (hV : Function.Surjective (stabilised T V))
    (v : Basis (Fin n) ℝ V) : ∃ r, r ≠ 0 ∧ HasFrameValue j T v w r := by
  obtain ⟨b, hb⟩ := hw
  obtain ⟨s, r, hr, hs, hsr⟩ := exists_hasCanonicalValue h hV b v
  exact ⟨r, hr, b, s, hb, hs, hsr⟩

/-- The canonical value of a frame is unique. -/
theorem HasFrameValue.unique {w : Fin n → X × V} {r r' : ℝ} (h : HasFrameValue j T v w r)
    (h' : HasFrameValue j T v w r') (hV : Function.Surjective (stabilised T V)) : r = r' := by
  have hfin : FiniteDimensional ℝ V := Module.Finite.of_basis v
  obtain ⟨b, -, hb, -, -⟩ := id h
  obtain ⟨E, _, hET, hE⟩ := exists_isFrame hV b
  have hw : w = E T := funext fun i => by rw [hET, hb]
  rw [hw] at h h'
  have h1 := tendsto_nhds_unique (h.tendsto hE.self_of_nhds.1 (hE.mono fun S hS => hS.2.2.1))
    (h'.tendsto hE.self_of_nhds.1 (hE.mono fun S hS => hS.2.2.1))
  exact mul_left_cancel₀ (by simp) h1

/-- The canonical value of a frame for an operator without kernel is its determinant, up to a sign
which depends only on the number of vectors. -/
theorem HasFrameValue.eq_frameDet {w : Fin n → X × V} {r : ℝ} (h : HasFrameValue j T v w r)
    (hV : Function.Surjective (stabilised T V)) (hT : Function.Injective T) :
    (-1) ^ (n * (n + 1) / 2) * r = frameDet v w := by
  have hfin : FiniteDimensional ℝ V := Module.Finite.of_basis v
  obtain ⟨b, -, hb, -, -⟩ := id h
  obtain ⟨E, _, hET, hE⟩ := exists_isFrame hV b
  have hw : w = E T := funext fun i => by rw [hET, hb]
  rw [hw] at h ⊢
  have h1 := h.tendsto hE.self_of_nhds.1 (hE.mono fun S hS => hS.2.2.1)
  have h0 : finrank ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗)) = 0 := by
    rw [LinearMap.ker_eq_bot.2 hT, finrank_bot]
  simp only [h0, pow_zero, div_one] at h1
  have h2 : Tendsto (fun δ : ℝ => T + δ • j) (𝓝[≠] 0) (𝓝 T) := by
    have h2 : Continuous fun δ : ℝ => T + δ • j := by fun_prop
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique h1
    ((continuous_frameDet.continuousAt.comp hE.self_of_nhds.1).tendsto.comp h2)

end FurtherNotions.OrientationTransport
