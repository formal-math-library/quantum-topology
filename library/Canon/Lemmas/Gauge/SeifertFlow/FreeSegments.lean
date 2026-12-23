/-
Segments of the chain along which nothing is in the kernel along the fibres.
-/
import Canon.Lemmas.Gauge.SeifertFlow.FibreKernel
import Canon.Lemmas.Gauge.SeifertFlow.FlowValue
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.FreeSegment
import Canon.Lemmas.Gauge.SeifertFlow.SlideChain

/-!
# Free segments of the chain

Along a segment whose fibre components stay apart by non-integers the fibre part of the twisted
operator is injective, so for fibres of small length the flow vanishes. This holds for the changes
of horizontal parts at the components `(2 m - 1) / 4` and for the short segments at `1 / 2`.

## Main results

* `Gauge.SeifertFlow.hasZeroFlows`: no integral difference, no flow.
* `Gauge.SeifertFlow.eventually_horizontal`, `Gauge.SeifertFlow.eventually_short`: the two fields
  of `Gauge.SeifertFlow.SegmentFlows`.
-/

open Set Filter Manifold3.SeifertBlocks
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ} (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 1 ≤ β i)

omit [T2Space M] [CompactSpace M] in
/-- The fibre part of a coefficient form that is such a pair is injective. -/
theorem eq_zero_of_fibreOp_of_eq (hβ' : ∀ i, 0 < β i) {n n' : Fin 3 → Fin 2 → ℤ}
    {G H : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hG : IsPantsFrame α β a b n G)
    (hH : IsPantsFrame α β a b n' H) {c d : Fin 2 → ℝ}
    {D E : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    {f e : skewHermitianForms (𝓡 3) M} (hf : HasReading B G D f.1) (he : HasReading B H E e.1)
    (hD : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → D p (1, 0) = imagDiag c)
    (hE : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → E p (1, 0) = imagDiag d)
    (hne : ∀ i j (k : ℤ), c i - d j ≠ k)
    {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (MatrixValues →L[ℝ] MatrixValues)}
    (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ) (he' : Φ = (matrixPair (𝓡 3) M (f, e)).1)
    (hF : ∀ (x : M) (v : TangentSpace (𝓡 3) x),
      twistedCurvature Φ x ((B.fibreData hβ').field x) v = 0) :
    ∀ v, (B.fibreData hβ').fibreOp hF hΦ v = 0 → v = 0 := by
  rw [coe_matrixPair] at he'
  subst he'
  exact fun v => eq_zero_of_fibreOp_eq_zero hβ' hG hH hf he hD hE hne hF hΦ

omit [T2Space M] [CompactSpace M] in
/-- A pair along a segment of pairs. -/
theorem matrixPair_segment (f f' e e' : skewHermitianForms (𝓡 3) M) (t : ℝ) :
    (matrixPair (𝓡 3) M (f, e)).1 +
      t • ((matrixPair (𝓡 3) M (f', e')).1 - (matrixPair (𝓡 3) M (f, e)).1) =
        (matrixPair (𝓡 3) M (f + t • (f' - f), e + t • (e' - e))).1 := by
  have h : matrixPair (𝓡 3) M (f, e) +
      t • (matrixPair (𝓡 3) M (f', e') - matrixPair (𝓡 3) M (f, e)) =
        matrixPair (𝓡 3) M (f + t • (f' - f), e + t • (e' - e)) :=
    Eq.trans (congrArg (fun w => matrixPair (𝓡 3) M (f, e) + t • w)
      (LinearMap.map_sub (matrixPair (𝓡 3) M) (f', e') (f, e)).symm) <|
    Eq.trans (congrArg (matrixPair (𝓡 3) M (f, e) + ·)
      (LinearMap.map_smul (matrixPair (𝓡 3) M) t ((f', e') - (f, e))).symm) <|
    (LinearMap.map_add (matrixPair (𝓡 3) M) (f, e) (t • ((f', e') - (f, e)))).symm
  exact congrArg Subtype.val h

omit [T2Space M] [CompactSpace M] in
/-- The fibre components of a segment of readings. -/
theorem segment_fibre {D D' : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} {c c' : Fin 2 → ℝ}
    {p : ℝ × ℂ} (h : D p (1, 0) = imagDiag c) (h' : D' p (1, 0) = imagDiag c') (t : ℝ) :
    (D + t • (D' - D)) p (1, 0) = imagDiag (c + t • (c' - c)) := by
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, _root_.add_apply, _root_.smul_apply,
    _root_.sub_apply, h, h', map_add, map_smul, map_sub]

omit [T2Space M] [CompactSpace M] in
/-- A segment of forms with readings in one frame has the segment of the readings. -/
theorem hasReading_segment {G : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {D D' : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} {f f' : skewHermitianForms (𝓡 3) M}
    (h : HasReading B G D f.1) (h' : HasReading B G D' f'.1) (t : ℝ) :
    HasReading B G (D + t • (D' - D)) (f + t • (f' - f)).1 := by
  simpa only [Submodule.coe_add, Submodule.coe_smul, AddSubgroupClass.coe_sub] using
    h.segment h' t

/-- **No integral difference, no flow.** -/
theorem hasZeroFlows :
    HasZeroFlows B (𝓝[>] (0 : ℝ))
      fun ε => pairRealisation (stretchMetric B hβ ε) o MatrixValues := by
  intro n n' G H D₀ D₁ E₀ E₁ c₀ c₁ d₀ d₁ f₀ f₁ e₀ e₁ hG hH h₀ h₁ k₀ k₁ hfib hflat hne
  have hβ' : ∀ i, 0 < β i := fun i => hβ i
  have hg : ∀ ε, 0 < ε → (B.fibreData hβ').IsStretched (stretchMetric B hβ ε) ε := fun ε hε => by
    rw [stretchMetric, dif_pos hε.ne']
    exact B.isStretched_contactMetric hβ' hε.ne'
  refine (FibreData.eventually_isSegmentFlow_zero (B.fibreData hβ') hg
    (matrixPair (𝓡 3) M (f₀, e₀)).2 (matrixPair (𝓡 3) M (f₁, e₁)).2
    (fun t => by
      rw [matrixPair_segment f₀ f₁ e₀ e₁ t]
      exact twistedCurvature_field_eq_zero hβ' (hflat t).1 (hflat t).2)
    (fun t => B.isStarInvariant_fibreData hβ' _ _) fun t ht =>
      eq_zero_of_fibreOp_of_eq B hβ' hG hH (hasReading_segment B h₀ h₁ t)
        (hasReading_segment B k₀ k₁ t)
        (fun p hp => segment_fibre (hfib p hp).1 (hfib p hp).2.1 t)
        (fun p hp => segment_fibre (hfib p hp).2.2.1 (hfib p hp).2.2.2 t) (hne t ht) _
        (matrixPair_segment f₀ f₁ e₀ e₁ t) _).mono
      fun ε hε => RegularRealisation.flow_eq_iff _ |>.mpr hε

omit [T2Space M] [CompactSpace M] in
/-- The zero form reads as the configuration of the trivial lines with vanishing components. -/
theorem hasReading_zero :
    HasReading B (fun _ => 1) (lineForm α β 0 fun _ => (0 : ℝ))
      (0 : skewHermitianForms (𝓡 3) M).1 := fun p _ v => by
  simp [gaugeForm_apply, lineForm_zero_const]

variable {A : skewHermitianForms (𝓡 3) M} {u : Fin 3 → ℕ} {m : ℕ}
  {G : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} {D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
  (hG : IsPantsFrame α β a b (lineInt α fun i => ((u i : ℤ) + m, -(u i : ℤ))) G)
  (hD : IsFibreConstant α β (lineInt α fun i => ((u i : ℤ) + m, -(u i : ℤ)))
    (fun _ => (m : ℝ) / 2) D)
  (hA : HasReading B G D A.1)
include hG hD hA

/-- The horizontal segments cost nothing. -/
theorem eventually_horizontal {n : Fin 3 → Fin 2 → ℤ} {G' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {E E' : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} {f f' : skewHermitianForms (𝓡 3) M}
    (hG' : IsPantsFrame α β a b n G')
    (hE : IsFibreConstant α β n (fun _ => (2 * (m : ℝ) - 1) / 4) E)
    (hE' : IsFibreConstant α β n (fun _ => (2 * (m : ℝ) - 1) / 4) E')
    (hf : HasReading B G' E f.1) (hf' : HasReading B G' E' f'.1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (pairRealisation (stretchMetric B hβ ε) o MatrixValues).family.flow
        (matrixPair (𝓡 3) M (A, f)) (matrixPair (𝓡 3) M (A, f')) = 0 ∧
      (pairRealisation (stretchMetric B hβ ε) o MatrixValues).family.flow
        (matrixPair (𝓡 3) M (0, f)) (matrixPair (𝓡 3) M (0, f')) = 0 := by
  have hflat : ∀ t : ℝ, IsFibreFlat B (f + t • (f' - f)).1 := fun t =>
    .of_isFibreConstant hG' (hE.segment hE' t) (hasReading_segment B hf hf' t)
  refine (hasZeroFlows B hβ _ _ G G' D D E E' (fun _ => (m : ℝ) / 2) (fun _ => (m : ℝ) / 2)
    (fun _ => (2 * (m : ℝ) - 1) / 4) (fun _ => (2 * (m : ℝ) - 1) / 4) A A f f' hG hG' hA hA hf hf'
    (fun p hp => ⟨hD.fibre p hp, hD.fibre p hp, hE.fibre p hp, hE'.fibre p hp⟩)
    (fun t => ⟨by simpa using IsFibreFlat.of_isFibreConstant hG hD hA, hflat t⟩)
    fun t _ i j d h => ?_).and
    (hasZeroFlows B hβ 0 _ (fun _ => 1) G' _ _ E E' (fun _ => 0) (fun _ => 0)
    (fun _ => (2 * (m : ℝ) - 1) / 4) (fun _ => (2 * (m : ℝ) - 1) / 4) 0 0 f f' IsPantsFrame.one hG'
    (hasReading_zero B) (hasReading_zero B) hf hf'
    (fun p hp => ⟨lineForm_fibre p, lineForm_fibre p, hE.fibre p hp, hE'.fibre p hp⟩)
    (fun t => ⟨by simpa using isFibreFlat_zero (B := B), hflat t⟩)
    fun t _ i j d h => ?_)
  · have h' : ((1 : ℤ) : ℝ) = ((4 * d : ℤ) : ℝ) := by push_cast; simp at h; linarith
    have := Int.cast_injective h'
    omega
  · have h' : ((1 - 2 * m : ℤ) : ℝ) = ((4 * d : ℤ) : ℝ) := by push_cast; simp at h; linarith
    have := Int.cast_injective h'
    omega

/-- The short segments cost nothing. -/
theorem eventually_short (hm : m = 1) {c : ℝ} (hc : |c| < 1 / 2)
    {s : skewHermitianForms (𝓡 3) M}
    (hs : HasReading B (fun _ => 1) (lineForm α β 0 fun _ => c) s.1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (pairRealisation (stretchMetric B hβ ε) o MatrixValues).family.flow
      (matrixPair (𝓡 3) M (A, 0)) (matrixPair (𝓡 3) M (A, s)) = 0 := by
  refine hasZeroFlows B hβ _ 0 G (fun _ => 1) D D _ _ (fun _ => (m : ℝ) / 2) (fun _ => (m : ℝ) / 2)
    (fun _ => 0) (fun _ => c) A A 0 s hG IsPantsFrame.one hA hA (hasReading_zero B) hs
    (fun p hp => ⟨hD.fibre p hp, hD.fibre p hp, lineForm_fibre p, lineForm_fibre p⟩)
    (fun t => ⟨by simpa using IsFibreFlat.of_isFibreConstant hG hD hA, ?_⟩) fun t ht i j d h => ?_
  · refine IsFibreFlat.of_lineForm IsPantsFrame.one
      (c := (fun _ => (0 : ℝ)) + t • ((fun _ => c) - fun _ => (0 : ℝ))) ?_
    rw [← lineForm_segment]
    exact hasReading_segment B (hasReading_zero B) hs t
  · simp [hm] at h
    obtain ⟨h1, h2⟩ := abs_lt.1 (lt_of_le_of_lt (by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg c) ht.2) hc : |t * c| < 1 / 2)
    have h0 : (0 : ℤ) < d := by exact_mod_cast (show (0 : ℝ) < d by linarith)
    have h3 : d < 1 := by exact_mod_cast (show (d : ℝ) < 1 by linarith)
    omega

end Gauge.SeifertFlow

end
