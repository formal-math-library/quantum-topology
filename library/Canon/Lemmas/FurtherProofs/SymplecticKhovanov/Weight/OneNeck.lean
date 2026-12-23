/-
One neck of a structure over the bigon, with its data.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckFlow
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckMiddle
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckPart
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckRange
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PlaneNeck
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleFreeNeck
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RegularPush

/-!
# One neck

A neck at a point of the edges of the bigon pushes the fibres along the flow of a function.  In the
middle of a long neck a disc that is short at the mouth stays near the lowest critical point of this
function.  So it has no pole there, for almost every phase and angle.

## Main results

* `SymplecticKhovanov.exists_hasDerivAt_neckPoint`: the directions of a neck.
* `SymplecticKhovanov.IsPoleTarget.exists_neck`: **one neck**.
-/

open EmbeddedKahler Filter FurtherTheory.SymplecticKhovanov FloerAnalysis Function HeegaardFloer
open MeasureTheory FurtherProofs.SeidelSmith SeidelSmith Set
open Manifold.IsChartExtension (restrictPath)
open scoped ContDiff Manifold Topology

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

namespace SymplecticKhovanov

/-! ### The push -/

theorem monotoneOn_pushPart : MonotoneOn pushPart (Icc 0 1) := fun t ht u hu h => by
  refine pow_le_pow_left₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.monotone ?_) 2
  linarith [Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
    (mul_le_of_le_one_right Real.pi_pos.le hu.2) (mul_le_mul_of_nonneg_left h Real.pi_pos.le)]

/-! ### The points of a neck -/

/-- **The derivative of the points of a neck**, up to a positive factor. -/
theorem exists_hasDerivAt_neckPoint (b : Bool) : ∃ u : ℝ → ℂ, ContDiff ℝ ∞ u ∧ (∀ t, u t ≠ 0) ∧
    ∀ ρ > 0, ∃ g : ℂ → ℂ,
      (∀ z, Complex.equivRealProdCLM (g z) = neckPoint b ρ (Complex.equivRealProdCLM z)) ∧
        ∀ z, ∃ l > (0 : ℝ), HasDerivAt g (l * u z.re) z := by
  set e : ℂ := if b then -1 else 1 with he
  have he0 : e ≠ 0 := by cases b <;> simp [he]
  refine ⟨fun t => e * Complex.exp (Real.pi * Complex.I * t), contDiff_const.mul
    (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)),
    fun t => mul_ne_zero he0 (Complex.exp_ne_zero _), fun ρ hρ => ?_⟩
  set f : ℂ → ℂ := fun z => -Complex.I * ρ * Complex.exp (Real.pi * Complex.I * z) with hf
  have h1 (z : ℂ) : Complex.equivRealProdCLM (f z) = ρ • neckMap (Complex.equivRealProdCLM z) := by
    have h2 := eq_mul_exp_of_neckMap (β := Complex.equivRealProdCLM.symm
      (ρ • neckMap (Complex.equivRealProdCLM z))) (Complex.equivRealProdCLM.apply_symm_apply _) 0
    refine (Complex.equivRealProdCLM.symm_apply_eq.1 (h2.trans ?_)).symm
    rw [mul_zero, neg_zero, Real.exp_zero, mul_one, sub_zero]
    rfl
  have h3 (z : ℂ) : HasDerivAt f ((Real.pi * ρ * Real.exp (-(Real.pi * z.im)) : ℝ) *
      Complex.exp (Real.pi * Complex.I * z.re)) z := by
    refine ((((hasDerivAt_id z).const_mul _).cexp).const_mul _).congr_deriv ?_
    have h4 : Complex.exp (Real.pi * Complex.I * z) =
        Real.exp (-(Real.pi * z.im)) * Complex.exp (Real.pi * Complex.I * z.re) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      refine Complex.ext ?_ ?_ <;> simp
    rw [id_eq, h4]
    push_cast
    linear_combination (-ρ * Real.pi * Complex.exp (-(Real.pi * z.im)) *
      Complex.exp (Real.pi * Complex.I * z.re)) * Complex.I_mul_I
  cases b
  · exact ⟨f, h1, fun z => ⟨Real.pi * ρ * Real.exp (-(Real.pi * z.im)), by positivity,
      (h3 z).congr_deriv (by simp [he])⟩⟩
  · refine ⟨fun z => 1 - f z, fun z => ?_, fun z => ⟨Real.pi * ρ * Real.exp (-(Real.pi * z.im)),
      by positivity, ((h3 z).const_sub 1).congr_deriv (by simp [he])⟩⟩
    rw [map_sub, h1]
    simp [neckPoint]

/-- The interior points of a neck, and their distance from the point of the edge. -/
theorem fst_neckPoint_mem {b : Bool} {ρ : ℝ} (hρ : 0 < ρ) {z : ℝ × ℝ} (hz : z.1 ∈ Ioo (0 : ℝ) 1)
    (hz1 : ρ * Real.exp (-(Real.pi * z.2)) < 1) : (neckPoint b ρ z).1 ∈ Ioo (0 : ℝ) 1 ∧
      ‖edgeCoordinate b ((neckPoint b ρ z).1 + (neckPoint b ρ z).2 * Complex.I)‖ =
        ρ * Real.exp (-(Real.pi * z.2)) := by
  rw [← Complex.equivRealProdCLM_symm_apply]
  have h1 := equivRealProdCLM_edgeCoordinate
    (Complex.equivRealProdCLM.apply_symm_apply (neckPoint b ρ z))
  have h2 := norm_eq_of_neckMap hρ.le h1
  have h3 := (congrArg Prod.fst h1).ge.trans_lt' (mul_pos hρ (mul_pos (Real.exp_pos _)
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hz.1)
      (mul_lt_of_lt_one_right Real.pi_pos hz.2))))
  have h4 := (Complex.re_le_norm _).trans_lt (h2.trans_lt hz1)
  refine ⟨?_, h2⟩
  cases b
  · exact ⟨h3, h4⟩
  · exact ⟨by simpa [edgeCoordinate] using h4, by simpa [edgeCoordinate] using h3⟩

/-- The time at which a neck reaches the half disc of half the radius. -/
theorem log_div_pi_add_le {ρ r T x : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (h : ρ * Real.exp (-(Real.pi * (x - (T + 1)))) ≤ r) :
    Real.log (2 * ρ / r) / Real.pi + T ≤ x := by
  refine le_sub_iff_add_le.1 ((div_le_iff₀ Real.pi_pos).2
    ((Real.log_le_iff_le_exp (by positivity)).2 ((div_le_iff₀ hr).2 ?_)))
  have h1 := mul_le_mul_of_nonneg_right h (Real.exp_pos (Real.pi * (x - (T + 1)))).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1
  have h2 : 2 ≤ Real.exp Real.pi := by linarith [Real.add_one_le_exp Real.pi, Real.pi_gt_three]
  rw [show (x - T) * Real.pi = Real.pi * (x - (T + 1)) + Real.pi by ring, Real.exp_add]
  nlinarith [mul_le_mul_of_nonneg_left h2 (hρ.le.trans h1)]

/-! ### Solutions on a neck -/

/-- A Hamiltonian flow stands still at the critical points of the function. -/
theorem velocity_eq_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
    {ι : M → E} (hι : IsKahlerEmbedding (d := d) ι) {H : E → ℝ} {x : M} {v : Fin d → ℂ}
    (hv : ∀ a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
      symplecticForm (derivAt ι x v) (derivAt ι x a) = derivAt (H ∘ ι) x a)
    (hH : DifferentiableAt ℝ H (ι x)) (h : fderiv ℝ H (ι x) = 0) : v = 0 := by
  have h1 : derivAt (H ∘ ι) x (Complex.I • v) = 0 := by
    have h2 := hH.hasFDerivAt.hasMFDerivAt.comp x
      ((hι.1.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [SeidelSmith.derivAt, h2.mfderiv, h]
    rfl
  have h3 : derivAt ι x (Complex.I • v) = Complex.I • derivAt ι x v := hι.2.2 x v
  have h4 : derivAt ι x v = 0 := eq_zero_of_im_inner_I (h3 ▸ (hv _).trans h1)
  exact injective_mfderiv_of_isKahlerEmbedding hι x (h4.trans (map_zero _).symm)

variable {n N : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace X] [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {j : M → X} {s : ℝ}

/-- The critical points of the function of a neck in a compact set on which the flow may move. -/
theorem IsNeckFlow.exists_isCompact [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] (hs : 0 < s)
    (hι : IsKahlerEmbedding (d := 2 * n) ι)
    {μ : Fin (2 * n) → ℂ} {V G : Set (M × (Fin N → ℂ))} {S : Set ℂ} {H : PlaneSpace (Slice n) N → ℝ}
    {P : Set (PlaneSpace (Slice n) N)} {k : PlaneSpace (Slice n) N → ℕ} {C C' : Set M} {R : ℝ}
    {F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)} {Y : M × (Fin N → ℂ) → Fin (2 * n + N) → ℂ}
    {q₀ : M × (Fin N → ℂ)} {m δ : ℝ} (hF : IsNeckFlow μ ι s V G S H P k C R F Y q₀ m δ)
    (hV : ∀ p ∈ V, ∀ k, p.2 k ∉ closure S)
    (hP : ∀ p, planesEmbedding s N ι p ∈ P → p.1 ∈ interior C') :
    ∃ B, IsCompact B ∧ planesEmbedding s N ι ⁻¹' P ⊆ interior B ∧
      B ⊆ {p | p.1 ∈ interior C' ∧ ∀ k, ‖p.2 k‖ < R ∧ p.2 k ∉ closure S} := by
  have hψ := isKahlerEmbedding_planesEmbedding (N := N) hs hι
  have hinj := hψ.1.isEmbedding.injective
  have h1 : IsOpen {p : M × (Fin N → ℂ) | p.1 ∈ interior C' ∧
      ∀ k, ‖p.2 k‖ < R ∧ p.2 k ∉ closure S} := by
    have h2 (k : Fin N) : Continuous fun p : M × (Fin N → ℂ) => p.2 k :=
      (continuous_apply k).comp continuous_snd
    simp only [ofPred_and, ofPred_forall]
    exact (isOpen_interior.preimage continuous_fst).inter (isOpen_iInter_of_finite fun k =>
      (isOpen_lt (h2 k).norm continuous_const).inter
        (isClosed_closure.isOpen_compl.preimage (h2 k)))
  have : LocallyCompactSpace (M × (Fin N → ℂ)) :=
    (⟨hψ.1.isEmbedding, hψ.2.1⟩ : Topology.IsClosedEmbedding _).locallyCompactSpace
  refine exists_compact_between (hF.isMorseOn.finite.preimage hinj.injOn).isCompact h1 fun p hp =>
    ⟨hP p hp, fun k => ⟨hF.norm_lt p hp k, hV p ?_ k⟩⟩
  obtain ⟨q, hq, hqp⟩ := hF.isMorseOn.subset hp
  exact hinj hqp ▸ hq

/-- The part of a disc on a neck is continuous at the interior points. -/
theorem IsNeckPart.continuousAt [Nonempty M]
    {hj : Manifold.IsChartExtension (Fin (2 * n) → ℂ) j}
    {V : Bool → Set (M × (Fin N → ℂ))} {D : NeckData (2 * n + N) (M × (Fin N → ℂ))} {b : Bool}
    {G : Set (M × (Fin N → ℂ))} {a r ρ R ε : ℝ} {q : ℝ × ℝ} {w : ℝ × ℝ → X × (Fin N → ℂ)}
    (hw : IsNeckPart hj ι s V D b G a r ρ R ε q w) (hρ : 0 < ρ) (hρ1 : ρ < 1) {z : ℝ × ℝ}
    (hz : z.1 ∈ Ioo (0 : ℝ) 1) (hz0 : 0 ≤ z.2) : ContinuousAt w (neckPoint b ρ z) := by
  obtain ⟨O, hO, -, hO'⟩ := hw.exists_isTermSolution
  have h1 : ρ * Real.exp (-(Real.pi * z.2)) ≤ ρ := mul_le_of_le_one_right hρ.le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg Real.pi_pos.le hz0)))
  have h2 := fst_neckPoint_mem (b := b) hρ hz (h1.trans_lt hρ1)
  exact hO.contMDiffOn.continuousOn.continuousAt (inter_mem (hO.isOpen.mem_nhds
    (hO' _ ⟨Ioo_subset_Icc_self h2.1, mem_univ _⟩ (h2.2.trans_le h1)))
    (prod_mem_nhds (Icc_mem_nhds h2.1.1 h2.1.2) univ_mem))

variable [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] [Nonempty M]
  {Z : Type} [TopologicalSpace Z] [ChartedSpace (Fin (2 * n) → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ Z] {κ : Z → Slice n} {i : Z → X}

/-- **One neck.**  In the middle of a long neck the discs have no pole of a generic phase and angle,
and those without pole are near the point `q₀`. -/
theorem IsPoleTarget.exists_neck [T2Space X] [SecondCountableTopology X]
    (h : IsPoleTarget ι κ j i) (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hμ : Injective μ)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ)
    (hY : range ι = fibre n μ) (hZ : range κ = poleSet n (fibrePolynomial μ)) (hs : 0 < s)
    {V : Bool → Set (M × (Fin N → ℂ))} {e : Bool → ℂ} {r₁ : ℝ}
    (he : ∀ b, e b ≠ 0 ∧ (e b ^ 2).im = 0)
    (hV : ∀ b, IsEvenLagrangian (range ι) (fibreVolume n) (planesEmbedding s N ι '' V b) (e b) r₁)
    (hVe : ∀ b, IsExactSubset (d := 2 * n + N) (planesEmbedding s N ι) (V b))
    (hVf : ∀ b, GLUB.IsFlattened (d := 2 * n + N) (V b)) {b : Bool} {G : Set (M × (Fin N → ℂ))}
    (hG : IsCompact G) {S : Set ℂ} (hS : IsOpen S) {H : PlaneSpace (Slice n) N → ℝ}
    {P : Set (PlaneSpace (Slice n) N)} {k : PlaneSpace (Slice n) N → ℕ} {C C' : Set M} {R : ℝ}
    {F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)} {Y : M × (Fin N → ℂ) → Fin (2 * n + N) → ℂ}
    {q₀ : M × (Fin N → ℂ)} {m δ : ℝ} (hF : IsNeckFlow μ ι s (V b) G S H P k C R F Y q₀ m δ)
    (hR : r₁ ≤ s * R) (hVS : ∀ p ∈ V b, ∀ k, p.2 k ∉ closure S) (hCC' : C ⊆ C')
    (hPC' : ∀ p, planesEmbedding s N ι p ∈ P → p.1 ∈ interior C') (R₀ : ℝ) :
    ∃ ε > 0, ∃ (B : Set (M × (Fin N → ℂ))) (R' : ℝ), IsCompact B ∧
      ∀ {ρ r : ℝ}, 0 < r → r ≤ ρ → ρ < 1 / 16 → ∃ D : NeckData (2 * n + N) (M × (Fin N → ℂ)),
        D.IsTamed (planesEmbedding s N ι) B ∧
        (∀ t, ∀ x ∈ Icc (0 : ℝ) (2 / 3), D.family t x = complexStructurePath (d := 2 * n + N) _ x) ∧
        (∀ a r b t, CoversPlanes (S ∪ {ζ | R' < ‖ζ‖}) (D.fibres a r b t) ∧
          ∀ x ∈ Icc (0 : ℝ) 1, ∀ p, p.1 ∉ C' → ∀ v : Fin (2 * n + N) → ℂ,
            ((joinEquiv (2 * n) N).symm (D.fibres a r b t x p v)).1 =
              Complex.I • ((joinEquiv (2 * n) N).symm v).1) ∧
        (∀ p, (p.1 ∉ C' → ((joinEquiv (2 * n) N).symm (D.velocity p)).1 = 0) ∧
          ∀ k, p.2 k ∈ S ∪ {ζ | R' < ‖ζ‖} → ((joinEquiv (2 * n) N).symm (D.velocity p)).2 k = 0) ∧
        (∀ᵐ c : ℝ × ℝ, c.2 ∈ Ioo (2 / 5 : ℝ) (3 / 5) → ∃ T₀ > 0, ∀ᶠ c' in 𝓝 c, ∀ {a T w},
          0 < a → ρ * Real.exp (-(Real.pi * (T - T₀))) ≤ r →
          a ≤ ρ * Real.exp (-(Real.pi * (T + T₀))) →
          IsNeckPart h.isChartExtension ι s V D b G a r ρ R₀ ε (c'.2, T) w →
          (w (neckPoint b ρ (c'.2, T))).1 ∉ range j → ∀ {z r' : ℂ} {x : ℝ},
            Complex.equivRealProdCLM z = neckPoint b ρ (c'.2, T) →
            HasDerivAt (fun z : ℂ => extend i (fun z => poleFunction n (κ z)) 0
              (w (Complex.equivRealProdCLM z)).1) r'⁻¹ z → 0 < x →
                r' ≠ x * (1 + c'.1 * Complex.I)) ∧
        ∀ ε' > 0, ∃ T₀ > 0, ∀ {a w}, 0 < a →
          IsNeckPart h.isChartExtension ι s V D b G a r ρ R₀ ε (0, -1) w →
          ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ρ * Real.exp (-(Real.pi * (z.2 - T₀))) ≤ r →
            a ≤ ρ * Real.exp (-(Real.pi * (z.2 + T₀))) →
              ∀ p, Prod.map j id p = w (neckPoint b ρ z) →
                dist (planesEmbedding s N ι p) (planesEmbedding s N ι q₀) < ε' := by
  set ψ : M × (Fin N → ℂ) → PlaneSpace (Slice n) N := planesEmbedding s N ι with hψ_def
  have hψ : IsKahlerEmbedding (d := 2 * n + N) ψ := isKahlerEmbedding_planesEmbedding hs hι
  have hinj : Injective ψ := hψ.1.isEmbedding.injective
  have hψc : Continuous ψ := hψ.1.isEmbedding.continuous
  obtain ⟨Φ, hΦ, hFΦ⟩ := hF.exists_isLevelFlow
  have hH : ContDiff ℝ ∞ H := hF.isMorseOn.contDiff
  obtain ⟨θ, hθ⟩ := (hV b).exists_isGradedLagrangian
  have hVψ : ψ ⁻¹' (ψ '' V b) = V b := preimage_image_eq _ hinj
  have hVc : IsClosed (V b) := hVψ ▸ (hV b).isClosed.preimage hψc
  have hreg : IsRegularFibre (fun y => fibreEquation n (μ, y)) (range ι) :=
    hY ▸ isRegularFibre_fibre (Nat.one_le_iff_ne_zero.2 hn) hμ
  have hr : range ψ = overPlanes (range ι) N := range_planesEmbedding hs.ne'
  have hT2 : T2Space M := hι.1.isEmbedding.t2Space
  -- the velocity
  have hYH := (show IsLevelFlow (fun p => fibreEquation n (μ, p.fst)) (range ψ) H Φ from
    hr ▸ hΦ).symplecticForm_velocity hψ (hr ▸ hreg.overPlanes N) hH hFΦ hF.hasMFDerivAt
  -- the compact subset
  obtain ⟨B₀, hB₀, hPB₀, hB₀s⟩ := hF.exists_isCompact hs hι hVS hPC'
  have hVim : ∀ b, ∀ p ∈ V b, ∀ k, R ≤ ‖p.2 k‖ → (e b * p.2 k ^ 2).im = 0 := by
    intro b p hp k hk
    have h1 := (hV b).im_eq_zero (ψ p) (mem_image_of_mem ψ hp) k (hR.trans ?_)
    · rw [show (ψ p).snd k = s * p.2 k from Complex.real_smul, mul_pow, mul_left_comm,
        ← Complex.ofReal_pow, Complex.im_ofReal_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left (by positivity)
    · exact (mul_le_mul_of_nonneg_left hk hs.le).trans_eq (norm_smul_of_nonneg hs.le _).symm
  obtain ⟨R₂, hR₂⟩ := (hG.image hψc).isBounded.exists_norm_le
  obtain ⟨B, c, R', hB, hc, hdata⟩ := hF.isTurningFlow.exists_neckData hι hs
    hF.isCompact.isClosed hS hΦ.contDiff hFΦ hF.hasMFDerivAt hB₀ (fun p hp =>
      ⟨interior_subset (hB₀s hp).1, fun k => ⟨((hB₀s hp).2 k).1, fun h => ((hB₀s hp).2 k).2
        (subset_closure h)⟩⟩) hCC'
    h.isChartExtension (fun b => (he b).1) hVim zero_le_two (max R₀ (s⁻¹ * (R₂ + 1)))
  -- the constants of the neck
  have hHψ : ContMDiff 𝓘(ℝ, Fin (2 * n + N) → ℂ) 𝓘(ℝ, ℝ) ∞ (H ∘ ψ) :=
    hH.contMDiff.comp hψ.1.contMDiff
  obtain ⟨κ₀, hκ₀, hpole⟩ := h.exists_forall_ne_pole (deg := fun p => k (ψ p)) hn hμ hι hκ hY hZ hs
    (hVe b) (hVf b) hVc hHψ hF.isTurningFlow.toIsSymplecticFlow hF.hasMFDerivAt hYH
    contDiff_pushPart monotoneOn_pushPart
    (fun t ht => pushPart_eq_zero ⟨ht.1, ht.2.trans (by norm_num)⟩) pushPart_one
    hF.rootValue_ne_zero R' c (half_pos hF.pos)
  obtain ⟨κ₁, hκ₁, hplain⟩ := exists_forall_dist_lt (deg := fun p => k (ψ p)) (q₀ := q₀)
    h.isChartExtension hι hs (hVe b) (hVf b) hVc hHψ hF.isTurningFlow.toIsSymplecticFlow
    hF.hasMFDerivAt hYH contDiff_pushPart monotoneOn_pushPart
    (pushPart_eq_zero ⟨le_rfl, by norm_num⟩) pushPart_one R' c (half_pos hF.pos)
  obtain ⟨ε₀, hε₀, hε₀H⟩ := (hG.image hψc).exists_cthickening_subset_open
    (isOpen_lt hH.continuous continuous_const : IsOpen {y | H y < m + δ / 2}) (by
      rintro _ ⟨p, hp, rfl⟩
      exact (hF.le p hp).trans_lt (lt_add_of_pos_right m (half_pos hF.pos)))
  set κ₂ := min κ₀ κ₁ with hκ₂
  have hκ₂0 : 0 < κ₂ := lt_min hκ₀ hκ₁
  set ε := min (min 1 ε₀) √κ₂ with hε
  have hε0 : 0 < ε := lt_min (lt_min one_pos hε₀) (Real.sqrt_pos.2 hκ₂0)
  refine ⟨ε, hε0, B, R', hB, fun {ρ r} hr0 hrρ hρ => ?_⟩
  have hρ0 : 0 < ρ := hr0.trans_le hrρ
  have hρ1 {x : ℝ} (hx : 0 ≤ x) : ρ * Real.exp (-(Real.pi * x)) ≤ ρ := mul_le_of_le_one_right hρ0.le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg Real.pi_pos.le hx)))
  set S' := Real.log (2 * ρ / r) / Real.pi with hS'
  have hS'0 : 0 ≤ S' := div_nonneg (Real.log_nonneg ((one_le_div hr0).2 (by linarith)))
    Real.pi_pos.le
  have hS1 {T₀ x : ℝ} (hx : ρ * Real.exp (-(Real.pi * (x - (T₀ + 1)))) ≤ r) : S' + T₀ ≤ x :=
    log_div_pi_add_le hr0 hρ0 hx
  have hS2 {a T₀ x : ℝ} (hx : a ≤ ρ * Real.exp (-(Real.pi * (x + (T₀ + 1))))) :
      a < ρ * Real.exp (-(Real.pi * (x + T₀))) := hx.trans_lt (mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.2 (by linarith [Real.pi_pos])) hρ0)
  have hσ := h.eventually_exists_isRegularPush hn hμ hι hκ hY hs hθ (hV b).isClosed (hV b).isBounded
    (he b).1 (he b).2 (fun p hp k hk => (hV b).im_eq_zero p hp k (hR.trans hk)) hF.isMorseOn hΦ
    hF.isCompact hF.isTurningFlow.toIsPlaneFlow hFΦ one_lt_two hB₀ hPB₀
  rw [hVψ] at hσ
  have hσ' : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ < 1 ∧ σ < κ₂ ∧ S' * σ < κ₂ ∧ ρ * σ < r / c := by
    have h1 (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ σ : ℝ in 𝓝[>] 0, a * σ < b :=
      (Continuous.tendsto' (by fun_prop) 0 0 (mul_zero a) |>.eventually_lt_const
        hb).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1 1 one_pos, h1 1 hκ₂0, h1 S' hκ₂0, h1 ρ (div_pos hr0 hc)] with σ h2 h3 h4 h5
    exact ⟨by rwa [one_mul] at h2, by rwa [one_mul] at h3, h4, h5⟩
  obtain ⟨σ, ⟨⟨hσP, K, hK, hKt⟩, hσ1, hσκ, hσS, hσr⟩, hσ0⟩ :=
    ((hσ.and hσ').and self_mem_nhdsWithin).exists
  obtain ⟨C₁, hC₁⟩ := hK.exists_isNeckPath
  have hKI : ∀ t ∈ Icc (0 : ℝ) (2 / 3), restrictPath (d := 2 * n + N) (Prod.map j id) K t =
      complexStructurePath (d := 2 * n + N) (M × (Fin N → ℂ)) t := fun t ht => funext fun p =>
    congrFun (hC₁.eq_of_notMem_times t ⟨ht.1, ht.2.trans (by norm_num)⟩ fun h => h.1.not_ge ht.2) _
  obtain ⟨D, hD, hD1, hD2, hD3, hD4⟩ := hdata σ ⟨hσ0.le, hσ1.le⟩ _ hKt hKI
    fun t ht p u => ⟨hC₁.norm_le t ht p u, hC₁.norm_sq_le t ht p u⟩
  -- the solutions on the neck
  have hmain : ∀ {a T : ℝ} {q : ℝ × ℝ} {w : ℝ × ℝ → X × (Fin N → ℂ)}, 0 < a →
      a < ρ * Real.exp (-(Real.pi * T)) → q.1 ∈ Icc (0 : ℝ) (3 / 5) → q.2 ≠ 0 →
      IsNeckPart h.isChartExtension ι s V D b G a r ρ R₀ ε q w → ∃ v : ℝ × ℝ → M × (Fin N → ℂ),
        (∀ z p, Prod.map j id p = w (neckPoint b ρ z) → v z = p) ∧
        IsNeckSolution (V b) (restrictPath (Prod.map j id) K) ψ Y F pushPart c σ R' S' T q v ∧
        ∀ t ∈ Icc (0 : ℝ) 1, (H ∘ ψ) (v (t, 0)) ≤ m + δ / 2 ∧ ‖fderivWithin ℝ (fun z => ψ (v z))
          (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (1, 0)‖ ^ 2 ≤ κ₂ := by
    intro a T q w ha hT hq1 hq2 hw
    obtain ⟨O, hO, -, hO'⟩ := hw.exists_isTermSolution
    have hji : Injective (Prod.map j id : M × (Fin N → ℂ) → _) :=
      h.isChartExtension.isOpenEmbedding.injective.prodMap injective_id
    obtain ⟨m₀, hm₀, h1⟩ := hw.exists_forall_mem hρ hq2
      (v := fun z => invFun (Prod.map j id) (w (neckPoint b ρ z)))
      fun z p hp => hp ▸ leftInverse_invFun hji p
    obtain ⟨v, hv, hsol⟩ := hD4 b ha hr0 hrρ hρ.le hσr.le hT hO hO' hq1 (fun z hz hzq => by
      obtain ⟨m, hm, hmR⟩ := hw.exists_eq z ⟨hz.1, mem_univ _⟩ ((hρ1 hz.2).trans hρ.le) hzq
      exact ⟨m, hm, hmR.trans (le_max_left _ _)⟩) fun t ht k => by
        obtain ⟨h2, h3, -⟩ := h1 t ht
        set p := invFun (Prod.map j id) (w (neckPoint b ρ (t, 0)))
        rw [← h2]
        refine le_max_of_le_right ((le_inv_mul_iff₀ hs).2 ?_)
        calc s * ‖p.2 k‖ = ‖(ψ p).snd k‖ := (norm_smul_of_nonneg hs.le _).symm
          _ ≤ ‖ψ p‖ := (PiLp.norm_apply_le _ k).trans (WithLp.norm_snd_le _ _)
          _ ≤ ‖ψ m₀‖ + dist (ψ p) (ψ m₀) := by
            rw [dist_eq_norm, add_comm]
            exact norm_le_norm_sub_add _ _
          _ ≤ R₂ + 1 := add_le_add (hR₂ _ (mem_image_of_mem ψ hm₀))
            (h3.trans ((min_le_left _ _).trans (min_le_left _ _)))
    obtain ⟨m₁, hm₁, h2⟩ := hw.exists_forall_mem hρ hq2 hv
    refine ⟨v, hv, hsol, fun t ht => ⟨?_, ?_⟩⟩
    · exact (hε₀H (Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem ψ hm₁)
        ((h2 t ht).2.1.trans ((min_le_left _ _).trans (min_le_right _ _))))).le
    · exact (pow_le_pow_left₀ (norm_nonneg _) ((h2 t ht).2.2.trans (min_le_right _ _)) 2).trans_eq
        (Real.sq_sqrt hκ₂0.le)
  have hQ : ∀ q ∈ F (-σ) '' V b ∩ V b, Y q = 0 ∧ (k (ψ q₀) : ℤ) ≤ k (ψ q) := fun q hq => by
    rw [hσP] at hq
    refine ⟨velocity_eq_zero hψ (hYH q) (hH.differentiable (by simp) _)
      (hF.isMorseOn.fderiv_eq_zero _ hq), ?_⟩
    rw [hF.eq_zero]
    exact Nat.cast_nonneg _
  have hlt : ∀ q ∈ F (-σ) '' V b ∩ V b, q ≠ q₀ → m + δ / 2 + δ / 2 < (H ∘ ψ) q := fun q hq hne => by
    rw [hσP] at hq
    rw [add_assoc, add_halves]
    exact hF.lt q hq hne
  refine ⟨D, hD, hD1, hD2, hD3, ?_, fun ε' hε' => ?_⟩
  · obtain ⟨u, hu, hu0, hg⟩ := exists_hasDerivAt_neckPoint b
    filter_upwards [hpole σ ⟨hσ0, (hσκ.trans_le (min_le_left _ _)).le⟩ S' hS'0
      (hσS.le.trans (min_le_left _ _)) hK hQ (hσP ▸ hF.mem) hu fun t _ => hu0 t] with c₁ h1 h2
    obtain ⟨T₀, hT₀, h3⟩ := h1 h2
    refine ⟨T₀ + 1, by positivity, ?_⟩
    filter_upwards [h3, continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds h2)]
      with c' h4 h5 a T w ha hT hT' hw hwj z r' x hz hd hx hr'
    have hST : S' + T₀ ≤ T := hS1 hT
    obtain ⟨v, hv, hsol, hmouth⟩ := hmain (T := T + T₀) ha (hS2 hT') ⟨by linarith [h5.1], h5.2.le⟩
      (by simp; linarith) hw
    obtain ⟨g, hgz, hgd⟩ := hg ρ hρ0
    set ζ : ℂ := ⟨c'.2, T⟩ with hζ
    obtain ⟨l, hl, hgl⟩ := hgd ζ
    have hgζ : g ζ = z := Complex.equivRealProdCLM.injective ((hgz ζ).trans hz.symm)
    refine h4 v _ T (T + T₀) hsol hST le_rfl
      (fun t ht => ⟨(hmouth t ht).1, (hmouth t ht).2.trans (min_le_left _ _)⟩) hlt
      (fun z => w (neckPoint b ρ (Complex.equivRealProdCLM z))) (r' / (l * u c'.2)) (x / l)
      ?_ hwj ?_ ?_ (div_pos hx hl) ?_
    · have h7 := hw.continuousAt hρ0 (by linarith) (z := (c'.2, T))
        ⟨by linarith [h5.1], by linarith [h5.2]⟩ (by simp; linarith)
      have h8 : ContinuousAt (fun z => Complex.equivRealProdCLM (g z)) ζ :=
        Complex.equivRealProdCLM.continuous.continuousAt.comp hgl.continuousAt
      simp only [hgz] at h8
      exact ContinuousAt.comp (f := fun z => neckPoint b ρ (Complex.equivRealProdCLM z)) h7 h8
    · have h6 : ∀ᶠ z : ℂ in 𝓝 ζ, z.re ∈ Ioo (0 : ℝ) 1 ∧ 0 < z.im :=
        (Complex.continuous_re.continuousAt.eventually (isOpen_Ioo.mem_nhds
          ⟨by linarith [h5.1], by linarith [h5.2]⟩)).and
        (Complex.continuous_im.continuousAt.eventually_const_lt (by linarith : 0 < T))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h6] with z' hne h7
      obtain ⟨m₂, hm₂, -⟩ := hw.exists_eq (Complex.equivRealProdCLM z')
        ⟨Ioo_subset_Icc_self h7.1, mem_univ _⟩ ((hρ1 h7.2.le).trans hρ.le)
        fun h8 => hne (Complex.equivRealProdCLM.injective h8)
      have h8 : Prod.map j id (m₂, (w (neckPoint b ρ (Complex.equivRealProdCLM z'))).2) =
        w (neckPoint b ρ (Complex.equivRealProdCLM z')) := Prod.ext hm₂ rfl
      rw [hv _ _ h8, h8]
    · refine (HasDerivAt.comp ζ (hgζ ▸ hd : HasDerivAt _ r'⁻¹ (g ζ)) hgl).congr_of_eventuallyEq
        (.of_forall fun z => ?_) |>.congr_deriv ?_
      · exact congrArg (fun q => extend i (fun z => poleFunction n (κ z)) 0 (w q).1) (hgz z).symm
      · rw [inv_div, div_eq_inv_mul]
    · rw [hr', div_mul_eq_mul_div, mul_div_mul_right _ _ (hu0 _), Complex.ofReal_div,
        div_mul_eq_mul_div]
  · obtain ⟨T₀, hT₀, hdist⟩ := hplain σ ⟨hσ0, (hσκ.trans_le (min_le_right _ _)).le⟩ S' hS'0
      (hσS.le.trans (min_le_right _ _)) hK hQ hε'
    refine ⟨T₀ + 1, by positivity, fun {a w} ha hw z hz hz1 hz2 p hp => ?_⟩
    have hST : S' + T₀ ≤ z.2 := hS1 hz1
    obtain ⟨v, hv, hsol, hmouth⟩ :=
      hmain (T := z.2 + T₀) ha (hS2 hz2) (by norm_num) (by norm_num) hw
    have h1 := hdist v _ _ _ hsol (by linarith) le_rfl (fun t ht => ⟨(hmouth t ht).1,
      (hmouth t ht).2.trans (min_le_right _ _)⟩) hlt z ⟨hz.1, hST, by linarith⟩
    rwa [hv z p hp] at h1

end SymplecticKhovanov
