/-
Oblique perturbations of the Chern-Simons function over an orbifold exist.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Oblique
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.RegularSeries
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Eigenpairs

/-!
# Oblique perturbations exist

A perturbation of the Chern-Simons function over an orbifold is oblique if its gradient at the
critical connections is not an eigenform of the Hessian.  Near a small multiple of a cylinder
function whose gradient vanishes over an open set, but is not zero at flat connections, all
perturbations are oblique: in the limit the gradient of the cylinder function is an eigenform at a
flat connection, so it is zero by unique continuation.  Some of these perturbations have only
non-degenerate critical connections.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_isOblique`: oblique perturbations with
  non-degenerate critical connections.
-/

open scoped Manifold Quaternion RealInnerProductSpace Topology
open Filter Manifold MeasureTheory Set TopologicalSpace
open InstantonFloer.Closed (CylinderData Form IsTransport OrientedFrame alongCurve holonomy)

noncomputable section

namespace FurtherProofs.Orbifold

/-- A limit of eigenvectors of symmetric operators is an eigenvector. -/
private theorem exists_eq_smul_of_tendsto {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : ℕ → Module.End ℝ V} {M : Module.End ℝ V} (hL : ∀ n, (L n).IsSymmetric)
    (hM : M.IsSymmetric) {w : ℕ → V} {q : V} {r : ℕ → ℝ}
    (h : ∀ u, Tendsto (fun n => L n u) atTop (𝓝 (M u))) (hw : Tendsto w atTop (𝓝 q))
    (hr : ∀ n, L n (w n) = r n • w n) : ∃ s : ℝ, M q = s • q := by
  obtain rfl | hq := eq_or_ne q 0
  · exact ⟨0, by simp⟩
  have h1 (u : V) : Tendsto (fun n => r n * ⟪w n, u⟫) atTop (𝓝 ⟪M q, u⟫) := by
    rw [hM]
    refine (hw.inner (𝕜 := ℝ) (h u)).congr fun n => ?_
    rw [← hL, hr, real_inner_smul_left]
  have h2 := hw.inner (𝕜 := ℝ) (tendsto_const_nhds (x := q))
  have h3 : Tendsto r atTop (𝓝 (⟪M q, q⟫ / ⟪q, q⟫)) :=
    ((h1 q).div h2 (inner_self_ne_zero.2 hq)).congr' <| by
      filter_upwards [h2.eventually_ne (inner_self_ne_zero.2 hq)] with n hn
        using mul_div_cancel_right₀ _ hn
  refine ⟨⟪M q, q⟫ / ⟪q, q⟫, ext_inner_right ℝ fun u => tendsto_nhds_unique (h1 u) ?_⟩
  rw [real_inner_smul_left]
  exact h3.mul (hw.inner tendsto_const_nhds)

namespace SliceTerm

open QuaternionBundle (conjPairs)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {Q S : SliceTerm F}

/-- The gradient of a perturbation which is not oblique is an eigenvector of the extended Hessian at
some critical connection. -/
private theorem exists_hessian_gradientPair (h : ¬ S.IsOblique) : ∃ b, ∃ hb : S.IsCritical b,
    ∃ r : ℝ, S.hessian hb.1 (S.gradientPair hb.1) = r • S.gradientPair hb.1 := by
  simp only [IsOblique, not_forall, not_not] at h
  obtain ⟨b, hb, r, h⟩ := h
  refine ⟨b, hb, r, DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2
    (Prod.ext ?_ (Eq.trans (PiLp.ext fun i => ?_) (congrFun h x))))⟩
  · exact ((S.hessian_formPair_fst hb.1 _ x).trans (S.divergence_toFun hb.1 x)).trans
      (smul_zero r).symm
  · exact S.hessian_formPair_snd hb.1 _ x i

/-- Conjugates of gradients. -/
private theorem gradientPair_gaugeTransform (S : SliceTerm F) {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.IsConnection A) {g : N → ℍ[ℝ]} (hg : g ∈ F.gaugeGroup) :
    S.gradientPair (hA.gaugeTransform hg) = conjPairs hg (S.gradientPair hA) :=
  DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext
    (by show (0 : ℍ[ℝ]) = (g x)⁻¹ * 0 * g x; rw [mul_zero, zero_mul])
    (PiLp.ext fun i => S.toFun_gaugeTransform hA hg x i)))

omit [T2Space N] in
/-- The gradient of a perturbation near a multiple of `Q`. -/
private theorem IsNear.norm_gradientPair_sub_le {η ε : ℝ} (h : S.IsNear (η • Q) (ε * η))
    (hη : 0 < η) (hε : 0 ≤ ε) {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) :
    ‖η⁻¹ • S.gradientPair hA - Q.gradientPair hA‖ ≤ √(T.volume.real univ) * ε := by
  refine SmoothSection.norm_le _ hε fun x => ?_
  have h1 : ((η⁻¹ • S.gradientPair hA - Q.gradientPair hA) x).1 =
      WithLp.toLp 2 (0, η⁻¹ • (S.toFun A x - (η • Q).toFun A x)) := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · show η⁻¹ • (0 : ℍ[ℝ]) - 0 = 0
      rw [smul_zero, sub_zero]
    · show η⁻¹ • S.toFun A x - Q.toFun A x = η⁻¹ • (S.toFun A x - η • Q.toFun A x)
      rw [smul_sub, inv_smul_smul₀ hη.ne']
  refine (congrArg norm h1).trans_le ((WithLp.norm_toLp_snd 2 _ _ _).trans_le ?_)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hη.le, inv_mul_le_iff₀ hη, mul_comm η]
  exact (h A hA).1 x

variable [ConnectedSpace N]

/-- **Perturbations near small multiples of `Q`** are oblique, if the gradient of `Q` is not an
eigenvector of the extended Hessian at any flat connection. -/
private theorem exists_isOblique_of_isNear (h : ∀ X (hX : (0 : SliceTerm F).IsCritical X) (r : ℝ),
      (0 : SliceTerm F).hessian hX.1 (Q.gradientPair hX.1) ≠ r • Q.gradientPair hX.1) :
    ∃ ε > 0, ∀ η > 0, η ≤ ε → ∀ S : SliceTerm F, S.IsNear (η • Q) (ε * η) → S.IsOblique := by
  by_contra! hcon
  choose η hη hη' S hS hS' using fun n : ℕ => hcon (1 / (n + 1)) Nat.one_div_pos_of_nat
  choose b hb r hr using fun n => exists_hessian_gradientPair (hS' n)
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨K, hK, hK'⟩ := exists_isNear fun _ : Unit => Q
  have h1 (n : ℕ) : (S n).IsNear 0 ((1 + K) * (1 / (n + 1))) := by
    have h2 : (1 : ℝ) / (n + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    refine (hS n).trans (hK' (fun _ => η n) _ 0 (fun A _ => by
      simp [smul_function, zero_function]) _ le_rfl) ?_
    rw [pi_norm_const, Real.norm_of_nonneg (hη n).le]
    nlinarith [hη n, hη' n]
  -- a flat connection in the limit
  obtain ⟨X, hX, hlim⟩ := (0 : SliceTerm F).exists_isCritical (l := hyperfilter ℕ)
    (fun n => (hb n).1) fun ε hε => (((h0.const_mul (1 + K)).eventually_le_const
      (by simpa using hε)).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn x =>
        ((h1 n).norm_gradient_le (hb n) x).trans hn
  choose φ hφ g hg hgX using fun n : ℕ => (((eventually_ge_atTop n).filter_mono
    Nat.hyperfilter_le_atTop).and (hlim (1 / (n + 1)) Nat.one_div_pos_of_nat)).exists
  have hA (n : ℕ) := (hb (φ n)).1.gaugeTransform (hg n)
  have h2 : Tendsto (fun n => (1 : ℝ) / (φ n + 1)) atTop (𝓝 0) :=
    h0.comp (tendsto_atTop_mono hφ tendsto_id)
  refine absurd (exists_eq_smul_of_tendsto (L := fun n => (S (φ n)).hessian (hA n))
    (M := (0 : SliceTerm F).hessian hX.1) (fun n => isSymmetric_hessian (hA n))
    (isSymmetric_hessian hX.1) (q := Q.gradientPair hX.1)
    (w := fun n => (η (φ n))⁻¹ • (S (φ n)).gradientPair (hA n)) (r := fun n => r (φ n))
    (fun u => ?_) ?_ fun n => ?_) fun ⟨s, hs⟩ => h X hX s hs
  · obtain ⟨C, hC, hC'⟩ := (0 : SliceTerm F).exists_norm_hessian_sub_le
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      (norm_sub_le_norm_sub_add_norm_sub _ ((0 : SliceTerm F).hessian (hA n) u) _).trans
        (add_le_add ((h1 (φ n) _ (hA n)).2 u) (hC' _ _ (hA n) hX.1 _ (hgX n) u))) ?_)
    simpa using ((h2.const_mul (1 + K)).mul_const ‖u‖).add ((h0.const_mul C).mul_const ‖u‖)
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      (norm_sub_le_norm_sub_add_norm_sub _ (Q.gradientPair (hA n)) _).trans (add_le_add
        ((hS (φ n)).norm_gradientPair_sub_le (hη _) (by positivity) (hA n))
          (Q.norm_gradientPair_sub_le (hA n) hX.1 (by positivity) (hgX n)))) ?_)
    simpa using (h2.const_mul √(T.volume.real univ)).add
      ((h0.const_mul (Q.bound : ℝ)).const_mul √(T.volume.real univ))
  · have h3 : (S (φ n)).hessian (hA n) ((S (φ n)).gradientPair (hA n)) =
        r (φ n) • (S (φ n)).gradientPair (hA n) := by
      rw [gradientPair_gaugeTransform _ (hb _).1 (hg n), ← map_smul, ← hr]
      exact hessian_gaugeTransform _ (hb _).1 (hg n) _
    rw [map_smul, h3, smul_comm]

end SliceTerm

namespace QuaternionBundle.IsPart

open OrbifoldSpace RegularPart

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {A₀ : Form U} {D₀ : CylinderData U}

/-- Cylinder functions only see the values of a form on the solid tori. -/
private theorem eval_congr {A B : Form U}
    (h : ∀ j τ y, ‖y‖ ≤ 1 → ∀ i, A i (D₀.q j τ y) = B i (D₀.q j τ y)) :
    D₀.eval e A = D₀.eval e B := by
  obtain ⟨r, hr, hμ⟩ := D₀.support_μ
  refine integral_congr_ae (.of_forall fun y => ?_)
  rcases le_or_gt r ‖y‖ with hy | hy
  · simp only [hμ y hy, mul_zero]
  refine congrArg (D₀.h · * D₀.μ y) (funext fun j => ?_)
  have h1 : alongCurve e A (fun τ => D₀.q j τ y) = alongCurve e B fun τ => D₀.q j τ y :=
    funext fun τ => Finset.sum_congr rfl fun i _ => by rw [h j τ y (hy.trans hr).le]
  have h2 : IsTransport e A (fun τ => D₀.q j τ y) = IsTransport e B fun τ => D₀.q j τ y :=
    funext fun u => by rw [IsTransport, IsTransport, h1]
  rw [holonomy, holonomy, h2]

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The gradient of a cylinder function vanishes over the open sets which the solid tori do not
meet. -/
private theorem gradientPair_eq_zero {Q : SliceTerm F} (hQ : ∀ a, F.IsConnection a →
      Q.function a = D₀.eval e (A₀ + onPart U a)) {V : Set X} (hV : IsOpen V)
    (hD : ∀ j τ y, ‖y‖ ≤ 1 → (D₀.q j τ y).1.1 ∉ V) {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnection a) {x : X} (hx : x ∈ V) : Q.gradientPair ha x = 0 := by
  have hu := (Q.gradientPair ha).isSmooth
  refine MetricBundle.eqOn_of_ae_eq (g := fun _ => 0) hV (fun x _ => hu.isSmoothAt x)
    (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x)
    (MetricBundle.ae_eq_zero_of_integral_inner (F := F.imaginaryPairs) hV
      (((hu.continuous_norm.locallyIntegrable (μ := T.volume)).mono
        hu.stronglyMeasurable.aestronglyMeasurable (.of_forall fun x => (norm_norm _).ge)
          ).locallyIntegrableOn _) fun b hb _ hbV => ?_) hx
  let v := SmoothSection.mk _ b hb
  refine (SmoothSection.inner_def _ v).symm.trans ((Q.hasDerivAt_function_pair ha v).unique
    ((hasDerivAt_const 0 (Q.function a)).congr_of_eventuallyEq (.of_forall fun s => ?_)))
  refine (hQ _ ((ha.line (isConnection_snd v)).isConnection s)).trans (Eq.trans
    (eval_congr fun j τ y hy i => congrArg (A₀ i (D₀.q j τ y) + ·) ?_) (hQ a ha).symm)
  have h1 : b (D₀.q j τ y).1.1 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hD j τ y hy (hbV h)
  show a (D₀.q j τ y).1.1 i + s • (b (D₀.q j τ y).1.1).1.snd i = a (D₀.q j τ y).1.1 i
  rw [h1]
  exact (congrArg _ (smul_zero s)).trans (add_zero _)

variable [IsNearlyDouble (𝓡 3) X] [ConnectedSpace X]

/-- **Oblique perturbations.**  Let flat connections have no parallel sections, and let a cylinder
function have a gradient which is not zero at any flat connection and vanishes over an open set.
Then some combination of cylinder functions has only non-degenerate critical connections, and its
gradients there are not eigenforms of the Hessian. -/
theorem exists_isOblique (h : F.IsPart e A₀)
    (h0 : ∀ a, (0 : SliceTerm F).IsCritical a → ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) →
      F.covForm a f = 0 → f = 0)
    (h1 : ∀ a, (0 : SliceTerm F).IsCritical a → ∃ b, F.IsConnection b ∧
      deriv (fun s : ℝ => D₀.eval e (A₀ + onPart U a + s • onPart U b)) 0 ≠ 0)
    {V : Set X} (hV : IsOpen V) (hV' : V.Nonempty)
    (h2 : ∀ j τ y, ‖y‖ ≤ 1 → (D₀.q j τ y).1.1 ∉ V) :
    ∃ (k : ℕ) (D : Fin k → CylinderData U) (c : Fin k → ℝ) (S : SliceTerm F), S.IsSmoothTerm ∧
      S.IsRegular ∧ S.IsOblique ∧ ∀ a, F.IsConnection a →
        S.function a = ∑ j, c j * (D j).eval e (A₀ + onPart U a) := by
  obtain ⟨Q, hQ, hQD⟩ := h.exists_sliceTerm D₀
  let 𝓕 : Set (SliceTerm F) := {R | R.IsSmoothTerm ∧ ∃ D : CylinderData U, ∀ a, F.IsConnection a →
    R.function a = D.eval e (A₀ + onPart U a)}
  obtain ⟨k, R, hR, r, hr, hreg⟩ := SliceTerm.exists_isRegular (𝓕 := 𝓕) (fun R h => h.1)
    fun a ha u hu h3 => h.eq_zero_of_hessian (S := 0) (fun D => by
      obtain ⟨R, hR, hD⟩ := h.exists_sliceTerm D
      exact ⟨R, ⟨hR.1, D, hD⟩, hD⟩) ha (h0 a ha) hu h3
  choose D hD using fun j => (hR j).2
  obtain ⟨ε, hε, hob⟩ := SliceTerm.exists_isOblique_of_isNear (Q := Q) fun a ha s h3 => by
    have h4 : Q.gradientPair ha.1 = 0 := eq_zero_of_hessian_eq_smul ha.1.1 (r := s)
      ((add_zero _).symm.trans h3) hV hV' fun x hx => gradientPair_eq_zero hQD hV h2 ha.1 hx
    obtain ⟨b, hb, h5⟩ := h1 a ha
    have h6 := Q.hasDerivAt_function_pair ha.1 (formPair hb)
    rw [h4, inner_zero_left] at h6
    refine h5 (Eq.trans (congrArg (deriv · 0) (funext fun s => ?_)) h6.deriv)
    refine Eq.trans ?_ (hQD _ ((ha.1.line hb).isConnection s)).symm
    congr 1
    exact add_assoc _ _ _
  obtain ⟨K, hK, hK'⟩ := SliceTerm.exists_isNear R
  obtain ⟨L, hL, hL'⟩ := SliceTerm.exists_isNear fun _ : Unit => Q
  have hη : 0 < min ε (r / L) := lt_min hε (div_pos hr hL)
  set η := min ε (r / L)
  obtain ⟨c, S, hc, hS, hSr, hSf⟩ := hreg (η • Q) (SliceTerm.isSmoothTerm_ofField (hQ.1.smul η))
    (hL' (fun _ => η) _ 0 (fun A _ => by simp [SliceTerm.smul_function, SliceTerm.zero_function]) _
      (by
        rw [pi_norm_const, Real.norm_of_nonneg hη.le, ← le_div_iff₀ hL]
        exact min_le_right _ _)) (ε * η / K) (by positivity)
  refine ⟨k + 1, Fin.cons D₀ D, Fin.cons η c, S, hS, hSr, hob η hη (min_le_left _ _) S
    (hK' c S _ (fun A _ => hSf A) _ ((le_div_iff₀ hK).1 hc)), fun a ha => ?_⟩
  rw [hSf, Fin.sum_univ_succ, SliceTerm.smul_function, hQD a ha]
  simp [hD _ a ha]

end QuaternionBundle.IsPart

end FurtherProofs.Orbifold
