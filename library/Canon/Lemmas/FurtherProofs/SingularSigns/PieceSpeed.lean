/-
The speed of the pieces of a cobordism which are translated against each other.
-/
import Canon.Lemmas.Analysis.ParametricManifoldIntegral
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.ClockEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Deformation
import Canon.Lemmas.FurtherProofs.SingularCobordism.FamilyEquation
import Canon.Lemmas.FurtherProofs.SingularCobordism.Orbifold
import Canon.Lemmas.FurtherProofs.SingularSigns.FamilyReading

/-!
# The speed of the pieces

Over the orbifold of a cobordism whose pieces are translated against each other the time is another
function for each parameter.  Its derivative in the parameter and the displacement of the pieces
differ by a smooth function which is bounded with its derivatives.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isBoundedCutoff_of_frameDeriv_eq_zero`: functions
  which do not depend on the time far out are bounded.
* `FurtherProofs.Orbifold.IsFamilyReading.exists_bound`: the speed of the pieces.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter SingularInstanton TranslationFamily

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The derivative in the parameter of a smooth family is a smooth family. -/
private theorem contMDiffOn_fderiv_fst {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ B H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold J ∞ N] {U : Set P} {f : P × N → V} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ, V) ∞ f (U ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ, P →L[ℝ] V) ∞
      (fun q : P × N => fderiv ℝ (fun z => f (z, q.2)) q.1) (U ×ˢ univ) := by
  have : IsManifold J 1 N := .of_le (n := ∞) (mod_cast le_top)
  intro q hq
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hfq : ContMDiffAt (𝓘(ℝ, P).prod J) 𝓘(ℝ, V) ∞ f (q.1, q.2) :=
    hf.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hq)
  have h := ContMDiffAt.mfderiv (I := 𝓘(ℝ, P)) (I' := 𝓘(ℝ, V))
    (fun (r : P × N) (z : P) => f (z, r.2)) Prod.fst (x₀ := q) (m := ∞)
    (ContMDiffAt.comp (g := f) (f := fun r : (P × N) × P => (r.2, r.1.2)) (q, q.1) hfq
      (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)).contMDiffAt)
    contMDiffAt_fst (by simp)
  erw [inTangentCoordinates_model_space] at h
  simp only [mfderiv_eq_fderiv] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 4} {F : QuaternionBundle T}

namespace QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ς : κ → ℝ} (Z : F.Ends N ς)
  {φ : X → ℝ} (hφ : IsSmoothFunction I φ) {k : κ}
include hφ

private theorem isSmoothFunctionAt_comp_map {p : ℝ × (N k).Slice} (hp : 0 < ς k * p.1) :
    IsSmoothFunctionAt (𝓘(ℝ, ℝ).prod J) (φ ∘ (Z.endAt k).map) p :=
  ((Z.endAt k).isIdentification.toIsIdentification.isSmoothFunctionAt_comp_iff
    (((Z.endAt k).mem_source_map p).2 hp)).2 (hφ.isSmoothFunctionAt _)

/-- The derivative of a function along the time of an end. -/
theorem deriv_comp_map {p : ℝ × (N k).Slice} (hp : 0 < ς k * p.1) :
    deriv (fun t => φ ((Z.endAt k).map (t, p.2))) p.1 =
      T.frameDeriv 0 φ ((Z.endAt k).map p) :=
  ((N k).frame.frameDeriv_cylinder_zero
    (isSmoothFunctionAt_comp_map Z hφ hp).isDiffFunctionAt).symm.trans
    ((Z.endAt k).isIdentification.toIsIdentification.frameDeriv_comp
      (((Z.endAt k).mem_source_map p).2 hp) 0 (hφ.isDiffFunctionAt _))

/-- Functions whose derivative along the time is zero do not depend on the time. -/
private theorem map_eq_map {R : ℝ} (hR : 0 ≤ R) (h : ∀ p : ℝ × (N k).Slice, R < ς k * p.1 →
      T.frameDeriv 0 φ ((Z.endAt k).map p) = 0) {s t : ℝ} (hs : R < ς k * s) (ht : R < ς k * t)
    (y : (N k).Slice) : φ ((Z.endAt k).map (s, y)) = φ ((Z.endAt k).map (t, y)) := by
  have h1 : Convex ℝ {t : ℝ | R < ς k * t} :=
    (convex_Ioi R).linear_preimage (LinearMap.mul ℝ ℝ (ς k))
  refine (isOpen_lt continuous_const (continuous_const.mul continuous_id)).is_const_of_deriv_eq_zero
    h1.isPreconnected (f := fun t => φ ((Z.endAt k).map (t, y))) (fun t ht => ?_) (fun t ht => ?_)
    hs ht
  · have h2 := isSmoothFunctionAt_comp_map Z hφ (p := (t, y)) (hR.trans_lt ht)
    have h3 := (ContMDiffAt.comp t (f := fun t : ℝ => (t, (lift y : Cover J (N k).Slice))) h2
      (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt
    have h4 : (fun t => φ ((Z.endAt k).map (t, y))) = ((φ ∘ (Z.endAt k).map) ∘
        proj (I := 𝓘(ℝ, ℝ).prod J)) ∘ fun t : ℝ => (t, (lift y : Cover J (N k).Slice)) :=
      funext fun t => congrArg (fun y => φ ((Z.endAt k).map (t, y))) (proj_lift y).symm
    rw [h4]
    exact (h3.differentiableAt (by simp)).differentiableWithinAt
  · exact (deriv_comp_map Z hφ (p := (t, y)) (hR.trans_lt ht)).trans (h (t, y) ht)

/-- **Functions which do not depend on the time far out** are bounded with their derivatives. -/
theorem isBoundedCutoff_of_frameDeriv_eq_zero [I.Boundaryless] {R : ℝ}
    (h : ∀ k (p : ℝ × (N k).Slice), R < ς k * p.1 →
      T.frameDeriv 0 φ ((Z.endAt k).map p) = 0) : T.IsBoundedCutoff φ := by
  set R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  have hK := Z.isEndSystem.isCompact_le (R' + 1)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨C, hC⟩ := (MetricBundle.isSmooth_trivial (T := T).2 hφ).exists_norm_deriv_le hK
  simp only [MetricBundle.deriv_trivial] at hC
  refine ⟨hφ, max B (max C 0), fun x => ?_⟩
  rcases le_or_gt (Z.time x) (R' + 1) with hx | hx
  · exact ⟨(hB x hx).trans (le_max_left _ _),
      fun i => (hC x hx i).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  obtain ⟨k, p, hp, rfl⟩ := Z.isEndSystem.exists_map_eq (by linarith)
  have hxp : Z.time ((Z.endAt k).map p) = ς k * p.1 := Z.isEndSystem.apply_map k p hp
  have h1 : R' < ς k * p.1 := by linarith [hxp.symm.trans_gt hx]
  set s := ς k * (R' + 1)
  have hs : ς k * s = R' + 1 := by rw [← mul_assoc, Z.sign_mul_self, one_mul]
  have h2 (y : (N k).Slice) : φ ((Z.endAt k).map (p.1, y)) = φ ((Z.endAt k).map (s, y)) :=
    map_eq_map Z hφ hR' (fun q hq => h k q ((le_max_left _ _).trans_lt hq)) h1
      (by rw [hs]; linarith) y
  have h3 : 0 < ς k * (s, p.2).1 := by
    rw [hs]
    linarith
  have h4 : Z.time ((Z.endAt k).map (s, p.2)) ≤ R' + 1 :=
    ((Z.isEndSystem.apply_map k (s, p.2) (((Z.endAt k).mem_source_map _).2 h3)).trans hs).le
  refine ⟨?_, Fin.cases ?_ fun i => ?_⟩
  · exact (congrArg abs (h2 p.2)).trans_le ((hB _ h4).trans (le_max_left _ _))
  · exact (abs_eq_zero.2 (h k p ((le_max_left _ _).trans_lt h1))).trans_le
      ((le_max_right _ _).trans (le_max_right _ _))
  · have h5 (q : ℝ × (N k).Slice) (hq : 0 < ς k * q.1) :
        T.frameDeriv i.succ φ ((Z.endAt k).map q) =
          (N k).frame.frameDeriv i (fun y => φ ((Z.endAt k).map (q.1, y))) q.2 :=
      ((Z.endAt k).isIdentification.toIsIdentification.frameDeriv_comp
        (((Z.endAt k).mem_source_map q).2 hq) i.succ (hφ.isDiffFunctionAt _)).symm.trans
        ((N k).frame.frameDeriv_cylinder_succ i
          (isSmoothFunctionAt_comp_map Z hφ hq).isDiffFunctionAt)
    have h6 : T.frameDeriv i.succ φ ((Z.endAt k).map p) =
        T.frameDeriv i.succ φ ((Z.endAt k).map (s, p.2)) := by
      rw [h5 p (hR'.trans_lt h1), h5 (s, p.2) h3]
      simp only [h2]
    exact (congrArg abs h6).trans_le
      ((hC _ h4 _).trans ((le_max_left _ _).trans (le_max_right _ _)))

end QuaternionBundle.Ends

variable [MeasurableSpace E] [BorelSpace E]

namespace IsCobordism

variable {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {f : ℍ[ℝ] → ℝ}
  (h : IsCobordism W G A₀ R F r)
include h

private theorem apply_eq (x : X) : f (r x).2 = f (‖(r x).2‖⁻¹ • (r x).2) := by
  rw [h.norm_eq_one, inv_one, one_smul]

variable (hf : SmoothOn f (Metric.sphere 0 1))
include hf

private theorem contDiffAt (x : X) : ContDiffAt ℝ ∞ (fun q => f (‖q‖⁻¹ • q)) (r x).2 := by
  refine ContDiffOn.contDiffAt hf ?_
  have h0 : (r x).2 ≠ 0 := norm_ne_zero_iff.1 (by rw [h.norm_eq_one]; exact one_ne_zero)
  filter_upwards [eventually_ne_nhds h0] with q hq
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hq)]

/-- Smooth functions on the three-sphere are smooth over the orbifold. -/
theorem isSmoothFunction_comp : IsSmoothFunction I fun x => f (r x).2 := fun y => by
  have h1 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y : Cover I X => (r (proj y)).2) y :=
    (ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ]).contDiff.contMDiff.contMDiffAt.comp y
      h.isReading.contMDiff.contMDiffAt
  exact (ContMDiffAt.comp y (g := fun q => f (‖q‖⁻¹ • q)) (contDiffAt h hf (proj y)).contMDiffAt
    h1).congr_of_eventuallyEq (.of_forall fun z => apply_eq h (proj z))

/-- The time is orthogonal to the three-sphere. -/
private theorem frameDeriv_comp {x : X} (hx : (r x).2 ∈ W (r x).1) :
    T.frameDeriv 0 (fun x => f (r x).2) x = 0 := by
  have h0 : IsSmoothFunction I r := h.isReading.contMDiff
  have h1 : T.frameDeriv 0 (fun x => (r x).2) x = 0 := by
    refine (T.frameDeriv_clm_apply 0 (.snd ℝ ℝ ℍ[ℝ]) (h0.isDiffFunctionAt x)).trans ?_
    have h2 := h.isReading.mfderiv_frame (y := lift x) 0 (by rwa [Function.comp_apply, proj_lift])
    refine (congrArg Prod.snd h2).trans ?_
    simp only [Function.comp_apply, proj_lift, h.isReading.apply_zero_succ _ hx, zero_smul,
      Finset.sum_const_zero]
  have h2 := (contDiffAt h hf x).differentiableAt (by simp)
  have h3 : IsSmoothFunction I fun x => (r x).2 :=
    (ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ]).contDiff.contMDiff.comp h.isReading.contMDiff
  have h4 : ((fun x => (r x).2) ∘ proj) (lift x : Cover I X) = (r x).2 := by
    rw [Function.comp_apply, proj_lift]
  have h5 := ((hasMFDerivAt_iff_hasFDerivAt.2 (h4 ▸ h2).hasFDerivAt).comp (lift x)
    (h3.isDiffFunctionAt x).mdifferentiableAt.hasMFDerivAt).mfderiv
  rw [funext (apply_eq h)]
  refine (congrArg (fun L : TangentSpace I (lift x : Cover I X) →L[ℝ] ℝ =>
    L (T.cover.frame 0 (lift x))) h5).trans ?_
  exact (congrArg (fderiv ℝ (fun q => f (‖q‖⁻¹ • q)) _) h1).trans (map_zero _)

variable [I.Boundaryless] [MeasurableSpace X] [BorelSpace X]

/-- On the ends of a cobordism the points of the three-sphere do not depend on the time. -/
theorem frameDeriv_map_eq_zero {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ς : κ → ℝ} (Z : F.Ends N ς)
    {k : κ} {p : ℝ × (N k).Slice} (hp : 0 < ς k * p.1) :
    T.frameDeriv 0 (fun x => f (r x).2) ((Z.endAt k).map p) = 0 := by
  have hφ := isSmoothFunction_comp h hf
  let U : Set ℝ := {t | 0 < ς k * t}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  let φ (q : ℝ × Cover J (N k).Slice) : ℝ := f (r ((Z.endAt k).map (q.1, proj q.2))).2
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞ φ (U ×ˢ univ) := fun q hq =>
    (isSmoothFunctionAt_proj.1 (Z.isSmoothFunctionAt_comp_map hφ
      (p := proj (I := 𝓘(ℝ, ℝ).prod J) q) hq.1)).contMDiffWithinAt
  have h2 := (contMDiffOn_fderiv_fst hU h1).continuousOn
  have h3 (q : ℝ × Cover J (N k).Slice) (hq : q.1 ∈ U) :
      fderiv ℝ (fun t => φ (t, q.2)) q.1 = 0 := by
    by_contra h0
    have hO := h2.isOpen_inter_preimage (hU.prod isOpen_univ) (isOpen_compl_singleton (x := 0))
    have h4 := (Z.endAt k).map.isOpen_image_of_subset_source
      ((isOpenQuotientMap_proj (𝓘(ℝ, ℝ).prod J) (ℝ × (N k).Slice)).isOpenMap _ hO) (by
        rintro _ ⟨q, hq, rfl⟩
        exact ((Z.endAt k).mem_source_map _).2 hq.1.1)
    obtain ⟨_, ⟨_, ⟨q', hq', rfl⟩, rfl⟩, hD⟩ :=
      (T.volume.dense_of_ae h.ae_mem).inter_open_nonempty _ h4
        ⟨_, mem_image_of_mem _ (mem_image_of_mem _ ⟨⟨hq, mem_univ _⟩, h0⟩)⟩
    refine hq'.2 (ContinuousLinearMap.ext_ring ?_)
    exact (Z.deriv_comp_map hφ (p := proj (I := 𝓘(ℝ, ℝ).prod J) q') hq'.1.1).trans
      (frameDeriv_comp h hf hD)
  refine (Z.deriv_comp_map hφ hp).symm.trans ?_
  have h4 := DFunLike.congr_fun (h3 (p.1, lift p.2) hp) 1
  simp only [φ, proj_lift] at h4
  exact h4

end IsCobordism

variable [I.Boundaryless] [MeasurableSpace X] [BorelSpace X]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {n : ℕ} {K : Finset (Fin n)}
  {W : (Fin n → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin n → ℝ) → Gram4} {A₀ : (Fin n → ℝ) → PairPath}
  {P : (Fin n → ℝ) → ℝ → Form → Form} {χ : Fin n → ℍ[ℝ] → ℝ} {τ : parameterSpace K}
  {r : X → ℝ × ℍ[ℝ]} {e : parameterSpace K ≃L[ℝ] Λ} {Q : Family F Λ} {θ : Λ → X → ℝ} {R : Gram4}

/-- **The speed of the pieces is bounded**: the derivative of the time in the parameter is the
displacement of the pieces, up to a smooth function which is bounded with its derivatives. -/
theorem IsFamilyReading.exists_bound
    (h : IsCobordism (W τ) (G τ) (A₀ τ) R F r) (hQ : IsFamilyReading W G P χ τ r e Q θ)
    {κ : Type*} {N : κ → SliceDatum (𝓡 3)} {ς c : κ → ℝ} {Z : F.Ends N ς}
    (hr : Z.IsClock (fun x => (r x).1) c) (v : parameterSpace K) {γ : X → ℝ}
    (hγ : ∀ x, γ x = fderiv ℝ (fun l => θ l x) (e τ) (e v) - displacement χ v (r x).2) :
    IsSmoothFunction I γ ∧ ∃ C : ℝ, ∀ x, |γ x| ≤ C ∧ ∀ i, |T.frameDeriv i γ x| ≤ C := by
  let γ₁ (x : X) : ℝ := fderiv ℝ (fun l => θ l x) (e τ) (e v)
  have hχ := SingularCobordism.smoothOn_displacement hQ.isTrivialisation.1 (-v : Fin n → ℝ)
  have h1 : IsSmoothFunction I γ₁ := by
    have h1 := contMDiffOn_fderiv_fst isOpen_univ
      (hQ.contMDiff.contMDiffOn (s := univ ×ˢ univ))
    rw [univ_prod_univ, contMDiffOn_univ] at h1
    exact (h1.comp (contMDiff_const.prodMk contMDiff_id)).clm_apply contMDiff_const
  have h2 := h.isSmoothFunction_comp hχ
  have h3 : γ = fun x => γ₁ x + displacement χ (-v : Fin n → ℝ) (r x).2 := funext fun x => by
    rw [hγ, sub_eq_add_neg]
    simp [displacement, γ₁]
  obtain ⟨b, hb⟩ := Q.isCompact_core.bddAbove_image
    Z.isEndSystem.contMDiff.continuous.continuousOn
  suffices h4 : T.IsBoundedCutoff γ from ⟨h4.contMDiff, h4.exists_bound⟩
  rw [h3]
  refine Z.isBoundedCutoff_of_frameDeriv_eq_zero (R := max b 0) (h1.add h2) fun k p hp => ?_
  have hp0 : 0 < ς k * p.1 := (le_max_right _ _).trans_lt hp
  have hpm := ((Z.endAt k).mem_source_map p).2 hp0
  rw [T.frameDeriv_fun_add 0 (h1.isDiffFunctionAt _) (h2.isDiffFunctionAt _),
    h.frameDeriv_map_eq_zero hχ Z hp0, add_zero]
  have hx : (Z.endAt k).map p ∉ Q.core := fun hx => by
    have h5 := hb (mem_image_of_mem _ hx)
    exact ((le_max_left b 0).trans_lt hp).not_ge ((Z.isEndSystem.apply_map k p hpm).ge.trans h5)
  have h5 : Tendsto (fun s : ℝ => e τ + s • e v) (𝓝 0) (𝓝 (e τ)) :=
    (Continuous.tendsto (by fun_prop) 0).trans_eq (by simp)
  refine (T.hasDerivAt_frameDeriv hQ.contMDiff (e v) 0 ((Z.endAt k).map p)).unique
    ((hasDerivAt_const 0 (1 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [h5.eventually hQ.isClock] with s hs
  have h6 := hr.frameDeriv_map k hpm
  rcases hs.eq_or_pos (mem_univ _) with h7 | h7
  · exact (h7 0).trans (h6 0)
  · have h8 := hs.toFun_eq (mem_univ ((Z.endAt k).map p))
    rw [Q.metric_eq_one _ hx, left_eq_add] at h8
    have h9 := congrFun₂ h8 0 0
    rw [Matrix.smul_apply, Matrix.vecMulVec_apply, h6 0] at h9
    have h10 := (smul_eq_zero.1 h9).resolve_left (inv_ne_zero h7.ne')
    have h11 : 0 = 1 - T.frameDeriv 0 (θ (e τ + s • e v)) ((Z.endAt k).map p) := by
      simpa [eq_comm] using h10
    linarith

end FurtherProofs.Orbifold
