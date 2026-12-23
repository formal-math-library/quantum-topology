/-
Hamiltonian flows of functions of quadratic growth on regular fibres.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactPath
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.FlowExact
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.AmbientVectors
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.AmbientMaps
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.CarriedFamily

/-!
# Hamiltonian flows of growing functions

A function whose derivative grows at most linearly has a Hamiltonian flow on a regular fibre, for
all times.  It is the restriction of a smooth flow of the Hermitian space.

## Main definitions

* `SeidelSmith.IsLevelFlow G Y H Φ`: the flow `Φ` keeps the levels of `G`, and is on `Y` the
  Hamiltonian flow of `H`.

## Main results

* `SeidelSmith.IsRegularFibre.exists_isLevelFlow`: the flow exists.
* `SeidelSmith.IsLevelFlow.isExactSymplectomorphism`: its maps are exact symplectomorphisms.
* `SeidelSmith.IsLevelFlow.symplecticForm_eq`: it preserves the symplectic form.
* `SeidelSmith.IsLevelFlow.exists_primitive_image`: it preserves exactness.
* `SeidelSmith.IsLevelFlow.exists_isSymplecticFlow`: the flow on a manifold.
-/

open EmbeddedKahler Function Set Topology
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace SeidelSmith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {G : E → W} {Y : Set E} {H : E → ℝ}
  {Φ : ℝ × E → E}

/-- The flow `Φ` keeps the levels of `G`, and is on `Y` the Hamiltonian flow of `H`. -/
structure IsLevelFlow (G : E → W) (Y : Set E) (H : E → ℝ) (Φ : ℝ × E → E) : Prop where
  contDiff : ContDiff ℝ ∞ Φ
  zero : ∀ y, Φ (0, y) = y
  add : ∀ s t y, Φ (s + t, y) = Φ (s, Φ (t, y))
  map_eq : ∀ t y, G (Φ (t, y)) = G y
  fderiv_apply : ∀ y ∈ Y, fderiv ℝ Φ (0, y) (1, 0) = hamiltonianField G y (fderiv ℝ H y)

/-- **The flow of a growing function.** -/
theorem IsRegularFibre.exists_isLevelFlow [FiniteDimensional ℂ W] (h : IsRegularFibre G Y)
    (hH : ContDiff ℝ ∞ H) {C : ℝ} (hC : ∀ y, ‖fderiv ℝ H y‖ ≤ C * (1 + ‖y‖)) :
    ∃ Φ, IsLevelFlow G Y H Φ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨χ, h0, h1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E) (n := ⊤)
    h.isOpen_regular.isClosed_compl h.isClosed
    (disjoint_compl_left_iff_subset.2 fun y hy => h.surjective y hy)
  let X : E → E := fun y => χ y • hamiltonianField G y (fderiv ℝ H y)
  have hX : ContDiff ℝ ∞ X := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : Surjective (fderiv ℂ G y)
    · exact χ.contMDiff.contDiff.contDiffAt.smul ((h.contDiffOn_hamiltonianField.contDiffAt
        (h.isOpen_regular.mem_nhds hy)).clm_apply (hH.fderiv_right (m := ∞) (by simp)).contDiffAt)
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [Filter.Eventually.filter_mono (nhds_le_nhdsSet hy) h0] with z hz
      simp [X, hz]
  have hb : ∀ y, ‖X y‖ ≤ ‖symplecticGradient E‖ * C * (1 + ‖y‖) := fun y => by
    have h2 : ‖hamiltonianField G y (fderiv ℝ H y)‖ ≤ ‖symplecticGradient E (fderiv ℝ H y)‖ :=
      Submodule.norm_starProjection_apply_le _ _
    refine (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans (h2.trans ?_))
    · rw [Real.norm_of_nonneg (hχ y).1]
      exact (hχ y).2
    · rw [mul_assoc]
      exact ((symplecticGradient E).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _))
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘa⟩ := Transport.exists_drivenFlow (0 : ℝ) (hX.comp contDiff_snd)
    continuous_const fun _ => hb
  have hΘs : ContDiff ℝ ∞ fun p : ℝ × E => Θ p.1 0 p.2 :=
    hΘ.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  refine ⟨fun p => Θ p.1 0 p.2, hΘs, hΘ0 0, fun s t y => ?_, fun t y => ?_, fun y hy => ?_⟩
  · simpa using hΘa s t 0 y
  · have hd : ∀ r, HasDerivAt (fun r => G (Θ r 0 y)) 0 r := fun r => by
      have h2 := ((h.contDiff.differentiable (by simp) (Θ r 0 y)).hasFDerivAt).comp_hasDerivAt r
        (hΘd r 0 y)
      rw [h.fderiv_real] at h2
      refine h2.congr_deriv ?_
      change fderiv ℂ G (Θ r 0 y) (χ _ • hamiltonianField G (Θ r 0 y) _) = 0
      rw [← Complex.coe_smul, map_smul, fderiv_hamiltonianField, smul_zero]
    have h2 := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) t 0
    rwa [hΘ0] at h2
  · have h2 := ((hΘs.differentiable (by simp) (0, y)).hasFDerivAt).comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y))
    refine (h2.unique (hΘd 0 0 y)).trans ?_
    change X (Θ 0 0 y) = _
    rw [hΘ0]
    change χ y • _ = _
    rw [h1.self_of_nhdsSet y hy, one_smul]

namespace IsLevelFlow

variable (hΦ : IsLevelFlow G Y H Φ)
include hΦ

/-- The velocity of the flow. -/
theorem hasDerivAt (t : ℝ) (y : E) :
    HasDerivAt (fun t => Φ (t, y)) (fderiv ℝ Φ (0, Φ (t, y)) (1, 0)) t := by
  have h1 := ((hΦ.contDiff.differentiable (by simp) (0, Φ (t, y))).hasFDerivAt).comp_hasDerivAt
    (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (Φ (t, y))))
  have h2 := HasDerivAt.comp_sub_const (f := fun r => Φ (r, Φ (t, y))) t t (by rwa [sub_self])
  simpa only [← hΦ.add, sub_add_cancel] using h2

/-- The flow keeps the fibre. -/
theorem mem (h : IsRegularFibre G Y) (t : ℝ) {y : E} (hy : y ∈ Y) : Φ (t, y) ∈ Y := by
  rwa [h.mem_iff, hΦ.map_eq, ← h.mem_iff]

/-- **Uniqueness.** -/
theorem eq_of_hasDerivAt {c : ℝ → E} (hcY : ∀ t, c t ∈ Y)
    (hc : ∀ t, HasDerivAt c (hamiltonianField G (c t) (fderiv ℝ H (c t))) t) (t : ℝ) :
    Φ (t, c 0) = c t := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have h1 : ContDiff ℝ ∞ fun y => fderiv ℝ Φ (0, y) (1, 0) :=
    ((hΦ.contDiff.fderiv_right (m := ∞) (by simp)).comp
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  exact congrFun (FlowOrbit.eq_of_hasDerivAt (h1.of_le (by simp)) (fun s => hΦ.hasDerivAt s (c 0))
    (fun s => (hc s).congr_deriv (hΦ.fderiv_apply _ (hcY s)).symm) (c := 0) (hΦ.zero _)) t

variable [FiniteDimensional ℂ W]

/-- The maps of the flow are exact symplectomorphisms. -/
theorem isExactSymplectomorphism (h : IsRegularFibre G Y) (hH : ContDiff ℝ ∞ H) (t : ℝ) :
    IsExactSymplectomorphism Y fun y => Φ (t, y) := by
  have hinv : ∀ s y, Φ (-s, Φ (s, y)) = y := fun s y => by rw [← hΦ.add, neg_add_cancel, hΦ.zero]
  have h1 : IsExactHamiltonianIsotopy Y (fun _ y => t * H y) fun r y => Φ (t * r, y) := by
    refine .of_contDiff h.isSymplecticSubmanifold (contDiff_const.mul (hH.comp contDiff_snd))
      (fun y _ => by simp [hΦ.zero]) (fun s _ => ⟨fun y hy => hΦ.mem h _ hy, fun y _ z _ hyz => ?_,
        fun y hy => ⟨_, hΦ.mem h (-(t * s)) hy, ?_⟩⟩) fun y hy s _ => ?_
    · rw [← hinv (t * s) y, ← hinv (t * s) z]
      exact congrArg (fun y => Φ (-(t * s), y)) hyz
    · simpa using hinv (-(t * s)) y
    · have h2 := hΦ.mem h (t * s) hy
      refine ⟨t • hamiltonianField G (Φ (t * s, y)) (fderiv ℝ H (Φ (t * s, y))), ?_, ?_, ?_⟩
      · exact Submodule.smul_mem _ _ ((h.mem_tangent_iff h2).2 fderiv_hamiltonianField)
      · have h3 := (hΦ.hasDerivAt (t * s) y).scomp s ((hasDerivAt_id s).const_mul t)
        rw [mul_one, hΦ.fderiv_apply _ h2] at h3
        exact h3.hasDerivWithinAt
      · intro w hw
        rw [fderiv_const_mul (hH.differentiable (by simp) _), symplecticForm, ← Complex.coe_smul,
          inner_smul_left, Complex.conj_ofReal, Complex.im_ofReal_mul,
          im_inner_hamiltonianField ((h.mem_tangent_iff h2).1 hw)]
        rfl
  simpa only [mul_one] using h.isExactSymplectomorphism_flow h1 (right_mem_Icc.2 zero_le_one)

/-- **The flow preserves the symplectic form.** -/
theorem symplecticForm_eq (h : IsRegularFibre G Y) (hH : ContDiff ℝ ∞ H) (t : ℝ) {y : E}
    (hy : y ∈ Y) {v w : E} (hv : v ∈ tangent Y y) (hw : w ∈ tangent Y y) :
    symplecticForm (fderiv ℝ (fun y => Φ (t, y)) y v) (fderiv ℝ (fun y => Φ (t, y)) y w) =
      symplecticForm v w := by
  have h2 := (hΦ.isExactSymplectomorphism h hH t).symplecticForm_map y hy v hv w hw
  have h3 : DifferentiableAt ℝ (fun y => Φ (t, y)) y :=
    (hΦ.contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y
  rwa [h.fderivWithin_apply h3 (.of_forall fun _ => rfl) hy ((h.mem_tangent_iff hy).1 hv),
    h.fderivWithin_apply h3 (.of_forall fun _ => rfl) hy ((h.mem_tangent_iff hy).1 hw)] at h2

/-- **The flow preserves exactness.**  If the Liouville form restricts to a subset of the fibre as
the differential of a function, it does so to the image of the subset. -/
theorem exists_primitive_image (h : IsRegularFibre G Y) (hH : ContDiff ℝ ∞ H) (t : ℝ) {L : Set E}
    (hL : L ⊆ Y) {k : E → ℝ} (hk : ContDiff ℝ ∞ k)
    (hkL : ∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ k y v = liouvilleForm y v) :
    ∃ k' : E → ℝ, ContDiff ℝ ∞ k' ∧ ∀ y ∈ (fun y => Φ (t, y)) '' L,
      ∀ v ∈ tangent ((fun y => Φ (t, y)) '' L) y, fderiv ℝ k' y v = liouvilleForm y v := by
  obtain ⟨l, hl, hlY⟩ := (hΦ.isExactSymplectomorphism h hH (-t)).exists_primitive
  obtain ⟨l', hl', hll⟩ := h.exists_contDiff_extension hl
  have hs : ContDiff ℝ ∞ fun y => Φ (-t, y) := hΦ.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hinv : ∀ y, Φ (-t, Φ (t, y)) = y := fun y => by rw [← hΦ.add, neg_add_cancel, hΦ.zero]
  have hmap : MapsTo (fun y => Φ (-t, y)) ((fun y => Φ (t, y)) '' L) L := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_of_eq_of_mem (hinv y) hy
  refine ⟨fun y => k (Φ (-t, y)) - l' y, (hk.comp hs).sub hl', fun y hy v hv => ?_⟩
  have hyY : y ∈ Y := by
    obtain ⟨y, hy, rfl⟩ := hy
    exact hΦ.mem h t (hL hy)
  have hvY : v ∈ tangent Y y := Submodule.span_mono (tangentConeAt_mono
    (image_subset_iff.2 fun y hy => hΦ.mem h t (hL hy))) hv
  have hv' := (h.mem_tangent_iff hyY).1 hvY
  have h1 := hlY y hyY v hvY
  rw [h.fderivWithin_apply (hs.differentiable (by simp) y) (.of_forall fun _ => rfl) hyY hv',
    h.fderivWithin_apply (hl'.differentiable (by simp) y)
      (eventually_mem_nhdsWithin.mono fun z hz => hll z hz) hyY hv'] at h1
  have h2 := hkL _ (hmap hy) _ (FurtherTheory.SymplecticKhovanov.fderiv_mem_tangent
    (hs.differentiable (by simp) y) hmap hv)
  have h3 : HasFDerivAt (fun y => k (Φ (-t, y)) - l' y) _ y :=
    (((hk.differentiable (by simp) _).hasFDerivAt).comp y
      (hs.differentiable (by simp) y).hasFDerivAt).sub (hl'.differentiable (by simp) y).hasFDerivAt
  rw [h3.fderiv, sub_apply, ContinuousLinearMap.comp_apply, h2, ← h1, sub_sub_cancel]

end IsLevelFlow

/-- **The flow on a manifold** that is embedded with the fibre as its image, and its velocity. -/
theorem IsLevelFlow.exists_isSymplecticFlow [FiniteDimensional ℂ W] {d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E}
    (hΦ : IsLevelFlow G (range ι) H Φ) (hY : IsRegularFibre G (range ι)) (hH : ContDiff ℝ ∞ H)
    (hι : IsKahlerEmbedding (d := d) ι) :
    ∃ (F : ℝ → M → M) (X : M → Fin d → ℂ), IsSymplecticFlow (d := d) ι F ∧
      (∀ t x, ι (F t x) = Φ (t, ι x)) ∧
      ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) M)) ∧
      ∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (fun t => F t x) t
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (X (F t x))) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hinj : Injective ι := hι.1.isEmbedding.injective
  choose F hF using fun t x => hΦ.mem hY t (mem_range_self (f := ι) x)
  have hFs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (uncurry F) :=
    FloerAnalysis.MOV.contMDiff_of_smoothEmbedding_comp hι.1 ((hΦ.contDiff.contMDiff.comp
      (contMDiff_fst.prodMk_space (hι.1.contMDiff.comp contMDiff_snd))).congr fun p => hF _ _)
  have hF0 : ∀ x, F 0 x = x := fun x => hinj (by rw [hF, hΦ.zero])
  have hFt : ∀ t, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (F t) := fun t =>
    hFs.comp (contMDiff_const.prodMk contMDiff_id)
  have hFx : ∀ x, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ fun t => F t x := fun x =>
    hFs.comp (contMDiff_id.prodMk contMDiff_const)
  have h1 : ∀ t x (v : Fin d → ℂ), differentialAt ι (F t x) (flowDeriv F t x v) =
      fderiv ℝ (fun y => Φ (t, y)) (ι x) (differentialAt ι x v) := fun t x v => by
    have h2 := mfderiv_comp x ((hι.1.contMDiff (F t x)).mdifferentiableAt (by simp))
      ((hFt t x).mdifferentiableAt (by simp))
    rw [← differentialAt_comp hι (g := fun y => Φ (t, y))
      (hΦ.contDiff.comp (contDiff_const.prodMk contDiff_id))]
    refine (DFunLike.congr_fun h2 v).symm.trans ?_
    rw [show ι ∘ F t = fun x => Φ (t, ι x) from funext (hF t)]
    rfl
  let V : ℝ → M → Fin d → ℂ := fun t x => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (fun t => F t x) t (1 : ℝ)
  have h2 : ∀ t x, differentialAt ι (F t x) (V t x) = fderiv ℝ Φ (0, ι (F t x)) (1, 0) :=
    fun t x => by
      have h3 := mfderiv_comp t ((hι.1.contMDiff (F t x)).mdifferentiableAt (by simp))
        ((hFx x t).mdifferentiableAt (by simp))
      have h4 := (hΦ.hasDerivAt t (ι x)).hasFDerivAt.hasMFDerivAt.mfderiv
      rw [hF]
      refine (DFunLike.congr_fun h3 (1 : ℝ)).symm.trans ?_
      rw [show (ι ∘ fun t => F t x) = fun t => Φ (t, ι x) from funext fun t => hF t x, h4]
      exact one_smul ℝ _
  have h3 : ∀ x, differentialAt ι x (V 0 x) = fderiv ℝ Φ (0, ι x) (1, 0) := fun x => by
    have h4 := h2 0 x
    rwa [hF0] at h4
  refine ⟨F, V 0, ⟨hFs, hF0, fun s t x => hinj ?_, fun t x v w => ?_⟩, hF, ?_, fun t x => ?_⟩
  · rw [hF, hF, hF, hΦ.add]
  · rw [inducedForm, h1, h1]
    exact hΦ.symplecticForm_eq hY hH t (mem_range_self x)
      (differentialAt_mem_tangent_range hι x v) (differentialAt_mem_tangent_range hι x w)
  · refine contMDiffOn_univ.1 (contMDiffOn_mk_of_differentialAt hι contMDiffOn_id ?_)
    simp only [h3]
    exact (((hΦ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).contMDiff.comp
      (contMDiff_const.prodMk_space hι.1.contMDiff)).contMDiffOn
  · refine ((hFx x t).mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring (Eq.trans ?_ (one_smul ℝ _).symm)
    exact injective_mfderiv_of_isKahlerEmbedding hι (F t x) ((h2 t x).trans (h3 (F t x)).symm)

end SeidelSmith
