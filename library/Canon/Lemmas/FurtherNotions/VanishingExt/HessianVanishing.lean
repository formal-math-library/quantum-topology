/-
Local cohomology of the set where a function with positive second derivatives is at most zero.
-/
import Canon.Lemmas.MicrolocalSheaf.Manifold.ConstantSheafMicroSupport
import Canon.Lemmas.FurtherNotions.VanishingExt.ConvexFibres
import Canon.Lemmas.FurtherNotions.VanishingExt.LeviForm
import Mathlib.Analysis.Convex.Deriv

/-!
# Local cohomology from the second derivative

The cohomology with constant coefficients and supports in the set where a function is at most zero
vanishes at a zero of the function below the dimension of a subspace on which its second derivative
is positive.

## Main results

* `FurtherNotions.VanishingExt.exists_ball_of_hessian_pos`: convexity in the positive directions.
* `FurtherNotions.VanishingExt.relAcyclicBelow_of_hessian`: the local cohomology vanishes.
* `FurtherNotions.VanishingExt.hasConvexVanishing`: this for flasque resolutions of constant sheaves.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Opposite Set Filter Function Topology Metric
open TopCat.SheafComplex MicrolocalSheaf
open scoped Manifold

noncomputable section

namespace FurtherNotions.VanishingExt

/-! ### Positive second derivatives in some directions

A function that is twice continuously differentiable near a critical point `p`, with second
derivative positive on the nonzero vectors of a subspace `V`, is convex near `p` on the affine
subspaces parallel to `V`, and greater than its value at `p` on `p + V`. -/

section Convexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Submodule ℝ E} {H : E → ℝ} {p : E}

/-- A bilinear form that is positive on the nonzero vectors of a subspace is there at least a
multiple of the square of the norm. -/
theorem exists_mul_sq_le {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ v ∈ V, v ≠ 0 → 0 < B v v) :
    ∃ c > 0, ∀ v ∈ V, c * ‖v‖ ^ 2 ≤ B v v := by
  rcases (sphere (0 : V) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun v hv => ?_⟩
    by_cases h : v = 0
    · simp [h]
    · refine (eq_empty_iff_forall_notMem.1 he (‖v‖⁻¹ • ⟨v, hv⟩) ?_).elim
      simp [norm_smul, h]
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hne
    (f := fun v : V => B v v) (by fun_prop)
  have hu0 : (u : E) ≠ 0 := fun h => by simp [ZeroMemClass.coe_eq_zero.1 h] at hu
  refine ⟨B u u, hB u u.2 hu0, fun v hv => ?_⟩
  by_cases h : v = 0
  · simp [h]
  have hn : 0 < ‖v‖ := norm_pos_iff.2 h
  have h₁ : B u u ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) :=
    hmin (a := ‖v‖⁻¹ • (⟨v, hv⟩ : V)) (by simp [norm_smul, h])
  have h₂ : B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = B v v / ‖v‖ ^ 2 := by
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    field_simp
  rwa [h₂, le_div_iff₀ (by positivity)] at h₁

/-- Near a point at which the second derivative is positive on a subspace, the derivative increases
along that subspace. -/
theorem exists_ball_fderiv_lt (hH : ContDiffAt ℝ 2 H p)
    (hV : ∀ v ∈ V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ H) p v v) :
    ∃ r > 0, (∀ x ∈ ball p r, DifferentiableAt ℝ H x) ∧
      ∀ x ∈ ball p r, ∀ y ∈ ball p r, y - x ∈ V → y ≠ x →
        fderiv ℝ H x (y - x) < fderiv ℝ H y (y - x) := by
  obtain ⟨c, hc, hB⟩ := exists_mul_sq_le hV
  have h₁ : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ H x :=
    (hH.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  have h₂ := ((hH.fderiv_right (m := 1) (by norm_num)).hasStrictFDerivAt
    one_ne_zero).isLittleO.def (half_pos hc)
  rw [nhds_prod_eq, eventually_prod_self_iff'] at h₂
  obtain ⟨t, ht, h₂⟩ := h₂
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (h₁.and ht)
  refine ⟨r, hr, fun x hx => (h x hx).1, fun x hx y hy hV hne => ?_⟩
  have h₃ := h₂ y (h y hy).2 x (h x hx).2
  have h₄ := (ContinuousLinearMap.le_opNorm _ (y - x)).trans
    (mul_le_mul_of_nonneg_right h₃ (norm_nonneg (y - x)))
  have h₅ := hB _ hV
  have h₆ : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  simp only [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs] at h₄
  nlinarith [neg_abs_le (fderiv ℝ H y (y - x) - fderiv ℝ H x (y - x) -
    fderiv ℝ (fderiv ℝ H) p (y - x) (y - x)), mul_pos hc (mul_pos h₆ h₆)]

/-- **Convexity from the second derivative.**  Near a critical zero `p` of a function whose second
derivative is positive on a subspace the function is convex along that subspace, and positive on it
off `p`. -/
theorem exists_ball_of_hessian_pos (hH : ContDiffAt ℝ 2 H p) (h0 : H p = 0)
    (h1 : fderiv ℝ H p = 0) (hV : ∀ v ∈ V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ H) p v v) :
    ∃ r > 0, ContinuousOn H (ball p r) ∧
      (∀ x ∈ ball p r, ∀ y ∈ ball p r, y - x ∈ V → H x ≤ 0 → H y ≤ 0 →
        ∀ t ∈ Icc (0 : ℝ) 1, H (x + t • (y - x)) ≤ 0) ∧
      ∀ v ∈ V, v ≠ 0 → p + v ∈ ball p r → 0 < H (p + v) := by
  obtain ⟨r, hr, hd, hlt⟩ := exists_ball_fderiv_lt hH hV
  have hseg : ∀ x ∈ ball p r, ∀ y ∈ ball p r, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ ball p r :=
    fun x hx y hy t ht => (convex_ball p r).add_smul_sub_mem hx hy ht
  have hderiv : ∀ x ∈ ball p r, ∀ y ∈ ball p r, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => H (x + t • (y - x))) (fderiv ℝ H (x + t • (y - x)) (y - x)) t := by
    intro x hx y hy t ht
    refine (hd _ (hseg x hx y hy t ht)).hasFDerivAt.comp_hasDerivAt t ?_
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hmono : ∀ x ∈ ball p r, ∀ y ∈ ball p r, y - x ∈ V → y ≠ x → ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, s < t →
        fderiv ℝ H (x + s • (y - x)) (y - x) < fderiv ℝ H (x + t • (y - x)) (y - x) := by
    intro x hx y hy hxy hne s hs t ht hst
    have e : x + t • (y - x) - (x + s • (y - x)) = (t - s) • (y - x) := by module
    have h := hlt _ (hseg x hx y hy s hs) _ (hseg x hx y hy t ht) (e ▸ V.smul_mem _ hxy)
      (sub_ne_zero.1 (e ▸ smul_ne_zero (sub_pos.2 hst).ne' (sub_ne_zero.2 hne)))
    rw [e, map_smul, map_smul] at h
    exact lt_of_mul_lt_mul_left h (sub_pos.2 hst).le
  refine ⟨r, hr, fun x hx => (hd x hx).continuousAt.continuousWithinAt,
    fun x hx y hy hxy hHx hHy t ht => ?_, fun v hv hv0 hpv => ?_⟩
  · rcases eq_or_ne y x with rfl | hne
    · simpa using hHx
    have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) fun t => H (x + t • (y - x)) := by
      refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
        (fun t ht => (hderiv x hx y hy t ht).continuousAt.continuousWithinAt)
        (fun t ht => HasDerivWithinAt.differentiableWithinAt
          (hderiv x hx y hy t (interior_subset ht)).hasDerivWithinAt)
        (StrictMonoOn.monotoneOn fun s hs t ht hst => ?_)
      rw [(hderiv x hx y hy s (interior_subset hs)).deriv,
        (hderiv x hx y hy t (interior_subset ht)).deriv]
      exact hmono x hx y hy hxy hne s (interior_subset hs) t (interior_subset ht) hst
    have h : H (x + t • (y - x)) ≤ (1 - t) * H x + t * H y := by
      simpa using hconv.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
        (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    nlinarith [ht.1, ht.2]
  · have hp : p ∈ ball p r := mem_ball_self hr
    have hmono' : StrictMonoOn (fun t : ℝ => H (p + t • (p + v - p))) (Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (fun t ht => (hderiv p hp _ hpv t ht).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [(hderiv p hp _ hpv t (interior_subset ht)).deriv]
      rw [interior_Icc] at ht
      have := hmono p hp _ hpv (by simpa using hv) (by simpa using hv0) 0
        (left_mem_Icc.2 zero_le_one) t (Ioo_subset_Icc_self ht) ht.1
      simpa [h1] using this
    simpa [h0] using hmono' (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one

end Convexity

/-! ### Local cohomology

Let `H` be a function of class `C²` near a zero `p` of a real vector space.  If `p` is not critical,
or the second derivative at `p` is positive on a subspace of dimension `m`, then the cohomology with
constant coefficients and supports in `{H ≤ 0}` vanishes at `p` below degree `m`. -/

section Local

variable {k : Type u} [Ring k] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- Near a critical zero of a function with second derivative positive on a subspace there are no
classes with supports in the set where the function is at most zero below the dimension of the
subspace. -/
theorem exists_classesVanish_of_hessian_pos (A : ModuleCat.{u} k) {V : Submodule ℝ E} {H : E → ℝ}
    {p : E} (hH : ContDiffAt ℝ 2 H p) (h0 : H p = 0) (h1 : fderiv ℝ H p = 0)
    (hV : ∀ v ∈ V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ H) p v v) {Ω : Opens E}
    (hΩ : ∀ᶠ x in 𝓝 p, x ∈ Ω ↔ 0 < H x) {U : Set E} (hU : U ∈ 𝓝 p) :
    ∃ B : Opens E, p ∈ B ∧ (B : Set E) ⊆ U ∧ ∀ i : ℤ, i < Module.finrank ℝ V →
      ClassesVanish ((DerivedCategory.singleFunctor _ 0).obj
        (constantSheafObj k (TopCat.of E) A)) i Ω B := by
  obtain ⟨r, hr, hcont, hconv, hpos⟩ := exists_ball_of_hessian_pos hH h0 h1 hV
  obtain ⟨W, hW⟩ := V.exists_isCompl
  let e : (W × V) ≃L[ℝ] E := (Submodule.prodEquivOfIsCompl W V hW.symm).toContinuousLinearEquiv
  let Ψ : (W × V) ≃ₜ E := e.toHomeomorph.trans (Homeomorph.addLeft p)
  have hΨ : ∀ z, Ψ z = p + (z.1 + z.2) := fun z => rfl
  have hΨ0 : Ψ 0 = p := by simp [hΨ]
  have hG : ∀ᶠ z in 𝓝 (0 : W × V), Ψ z ∈ ball p r ∧ Ψ z ∈ U ∧ (Ψ z ∈ Ω ↔ 0 < H (Ψ z)) := by
    have : Tendsto Ψ (𝓝 0) (𝓝 p) := by simpa only [hΨ0] using Ψ.continuous.tendsto 0
    exact this.eventually ((eventually_mem_set.2 (ball_mem_nhds p hr)).and
      ((eventually_mem_set.2 hU).and hΩ))
  obtain ⟨s, hs, hG⟩ := nhds_basis_closedBall.eventually_iff.1 hG
  have hmem : ∀ {w : W} {v : V}, ‖w‖ ≤ s → ‖v‖ ≤ s → (w, v) ∈ closedBall (0 : W × V) s := by
    intro w v hw hv
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le hw hv
  have hK : IsCompact (closedBall (0 : V) s \ ball 0 (s / 2)) :=
    (isCompact_closedBall _ _).diff isOpen_ball
  have hO : ∀ᶠ w in 𝓝 (0 : W), ∀ v ∈ closedBall (0 : V) s \ ball 0 (s / 2), 0 < H (Ψ (w, v)) := by
    refine hK.eventually_forall_of_forall_eventually fun v hv => ?_
    have hv' := (hG (hmem (norm_zero.trans_le hs.le) (mem_closedBall_zero_iff.1 hv.1))).1
    have hv0 : (v : E) ≠ 0 := fun h => hv.2 (by
      rw [ZeroMemClass.coe_eq_zero.1 h]
      exact mem_ball_self (half_pos hs))
    have hcont' : ContinuousAt (fun z => H (Ψ z)) ((0 : W), v) :=
      (hcont.continuousAt (isOpen_ball.mem_nhds hv')).comp Ψ.continuous.continuousAt
    refine hcont'.eventually_const_lt ?_
    have := hpos v v.2 hv0 (by simpa [hΨ] using hv')
    simpa [hΨ] using this
  obtain ⟨O, hO, hOo, h0O⟩ :=
    _root_.eventually_nhds_iff.1 (hO.and (closedBall_mem_nhds (0 : W) hs))
  let D : Opens (W × V) := ⟨O ×ˢ ball 0 s, hOo.prod isOpen_ball⟩
  have hDG : ∀ z ∈ D, Ψ z ∈ ball p r ∧ Ψ z ∈ U ∧ (Ψ z ∈ Ω ↔ 0 < H (Ψ z)) := fun z hz =>
    hG (hmem (mem_closedBall_zero_iff.1 (hO _ hz.1).2) (mem_ball_zero_iff.1 hz.2).le)
  let j : TopCat.of (W × V) ⟶ TopCat.of E := TopCat.ofHom (Ψ : C(W × V, E))
  have hj : IsOpenEmbedding j := Ψ.isOpenEmbedding
  refine ⟨hj.functor.obj D, ⟨0, ⟨h0O, mem_ball_self hs⟩, hΨ0⟩, ?_, fun i hi => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hDG z hz).2.1
  refine (classesVanish_inverseImage_iff rfl hj _).1 (ClassesVanish.of_iso ?_
      (derivedInverseImageConstantIso k j A).symm)
  have hfar : ∀ z ∈ D, z.2 ∉ closedBall (0 : V) (s / 2) → Ψ z ∈ Ω := fun z hz hv =>
    (hDG z hz).2.2.2 ((hO _ hz.1).1 _ ⟨ball_subset_closedBall hz.2, fun h => hv
      (ball_subset_closedBall h)⟩)
  have hCB : closedBall (0 : V) (s / 2) ⊆ ball 0 s := closedBall_subset_ball (half_lt_self hs)
  refine classesVanish_of_convexFibres A (O := ⟨O, hOo⟩) isOpen_ball (convex_ball 0 s)
    (isCompact_closedBall (0 : V) (s / 2)) hCB
    (Z := (D : Set (W × V)) \ Ψ ⁻¹' Ω) ?_ (fun z hz => ⟨hz.1.1, ?_⟩) (fun w => ?_) rfl ?_ hi
  · have : (O ×ˢ univ \ ((D : Set (W × V)) \ Ψ ⁻¹' Ω)) =
        O ×ˢ (closedBall (0 : V) (s / 2))ᶜ ∪ (D ∩ Ψ ⁻¹' Ω) := by
      ext z
      refine ⟨fun h => ?_, fun h => h.elim
        (fun h => ⟨⟨h.1, trivial⟩, fun hz => hz.2 (hfar z hz.1 h.2)⟩)
        fun h => ⟨⟨h.1.1, trivial⟩, fun hz => hz.2 h.2⟩⟩
      by_cases hz : z.2 ∈ closedBall (0 : V) (s / 2)
      · exact Or.inr ⟨⟨h.1.1, hCB hz⟩, by_contra fun hΩ => h.2 ⟨⟨h.1.1, hCB hz⟩, hΩ⟩⟩
      · exact Or.inl ⟨h.1.1, hz⟩
    exact this ▸ (hOo.prod isClosed_closedBall.isOpen_compl).union
      (D.isOpen.inter (Ω.isOpen.preimage Ψ.continuous))
  · by_contra h
    exact hz.2 (hfar z hz.1 h)
  · intro v hv v' hv' a b ha hb hab
    have hD : (w, a • v + b • v') ∈ D := ⟨hv.1.1, convex_ball 0 s hv.1.2 hv'.1.2 ha hb hab⟩
    refine ⟨hD, fun h => ((hDG _ hD).2.2.1 h).not_ge ?_⟩
    have hle : ∀ {v}, (w, v) ∈ (D : Set (W × V)) \ Ψ ⁻¹' Ω → H (Ψ (w, v)) ≤ 0 := fun {v} hv =>
      not_lt.1 fun h => hv.2 ((hDG _ hv.1).2.2.2 h)
    have hsub : Ψ (w, v') - Ψ (w, v) = (v' - v : V) := by
      simp only [hΨ, Submodule.coe_sub]
      abel
    have := hconv _ (hDG _ hv.1).1 _ (hDG _ hv'.1).1 (hsub ▸ (v' - v).2) (hle hv) (hle hv') b
      ⟨hb, by linarith⟩
    rw [hsub] at this
    have e : Ψ (w, a • v + b • v') = Ψ (w, v) + b • ((v' - v : V) : E) := by
      obtain rfl : a = 1 - b := by linarith
      simp only [hΨ, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub]
      module
    exact (congrArg H e).trans_le this
  · exact (sdiff_sdiff_right_self _ _).symm

/-- At a zero of a function that is not critical there are no classes with supports in the set where
the function is at most zero. -/
theorem exists_supportStalkVanishes_of_fderiv_ne_zero (A : ModuleCat.{u} k) {X : TopCat.{u}}
    {j : X ⟶ TopCat.of E} (hj : IsOpenEmbedding j) {H : E → ℝ} {x : X}
    (hH : ContDiffAt ℝ 1 H (j x)) (h0 : H (j x) = 0) (h1 : fderiv ℝ H (j x) ≠ 0) {Ω : Opens X}
    (hΩ : ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ 0 < H (j y)) :
    ∃ Ω' : Opens X, (∀ᶠ y in 𝓝 x, y ∈ Ω ↔ y ∈ Ω') ∧ SupportStalkVanishes Ω' x
      ((DerivedCategory.singleFunctor _ 0).obj (constantSheafObj k X A)) := by
  let N : Submodule ℝ E := ⊥
  let ι : X ⟶ TopCat.of (N × E) := j ≫ TopCat.ofHom ((Homeomorph.uniqueProd N E).symm : C(E, N × E))
  have hι : IsOpenEmbedding ι := (Homeomorph.uniqueProd N E).symm.isOpenEmbedding.comp hj
  let φ : N × E → ℝ := fun z => - H z.2
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.1 ((hH.comp (ι x)
    (contDiffAt_snd (𝕜 := ℝ) (E := N) (F := E) (n := 1))).neg.eventually (by simp))
  have hφ : ContMDiffOn 𝓘(ℝ, N × E) 𝓘(ℝ, ℝ) 1 φ O :=
    contMDiffOn_iff_contDiffOn.2 fun z hz => (hO z hz).contDiffWithinAt
  have hd : HasFDerivAt φ (-(fderiv ℝ H (j x)).comp (ContinuousLinearMap.snd ℝ N E)) (ι x) :=
    ((hH.differentiableAt one_ne_zero).hasFDerivAt.comp (ι x) hasFDerivAt_snd).neg
  have hnot : (⟨ι x, mfderiv 𝓘(ℝ, N × E) 𝓘(ℝ, ℝ) φ (ι x)⟩ :
      Manifold.CotangentBundle 𝓘(ℝ, N × E) (N × E)) ∉ microSupport 𝓘(ℝ, N × E)
        ((DerivedCategory.singleFunctor _ 0).obj (constantSheafObj k (TopCat.of (N × E)) A)) := by
    intro h
    have h' : fderiv ℝ φ (ι x) = 0 :=
      mfderiv_eq_fderiv.symm.trans (microSupport_constant_subset_of_subsingleton k A h)
    refine h1 (ContinuousLinearMap.ext fun v => ?_)
    have := congrArg (fun L : N × E →L[ℝ] ℝ => L (0, v)) (hd.fderiv.symm.trans h')
    simpa using this
  have hv : SupportStalkVanishes (⟨O ∩ φ ⁻¹' Iio 0, hφ.continuousOn.isOpen_inter_preimage hOo
      isOpen_Iio⟩ : Opens (TopCat.of (N × E))) (ι x) ((DerivedCategory.singleFunctor _ 0).obj
        (constantSheafObj k (TopCat.of (N × E)) A)) :=
    by_contra fun hns => hnot fun U hU =>
      ⟨ι x, φ, ⟨O, hOo⟩, hφ, hxO, neg_eq_zero.2 h0, mem_of_mem_nhds hU, hns⟩
  refine ⟨(Opens.map ι).obj ⟨O ∩ φ ⁻¹' Iio 0, _⟩, ?_, ((supportStalkVanishes_derivedInverseImage_iff
    rfl hι x _).2 hv).of_iso (derivedInverseImageConstantIso k ι A)⟩
  filter_upwards [hΩ, hι.continuous.continuousAt.eventually_mem (hOo.mem_nhds hxO)] with y hy hyO
  rw [hy]
  exact ⟨fun h => ⟨hyO, neg_lt_zero.2 h⟩, fun h => neg_lt_zero.1 h.2⟩

omit [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)] in
/-- Acyclicity at a point relative to an open set only depends on that set near the point. -/
theorem RelAcyclicBelow.congr {X : TopCat.{u}}
    {F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ} {N : ℤ} {Ω Ω' U' : Opens X} {x : X}
    (h : RelAcyclicBelow F N Ω U' x) (hΩ : ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ y ∈ Ω') :
    RelAcyclicBelow F N Ω' U' x := by
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.1 hΩ
  intro i hi A hxA c hc
  have hc' : IsRelCocycle Ω (res F (inf_le_inf_right U' (inf_le_left : A ⊓ ⟨O, hOo⟩ ≤ A)) c) :=
    ⟨(hc.res _).1, (res_res _ _ _).trans
      (hc.2.res_eq_zero _ fun y hy => (hO y hy.1.1.2).1 hy.2)⟩
  obtain ⟨B, hB, hxB, b, hb, hdb⟩ := h i hi (A ⊓ ⟨O, hOo⟩) ⟨hxA, hxO⟩ _ hc'
  exact ⟨B, hB.trans inf_le_left, hxB, b,
    hb.res_eq_zero inf_le_left fun y hy => (hO y (hB hy.1.1).2).2 hy.2, hdb.trans (res_res _ _ _)⟩

omit [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)] in
/-- **Local cohomology from the second derivative.**  Let `H` be a function of class `C²` near a
zero in an open part of `X` that is identified with an open subset of a vector space.  If the zero
is not critical, or the second derivative is positive there on a subspace of dimension at least `m`,
then the cohomology with constant coefficients and supports in the set where the function is at most
zero vanishes at that point below degree `m`. -/
theorem relAcyclicBelow_of_hessian {X S : TopCat.{u}} {ι : S ⟶ X} (hι : IsOpenEmbedding ι)
    {j : S ⟶ TopCat.of E} (hj : IsOpenEmbedding j)
    {F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ} (hF : ∀ i, (F.X i).IsFlasque)
    {n₀ : ℤ} (hFb : ∀ i < n₀, IsZero (F.X i)) {A : ModuleCat.{u} k}
    (ε : (CochainComplex.singleFunctor _ 0).obj (constantSheafObj k X A) ⟶ F) [QuasiIso ε]
    {H : E → ℝ} {x : S} (hH : ContDiffAt ℝ 2 H (j x)) (h0 : H (j x) = 0) {m : ℕ}
    (h : fderiv ℝ H (j x) = 0 → ∃ V : Submodule ℝ E, m ≤ Module.finrank ℝ V ∧
      ∀ v ∈ V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ H) (j x) v v)
    {Ω : Opens X} (hΩ : ∀ᶠ y in 𝓝 x, ι y ∈ Ω ↔ 0 < H (j y)) :
    RelAcyclicBelow F m Ω ⊤ (ι x) := by
  let := fun X : TopCat.{u} => HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) X)
  let e : (DerivedCategory.singleFunctor _ 0).obj (constantSheafObj k X A) ≅
      DerivedCategory.Q.obj F :=
    (DerivedCategory.singleFunctorIsoCompQ _ 0).app _ ≪≫ asIso (DerivedCategory.Q.map ε)
  by_cases h1 : fderiv ℝ H (j x) = 0
  · obtain ⟨V, hm, hV⟩ := h h1
    let Ω₁ : Opens S := (Opens.map ι).obj Ω
    have hΩ' : ∀ᶠ y in 𝓝 (j x), y ∈ hj.functor.obj Ω₁ ↔ 0 < H y := by
      rw [← hj.map_nhds_eq, eventually_map]
      filter_upwards [hΩ] with y hy
      rw [← hy]
      exact hj.injective.mem_set_image
    have hmap : (Opens.map j).obj (hj.functor.obj Ω₁) = Ω₁ :=
      Opens.ext (preimage_image_eq _ hj.injective)
    intro i hi U hxU c hc
    obtain ⟨B, hxB, hBU, hB⟩ := exists_classesVanish_of_hessian_pos A hH h0 h1 hV hΩ'
      (hj.isOpenMap.image_mem_nhds (((Opens.map ι).obj U).isOpen.mem_nhds hxU))
    have hW : hj.functor.obj ((Opens.map j).obj B) = B :=
      Opens.ext (image_preimage_eq_of_subset (hBU.trans (image_subset_range _ _)))
    have hS := ((classesVanish_inverseImage_iff hmap hj _).2 (hW.symm ▸
      hB i (hi.trans_le (by exact_mod_cast hm)))).of_iso (derivedInverseImageConstantIso k j A ≪≫
        (derivedInverseImageConstantIso k ι A).symm)
    have hX := ((classesVanish_inverseImage_iff rfl hι _).1 hS).of_iso e
    rw [← inf_top_eq (hι.functor.obj ((Opens.map j).obj B))] at hX
    refine ⟨hι.functor.obj ((Opens.map j).obj B), ?_, ⟨x, hxB, rfl⟩,
      hX.isRelCoboundary hF hFb (hc.res _)⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hBU hy
    exact hj.injective hzy ▸ hz
  · obtain ⟨Ω', hΩ', hv⟩ := exists_supportStalkVanishes_of_fderiv_ne_zero A hj
      (hH.of_le one_le_two) h0 h1 (Ω := (Opens.map ι).obj Ω) hΩ
    have hmap : (Opens.map ι).obj (hι.functor.obj Ω') = Ω' :=
      Opens.ext (preimage_image_eq _ hι.injective)
    refine RelAcyclicBelow.congr (fun i _ => relAcyclicAt_of_supportStalkVanishes hF hFb
      (((supportStalkVanishes_derivedInverseImage_iff hmap hι x _).1 (hv.of_iso
        (derivedInverseImageConstantIso k ι A).symm)).of_iso e) i) ?_
    rw [← hι.map_nhds_eq, eventually_map]
    filter_upwards [hΩ'] with y hy
    exact hι.injective.mem_set_image.trans hy.symm

end Local

/-! ### Flasque resolutions of constant sheaves -/

variable {k : Type} [Ring k] {X : TopCat.{0}}
  {F : CochainComplex (TopCat.Sheaf (ModuleCat.{0} k) X) ℤ} {n₀ : ℤ}

/-- **Convex vanishing for constant sheaves.** -/
theorem hasConvexVanishing (hF : ∀ i, (F.X i).IsFlasque) (hFb : ∀ i < n₀, IsZero (F.X i))
    {A : ModuleCat.{0} k} (ε : (CochainComplex.singleFunctor _ 0).obj
      (MicrolocalSheaf.constantSheafObj k X A) ⟶ F) [QuasiIso ε] : HasConvexVanishing F := by
  intro V _ _ _ e x hx h hh h0 hH P hP
  let ι : TopCat.of e.source ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let j : TopCat.of e.source ⟶ TopCat.of V :=
    TopCat.ofHom ⟨e.source.domRestrict e, e.continuousOn.domRestrict⟩
  have hj : IsOpenEmbedding j := e.isOpenEmbedding_restrict
  have he : ∀ y ∈ e.source, h (e.symm (e y)) = h y := fun y hy => congrArg h (e.left_inv hy)
  exact relAcyclicBelow_of_hessian (ι := ι) (j := j) e.open_source.isOpenEmbedding_subtypeVal hj hF
    hFb ε (x := ⟨x, hx⟩) hH ((he x hx).trans h0) (fun _ => ⟨P, le_rfl, hP⟩)
    (Eventually.of_forall fun y => iff_of_eq (congrArg (0 < ·) (he y y.2).symm))

end FurtherNotions.VanishingExt

end
