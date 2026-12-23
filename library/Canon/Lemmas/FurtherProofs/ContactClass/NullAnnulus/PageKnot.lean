/-
Knots in a page of an open book that bound discs off themselves when pushed off the page.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.RealMaps
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.FurtherProofs.ContactClass.ContactFlow
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Knot
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Complex.Tietze

/-!
# Null knots in a page

A knot in a page of an open book is a null knot of the page if it bounds a disc off itself when it
is pushed off the page.  Changes of its parameter, and diffeomorphisms that keep the pages, give
such knots again.  The parameter can be chosen so that the knot runs along a given arc.

## Main definitions

* `FurtherProofs.ContactClass.IsPageNull L ρ K`: the knot `K` is a null knot of the page of
  angle `π`.

## Main results

* `FurtherProofs.ContactClass.IsPageNull.image`: diffeomorphisms that keep the pages.
* `FurtherProofs.ContactClass.IsPageNull.exists_parameter`: knots that run along a given arc.
-/

open Set Filter Topology Function ContactClass
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

section Push

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {A : ℝ × ℝ → M}

/-- Null pushes go along with injective maps. -/
theorem HasNullPush.image (h : HasNullPush A) {f : M → M'} (hf : Continuous f)
    (hi : Injective f) : HasNullPush fun p => f (A p) := by
  filter_upwards [h] with s ⟨D, hD, hDs, hD0⟩
  exact ⟨f ∘ D, hf.comp hD, fun u => congrArg f (hDs u), fun z u h => hD0 z u (hi h)⟩

/-- Null pushes do not depend on the parameter of the curve. -/
theorem HasNullPush.comp_parameter (h : HasNullPush A) {θ : ℝ → ℝ} (hθ : Continuous θ) {k : ℤ}
    (hk : ∀ u, θ (u + 2 * π) = θ u + k * (2 * π)) : HasNullPush fun p => A (θ p.1, p.2) := by
  have hper : Periodic (fun u : ℝ => Complex.exp (θ u * Complex.I)) (2 * π) := fun u => by
    simp only [hk]
    push_cast
    rw [add_mul, Complex.exp_add, mul_assoc, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hc : Continuous fun u : ℝ => Complex.exp (θ u * Complex.I) := by fun_prop
  obtain ⟨g, hg⟩ : ∃ g : C(ℂ, ℂ), ∀ u : ℝ,
      g (Complex.exp (u * Complex.I)) = Complex.exp (θ u * Complex.I) := by
    have hl : Continuous hper.lift := continuous_quot_lift _ hc
    let f : C(Circle, ℂ) := ⟨fun z => hper.lift (AddCircle.homeomorphCircle'.symm z),
      hl.comp (Homeomorph.continuous _)⟩
    obtain ⟨g, hg⟩ := ContinuousMap.exists_extension (e := ((↑) : Circle → ℂ))
      (Topology.IsClosedEmbedding.subtypeVal Metric.isClosed_sphere) f
    refine ⟨g, fun u => ?_⟩
    have h1 : g (Circle.exp u) = hper.lift (AddCircle.homeomorphCircle'.symm (Circle.exp u)) :=
      DFunLike.congr_fun hg (Circle.exp u)
    rwa [(Homeomorph.symm_apply_eq _).2 (AddCircle.homeomorphCircle'_apply_mk u).symm,
      hper.lift_coe, Circle.coe_exp] at h1
  filter_upwards [h] with s ⟨D, hD, hDs, hD0⟩
  exact ⟨D ∘ g, hD.comp g.continuous, fun u => by rw [comp_apply, hg, hDs], fun z u => hD0 _ _⟩

end Push

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K K' : Knot.Link (𝓡 3) M 1} {N : (x : M) → TangentSpace (𝓡 3) x}

/-- Null fields do not depend on the parameter of the knot. -/
theorem IsNullField.comp_parameter (h : IsNullField K N) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {k : ℤ}
    (hk : ∀ u, θ (u + 2 * π) = θ u + k * (2 * π)) (hK : ∀ u, K' 0 u = K 0 (θ u)) :
    IsNullField K' N := by
  obtain ⟨A, hA, hpA, hA0, hAN, hA'⟩ := h
  have hA₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => A (θ p.1, p.2) :=
    hA.comp ((hθ.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  refine ⟨fun p => A (θ p.1, p.2), hA₁, fun u s => ?_, fun u => (hA0 _).trans (hK u).symm,
    fun u => ?_, hA'.comp_parameter hθ.continuous hk⟩
  · simp only [hk]
    exact Periodic.int_mul (f := fun u => A (u, s)) (fun u => hpA u s) k (θ u)
  · rw [mfderiv_surface_snd hA₁, hK, ← hAN, mfderiv_surface_snd hA]

/-- Null fields go along with diffeomorphisms. -/
theorem IsNullField.image (h : IsNullField K N) (Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (hK : ∀ u, K' 0 u = Ψ (K 0 u)) {N' : (x : M) → TangentSpace (𝓡 3) x}
    (hN : ∀ x, N' (Ψ x) = mfderiv (𝓡 3) (𝓡 3) Ψ x (N x)) : IsNullField K' N' := by
  obtain ⟨A, hA, hpA, hA0, hAN, hA'⟩ := h
  refine ⟨fun p => Ψ (A p), Ψ.contMDiff.comp hA, fun u s => congrArg Ψ (hpA u s),
    fun u => (congrArg Ψ (hA0 u)).trans (hK u).symm, fun u => ?_,
    hA'.image Ψ.continuous Ψ.injective⟩
  have h1 : ∀ {x y : M} {v w : EuclideanSpace ℝ (Fin 3)}, x = y → v = w →
      (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) Ψ x v) =
        mfderiv (𝓡 3) (𝓡 3) Ψ y w := by
    rintro x _ v _ rfl rfl
    rfl
  rw [hK, hN]
  exact (mfderiv_comp_apply (u, (0 : ℝ)) (Ψ.contMDiff.mdifferentiable (by simp) _)
    (hA.mdifferentiable (by simp) _) ((0 : ℝ), (1 : ℝ))).trans (h1 (hA0 u) (hAN u))

/-- A non-zero linear map from the line is injective. -/
private theorem injective_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : ℝ →L[ℝ] E} (hl : l ≠ 0) : Injective l :=
  (injective_iff_map_eq_zero l).2 fun v hv => by
    by_contra hv0
    have h1 := l.map_smul v 1
    rw [smul_eq_mul, mul_one, hv] at h1
    exact hl (ContinuousLinearMap.ext_ring ((smul_eq_zero.1 h1.symm).resolve_left hv0))

/-- **Knots along an arc.**  A knot that contains a smooth arc has a parameter in which it runs
along this arc. -/
theorem exists_parameter (K : Knot.Link (𝓡 3) M 1) {α : ℝ → M} {p q a b : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ α (Ioo p q))
    (hα' : ∀ t ∈ Ioo p q, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) α t ≠ 0) (hi : InjOn α (Ioo p q))
    (hK : α '' Ioo p q ⊆ range (K 0)) (hpa : p < a) (hab : a ≤ b) (hbq : b < q)
    (hlen : b < a + 2 * π) :
    ∃ (K' : Knot.Link (𝓡 3) M 1) (θ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ θ ∧
      (∀ u, θ (u + 2 * π) = θ u + k * (2 * π)) ∧ (∀ u, K' 0 u = K 0 (θ u)) ∧
      ∀ u ∈ Icc a b, K' 0 u = α u := by
  have := K.t2Space
  obtain ⟨p', hpp, hpa⟩ := exists_between hpa
  obtain ⟨q', hbq, hqq⟩ := exists_between hbq
  have hpq : p' ≤ q' := hpa.le.trans (hab.trans hbq.le)
  have hsub : Icc p' q' ⊆ Ioo p q := Icc_subset_Ioo hpp hqq
  have hIc : Icc a b ⊆ Ioo p' q' := Icc_subset_Ioo hpa hbq
  -- a continuous parameter of the arc
  obtain ⟨φ, hφ, hφα⟩ := Knot.Link.exists_continuous_lift_of_range_subset (K.contMDiff 0).continuous
    (K.periodic 0) (fun _ _ h => (K.injective h).2) (γ' := fun t => α (projIcc p' q' hpq t))
    (hα.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t => hsub (projIcc _ _ _ t).2)
    (by
      rintro _ ⟨t, rfl⟩
      exact hK (mem_image_of_mem _ (hsub (projIcc _ _ _ t).2)))
  have hφe : ∀ t ∈ Icc p' q', α t = K 0 (φ t) := fun t ht => by
    rw [← hφα, projIcc_of_mem hpq ht]
  have hev : ∀ t ∈ Ioo p' q', α =ᶠ[𝓝 t] K 0 ∘ φ := fun t ht => by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact hφe u (Ioo_subset_Icc_self hu)
  have hαt : ∀ t ∈ Ioo p' q', ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ α t := fun t ht =>
    hα.contMDiffAt (isOpen_Ioo.mem_nhds (hsub (Ioo_subset_Icc_self ht)))
  -- it is smooth, and its derivative has no zeros
  have hφs : ContDiffOn ℝ ∞ φ (Ioo p' q') := fun t ht => by
    obtain ⟨r, hr, hrK⟩ := Manifold.exists_localRetraction (K.contMDiff 0) (z := φ t)
      (injective_of_ne_zero (E := EuclideanSpace ℝ (Fin 3)) (K.mfderiv_ne_zero 0 (φ t)))
    refine ContDiffAt.contDiffWithinAt (contMDiffAt_iff_contDiffAt.1 ?_)
    refine (ContMDiffAt.comp_of_eq hr (hαt t ht) (hφe t (Ioo_subset_Icc_self ht))
      ).congr_of_eventuallyEq ?_
    filter_upwards [hev t ht, hφ.continuousAt.eventually hrK] with u hu hu'
    rw [comp_apply, hu]
    exact hu'.symm
  have hφd : ∀ t ∈ Ioo p' q', HasDerivAt φ (deriv φ t) t := fun t ht =>
    ((hφs.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hφ0 : ∀ t ∈ Ioo p' q', deriv φ t ≠ 0 := fun t ht h0 => by
    refine hα' t (hsub (Ioo_subset_Icc_self ht)) ?_
    have h1 := (hφd t ht).hasFDerivAt.hasMFDerivAt
    have h2 := ((K.contMDiff 0).mdifferentiable (by simp) (φ t)).hasMFDerivAt.comp t h1
    rw [(hev t ht).mfderiv_eq, h2.mfderiv, h0]
    exact ContinuousLinearMap.ext fun v => (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) (φ t))
      (smul_zero (M := ℝ) (A := ℝ) v)).trans (map_zero _)
  -- an increasing parameter extends to the circle
  have key : ∀ (K₁ : Knot.Link (𝓡 3) M 1) (v : ℝ → ℝ), Continuous v →
      ContDiffOn ℝ ∞ v (Ioo p' q') → (∀ t ∈ Ioo p' q', 0 < deriv v t) →
      (∀ t ∈ Icc p' q', α t = K₁ 0 (v t)) → ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
        (∀ u, 0 < deriv θ u) ∧ (∀ u, θ (u + 2 * π) = θ u + 2 * π) ∧
        ∀ u ∈ Icc a b, K₁ 0 (θ u) = α u := fun K₁ v hv hvs hv' hvα => by
    obtain ⟨θ, h1, h2, h3, h4⟩ := FloerTheory.TorsionNonvanishing.exists_circleLift hvs hv' hpa hab
      hbq hlen (by
        by_contra! hlt
        obtain ⟨c, hc, hvc⟩ := intermediate_value_Icc hab hv.continuousOn
          ⟨le_add_of_nonneg_right Real.two_pi_pos.le, hlt⟩
        have h1 : α c = α a := by
          rw [hvα c (Ioo_subset_Icc_self (hIc hc)), hvc, K₁.periodic 0,
            hvα a (Ioo_subset_Icc_self (hIc ⟨le_rfl, hab⟩))]
        rw [hi (hsub (Ioo_subset_Icc_self (hIc hc)))
          (hsub (Ioo_subset_Icc_self (hIc ⟨le_rfl, hab⟩))) h1] at hvc
        linarith [Real.two_pi_pos])
    exact ⟨θ, h1, h2, h3, fun u hu => by
      rw [h4 hu, hvα u (Ioo_subset_Icc_self (hIc hu))]⟩
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo p' q')
    (fun t ht => (hφd t ht).hasDerivWithinAt) hφ0 with h | h
  · obtain ⟨θ, h1, h2, h3, h4⟩ := key K.reverse (fun t => -φ t) hφ.neg hφs.neg (fun t ht => by
      rw [deriv.fun_neg]
      exact neg_pos.2 (h t ht)) fun t ht => by
        rw [hφe t ht]
        exact congrArg (K 0) (neg_neg _).symm
    refine ⟨K.reverse.reparam (fun _ => θ) (fun _ => h1) (fun _ => h2) (fun _ => h3),
      fun u => -θ u, -1, h1.neg, fun u => ?_, fun u => rfl, h4⟩
    simp only [h3, Int.cast_neg, Int.cast_one]
    ring
  · obtain ⟨θ, h1, h2, h3, h4⟩ := key K φ hφ hφs h hφe
    exact ⟨K.reparam (fun _ => θ) (fun _ => h1) (fun _ => h2) (fun _ => h3), θ, 1, h1,
      fun u => by rw [h3, Int.cast_one, one_mul], fun u => rfl, h4⟩

variable {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ}

/-- The knot `K` lies in the page of angle `π` and bounds a disc off itself when it is pushed
forward, off the page. -/
def IsPageNull (L : Knot.Link (𝓡 3) M n) (ρ : M → ℂ) (K : Knot.Link (𝓡 3) M 1) : Prop :=
  range (K 0) ⊆ openPage L ρ ∧ ∃ N : (x : M) → TangentSpace (𝓡 3) x, (∀ x ∈ range (K 0),
    0 < (conj (ρ x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x (N x))).im) ∧ IsNullField K N

/-- **Null knots along an arc.**  A null knot of the page that contains a smooth arc has a parameter
in which it runs along this arc. -/
theorem IsPageNull.exists_parameter (h : IsPageNull L ρ K) {α : ℝ → M} {p q a b : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ α (Ioo p q))
    (hα' : ∀ t ∈ Ioo p q, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) α t ≠ 0) (hi : InjOn α (Ioo p q))
    (hK : α '' Ioo p q ⊆ range (K 0)) (hpa : p < a) (hab : a ≤ b) (hbq : b < q)
    (hlen : b < a + 2 * π) :
    ∃ K' : Knot.Link (𝓡 3) M 1, IsPageNull L ρ K' ∧ range (K' 0) ⊆ range (K 0) ∧
      ∀ u ∈ Icc a b, K' 0 u = α u := by
  obtain ⟨K', θ, k, h1, h2, h3, h4⟩ :=
    ContactClass.exists_parameter K hα hα' hi hK hpa hab hbq hlen
  have hsub : range (K' 0) ⊆ range (K 0) := range_subset_iff.2 fun u => ⟨θ u, (h3 u).symm⟩
  obtain ⟨hKL, N, hN, hNK⟩ := h
  exact ⟨K', ⟨hsub.trans hKL, N, fun x hx => hN x (hsub hx), hNK.comp_parameter h1 h2 h3⟩, hsub, h4⟩

/-- **Null knots and diffeomorphisms.**  A diffeomorphism that keeps the pages carries null knots of
the page to such knots. -/
theorem IsPageNull.image (h : IsPageNull L ρ K)
    (hρ : ∀ x ∉ ⋃ i, range (L i), MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) ρ x) (Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (hΨ : ∀ x ∉ ⋃ i, range (L i), Ψ x ∉ ⋃ i, range (L i) ∧ ρ (Ψ x) = ρ x) :
    ∃ K' : Knot.Link (𝓡 3) M 1, (∀ u, K' 0 u = Ψ (K 0 u)) ∧ IsPageNull L ρ K' := by
  have := K.t2Space
  have := K.isManifold
  obtain ⟨hKL, N, hN, hNK⟩ := h
  let N' : (x : M) → TangentSpace (𝓡 3) x := fun x =>
    (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) Ψ (Ψ.symm x) (N (Ψ.symm x)))
  have hN' : ∀ x, N' (Ψ x) = mfderiv (𝓡 3) (𝓡 3) Ψ x (N x) := fun x => by
    have h1 : ∀ y, y = x → (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) Ψ y (N y)) =
        mfderiv (𝓡 3) (𝓡 3) Ψ x (N x) := by
      rintro _ rfl
      rfl
    exact h1 _ (Ψ.symm_apply_apply x)
  refine ⟨K.map Ψ Ψ.contMDiff Ψ.injective fun x => ?_, fun u => rfl, ?_, N', ?_,
    hNK.image Ψ (fun u => rfl) hN'⟩
  · exact (Ψ.mfderivToContinuousLinearEquiv (by simp) x).injective
  · rintro _ ⟨u, rfl⟩
    obtain ⟨h1, h2⟩ := hKL ⟨u, rfl⟩
    exact ⟨(hΨ _ h2).2.trans h1, (hΨ _ h2).1⟩
  · rintro _ ⟨u, rfl⟩
    have hu := (hKL ⟨u, rfl⟩).2
    have h1 : ρ ∘ Ψ =ᶠ[𝓝 (K 0 u)] ρ := by
      filter_upwards [L.isClosed_carrier.isOpen_compl.mem_nhds hu] with x hx
      exact (hΨ x hx).2
    have h2 := mfderiv_comp_apply (K 0 u) (hρ _ (hΨ _ hu).1)
      (Ψ.contMDiff.mdifferentiable (by simp) _) (N (K 0 u))
    rw [h1.mfderiv_eq] at h2
    have h3 := hN _ ⟨u, rfl⟩
    rw [← (hΨ _ hu).2] at h3
    refine h3.trans_eq (congrArg (fun z : ℂ => (conj (ρ (Ψ (K 0 u))) * z).im) ?_)
    exact h2.trans (congrArg (fun v => (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (Ψ (K 0 u)) v))
      (hN' (K 0 u)).symm)

end FurtherProofs.ContactClass
