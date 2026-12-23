/-
A gradient-like field on the sphere with two zeros.
-/
import Canon.Lemmas.Links2.Morse.Scaling
import Canon.Lemmas.Manifold.HandleOrderModels

/-!
# A gradient-like field on the sphere

The sphere of dimension `n` has a Morse function with the values zero and `c > 0` at two opposite
points, of the indices zero and `n`, with no other critical points, and with a gradient-like field:
the radial field in the stereographic coordinates.

## Main results

* `Published2.Morse.exists_isGradientLike_poles`: the function with a given greatest value;
* `Published2.Morse.exists_isSelfIndexing_poles`: the self-indexing function.
-/

open Set Manifold Manifold.HandleModels
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Morse

variable {n : ℕ} (v : Sn n)

private theorem finrank_fact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  Fact.mk finrank_euclideanSpace_fin

attribute [local instance] finrank_fact

/-- The radial field in the stereographic coordinates from `v`. -/
private def radial (x : Sn n) : TangentSpace (𝓡 n) x :=
  if x = v then 0 else
    (show En n from mfderiv (𝓡 n) (𝓡 n) (stereo v).symm (stereo v x) (stereo v x))

private theorem mdifferentiable_stereo (v : Sn n) :
    (stereo v).MDifferentiable (𝓡 n) (𝓡 n) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas (stereo_mem v)).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas (stereo_mem v)).mdifferentiableOn (by simp)⟩

/-- In the stereographic coordinates from `v` the field is the identity. -/
private theorem mfderiv_stereo_radial {x : Sn n} (hx : x ≠ v) :
    (show En n from mfderiv (𝓡 n) (𝓡 n) (stereo v) x (radial v x)) = stereo v x := by
  have h := (mdifferentiable_stereo v).comp_symm_deriv
    ((stereo v).map_source (mem_stereo_source.2 hx))
  rw [stereo_left_inv hx] at h
  refine Eq.trans ?_ (DFunLike.congr_fun h (stereo v x))
  exact congrArg (fun u : TangentSpace (𝓡 n) x =>
    (show En n from mfderiv (𝓡 n) (𝓡 n) (stereo v) x u)) (if_neg hx)

/-- In the stereographic coordinates from `-v` the field is minus the identity. -/
private theorem mfderiv_stereo_neg_radial {x : Sn n} (hx : x ≠ -v) :
    (show En n from mfderiv (𝓡 n) (𝓡 n) (stereo (-v)) x (radial v x)) = -stereo (-v) x := by
  by_cases hv : x = v
  · subst hv
    rw [stereo_self, neg_zero]
    refine Eq.trans ?_ (map_zero (mfderiv (𝓡 n) (𝓡 n) (stereo (-x)) x))
    exact congrArg (fun u : TangentSpace (𝓡 n) x =>
      (show En n from mfderiv (𝓡 n) (𝓡 n) (stereo (-x)) x u)) (if_pos rfl)
  set y := stereo v x
  have hA : HasMFDerivAt (𝓡 n) (𝓡 n) (stereo (-v)) ((stereo v).symm y)
      (mfderiv (𝓡 n) (𝓡 n) (stereo (-v)) ((stereo v).symm y)) :=
    ((mdifferentiable_stereo (-v)).mdifferentiableAt
      (by rwa [stereo_left_inv hv, mem_stereo_source])).hasMFDerivAt
  have hB : HasMFDerivAt (𝓡 n) (𝓡 n) (stereo v).symm y
      (mfderiv (𝓡 n) (𝓡 n) (stereo v).symm y) :=
    ((mdifferentiable_stereo v).mdifferentiableAt_symm
      ((stereo v).map_source (mem_stereo_source.2 hv))).hasMFDerivAt
  have hAB := hasMFDerivAt_iff_hasFDerivAt.1 (hA.comp y hB)
  have hc : HasDerivAt (fun t : ℝ => Real.exp t • y) y 0 := by
    simpa using (Real.hasDerivAt_exp 0).smul_const y
  have h₁ := hAB.comp_hasDerivAt_of_eq 0 hc (by simp)
  have h₂ : HasDerivAt (fun t : ℝ => Real.exp (-t) • stereo (-v) x) (-stereo (-v) x) 0 := by
    simpa using (hasDerivAt_neg (0 : ℝ)).exp.smul_const (stereo (-v) x)
  have h₃ : (stereo (-v) ∘ (stereo v).symm) ∘ (fun t : ℝ => Real.exp t • y) =
      fun t : ℝ => Real.exp (-t) • stereo (-v) x := funext fun t => by
    have h := (stereo_neg_sphereFlow v hx (t / 2)).2
    rw [sphereFlow, if_neg hv, mul_div_cancel₀ t two_ne_zero] at h
    exact h
  have h₄ := h₁.unique (h₃ ▸ h₂)
  refine Eq.trans (congrArg (fun u : TangentSpace (𝓡 n) x =>
    (show En n from mfderiv (𝓡 n) (𝓡 n) (stereo (-v)) x u)) (if_neg hv)) (Eq.trans ?_ h₄)
  exact congrArg (fun z : Sn n => (show En n from mfderiv (𝓡 n) (𝓡 n) (stereo (-v)) z
    (show En n from mfderiv (𝓡 n) (𝓡 n) (stereo v).symm y y))) (stereo_left_inv hv).symm

/-- A field that is linear in a stereographic chart is smooth there. -/
private theorem contMDiffAt_of_mfderiv_stereo {u x : Sn n} {X : ∀ x : Sn n, TangentSpace (𝓡 n) x}
    {ε : ℝ} (hX : ∀ x ≠ u, (show En n from mfderiv (𝓡 n) (𝓡 n) (stereo u) x (X x)) = ε • stereo u x)
    (hx : x ≠ u) :
    ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle (𝓡 n) (Sn n))) x := by
  set e := stereo u
  have he := stereo_mem u
  replace hx := mem_stereo_source.2 hx
  have hs : ContMDiffOn (𝓡 n).tangent (𝓡 n).tangent ∞
      (tangentMapWithin (𝓡 n) (𝓡 n) e.symm e.target) (Bundle.TotalSpace.proj ⁻¹' e.target) :=
    ContMDiffOn.contMDiffOn_tangentMapWithin (contMDiffOn_symm_of_mem_maximalAtlas he) (by simp)
      e.open_target.uniqueMDiffOn
  have hsec : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun z : En n => (⟨z, ε • z⟩ : TangentBundle (𝓡 n) (En n)) :=
    fun z => contMDiffAt_vectorSpace_iff_contDiffAt.2 (contDiff_const_smul ε).contDiffAt
  have hsece := (hsec.contMDiffAt (x := e x)).comp x (contMDiffAt_of_mem_maximalAtlas he hx)
  have hmem : Bundle.TotalSpace.proj ⁻¹' e.target ∈
      𝓝 ((⟨e x, ε • e x⟩ : TangentBundle (𝓡 n) (En n))) :=
    (e.open_target.preimage (FiberBundle.continuous_proj (En n) (TangentSpace (𝓡 n)))).mem_nhds
      (e.map_source hx)
  refine ((hs.contMDiffAt hmem).comp x hsece).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  show (⟨y, X y⟩ : TangentBundle (𝓡 n) (Sn n)) =
    tangentMapWithin (𝓡 n) (𝓡 n) e.symm e.target ⟨e y, ε • e y⟩
  rw [tangentMapWithin, mfderivWithin_of_isOpen e.open_target (e.map_source hy),
    ← hX y (mem_stereo_source.1 hy)]
  refine Bundle.TotalSpace.ext (e.left_inv hy).symm (heq_of_eq ?_)
  exact (DFunLike.congr_fun ((mdifferentiable_stereo u).symm_comp_deriv hy) (X y)).symm

/-- The field is smooth. -/
private theorem contMDiff_radial :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, radial v x⟩ : TangentBundle (𝓡 n) (Sn n)) := by
  intro x
  rcases eq_or_ne x v with rfl | hx
  · exact contMDiffAt_of_mfderiv_stereo (ε := -1) (fun y hy =>
      (mfderiv_stereo_neg_radial x hy).trans (neg_one_smul ℝ _).symm) (HandleModels.self_ne_neg x)
  · exact contMDiffAt_of_mfderiv_stereo (ε := 1) (fun x hx =>
      (mfderiv_stereo_radial v hx).trans (one_smul ℝ _).symm) hx

variable {v} in
/-- If about the point opposite to `v` a function is a sum of squares with one sign in the
stereographic coordinates and a field is linear with the same sign, then a chart there is as for
gradient-like fields. -/
private theorem exists_chart_pole {u : Sn n} (hu : u ≠ v) (h0 : stereo v u = 0) {f : Sn n → ℝ}
    {X : ∀ x : Sn n, TangentSpace (𝓡 n) x} {k : ℕ} {ε : ℝ} (hk : k ≤ n)
    (hε : ∀ i : Fin n, ε = if (i : ℕ) < k then -1 else 1)
    (hf : f =ᶠ[𝓝 u] fun x => f u + ∑ i, ε * stereo v x i ^ 2)
    (hX : ∀ x ≠ v, (show En n from mfderiv (𝓡 n) (𝓡 n) (stereo v) x (X x)) = ε • stereo v x) :
    ∃ φ : OpenPartialHomeomorph (Sn n) (En n), IsMorseChart (𝓡 n) f u k φ ∧
      IsLinearChart (𝓡 n) X u k φ := by
  obtain ⟨U, hUf, hU, huU⟩ := mem_nhds_iff.1 hf
  have hsub : ∀ x ∈ ((stereo v).restrOpen U hU).source, x ≠ v ∧ x ∈ U := fun x hx =>
    ⟨mem_stereo_source.1 hx.1, hx.2⟩
  have hc : IsCentredChart (𝓡 n) u ((stereo v).restrOpen U hU) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas (stereo_mem v)).mono fun x hx => hx.1,
      (contMDiffOn_symm_of_mem_maximalAtlas (stereo_mem v)).mono fun x hx => hx.1,
      ⟨mem_stereo_source.2 hu, huU⟩, h0⟩
  refine ⟨_, ⟨hc, hk, fun x hx => ?_⟩, ⟨hc, hk, fun x hx => ?_⟩⟩
  · refine (hUf (hsub x hx).2).trans (congrArg (f u + ·) (Finset.sum_congr rfl fun i _ => ?_))
    show ε * stereo v x i ^ 2 = if (i : ℕ) < k then -stereo v x i ^ 2 else stereo v x i ^ 2
    rw [hε i]
    split <;> ring
  · refine (hX x (hsub x hx).1).trans (PiLp.ext fun i => ?_)
    show ε * stereo v x i = if (i : ℕ) < k then -stereo v x i else stereo v x i
    rw [hε i]
    split <;> ring

/-- The derivative of the standard function of the sphere along the field is positive off the
poles. -/
private theorem mfderiv_sphereFun_radial_pos {x : Sn n} (hx : x ≠ v) (hx' : x ≠ -v) :
    (0 : ℝ) < mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (sphereFun v 18) x (radial v x) := by
  set y := stereo v x
  have hy : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 fun h => hx' ((stereo_eq_zero_iff hx).1 h)) 2
  have h₁ : HasFDerivAt (fun y : En n => profile 18 (‖y‖ ^ 2))
      (deriv (profile 18) (‖y‖ ^ 2) • 2 • innerSL ℝ y) y :=
    ((contDiff_profile 18).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt y
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have h₂ : sphereFun v 18 =ᶠ[𝓝 x] (fun y : En n => profile 18 (‖y‖ ^ 2)) ∘ stereo v := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
    exact if_neg hz
  have h₃ := (h₁.hasMFDerivAt.comp x ((mdifferentiable_stereo v).mdifferentiableAt
    (mem_stereo_source.2 hx)).hasMFDerivAt).congr_of_eventuallyEq h₂
  refine lt_of_lt_of_eq (mul_pos (deriv_profile_pos le_rfl hy) (mul_pos two_pos hy)) ?_
  rw [h₃.mfderiv]
  refine Eq.trans ?_ (congrArg (fun u : En n => (deriv (profile 18) (‖y‖ ^ 2) • 2 • innerSL ℝ y) u)
    (mfderiv_stereo_radial v hx)).symm
  simp [y]

/-- **Example.** The sphere of dimension `n` has a function with a gradient-like field whose
critical points are two points, of the indices zero and `n`, with the values zero and `c`. -/
theorem exists_isGradientLike_poles (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
      (ξ : ∀ x, TangentSpace (𝓡 n) x) (p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      p ≠ q ∧ IsGradientLike (𝓡 n) f ξ ∧ (∀ x, IsCriticalPoint (𝓡 n) f x ↔ x = p ∨ x = q) ∧
        f p = 0 ∧ f q = c ∧ morseIndexB (𝓡 n) f p = 0 ∧ morseIndexB (𝓡 n) f q = n := by
  obtain ⟨v⟩ : Nonempty (Sn n) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hv := HandleModels.self_ne_neg v
  obtain ⟨φ, hφ, hφ'⟩ := exists_chart_pole (f := sphereFun v 18) (X := radial v) (ε := -1) hv
    (stereo_self v) le_rfl (fun i => by simp)
    (by simpa [poleSign, hv.symm] using sphereFun_eventuallyEq v 18 (u := v) (.inl rfl))
    fun x hx => (mfderiv_stereo_neg_radial v hx).trans (neg_one_smul ℝ _).symm
  obtain ⟨ψ, hψ, hψ'⟩ := exists_chart_pole (f := sphereFun v 18) (X := radial v) (ε := 1) hv.symm
    (stereo_neg_self v) n.zero_le (fun i => by simp)
    (by simpa [poleSign] using sphereFun_eventuallyEq v 18 (u := -v) (.inr rfl))
    fun x hx => (mfderiv_stereo_radial v hx).trans (one_smul ℝ _).symm
  have hcrit : ∀ x, IsCriticalPoint (𝓡 n) (sphereFun v 18) x ↔ x = -v ∨ x = v := by
    refine fun x => ⟨fun h => ?_, ?_⟩
    · by_contra! hx
      have := mfderiv_sphereFun_radial_pos v hx.2 hx.1
      rw [h.2] at this
      exact lt_irrefl _ this
    · rintro (rfl | rfl)
      · exact hψ.isNondegenerateCriticalPointB.2.1
      · exact hφ.isNondegenerateCriticalPointB.2.1
  have h : IsGradientLike (𝓡 n) (sphereFun v 18) (radial v) := by
    refine ⟨contMDiff_sphereFun v 18, contMDiff_radial v, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hcrit, not_or] at hx
      exact mfderiv_sphereFun_radial_pos v hx.2 hx.1
    · rcases (hcrit x).1 hx with rfl | rfl
      · exact ⟨n, 0, ψ, hψ, hψ'⟩
      · exact ⟨n, n, φ, hφ, hφ'⟩
  have hc' : 0 < c / 18 := by positivity
  refine ⟨_, radial v, -v, v, hv.symm, h.const_mul hc', fun x => ?_, ?_, ?_, ?_, ?_⟩
  · rw [isCriticalPoint_const_mul_iff (h.contMDiff.mdifferentiable (by simp)) hc'.ne', hcrit]
  · rw [sphereFun_neg, mul_zero]
  · rw [sphereFun_self, div_mul_cancel₀ c (by norm_num)]
  · rw [h.morseIndexB_const_mul hc' ((hcrit _).2 (.inl rfl)), hψ.morseIndexB_eq]
  · rw [h.morseIndexB_const_mul hc' ((hcrit _).2 (.inr rfl)), hφ.morseIndexB_eq]

/-- **Example.** If `n` is positive, the sphere of dimension `n` has a self-indexing function with a
gradient-like field and with one critical point of index zero, one of index `n` and no others. -/
theorem exists_isSelfIndexing_poles {n : ℕ} (hn : n ≠ 0) :
    ∃ (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) (ξ : ∀ x, TangentSpace (𝓡 n) x),
      IsGradientLike (𝓡 n) f ξ ∧ IsSelfIndexing (𝓡 n) f ∧
        (∀ k ∈ ({0, n} : Set ℕ), ∃! x, IsCriticalPoint (𝓡 n) f x ∧ morseIndexB (𝓡 n) f x = k) ∧
        ∀ x, IsCriticalPoint (𝓡 n) f x → morseIndexB (𝓡 n) f x ∈ ({0, n} : Set ℕ) := by
  obtain ⟨f, ξ, p, q, -, h, hcrit, hp, hq, hp', hq'⟩ :=
    exists_isGradientLike_poles n (c := n) (by positivity)
  refine ⟨f, ξ, h, ⟨h.contMDiff, fun x hx => ?_, fun x hx => ?_⟩, ?_, fun x hx => ?_⟩
  · obtain ⟨_, _, _, hφ, -⟩ := h.exists_chart x hx
    exact hφ.isNondegenerateCriticalPointB
  · rcases (hcrit x).1 hx with rfl | rfl
    · rw [hp, hp', Nat.cast_zero]
    · rw [hq, hq']
  · rintro k (rfl | rfl)
    · refine ⟨p, ⟨(hcrit p).2 (.inl rfl), hp'⟩, fun x hx => ((hcrit x).1 hx.1).resolve_right ?_⟩
      rintro rfl
      exact hn (hq'.symm.trans hx.2)
    · refine ⟨q, ⟨(hcrit q).2 (.inr rfl), hq'⟩, fun x hx => ((hcrit x).1 hx.1).resolve_left ?_⟩
      rintro rfl
      exact hn (hx.2.symm.trans hp')
  · rcases (hcrit x).1 hx with rfl | rfl
    · exact .inl hp'
    · exact .inr hq'

end Published2.Morse

end
