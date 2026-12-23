/-
The genus of a hyperelliptic curve.
-/
import Canon.Lemmas.Links2.Hyperelliptic.AffineFunctions
import Canon.Lemmas.Links2.Hyperelliptic.Differential
import Canon.Lemmas.Links2.Hyperelliptic.Topology

/-!
# The genus of a hyperelliptic curve

The holomorphic differentials of a surface with a hyperelliptic model of genus `g` are the
differentials `A(x) dx / y` for the polynomials `A` of degree less than `g`.  They form a space of
dimension `g`.

## Main results

* `Published2.Hyperelliptic.IsModel.existsUnique_eq_differential`: every holomorphic differential is
  `A(x) dx / y` for one such polynomial `A`.
* `Published2.Hyperelliptic.IsModel.exists_isHolomorphicForm_iff`: this differential is holomorphic
  if and only if the degree of `A` is less than `g`.
* `Published2.Hyperelliptic.IsModel.exists_basis`: the dimension of their space is `g`.
-/

open Polynomial Set Filter Topology Manifold TopologicalRecursion

open scoped ContDiff

namespace Published2.Hyperelliptic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}

omit [RiemannSurface S] in
/-- The coefficient of a form at a point in the chart at this point. -/
theorem chartCoeff_self (η : S → ℂ) (z : S) :
    chartCoeff η z (extChartAt 𝓘(ℂ) z z) = η z := by
  have h : chartCoeff η z (extChartAt 𝓘(ℂ) z z) =
      η z * deriv (extChartAt 𝓘(ℂ) z ∘ (extChartAt 𝓘(ℂ) z).symm) (extChartAt 𝓘(ℂ) z z) := by
    rw [chartCoeff, extChartAt_to_inv]
  have h' : extChartAt 𝓘(ℂ) z ∘ (extChartAt 𝓘(ℂ) z).symm =ᶠ[𝓝 (extChartAt 𝓘(ℂ) z z)] id :=
    mem_of_superset (extChartAt_target_mem_nhds z) fun _ ht => (extChartAt 𝓘(ℂ) z).right_inv ht
  rw [h, h'.deriv_eq, deriv_id, mul_one]

/-- The quotient of two holomorphic forms is a holomorphic function where the second one is not
zero. -/
theorem mdifferentiableAt_div {η ω₀ : S → ℂ} {z : S}
    (hη : AnalyticAt ℂ (chartCoeff η z) (extChartAt 𝓘(ℂ) z z))
    (hω : AnalyticAt ℂ (chartCoeff ω₀ z) (extChartAt 𝓘(ℂ) z z)) (h₀ : ω₀ z ≠ 0) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => η z / ω₀ z) z := by
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ω) (by simp)
  have h₁ : chartCoeff ω₀ z (extChartAt 𝓘(ℂ) z z) ≠ 0 := by rwa [chartCoeff_self]
  refine mdifferentiableAt_of_mem_atlas (chart_mem_atlas ℂ z) (mem_chart_source ℂ z)
    ((hη.div hω h₁).differentiableAt.congr_of_eventuallyEq ?_)
  filter_upwards [hω.continuousAt.eventually_ne h₁] with t ht
  exact (mul_div_mul_right _ _ (right_ne_zero_of_mul ht)).symm

variable {p : ℂ[X]} {U : Set S} {x y : S → ℂ}

namespace IsAffinePiece

/-- The inverse `φ` of the coordinates `(x, y)` is a holomorphic function of a standard
coordinate. -/
theorem mdifferentiableOn_symm (h : IsAffinePiece (curvePolynomial p) U x y) {φ : affineCurve p → S}
    (hφ : ∀ w, φ w ∈ U ∧ (x (φ w), y (φ w)) = w.1)
    {e : OpenPartialHomeomorph (affineCurve p) ℂ} (he : e ∈ coordinates p) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (φ ∘ e.symm) e.target := by
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ω) (by simp)
  have h₁ {f : S → ℂ} (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U)
      (hfe : ∀ w ∈ e.source, ∀ z, (x z, y z) = w.1 → f z = e w) :
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (φ ∘ e.symm) e.target := by
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 e.open_source
    have hN : IsOpen (U ∩ (fun z => (x z, y z)) ⁻¹' O) :=
      (h.mdifferentiableOn_x.continuousOn.prodMk
        h.mdifferentiableOn_y.continuousOn).isOpen_inter_preimage h.isOpen hO
    have hs (z) (hz : z ∈ U ∩ (fun z => (x z, y z)) ⁻¹' O) :
        ∃ w ∈ e.source, w.1 = (x z, y z) ∧ φ w = z := by
      refine ⟨⟨(x z, y z), h.mem z hz.1⟩, hOe.subset hz.2, rfl,
        h.bijOn.injOn (hφ _).1 hz.1 (hφ _).2⟩
    have hinv : InvOn (φ ∘ e.symm) f (U ∩ (fun z => (x z, y z)) ⁻¹' O) e.target := by
      refine ⟨fun z hz => ?_, fun t ht => ?_⟩
      · obtain ⟨w, hw, hwz, hw'⟩ := hs z hz
        rw [hfe w hw z hwz.symm, Function.comp_apply, e.left_inv hw, hw']
      · exact (hfe _ (e.map_target ht) _ (hφ _).2).trans (e.right_inv ht)
    have hm : MapsTo f (U ∩ (fun z => (x z, y z)) ⁻¹' O) e.target := fun z hz => by
      obtain ⟨w, hw, hwz, -⟩ := hs z hz
      rw [hfe w hw z hwz.symm]
      exact e.map_source hw
    have hm' : MapsTo (φ ∘ e.symm) e.target (U ∩ (fun z => (x z, y z)) ⁻¹' O) := fun t ht => by
      refine ⟨(hφ _).1, ?_⟩
      rw [mem_preimage, Function.comp_apply, (hφ _).2]
      exact hOe.superset (e.map_target ht)
    have hb := hinv.bijOn hm hm'
    have hfN := hf.mono (inter_subset_left (t := (fun z => (x z, y z)) ⁻¹' O))
    refine RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn hN e.open_target hfN hb hinv
      ((continuousOn_open_iff e.open_target).2 fun W hW => ?_)
    have hW' : e.target ∩ φ ∘ e.symm ⁻¹' W = f '' (U ∩ (fun z => (x z, y z)) ⁻¹' O ∩ W) := by
      ext t
      constructor
      · exact fun ht => ⟨_, ⟨hm' ht.1, ht.2⟩, hinv.2 ht.1⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hm hz.1, by rw [mem_preimage, hinv.1 hz.1]; exact hz.2⟩
    rw [hW']
    exact RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn (hN.inter hW)
      (hfN.mono inter_subset_left) (hb.injOn.mono inter_subset_left)
  rcases he with he | he
  · exact h₁ h.mdifferentiableOn_x fun w hw z hz => by rw [(he w hw).1, ← hz]
  · exact h₁ h.mdifferentiableOn_y fun w hw z hz => by rw [(he w hw).1, ← hz]

/-- On an affine piece `dx / y` has no zeros. -/
theorem pieceCoeff_ne_zero (h : IsAffinePiece (curvePolynomial p) U x y) {z : S} (hz : z ∈ U) :
    pieceCoeff p 1 x y z ≠ 0 := by
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ω) (by simp)
  choose φ hφ using fun w : affineCurve p => h.bijOn.surjOn w.2
  obtain ⟨e, he, hw⟩ := exists_mem_coordinates h.separable ⟨(x z, y z), h.mem z hz⟩
  have hd {f : S → ℂ} (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U)
      (hfe : ∀ w ∈ e.source, ∀ z, (x z, y z) = w.1 → f z = e w) :
      deriv (f ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ≠ 0 := by
    have hz₀ := mem_chart_source ℂ z
    have ht := e.map_source hw
    have hφz : (φ ∘ e.symm) (e ⟨(x z, y z), h.mem z hz⟩) = z := by
      rw [Function.comp_apply, e.left_inv hw]
      exact h.bijOn.injOn (hφ _).1 hz (hφ _).2
    have h₁ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (φ ∘ e.symm) (e ⟨(x z, y z), h.mem z hz⟩) :=
      (h.mdifferentiableOn_symm hφ he _ ht).mdifferentiableAt (e.open_target.mem_nhds ht)
    have h₂ : DifferentiableAt ℂ (chartAt ℂ z ∘ φ ∘ e.symm) (e ⟨(x z, y z), h.mem z hz⟩) :=
      mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp _
        (mdifferentiableAt_atlas (chart_mem_atlas ℂ z) (by rwa [hφz])) h₁)
    have h₃ : DifferentiableAt ℂ (f ∘ (chartAt ℂ z).symm)
        ((chartAt ℂ z ∘ φ ∘ e.symm) (e ⟨(x z, y z), h.mem z hz⟩)) := by
      rw [Function.comp_apply, hφz]
      refine differentiableAt_comp_symm ((chartAt ℂ z).map_source hz₀) ?_
      rw [(chartAt ℂ z).left_inv hz₀]
      exact (hf z hz).mdifferentiableAt (h.isOpen.mem_nhds hz)
    have h₄ : (f ∘ (chartAt ℂ z).symm) ∘ chartAt ℂ z ∘ φ ∘ e.symm
        =ᶠ[𝓝 (e ⟨(x z, y z), h.mem z hz⟩)] id := by
      filter_upwards [e.open_target.mem_nhds ht, h₁.continuousAt.eventually_mem
        ((chartAt ℂ z).open_source.mem_nhds (by rwa [hφz]))] with t h₅ h₆
      exact (congrArg f ((chartAt ℂ z).left_inv h₆)).trans
        ((hfe _ (e.map_target h₅) _ (hφ _).2).trans (e.right_inv h₅))
    have h₅ := h₄.deriv_eq
    rw [deriv_comp _ h₃ h₂, deriv_id, Function.comp_apply (f := chartAt ℂ z), hφz] at h₅
    exact left_ne_zero_of_mul_eq_one h₅
  obtain ⟨h₁, h₂⟩ := h.pieceCoeff_mul 1 hz
  intro h₀
  rw [h₀, zero_mul, eval_one, one_mul] at h₁
  rw [h₀, zero_mul, eval_one, mul_one] at h₂
  rcases he with he | he
  · exact hd h.mdifferentiableOn_x (fun w hw z hz => by rw [(he w hw).1, ← hz]) h₁.symm
  · exact hd h.mdifferentiableOn_y (fun w hw z hz => by rw [(he w hw).1, ← hz])
      ((mul_eq_zero.1 h₂.symm).resolve_left two_ne_zero)

/-- On an affine piece a holomorphic form is `dx / y` times a holomorphic function on the curve. -/
theorem exists_eq_mul_pieceCoeff (h : IsAffinePiece (curvePolynomial p) U x y) {η : S → ℂ}
    (hη : IsHolomorphicForm η) :
    ∃ K : affineCurve p → ℂ, (∀ e ∈ coordinates p, DifferentiableOn ℂ (K ∘ e.symm) e.target) ∧
      ∀ z ∈ U, ∀ w, w.1 = (x z, y z) → η z = K w * pieceCoeff p 1 x y z := by
  choose φ hφ using fun w : affineCurve p => h.bijOn.surjOn w.2
  refine ⟨fun w => η (φ w) / pieceCoeff p 1 x y (φ w), fun e he t ht => ?_, fun z hz w hw => ?_⟩
  · have h₁ := (hφ (e.symm t)).1
    exact (mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_div (hη _)
      (h.analyticAt_chartCoeff 1 h₁) (h.pieceCoeff_ne_zero h₁)).comp t
        ((h.mdifferentiableOn_symm hφ he t ht).mdifferentiableAt
          (e.open_target.mem_nhds ht)))).differentiableWithinAt
  · have hφz : φ w = z := h.bijOn.injOn (hφ w).1 hz ((hφ w).2.trans hw)
    change η z = η (φ w) / pieceCoeff p 1 x y (φ w) * pieceCoeff p 1 x y z
    rw [hφz, div_mul_cancel₀ _ (h.pieceCoeff_ne_zero hz)]

end IsAffinePiece

omit [RiemannSurface S] in
/-- The differential `A(x) dx / y` is `dx / y` times `A(x)`. -/
theorem pieceCoeff_eq_eval_mul (A : ℂ[X]) (z : S) :
    pieceCoeff p A x y z = A.eval (x z) * pieceCoeff p 1 x y z := by
  rw [pieceCoeff, pieceCoeff]
  split_ifs
  · rw [eval_one]
    ring
  · rw [eval_one]
    ring

variable {E : Equation g} {V : Set S} {u v : S → ℂ}

namespace IsModel

/-- In the coordinates `(u, v)` one has `x du / v = -x ^ g dx / y`, where `y ≠ 0`. -/
theorem mul_pieceCoeff (h : IsModel E U V x y u v) {z : S} (hU : z ∈ U) (hV : z ∈ V)
    (hy : y z ≠ 0) : x z * pieceCoeff E.atInfinity.1 1 u v z =
      -(x z ^ g * pieceCoeff E.1 1 x y z) := by
  have hx : x z ≠ 0 := (h.mem_iff z hU).1 hV
  obtain ⟨hu, hv⟩ := h.eq_change z ⟨hU, hV⟩
  have hv₀ : v z ≠ 0 := by
    rw [hv, hu]
    exact mul_ne_zero hy (pow_ne_zero _ (inv_ne_zero hx))
  have h₁ := (h.hasDerivAt_u hU hV).deriv
  rw [pieceCoeff, if_neg hv₀, pieceCoeff, if_neg hy, eval_one, eval_one]
  change x z * (1 / v z * deriv (u ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)) =
    -(x z ^ g * (1 / y z * deriv (x ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)))
  rw [h₁, hv, hu, inv_pow, pow_succ]
  field_simp

/-- A holomorphic differential on a hyperelliptic surface of genus `g` is `A(x) dx / y` for a
polynomial `A` of degree less than `g`. -/
theorem exists_eq_pieceCoeff (h : IsModel E U V x y u v) {η : S → ℂ} (hη : IsHolomorphicForm η) :
    ∃ A : ℂ[X], A.degree < g ∧ ∀ z ∈ U, η z = pieceCoeff E.1 A x y z := by
  obtain ⟨K, hK, hηK⟩ := h.affine.exists_eq_mul_pieceCoeff hη
  obtain ⟨L, hL, hηL⟩ := h.infinity.exists_eq_mul_pieceCoeff hη
  obtain ⟨B, hB⟩ := (isCompact_preimage_fst E.atInfinity.1
    (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn
      (continuous_of_coordinates E.atInfinity.2.1 hL).continuousOn
  obtain ⟨A, hA, hKA⟩ := exists_eq_eval E.2.1 (g := g) (by have := E.2.2; omega) hK (B := B) (by
    have h₀ := (finite_setOfPred_isRoot E.2.1.ne_zero).isCompact.compl_mem_cocompact
    filter_upwards [h₀, (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop 1] with t h₁ h₂
    rintro w rfl
    obtain ⟨z, hU, hw⟩ := h.affine.bijOn.surjOn w.2
    have hxw : x z = w.1.1 := congrArg Prod.fst hw
    have hx : x z ≠ 0 := fun h => by
      rw [← hxw, h, norm_zero] at h₂
      exact zero_lt_one.not_ge h₂
    have hV := (h.mem_iff z hU).2 hx
    have hy : y z ≠ 0 := fun hy => h₁ (by
      rw [mem_ofPred_eq, IsRoot, ← hxw, ← show y z ^ 2 = _ from h.affine.mem z hU, hy,
        zero_pow two_ne_zero])
    have h₃ := hηK z hU w hw.symm
    rw [hηL z hV ⟨_, h.infinity.mem z hV⟩ rfl] at h₃
    have h₄ : x z * K w = -(L ⟨_, h.infinity.mem z hV⟩ * x z ^ g) :=
      mul_right_cancel₀ (h.affine.pieceCoeff_ne_zero hU) (by
        linear_combination L ⟨_, h.infinity.mem z hV⟩ * h.mul_pieceCoeff hU hV hy - x z * h₃)
    rw [← hxw, ← norm_mul, h₄, norm_neg, norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right (hB _ ?_) (by positivity)
    rw [mem_preimage, mem_closedBall_zero_iff]
    change ‖u z‖ ≤ 1
    rw [(h.eq_change z ⟨hU, hV⟩).1, norm_inv, hxw]
    exact inv_le_one_of_one_le₀ h₂)
  refine ⟨A, hA, fun z hz => ?_⟩
  rw [hηK z hz ⟨_, h.affine.mem z hz⟩ rfl, hKA, pieceCoeff_eq_eval_mul A]

/-- The points that are not on the affine curve are on the other one. -/
theorem mem_infinity (h : IsModel E U V x y u v) {z : S} (hz : z ∉ U) : z ∈ V :=
  (h.union_eq.ge (mem_univ z)).resolve_left hz

/-- There `u = 0`. -/
theorem u_eq_zero (h : IsModel E U V x y u v) {z : S} (hz : z ∉ U) : u z = 0 := by
  by_contra hu
  obtain ⟨z', hz', hzz'⟩ := h.affine.bijOn.surjOn
    (change_mem' E (h.infinity.mem z (h.mem_infinity hz)) hu)
  obtain ⟨hx, hy⟩ : x z' = (u z)⁻¹ ∧ y z' = v z / u z ^ (g + 1) := Prod.ext_iff.1 hzz'
  have hV' := (h.mem_iff z' hz').2 (hx ▸ inv_ne_zero hu)
  obtain ⟨hu', hv'⟩ := h.eq_change z' ⟨hz', hV'⟩
  rw [hx, inv_inv] at hu'
  rw [hy, hu', div_mul_cancel₀ _ (pow_ne_zero _ hu)] at hv'
  exact hz (h.infinity.bijOn.injOn hV' (h.mem_infinity hz) (Prod.ext hu' hv') ▸ hz')

/-- Only finitely many points of the surface are not on the affine curve. -/
theorem finite_compl (h : IsModel E U V x y u v) : Uᶜ.Finite := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (E.atInfinity.1.eval 0) two_pos
  refine Finite.of_injOn (f := fun z => (u z, v z)) (t := {((0 : ℂ), b), (0, -b)}) (fun z hz => ?_)
    (h.infinity.bijOn.injOn.mono fun z hz => h.mem_infinity hz) (toFinite _)
  have hu := h.u_eq_zero hz
  have hv : v z ^ 2 = E.atInfinity.1.eval (u z) := h.infinity.mem z (h.mem_infinity hz)
  rw [hu, ← hb] at hv
  exact (sq_eq_sq_iff_eq_or_eq_neg.1 hv).imp (Prod.ext hu) fun h => Prod.ext hu h

/-- A holomorphic differential that vanishes on the affine curve is zero. -/
theorem eq_zero_of_eqOn (h : IsModel E U V x y u v) {η : S → ℂ}
    (hη : IsHolomorphicForm η) (h₀ : ∀ z ∈ U, η z = 0) : η = 0 := by
  funext z
  have hc : Tendsto (chartCoeff η z) (𝓝[≠] (extChartAt 𝓘(ℂ) z z)) (𝓝 (η z)) := by
    have := (hη z).continuousAt.tendsto
    rw [chartCoeff_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hc (tendsto_const_nhds.congr' ?_)
  have hN : (Uᶜ \ {z})ᶜ ∈ 𝓝 ((extChartAt 𝓘(ℂ) z).symm (extChartAt 𝓘(ℂ) z z)) := by
    rw [extChartAt_to_inv]
    exact (h.finite_compl.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (extChartAt_target_mem_nhds z),
    nhdsWithin_le_nhds ((continuousAt_extChartAt_symm z).eventually_mem hN)] with t h₁ h₂ h₃
  have h₄ : (extChartAt 𝓘(ℂ) z).symm t ∈ U := by
    by_contra h₄
    refine h₃ ⟨h₄, fun h₅ => h₁ ?_⟩
    rw [mem_singleton_iff, ← (extChartAt 𝓘(ℂ) z).right_inv h₂, h₅]
  rw [chartCoeff, h₀ _ h₄, zero_mul, Pi.zero_apply]

/-- A polynomial is determined by its values on the surface. -/
theorem eq_of_forall_eval_eq (h : IsModel E U V x y u v) {A B : ℂ[X]}
    (hAB : ∀ z ∈ U, A.eval (x z) = B.eval (x z)) : A = B := by
  refine Polynomial.funext fun t => ?_
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (E.1.eval t) two_pos
  obtain ⟨z, hz, hzt⟩ := h.affine.bijOn.surjOn (show (t, b) ∈ affineCurve E.1 from hb)
  obtain rfl : x z = t := congrArg Prod.fst hzt
  exact hAB z hz

/-- The differential `A(x) dx / y` is holomorphic on the whole surface if and only if the degree of
`A` is less than `g`. -/
theorem exists_isHolomorphicForm_iff (h : IsModel E U V x y u v) (A : ℂ[X]) :
    (∃ η : S → ℂ, IsHolomorphicForm η ∧ ∀ z ∈ U, η z = pieceCoeff E.1 A x y z) ↔
      A.degree < g := by
  constructor
  · rintro ⟨η, hη, hηA⟩
    obtain ⟨B, hB, hηB⟩ := h.exists_eq_pieceCoeff hη
    rwa [h.eq_of_forall_eval_eq (A := A) (B := B) fun z hz => ?_]
    refine mul_right_cancel₀ (h.affine.pieceCoeff_ne_zero hz) ?_
    rw [← pieceCoeff_eq_eval_mul, ← pieceCoeff_eq_eval_mul, ← hηA z hz, hηB z hz]
  · intro hA
    exact ⟨differential h ⟨A, mem_degreeLT.2 hA⟩, h.isHolomorphicForm_differential _,
      fun z hz => if_pos hz⟩

/-- Every holomorphic differential on a hyperelliptic surface of genus `g` is `A(x) dx / y` for
exactly one polynomial `A` of degree less than `g`. -/
theorem existsUnique_eq_differential (h : IsModel E U V x y u v) {η : S → ℂ}
    (hη : IsHolomorphicForm η) : ∃! A : degreeLT ℂ g, η = differential h A := by
  obtain ⟨A, hA, hηA⟩ := h.exists_eq_pieceCoeff hη
  refine ⟨⟨A, mem_degreeLT.2 hA⟩, ?_, fun B hB => Subtype.ext ?_⟩
  · have hd : IsHolomorphicForm (η - differential h ⟨A, mem_degreeLT.2 hA⟩) := fun z => by
      rw [show chartCoeff (η - differential h ⟨A, mem_degreeLT.2 hA⟩) z =
        chartCoeff η z - chartCoeff (differential h ⟨A, mem_degreeLT.2 hA⟩) z from
          funext fun t => sub_mul ..]
      exact (hη z).sub (h.isHolomorphicForm_differential _ z)
    exact sub_eq_zero.1 (h.eq_zero_of_eqOn hd fun z hz =>
      sub_eq_zero.2 ((hηA z hz).trans (if_pos hz).symm))
  · refine h.eq_of_forall_eval_eq fun z hz => mul_right_cancel₀ (h.affine.pieceCoeff_ne_zero hz) ?_
    rw [← pieceCoeff_eq_eval_mul, ← pieceCoeff_eq_eval_mul, ← hηA z hz, hB]
    exact (if_pos hz).symm

/-- The space of holomorphic differentials on a hyperelliptic surface of genus `g` has a basis of
`g` elements. -/
theorem exists_basis (h : IsModel E U V x y u v) :
    ∃ η : Fin g → S → ℂ, (∀ i, IsHolomorphicForm (η i)) ∧
      ∀ f, IsHolomorphicForm f → ∃! c : Fin g → ℂ, f = ∑ i, c i • η i := by
  choose η hη hηU using fun i : Fin g => (h.exists_isHolomorphicForm_iff (X ^ (i : ℕ))).2 (by
    rw [degree_X_pow]
    exact_mod_cast i.2)
  have hsum (c : Fin g → ℂ) (z : S) (hz : z ∈ U) : (∑ i, c i • η i) z =
      ((degreeLTEquiv ℂ g).symm c).1.eval (x z) * pieceCoeff E.1 1 x y z := by
    rw [eval_eq_sum_degreeLTEquiv ((degreeLTEquiv ℂ g).symm c).2, Finset.sum_mul,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, hηU i z hz, pieceCoeff_eq_eval_mul]
    simp [mul_assoc]
  refine ⟨η, hη, fun f hf => ?_⟩
  obtain ⟨A, hA, hfA⟩ := h.exists_eq_pieceCoeff hf
  have hc (c : Fin g → ℂ) : f = ∑ i, c i • η i ↔ ((degreeLTEquiv ℂ g).symm c).1 = A := by
    refine ⟨fun hfc => h.eq_of_forall_eval_eq fun z hz => ?_, fun hcA => ?_⟩
    · refine mul_right_cancel₀ (h.affine.pieceCoeff_ne_zero hz) ?_
      rw [← hsum c z hz, ← hfc, hfA z hz, pieceCoeff_eq_eval_mul A]
    · have hd : IsHolomorphicForm (f - ∑ i, c i • η i) := fun z => by
        have h₁ : chartCoeff (f - ∑ i, c i • η i) z =
            fun t => chartCoeff f z t - ∑ i, c i * chartCoeff (η i) z t := by
          funext t
          simp [chartCoeff, sub_mul, Finset.sum_mul, mul_assoc]
        rw [h₁]
        exact (hf z).sub (Finset.univ.analyticAt_fun_sum fun i _ => analyticAt_const.mul (hη i z))
      refine sub_eq_zero.1 (h.eq_zero_of_eqOn hd fun z hz => ?_)
      rw [Pi.sub_apply, hsum c z hz, hcA, hfA z hz, pieceCoeff_eq_eval_mul A, sub_self]
  refine ⟨degreeLTEquiv ℂ g ⟨A, mem_degreeLT.2 hA⟩, (hc _).2 (by simp), fun c hc' => ?_⟩
  rw [← (degreeLTEquiv ℂ g).symm_apply_eq]
  exact Subtype.ext ((hc c).1 hc')

end IsModel

end Published2.Hyperelliptic
