/-
Near its punctures a curve has nearly the contact planes as normal planes.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.NormalPlanes
import Canon.Lemmas.FloerApplications.Taubes.Frames.Potential

/-!
# Normal planes near a puncture

Near a puncture a holomorphic curve is close to the cylinder over a closed orbit, whose normal
planes are the contact planes.  So the normal part of a section `ψ` of the contact planes is nearly
`ψ` there.

## Main result

* `FarFloer.Taubes.tendsto_frameCoordinate_normalPart`
-/

universe u

open Complex EmbeddedContact Filter Manifold3 Set
open EmbeddedContact.Ends (modelDeriv tubeDeriv)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

/-- Properties near a compact set hold for points that come close to it. -/
theorem eventually_of_tendsto_sub_zero {X ι : Type*} [SeminormedAddCommGroup X] {l : Filter ι}
    {P : X → Prop} {S : Set X} (hS : IsCompact S) (hP : ∀ a ∈ S, ∀ᶠ x in 𝓝 a, P x) {a x : ι → X}
    (ha : ∀ᶠ i in l, a i ∈ S) (hx : Tendsto (fun i => x i - a i) l (𝓝 0)) :
    ∀ᶠ i in l, P (x i) := by
  obtain ⟨δ, hδ, h⟩ := hS.exists_thickening_subset_open (isOpen_interior (s := {x | P x}))
    fun a ha => mem_interior_iff_mem_nhds.2 (hP a ha)
  filter_upwards [ha, Metric.tendsto_nhds.1 hx δ hδ] with i h1 h2
  rw [dist_zero_right, ← dist_eq_norm] at h2
  exact interior_subset (h (Metric.mem_thickening_iff.2 ⟨_, h1, h2⟩))

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {v : Parametrisation M}

section Point

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
include hα hJ

/-- The coordinates in the frame `(ψ, J ψ)` are the quotient by `ψ`. -/
theorem frameCoordinate_eq_quotientMap {y : M} (hψ : α y (fun _ => ψ y) = 0) (w : ℝ × Space) :
    frameCoordinate α J ψ y w.2 = quotientMap α J y (0, ψ y) w := by
  have h := isComplexPlane hα hJ y
  have hR := (isStableStructure_of_isContactForm hα hJ).complex_field y
  let η : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α y
  let L : Space →L[ℝ] Space := J y
  let a : Space := ψ y
  have hA : contactCovector α y a = 0 := (contactCovector_apply y _).trans hψ
  have h1 (w : ℝ × Space) : metricForm α J y (0, a) w = η ![a, L w.2] := by
    rw [metricForm_apply, hA, zero_mul, zero_mul, zero_add, zero_add]
  have h2 : metricForm α J y (complexStructure α J y (0, a)) w = η ![a, w.2] := by
    have h3 : complexStructure α J y (0, a) = (0, L a) := by
      refine Prod.ext (neg_eq_zero.2 hA) ?_
      exact (congrArg (· + L a) (zero_smul ℝ (reebVector α y))).trans (zero_add _)
    rw [h3, metricForm_apply, zero_mul, zero_add]
    refine (congrArg₂ (· + ·) (?_ : _ = (0 : ℝ)) (h.form_structure_structure hR a w.2)).trans
      (zero_add _)
    rw [show contactCovector α y (L a) = 0 from h.apply_structure a, zero_mul]
  rw [quotientMap_apply, complexQuotient]
  refine Complex.ext ?_ ?_
  · change -η ![L a, w.2] / η ![a, L a] =
      metricForm α J y (0, a) w / metricForm α J y (0, a) (0, a)
    rw [h1, h1, ← form_swap]
    exact congrArg (· / _) (h.form_structure_comm hR w.2 a)
  · change η ![a, w.2] / η ![a, L a] =
      metricForm α J y (complexStructure α J y (0, a)) w / metricForm α J y (0, a) (0, a)
    rw [h2, h1]

/-- The normal part of the frame `ψ` in the frame `(ψ, J ψ)`, for a curve with the tangent vector
`e`. -/
theorem frameCoordinate_normalPart {z : v.Domain} (hz : v.IsHolomorphicAt α J z)
    (hψ : α (v.map z).2 (fun _ => ψ (v.map z).2) = 0) (hψ0 : ψ (v.map z).2 ≠ 0) {k : ℂ}
    (hk : curveDeriv v z k ≠ 0) (c : ℂ) :
    frameCoordinate α J ψ (v.map z).2 (complexLine α J (v.map z).2
      (normalPart α J v z (0, ψ (v.map z).2)) c).2 = c * (1 -
        (normSq (frameCoordinate α J ψ (v.map z).2 (curveDeriv v z k).2) *
          metricForm α J (v.map z).2 (0, ψ (v.map z).2) (0, ψ (v.map z).2) /
            metricForm α J (v.map z).2 (curveDeriv v z k) (curveDeriv v z k) : ℝ)) := by
  set y := (v.map z).2
  set e := curveDeriv v z k
  let f : ℝ × Space := (0, ψ y)
  have hf : f ≠ 0 := fun h => hψ0 (congrArg Prod.snd h)
  have hk0 : k ≠ 0 := fun h => hk ((congrArg _ h).trans (map_zero _))
  have h1 : quotientMap α J y e f * quotientMap α J y f e =
      (normSq (quotientMap α J y f e) * metricForm α J y f f / metricForm α J y e e : ℝ) := by
    have he := (metricForm_self_pos hα hJ y hk).ne'
    have hf' := (metricForm_self_pos hα hJ y hf).ne'
    have h2 : metricForm α J y (complexStructure α J y e) f =
        -metricForm α J y (complexStructure α J y f) e := by
      rw [metricForm_comm hα hJ y _ e, metricForm_complexStructure_right hα hJ, neg_neg]
    rw [quotientMap_apply, quotientMap_apply, complexQuotient, complexQuotient, h2,
      metricForm_comm hα hJ y e f]
    apply Complex.ext
    · simp [normSq_apply]
      field_simp
      ring
    · simp
      ring
  rw [frameCoordinate_eq_quotientMap hα hJ hψ, frameCoordinate_eq_quotientMap hα hJ hψ,
    quotientMap_complexLine hα hJ, normalPart_apply hα hJ hz hk0, map_sub,
    quotientMap_complexLine hα hJ, quotientMap_self hα hJ _ hf, ← h1]

/-- The height of a vector is at most its length. -/
theorem fst_mul_fst_le_metricForm (y : M) (e : ℝ × Space) :
    e.1 * e.1 ≤ metricForm α J y e e := by
  rw [metricForm_apply]
  exact le_add_of_nonneg_right (add_nonneg (mul_self_nonneg _)
    ((isComplexPlane hα hJ y).form_structure_nonneg
      ((isStableStructure_of_isContactForm hα hJ).complex_field y) e.2))

end Point

omit [IsManifold (𝓡 3) ∞ M] in
/-- A tangent vector of a curve near a puncture, in the coordinates near the orbit. -/
theorem IsEndLift.eventually_exists_curveDeriv_eq [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior) {p : v.Domain} {s : ℤˣ}
    {θ T : ℝ} {Ψ : ℝ × ℂ → M} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {U : ℂ → ℝ × ℝ × ℂ} {R : ℝ}
    (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ) (h : IsEndLift v p s θ T Ψ K U R) :
    ∀ᶠ z in 𝓝[≠] p, z ∈ v.interior ∧ (v.map z).2 = Ψ (U (endCoordinate v p s z)).2 ∧
      ∃ k : ℂ, curveDeriv v z k = tubeDeriv T Ψ (U (endCoordinate v p s z)).2
        (fderiv ℝ U (endCoordinate v p s z) 1) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  have ht : Tendsto (endCoordinate v p s) (𝓝[≠] p) (comap (fun ζ : ℂ => (s : ℤ) * ζ.re) atTop) :=
    tendsto_comap_iff.2 (tendsto_re_endCoordinate p s)
  obtain ⟨R', hR'⟩ := exists_endMap s (eventually_mem_interior p)
  filter_upwards [ht.eventually (tendsto_comap.eventually (eventually_gt_atTop (max R R'))),
    self_mem_nhdsWithin, nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds
      (mem_chart_source ℂ p))] with z h1 h3 h4
  have hz : endMap v p s (endCoordinate v p s z) = z := endMap_endCoordinate s h4 h3
  set ζ := endCoordinate v p s z
  obtain ⟨h6, -, h7⟩ := hR' ζ ((le_max_right _ _).trans_lt h1)
  have hzi : z ∈ v.interior := hz ▸ h7
  have h8 := h.map_endMap ((le_max_left _ _).trans_lt h1)
  rw [hz] at h8
  refine ⟨hzi, congrArg Prod.snd h8, ?_⟩
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) v.map (endMap v p s ζ) :=
    (hv.contMDiffAt (isOpen_punctured.mem_nhds (hz.symm ▸ hzi))).mdifferentiableAt (by simp)
  have h10 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (endMap v p s) ζ := by
    have h11 : ContDiffAt ℝ ∞ (fun ζ : ℂ => chartAt ℂ p p + exp (-(2 * Real.pi * (s : ℤ) * ζ))) ζ :=
      contDiffAt_const.add ((contDiffAt_const.mul contDiffAt_id).neg.cexp)
    exact (((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := p)).contMDiffAt
      ((chartAt ℂ p).open_target.mem_nhds h6)).comp ζ h11.contMDiffAt).congr_of_eventuallyEq
        (.of_forall fun ζ => endMap_eq v p s ζ) |>.mdifferentiableAt (by simp)
  have ho : IsOpen {ζ : ℂ | R < s * ζ.re} := isOpen_lt continuous_const (by fun_prop)
  have h11 := ho.mem_nhds ((le_max_left _ _).trans_lt h1)
  have hU := ((h.contDiffOn.contDiffAt h11).differentiableAt (by simp)).hasFDerivAt
  have h0 : ∀ᶠ ζ' in 𝓝 ζ, v.map (endMap v p s ζ') = (T * (U ζ').1, Ψ (U ζ').2) := by
    filter_upwards [h11] with ζ' h12
    exact h.map_endMap h12
  have h12 := hasMFDerivAt_unique (hd.fst.hasMFDerivAt.comp ζ h10.hasMFDerivAt)
    ((hU.fst.const_mul T).hasMFDerivAt.congr_of_eventuallyEq
      (h0.mono fun ζ' h => congrArg Prod.fst h))
  have h13 := hasMFDerivAt_unique (hd.snd.hasMFDerivAt.comp ζ h10.hasMFDerivAt)
    ((HasMFDerivAt.comp ζ (g := Ψ) (f := fun ζ' => (U ζ').2)
      (hΨ.mdifferentiable (by simp) (U ζ).2).hasMFDerivAt
        hU.snd.hasMFDerivAt).congr_of_eventuallyEq (h0.mono fun ζ' h => congrArg Prod.snd h))
  let E : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (endMap v p s) ζ
  refine ⟨E 1, ?_⟩
  rw [← hz]
  exact Prod.ext (congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h12)
    (congrArg (fun L : ℂ →L[ℝ] Space => L 1) h13)

/-- The derivative of a smooth map is smooth in the point and the vector. -/
theorem contMDiff_modelDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ψ : V → M}
    (hΨ : ContMDiff 𝓘(ℝ, V) (𝓡 3) ∞ Ψ) : ContMDiff 𝓘(ℝ, V × V) (𝓡 3).tangent ∞
      fun x : V × V => (⟨Ψ x.1, modelDeriv Ψ x.1 x.2⟩ : TangentBundle (𝓡 3) M) := by
  have h1 : ContMDiff 𝓘(ℝ, V × V) 𝓘(ℝ, V × V).tangent ∞
      fun x : V × V => (⟨x, (x.2, 0)⟩ : TangentBundle 𝓘(ℝ, V × V) (V × V)) := fun x =>
    contMDiffAt_vectorSpace_iff_contDiffAt.2 (by fun_prop)
  have h2 := Manifold.contMDiffOn_mfderiv_along (I := 𝓡 3) isOpen_univ
    (hΨ.comp contDiff_fst.contMDiff).contMDiffOn h1.contMDiffOn
  rw [contMDiffOn_univ] at h2
  refine h2.congr fun x => ?_
  have h3 := (hΨ.mdifferentiable (by simp) x.1).hasMFDerivAt.comp x
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).hasMFDerivAt
  exact congrArg (fun L : V × V →L[ℝ] Space => (⟨Ψ x.1, L (x.2, 0)⟩ : TangentBundle (𝓡 3) M))
    h3.mfderiv.symm

/-- The two-form `dα` on two smooth vector fields along a map is continuous. -/
theorem continuous_extDeriv_along (hα : IsContactForm o α) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : V → M} {a b : V → Space}
    (ha : ContMDiff 𝓘(ℝ, V) (𝓡 3).tangent ∞ fun x => (⟨f x, a x⟩ : TangentBundle (𝓡 3) M))
    (hb : ContMDiff 𝓘(ℝ, V) (𝓡 3).tangent ∞ fun x => (⟨f x, b x⟩ : TangentBundle (𝓡 3) M)) :
    Continuous fun x => (show Space [⋀^Fin 2]→L[ℝ] ℝ from Manifold.extDeriv (𝓡 3) α (f x))
      ![a x, b x] :=
  (show ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ _ from fun x => hα.1.extDeriv.contMDiffAt_along
    (Bundle.contMDiffAt_totalSpace.1 (ha x)).1 fun i => by
      fin_cases i
      exacts [ha x, hb x]).continuous

private theorem eventually_normSq_mul_lt {X : Type*} [TopologicalSpace X] {D g g' : X → ℝ} {x₀ : X}
    (hD : ContinuousAt D x₀) (hg : ContinuousAt g x₀) (hg' : ContinuousAt g' x₀) (h0 : D x₀ ≠ 0)
    (h1 : g x₀ = 0) (h2 : g' x₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, D x ≠ 0 ∧ normSq ⟨-g x / D x, g' x / D x⟩ * D x < ε := by
  have h3 : ContinuousAt (fun x => ((-g x / D x) * (-g x / D x) + g' x / D x * (g' x / D x)) * D x)
      x₀ := (((hg.neg.div hD h0).mul (hg.neg.div hD h0)).add
        ((hg'.div hD h0).mul (hg'.div hD h0))).mul hD
  refine (hD.eventually_ne h0).and ((h3.eventually_lt_const ?_).mono fun x hx => hx)
  simpa [h1, h2] using hε

/-- Near a point at which `ψ` is not zero, the coordinates of a short vector are small. -/
theorem eventually_normSq_frameCoordinate_lt (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ψ : V → M} (hΨ : ContMDiff 𝓘(ℝ, V) (𝓡 3) ∞ Ψ) {q : V} (hq : ψ (Ψ q) ≠ 0) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ x in 𝓝 (q, (0 : V)), ψ (Ψ x.1) ≠ 0 ∧
      normSq (frameCoordinate α J ψ (Ψ x.1) (modelDeriv Ψ x.1 x.2)) *
        metricForm α J (Ψ x.1) (0, ψ (Ψ x.1)) (0, ψ (Ψ x.1)) < ε := by
  let η (y : M) : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α y
  let a (x : V × V) : Space := ψ (Ψ x.1)
  let b (x : V × V) : Space := J (Ψ x.1) (ψ (Ψ x.1))
  let c (x : V × V) : Space := modelDeriv Ψ x.1 x.2
  have h1 := contMDiff_modelDeriv hΨ
  have h2 : ContMDiff 𝓘(ℝ, V × V) (𝓡 3).tangent ∞
      fun x : V × V => (⟨Ψ x.1, a x⟩ : TangentBundle (𝓡 3) M) :=
    hψ.comp (hΨ.comp contDiff_fst.contMDiff)
  have h3 : ContMDiff 𝓘(ℝ, V × V) (𝓡 3).tangent ∞
      fun x : V × V => (⟨Ψ x.1, b x⟩ : TangentBundle (𝓡 3) M) := fun x =>
    IsSmoothEndomorphism.contMDiffAt_along hJ.1 (h2 x)
  have h5 : Continuous fun x => η (Ψ x.1) ![a x, b x] := continuous_extDeriv_along hα h2 h3
  have h6 : Continuous fun x => η (Ψ x.1) ![b x, c x] := continuous_extDeriv_along hα h3 h1
  have h7 : Continuous fun x => η (Ψ x.1) ![a x, c x] := continuous_extDeriv_along hα h2 h1
  have hD : 0 < η (Ψ q) ![a (q, 0), b (q, 0)] := (hJ.2.2.2 _ _ (hψα _)).2 hq
  have h8 (w : Space) : η (Ψ q) ![w, c (q, 0)] = 0 :=
    (η (Ψ q)).map_coord_zero 1 (map_zero (modelDeriv Ψ q))
  have h10 := eventually_normSq_mul_lt (D := fun x => η (Ψ x.1) ![a x, b x])
    (g := fun x => η (Ψ x.1) ![b x, c x]) (g' := fun x => η (Ψ x.1) ![a x, c x]) (x₀ := (q, 0))
    h5.continuousAt h6.continuousAt h7.continuousAt hD.ne' (h8 _) (h8 _) hε
  refine h10.mono fun x hx => ⟨fun h => hx.1 ((η (Ψ x.1)).map_coord_zero 0 h), ?_⟩
  have h9 : metricForm α J (Ψ x.1) (0, a x) (0, a x) = η (Ψ x.1) ![a x, b x] := by
    rw [metricForm_apply, show contactCovector α (Ψ x.1) (a x) = 0 from
      (contactCovector_apply _ _).trans (hψα _), zero_mul, zero_add, zero_add]
    rfl
  exact h9 ▸ hx.2

/-- **Near a puncture the normal planes are nearly the contact planes.** -/
theorem tendsto_frameCoordinate_normalPart [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hv : v.IsCurve α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) {p : v.Domain} {σ : ℤˣ} {C : Set M} {m : ℕ}
    (hC : v.IsEnd α p σ C m) (hC0 : ∀ y ∈ C, ψ y ≠ 0) (c : ℂ) :
    Tendsto (fun z => frameCoordinate α J ψ (v.map z).2 (complexLine α J (v.map z).2
      (normalPart α J v z (0, ψ (v.map z).2)) c).2) (𝓝[≠] p) (𝓝 c) := by
  have : T2Space v.Domain := hv.2.1
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.2.2.2.1
  obtain ⟨hm, γ, T, r, hγ, rfl, -, hW⟩ := hC
  obtain ⟨Ψ, K, hK⟩ := exists_isFramedTube hα hJ hψ hψα hγ fun t => hC0 _ (mem_range_self t)
  have hT : 0 < m * T := mul_pos (Nat.cast_pos.2 hm) hγ.1
  have hK' := hK.isTube.cover hm
  obtain ⟨U, R, h⟩ := exists_isEndLift (θ := r / (m * T)) (s := σ) (p := p) hα hn hJ hv hT hγ.2.1
    hK' fun W hWd => (hW W hWd).mono fun r hr t => by
      rw [mul_add, mul_div_cancel₀ _ hT.ne', add_comm]
      exact hr t
  set Ψ' : ℝ × ℂ → M := fun p => Ψ (m * p.1, p.2)
  set ζ := endCoordinate v p σ
  have hζ : Tendsto ζ (𝓝[≠] p) (comap (fun ζ : ℂ => (σ : ℤ) * ζ.re) atTop) :=
    tendsto_comap_iff.2 (tendsto_re_endCoordinate p σ)
  obtain ⟨a₀, ha₀⟩ := h.exists_tendsto
  let x (z : v.Domain) : (ℝ × ℂ) × (ℝ × ℂ) := ((U (ζ z)).2, (fderiv ℝ U (ζ z) 1).2)
  let a (z : v.Domain) : (ℝ × ℂ) × (ℝ × ℂ) := (((ζ z).im + r / (m * T), 0), 0)
  have hA : Tendsto (fun z => fderiv ℝ U (ζ z) 1) (𝓝[≠] p) (𝓝 (1, 0)) := by
    have h1 : Continuous fun A : ℂ →L[ℝ] ℝ × ℝ × ℂ => A 1 := by fun_prop
    exact (h1.tendsto' cylinderMap _ (by simp [cylinderMap])).comp (h.tendsto_fderiv.comp hζ)
  have hx : Tendsto (fun z => x z - a z) (𝓝[≠] p) (𝓝 0) := by
    have h1 := (continuous_snd.tendsto' (0 : ℝ × ℝ × ℂ) 0 rfl).comp (ha₀.comp hζ)
    have h2 := (continuous_snd.tendsto ((1, 0) : ℝ × ℝ × ℂ)).comp hA
    refine (h1.prodMk_nhds h2).congr fun z => ?_
    simp [x, a]
  let S : Set ((ℝ × ℂ) × (ℝ × ℂ)) := (fun t : ℝ => ((t, 0), 0)) ''
    Icc (-(1 / 2) + r / (m * T)) (1 / 2 + r / (m * T))
  have hS : IsCompact S := isCompact_Icc.image (by fun_prop)
  have ha (z : v.Domain) : a z ∈ S := mem_image_of_mem _
    ⟨add_le_add_left (im_endCoordinate_mem v p _ z).1 _,
      add_le_add_left (im_endCoordinate_mem v p _ z).2 _⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε' : 0 < ε * (m * T / 2) ^ 2 / (‖c‖ + 1) := by positivity
  filter_upwards [h.eventually_exists_curveDeriv_eq hv.2.2.2.2.1 hK'.contMDiff,
    eventually_of_tendsto_sub_zero hS (by
      rintro _ ⟨t, -, rfl⟩
      exact eventually_normSq_frameCoordinate_lt hα hJ hψ hψα hK'.contMDiff (q := (t, 0))
        (by rw [hK'.map_zero]; exact hC0 _ (mem_range_self _)) hε') (.of_forall ha) hx,
    ((continuous_fst.tendsto _).comp hA).eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)]
    with z ⟨h1, h2, k, hk⟩ ⟨h3, h4⟩ h5
  change ψ (Ψ' (U (ζ z)).2) ≠ 0 at h3
  change normSq (frameCoordinate α J ψ (Ψ' (U (ζ z)).2) (tubeDeriv (m * T) Ψ' (U (ζ z)).2
    (fderiv ℝ U (ζ z) 1)).2) * metricForm α J (Ψ' (U (ζ z)).2) (0, ψ (Ψ' (U (ζ z)).2))
      (0, ψ (Ψ' (U (ζ z)).2)) < _ at h4
  rw [← h2] at h3
  rw [← hk, ← h2] at h4
  have h6 : m * T / 2 < (curveDeriv v z k).1 := by
    rw [hk]
    change m * T / 2 < m * T * (fderiv ℝ U (ζ z) 1).1
    change 1 / 2 < (fderiv ℝ U (ζ z) 1).1 at h5
    nlinarith
  have h7 : curveDeriv v z k ≠ 0 := fun h => (half_pos hT).not_gt (by simpa [h] using h6)
  rw [frameCoordinate_normalPart hα hJ (hv.2.2.2.2.2.1 z h1) (hψα _) h3 h7]
  set N := normSq (frameCoordinate α J ψ (v.map z).2 (curveDeriv v z k).2) *
    metricForm α J (v.map z).2 (0, ψ (v.map z).2) (0, ψ (v.map z).2)
  have h8 : 0 ≤ N := mul_nonneg (normSq_nonneg _) (metricForm_self_pos hα hJ _
    fun h => h3 (congrArg Prod.snd h)).le
  have h9 : (m * T / 2) ^ 2 ≤ metricForm α J (v.map z).2 (curveDeriv v z k) (curveDeriv v z k) :=
    (by nlinarith : (m * T / 2) ^ 2 ≤ (curveDeriv v z k).1 * (curveDeriv v z k).1).trans
      (fst_mul_fst_le_metricForm hα hJ _ _)
  have h10 := div_le_div_of_nonneg_left h8 (by positivity) h9
  have h11 : N / (m * T / 2) ^ 2 < ε / (‖c‖ + 1) := by
    rw [div_lt_iff₀ (by positivity)]
    exact h4.trans_eq (by ring)
  rw [mul_one_sub, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, norm_real,
    Real.norm_of_nonneg (div_nonneg h8 ((sq_nonneg _).trans h9))]
  calc ‖c‖ * _ ≤ ‖c‖ * (ε / (‖c‖ + 1)) :=
        mul_le_mul_of_nonneg_left (h10.trans h11.le) (norm_nonneg c)
    _ < (‖c‖ + 1) * (ε / (‖c‖ + 1)) := mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

end FarFloer.Taubes
