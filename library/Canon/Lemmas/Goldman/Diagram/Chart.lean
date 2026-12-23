/-
A plane chart at a double point of a diagram.
-/
import Canon.Lemmas.Goldman.Diagram.System
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Skein.Homotopy.EventChart
import Canon.Manifold.Orientation.Euclidean

/-!
# The chart at a double point

At a double point `p = γ i₁ t₁ = γ i₂ t₂` of a diagram on an oriented surface the two branches
are the coordinate axes of an orientation-preserving chart `Γ : ℝ² → F`: the first branch is run
forwards along the first axis, the second one along the second axis in the direction given by the
sign of the crossing, and no other point of the diagram lies in the square `|x|, |y| ≤ 4`.

## Main definitions and results

* `Goldman.crossSign o p v w`: `1` when the pair `(v, w)` of tangent vectors at `p` is positive,
  and `-1` otherwise.
* `Goldman.IsCrossingChart`: the properties of the chart.
* `Goldman.IsDiagram.exists_crossingChart`: the chart exists at every small scale.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module

noncomputable section

namespace Goldman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold J ∞ F]

/-- The sign of the pair `(v, w)` of tangent vectors at `p`: it is `1` when a linear isomorphism
of the oriented plane onto the tangent space which preserves orientation sends the two unit
vectors to one positive multiple of `v` and `w`, and `-1` otherwise. -/
def crossSign (o : Manifold.Orientation J F) (p : F) (v w : E) : ℝ :=
  open Classical in
  if ∃ A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace J p,
      (∃ c : ℝ, 0 < c ∧ A (EuclideanSpace.single 0 1) = c • v ∧
        A (EuclideanSpace.single 1 1) = c • w) ∧
      _root_.Orientation.reindex ℝ (TangentSpace J p) (finCongr A.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A
          ((Manifold.Orientation.euclidean 2).toFun 0)) = o.toFun p
  then 1 else -1

/-- The sign of a pair of vectors is `1` or `-1`. -/
theorem abs_crossSign (o : Manifold.Orientation J F) (p : F) (v w : E) :
    |crossSign o p v w| = 1 := by
  unfold crossSign
  split_ifs <;> simp

/-- The standard orientation of the plane is that of the standard basis. -/
theorem euclidean_two_toFun (x : EuclideanSpace ℝ (Fin 2)) :
    (Manifold.Orientation.euclidean 2).toFun x =
      (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation :=
  (Basis.orientation_reindex _ _).symm

/-- An orientation-preserving isomorphism sending the unit vectors to `c v` and `c σ w`, for
`c > 0` and `σ = ±1`, shows that the sign of `(v, w)` is `σ`. -/
theorem crossSign_eq_of_preserves {o : Manifold.Orientation J F} {p : F}
    {v w : E} (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace J p) {c σ : ℝ} (hc : 0 < c)
    (hσ : |σ| = 1) (h0 : A (EuclideanSpace.single 0 1) = c • v)
    (h1 : A (EuclideanSpace.single 1 1) = (c * σ) • w)
    (hA : _root_.Orientation.reindex ℝ (TangentSpace J p) (finCongr A.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A
          ((Manifold.Orientation.euclidean 2).toFun 0)) = o.toFun p) :
    crossSign o p v w = σ := by
  rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
  · unfold crossSign
    exact if_pos ⟨A, ⟨c, hc, h0, by rwa [mul_one] at h1⟩, hA⟩
  · unfold crossSign
    refine if_neg ?_
    rintro ⟨A', ⟨c', hc', h0', h1'⟩, hA'⟩
    set e : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis with he
    set b : Basis (Fin 2) ℝ (TangentSpace J p) := e.map A with hb
    have hn : finrank ℝ (TangentSpace J p) = 2 := by
      rw [← A.finrank_eq, finrank_euclideanSpace_fin]
    have ho : o.toFun p = (b.reindex (finCongr hn.symm)).orientation := by
      rw [← hA, euclidean_two_toFun]
      refine (Manifold.reindex_map_orientation_eq_iff finrank_euclideanSpace_fin hn A.finrank_eq
        e b A).2 ?_
      have : (fun i => A (e i)) = b := by
        funext i
        simp [hb]
      rw [this, Basis.det_self]
      exact one_pos
    rw [ho, euclidean_two_toFun] at hA'
    have hdet : 0 < b.det fun i => A' (e i) :=
      (Manifold.reindex_map_orientation_eq_iff finrank_euclideanSpace_fin hn A'.finrank_eq
        e b A').1 hA'
    have hvec : (fun i => A' (e i)) = fun i => ![c' / c, -(c' / c)] i • b i := by
      funext i
      fin_cases i
      · have h2 : A' (e 0) = c' • v := by simpa [he] using h0'
        have h3 : b 0 = c • v := by simpa [hb, he] using h0
        show A' (e 0) = (c' / c) • b 0
        rw [h2, h3]
        exact (by rw [smul_smul, div_mul_cancel₀ c' hc.ne'] : c' • v = (c' / c) • (c • v))
      · have h2 : A' (e 1) = c' • w := by simpa [he] using h1'
        have h3 : b 1 = (c * (-1)) • w := by simpa [hb, he] using h1
        show A' (e 1) = (-(c' / c)) • b 1
        rw [h2, h3]
        exact (by
          rw [smul_smul, show -(c' / c) * (c * (-1)) = c' by field_simp] :
            c' • w = (-(c' / c)) • ((c * (-1)) • w))
    rw [hvec] at hdet
    have hmul := b.det.toMultilinearMap.map_smul_univ (![c' / c, -(c' / c)]) b
    rw [AlternatingMap.coe_multilinearMap] at hmul
    rw [hmul, Basis.det_self, smul_eq_mul, mul_one, Fin.prod_univ_two] at hdet
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
    nlinarith [mul_self_nonneg (c' / c)]

/-- The chart `Γ` shows the double point `γ i₁ t₁ = γ i₂ t₂` of the system `γ` at the scale `a`:
the branches are the axes, the second one run in the direction `σ`, and the square of radius `4`
contains no other point of the system. -/
structure IsCrossingChart (o : Manifold.Orientation J F) {n : ℕ} (γ : Fin n → ℝ → F) (i₁ : Fin n)
    (t₁ : ℝ) (i₂ : Fin n) (t₂ σ a : ℝ) (Γ : EuclideanSpace ℝ (Fin 2) → F) : Prop where
  /-- The chart is smooth. -/
  contMDiff : ContMDiff (𝓡 2) J ∞ Γ
  /-- The chart is injective. -/
  injective : Injective Γ
  /-- The chart preserves orientation. -/
  preserves : (Manifold.Orientation.euclidean 2).Preserves o Γ
  /-- The scale is positive. -/
  pos : 0 < a
  /-- The windows are short. -/
  small : 5 * a < 1 / 4
  /-- The sign is `±1`. -/
  abs_sign : |σ| = 1
  /-- The first branch is the first axis. -/
  axis_fst : ∀ x, |x| ≤ 4 → γ i₁ (t₁ + a * x) = Γ !₂[x, 0]
  /-- The second branch is the second axis. -/
  axis_snd : ∀ y, |y| ≤ 4 → γ i₂ (t₂ + σ * a * y) = Γ !₂[0, y]
  /-- The square meets the system in the two axes only. -/
  box : ∀ j s (q : EuclideanSpace ℝ (Fin 2)), (∀ k, |q k| ≤ 4) → γ j s = Γ q →
    (q 1 = 0 ∧ SameParam i₁ (t₁ + a * q 0) j s) ∨
      (q 0 = 0 ∧ SameParam i₂ (t₂ + σ * a * q 1) j s)
  /-- The two windows are disjoint. -/
  windows : ∀ d d', |d| ≤ 5 * a → |d'| ≤ 5 * a → ¬ SameParam i₁ (t₁ + d) i₂ (t₂ + d')
  /-- The only double point in the first window is the given one. -/
  only_fst : ∀ d j s, |d| ≤ 5 * a → γ i₁ (t₁ + d) = γ j s → ¬ SameParam i₁ (t₁ + d) j s →
    d = 0 ∧ SameParam i₂ t₂ j s
  /-- The only double point in the second window is the given one. -/
  only_snd : ∀ d j s, |d| ≤ 5 * a → γ i₂ (t₂ + d) = γ j s → ¬ SameParam i₂ (t₂ + d) j s →
    d = 0 ∧ SameParam i₁ t₁ j s

variable {n : ℕ} {γ : Fin n → ℝ → F}

omit [IsManifold J ∞ F] in
/-- Near a double point the system consists of the two branches: a parameter of a point close to
the double point lies near one of the two given parameters. -/
theorem IsDiagram.exists_nhds_windows [T2Space F] (h : IsDiagram J γ) {i₁ i₂ : Fin n}
    {t₁ t₂ : ℝ} (heq : γ i₁ t₁ = γ i₂ t₂) (hne : ¬ SameParam i₁ t₁ i₂ t₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Set F, IsOpen N ∧ γ i₁ t₁ ∈ N ∧ ∀ j s, γ j s ∈ N →
      (∃ d, |d| < δ ∧ SameParam i₁ (t₁ + d) j s) ∨
        (∃ d, |d| < δ ∧ SameParam i₂ (t₂ + d) j s) := by
  set U : Fin n → Set ℝ := fun j => {s | (∃ d, |d| < δ ∧ SameParam i₁ (t₁ + d) j s) ∨
    (∃ d, |d| < δ ∧ SameParam i₂ (t₂ + d) j s)} with hU
  have hUo : ∀ j, IsOpen (U j) := by
    intro j
    rw [Metric.isOpen_iff]
    intro s hs
    have key : ∀ {i : Fin n} {t d : ℝ}, |d| < δ → SameParam i (t + d) j s →
        ∀ s' ∈ Metric.ball s (δ - |d|), ∃ d', |d'| < δ ∧ SameParam i (t + d') j s' := by
      rintro i t d hd ⟨hi, k, hk⟩ s' hs'
      rw [Metric.mem_ball, Real.dist_eq] at hs'
      exact ⟨d + (s' - s), by linarith [abs_add_le d (s' - s)], hi, k, by rw [hk]; ring⟩
    rcases hs with ⟨d, hd, hp⟩ | ⟨d, hd, hp⟩
    · exact ⟨δ - |d|, by linarith, fun s' hs' => Or.inl (key hd hp s' hs')⟩
    · exact ⟨δ - |d|, by linarith, fun s' hs' => Or.inr (key hd hp s' hs')⟩
  set K : Set F := ⋃ j, γ j '' (Icc (0 : ℝ) 1 \ U j) with hK
  have hKc : IsCompact K := isCompact_iUnion fun j =>
    (isCompact_Icc.diff (hUo j)).image (h.contMDiff j).continuous
  have hp : γ i₁ t₁ ∉ K := by
    rintro hmem
    obtain ⟨j, s, ⟨-, hs⟩, hjs⟩ := mem_iUnion.1 hmem
    rcases h.eq_or_eq i₁ t₁ i₂ t₂ j s heq hjs.symm hne with h1 | h1
    · exact hs (Or.inl ⟨0, by simpa using hδ, by simpa using h1⟩)
    · exact hs (Or.inr ⟨0, by simpa using hδ, by simpa using h1⟩)
  refine ⟨Kᶜ, hKc.isClosed.isOpen_compl, hp, fun j s hs => ?_⟩
  have h2 : SameParam j (Int.fract s) j s :=
    ⟨rfl, ⌊s⌋, by rw [Int.fract]; ring⟩
  by_contra hcon
  refine hs (mem_iUnion.2 ⟨j, Int.fract s, ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩,
    (h.apply_eq_of_sameParam h2).symm⟩)
  rintro (⟨d, hd, hp'⟩ | ⟨d, hd, hp'⟩)
  · exact hcon (Or.inl ⟨d, hd, hp'.trans h2⟩)
  · exact hcon (Or.inr ⟨d, hd, hp'.trans h2⟩)

/-- Two parameters which are not the same have windows without a common parameter. -/
theorem exists_windows_disjoint {i₁ i₂ : Fin n} {t₁ t₂ : ℝ} (hne : ¬ SameParam i₁ t₁ i₂ t₂) :
    ∃ δ > 0, ∀ d d', |d| ≤ δ → |d'| ≤ δ → ¬ SameParam i₁ (t₁ + d) i₂ (t₂ + d') := by
  by_cases hi : i₁ = i₂
  · subst hi
    have hne' : t₂ - t₁ ∈ (range ((↑) : ℤ → ℝ))ᶜ := by
      rintro ⟨k, hk⟩
      exact hne ⟨rfl, k, by linarith⟩
    have hcl : IsClosed (range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hne'
    refine ⟨ε / 3, by linarith, ?_⟩
    rintro d d' hd hd' ⟨-, k, hk⟩
    refine hball (show (k : ℝ) ∈ Metric.ball (t₂ - t₁) ε from ?_) ⟨k, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, show (k : ℝ) - (t₂ - t₁) = d' - d by linarith]
    linarith [abs_sub d' d]
  · exact ⟨1, one_pos, fun _ _ _ _ hs => hi hs.1⟩

/-- The linear map of the plane onto `E` with the values `v` and `w` at the unit vectors. -/
def pairMap (v w : E) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
  (ContinuousLinearMap.toSpanSingleton ℝ v).comp
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
    (ContinuousLinearMap.toSpanSingleton ℝ w).comp
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)

/-- The value of the linear map of a pair of vectors. -/
theorem pairMap_apply (v w : E) (q : EuclideanSpace ℝ (Fin 2)) :
    pairMap v w q = q 0 • v + q 1 • w := by
  simp [pairMap]

/-- **A local chart with two given curves as axes**, before rescaling: near the origin the map
`(x, y) ↦ e (γ i₁ (t₁ + x)) + e (γ i₂ (t₂ + σ y)) - e p` is a local diffeomorphism onto the
interior of the chart target, and it restricts to the two curves on the axes. -/
theorem IsDiagram.exists_axesMap [FiniteDimensional ℝ E] (h : IsDiagram J γ)
    (hE : finrank ℝ E = 2) {i₁ i₂ : Fin n} {t₁ t₂ : ℝ} (heq : γ i₁ t₁ = γ i₂ t₂)
    (hne : ¬ SameParam i₁ t₁ i₂ t₂) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ (η : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → E), 0 < η ∧
      ContDiffOn ℝ ∞ Φ {q | ∀ k, |q k| < η} ∧
      InjOn Φ {q | ∀ k, |q k| < η} ∧
      (∀ q : EuclideanSpace ℝ (Fin 2), (∀ k, |q k| < η) →
        Bijective (fderiv ℝ Φ q) ∧ Φ q ∈ interior (extChartAt J (γ i₁ t₁)).target) ∧
      HasFDerivAt Φ (pairMap (pathVelocity J (γ i₁) t₁) (σ • pathVelocity J (γ i₂) t₂)) 0 ∧
      (∀ x, |x| < η → γ i₁ (t₁ + x) = (extChartAt J (γ i₁ t₁)).symm (Φ !₂[x, 0])) ∧
      (∀ y, |y| < η → γ i₂ (t₂ + σ * y) = (extChartAt J (γ i₁ t₁)).symm (Φ !₂[0, y])) := by
  set p := γ i₁ t₁ with hp
  set e := extChartAt J p with he
  set π0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0 with hπ0
  set π1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1 with hπ1
  set a : EuclideanSpace ℝ (Fin 2) → F := fun q => γ i₁ (t₁ + q 0) with ha
  set b : EuclideanSpace ℝ (Fin 2) → F := fun q => γ i₂ (t₂ + σ * q 1) with hb
  set Φ : EuclideanSpace ℝ (Fin 2) → E := fun q => e (a q) + e (b q) - e p with hΦ
  set Ω : Set (EuclideanSpace ℝ (Fin 2)) := a ⁻¹' e.source ∩ b ⁻¹' e.source with hΩ
  have hp0 : ∀ q : EuclideanSpace ℝ (Fin 2), π0 q = q 0 := fun q => rfl
  have hac : ContMDiff (𝓡 2) J ∞ a :=
    (h.contMDiff i₁).comp ((contDiff_const.add π0.contDiff).contMDiff)
  have hbc : ContMDiff (𝓡 2) J ∞ b :=
    (h.contMDiff i₂).comp ((contDiff_const.add (contDiff_const.mul π1.contDiff)).contMDiff)
  have hΩo : IsOpen Ω :=
    ((isOpen_extChartAt_source p).preimage hac.continuous).inter
      ((isOpen_extChartAt_source p).preimage hbc.continuous)
  have hea : ∀ c : EuclideanSpace ℝ (Fin 2) → F, ContMDiff (𝓡 2) J ∞ c →
      ContDiffOn ℝ ∞ (e ∘ c) (c ⁻¹' e.source) := by
    intro c hc
    refine contMDiffOn_iff_contDiffOn.1 ?_
    refine (contMDiffOn_extChartAt (I := J) (n := ∞) (x := p)).comp hc.contMDiffOn ?_
    intro q hq
    rwa [mem_preimage, he, extChartAt_source] at hq
  have hΦs : ContDiffOn ℝ ∞ Φ Ω :=
    (((hea a hac).mono inter_subset_left).add ((hea b hbc).mono inter_subset_right)).sub
      contDiffOn_const
  have h0Ω : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω :=
    ⟨by simp [ha, hp, he],
      by simp [hb, ← heq, hp, he]⟩
  set L := pairMap (pathVelocity J (γ i₁) t₁) (σ • pathVelocity J (γ i₂) t₂) with hL
  have hd0 : HasFDerivAt Φ L 0 := by
    have hf0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => t₁ + q 0) π0 0 :=
      π0.hasFDerivAt.const_add t₁
    have hf1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => t₂ + σ * q 1) (σ • π1) 0 :=
      (π1.hasFDerivAt.const_mul σ).const_add t₂
    have hg0 : HasFDerivAt (e ∘ γ i₁)
        (ContinuousLinearMap.toSpanSingleton ℝ (pathVelocity J (γ i₁) t₁))
        (t₁ + (0 : EuclideanSpace ℝ (Fin 2)) 0) := by
      rw [PiLp.zero_apply, add_zero]
      exact (h.hasStrictDerivAt_extChartAt i₁ t₁ hp.symm).hasDerivAt.hasFDerivAt
    have hg1 : HasFDerivAt (e ∘ γ i₂)
        (ContinuousLinearMap.toSpanSingleton ℝ (pathVelocity J (γ i₂) t₂))
        (t₂ + σ * (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      rw [PiLp.zero_apply, mul_zero, add_zero]
      exact (h.hasStrictDerivAt_extChartAt i₂ t₂ heq.symm).hasDerivAt.hasFDerivAt
    refine (((hg0.comp (0 : EuclideanSpace ℝ (Fin 2)) hf0).add
      (hg1.comp (0 : EuclideanSpace ℝ (Fin 2)) hf1)).sub_const (e p)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun q => ?_
    simp [hL, pairMap_apply, hπ0, hπ1, smul_smul, mul_comm]
  have hker : LinearMap.ker (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro q hq
    have h1 : q 0 • pathVelocity J (γ i₁) t₁ + (q 1 * σ) • pathVelocity J (γ i₂) t₂ = 0 := by
      simpa [hL, pairMap_apply, smul_smul] using hq
    obtain ⟨h2, h3⟩ := LinearIndependent.pair_iff.1 (h.transverse i₁ t₁ i₂ t₂ heq hne) _ _ h1
    ext k
    fin_cases k
    · simpa using h2
    · simpa using (mul_eq_zero.1 h3).resolve_right hσ
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hE]
  have hsurj : Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1
      (LinearMap.ker_eq_bot.1 hker)
  let A₀ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofBijective L hker (LinearMap.range_eq_top.2 hsurj)
  have hA₀ : (A₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] E) = L := ContinuousLinearMap.ext fun q => rfl
  have hΦ0 : ContDiffAt ℝ ∞ Φ 0 := hΦs.contDiffAt (hΩo.mem_nhds h0Ω)
  have hd0' : HasFDerivAt Φ (A₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] E) 0 := by rwa [hA₀]
  have hstrict := hΦ0.hasStrictFDerivAt' hd0' (by simp)
  let P := hstrict.toOpenPartialHomeomorph Φ
  have hU₂ : IsOpen (Ω ∩ fderiv ℝ Φ ⁻¹' range ((↑) : (EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] E)) :=
    (hΦs.continuousOn_fderiv_of_isOpen hΩo (by simp)).isOpen_inter_preimage hΩo
      (ContinuousLinearEquiv.isOpen (𝕜 := ℝ))
  have hU₃ : IsOpen (Ω ∩ Φ ⁻¹' interior e.target) :=
    hΦs.continuousOn.isOpen_inter_preimage hΩo isOpen_interior
  have hΦzero : Φ 0 = e p := by simp [hΦ, ha, hb, hp, ← heq]
  have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P.source ∩
      ((Ω ∩ fderiv ℝ Φ ⁻¹' range ((↑) : (EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] E)) ∩ (Ω ∩ Φ ⁻¹' interior e.target)) :=
    ⟨hstrict.mem_toOpenPartialHomeomorph_source, ⟨h0Ω, A₀, by rw [hA₀, hd0.fderiv]⟩, h0Ω, by
      rw [mem_preimage, hΦzero]
      exact ModelWithCorners.isInteriorPoint_iff.1 (hp ▸ h.isInteriorPoint i₁ t₁)⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (P.open_source.inter (hU₂.inter hU₃)) 0 hmem
  have hcube : ∀ q : EuclideanSpace ℝ (Fin 2), (∀ k, |q k| < ε / 2) →
      q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε := by
    intro q hq
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_lt' hε,
      Fin.sum_univ_two]
    have hk : ∀ k, ‖q k‖ ^ 2 < (ε / 2) ^ 2 := fun k => by
      rw [Real.norm_eq_abs]
      exact pow_lt_pow_left₀ (hq k) (abs_nonneg _) (by norm_num)
    nlinarith [hk 0, hk 1]
  refine ⟨ε / 2, Φ, by positivity, hΦs.mono fun q hq => (hball (hcube q hq)).2.1.1,
    fun q hq q' hq' hqq => P.injOn (hball (hcube q hq)).1 (hball (hcube q' hq')).1 hqq,
    fun q hq => ?_, hd0, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨A, hA⟩ := (hball (hcube q hq)).2.1.2
    exact ⟨by rw [← hA]; exact A.bijective, (hball (hcube q hq)).2.2.2⟩
  · have hcond : ∀ k, |(!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) k| < ε / 2 := by
      intro k; fin_cases k
      · simpa using hx
      · simpa using by linarith [abs_nonneg x]
    have hsrc : γ i₁ (t₁ + x) ∈ e.source := by
      simpa [ha] using (hball (hcube _ hcond)).2.1.1.1
    have : Φ !₂[x, 0] = e (γ i₁ (t₁ + x)) := by simp [hΦ, ha, hb, hp, ← heq]
    rw [this, e.left_inv hsrc]
  · have hcond : ∀ k, |(!₂[0, y] : EuclideanSpace ℝ (Fin 2)) k| < ε / 2 := by
      intro k; fin_cases k
      · simpa using by linarith [abs_nonneg y]
      · simpa using hy
    have hsrc : γ i₂ (t₂ + σ * y) ∈ e.source := by
      simpa [hb] using (hball (hcube _ hcond)).2.1.1.2
    have : Φ !₂[0, y] = e (γ i₂ (t₂ + σ * y)) := by simp [hΦ, ha, hb, hp]
    rw [this, e.left_inv hsrc]

/-- Two independent tangent vectors, the second one multiplied by the sign of the pair, form a
positive basis of the tangent plane. -/
theorem exists_crossSign_basis (o : Manifold.Orientation J F) (p : F) (hE : finrank ℝ E = 2)
    {v w : E} (hvw : LinearIndependent ℝ ![v, w]) :
    ∃ b : Basis (Fin 2) ℝ E, b 0 = v ∧ b 1 = crossSign o p v w • w ∧
      o.toFun p = (b.reindex (finCongr hE.symm)).orientation := by
  have hcard : Fintype.card (Fin 2) = finrank ℝ E := by rw [Fintype.card_fin, hE]
  set b : Basis (Fin 2) ℝ E := basisOfLinearIndependentOfCardEqFinrank hvw hcard with hb
  set b' : Basis (Fin 2) ℝ E := b.unitsSMul ![1, -1] with hb'
  have hb0 : b 0 = v := by simp [hb]
  have hb1 : b 1 = w := by simp [hb]
  have hb0' : b' 0 = v := by rw [hb', Basis.unitsSMul_apply, hb0]; simp
  have hb1' : b' 1 = (-1 : ℝ) • w := by
    rw [hb', Basis.unitsSMul_apply, hb1]
    simp [Units.smul_def]
  have key : ∀ (σ : ℝ) (c : Basis (Fin 2) ℝ E), |σ| = 1 → c 0 = v → c 1 = σ • w →
      o.toFun p = (c.reindex (finCongr hE.symm)).orientation → crossSign o p v w = σ := by
    intro σ c hσ h0 h1 ho
    set e : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis with he
    set A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace J p := e.equiv c (Equiv.refl _) with hA
    have hAe : ∀ i, A (e i) = c i := fun i => e.equiv_apply i c (Equiv.refl _)
    refine crossSign_eq_of_preserves A one_pos hσ ?_ ?_ ?_
    · have : A (e 0) = c 0 := hAe 0
      rw [one_smul, ← h0, ← this, he, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    · have : A (e 1) = c 1 := hAe 1
      rw [one_mul, ← h1, ← this, he, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    · rw [ho, euclidean_two_toFun]
      refine (Manifold.reindex_map_orientation_eq_iff finrank_euclideanSpace_fin hE A.finrank_eq
        e c A).2 ?_
      exact lt_of_lt_of_eq one_pos ((c.det_self).symm.trans (congrArg c.det (funext hAe).symm))
  by_cases hpos : o.toFun p = (b.reindex (finCongr hE.symm)).orientation
  · exact ⟨b, hb0, by rw [key 1 b abs_one hb0 (by rw [hb1, one_smul]) hpos, one_smul, hb1], hpos⟩
  · have hcomm : (b.reindex (finCongr hE.symm)).orientation ≠
        (b'.reindex (finCongr hE.symm)).orientation := by
      rw [ne_eq, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
      have hdet : b.det b' = -1 := by
        rw [hb', Basis.det_apply, Basis.toMatrix_unitsSMul, Matrix.det_diagonal,
          Fin.prod_univ_two]
        simp
      have : ((b'.reindex (finCongr hE.symm) : Fin (finrank ℝ E) → E) ∘ finCongr hE.symm) = b' := by
        funext i
        simp
      rw [this, hdet]
      norm_num
    have hneg : o.toFun p = -(b.reindex (finCongr hE.symm)).orientation :=
      ((b.reindex (finCongr hE.symm)).orientation_ne_iff_eq_neg _).1 hpos
    have hpos' : o.toFun p = (b'.reindex (finCongr hE.symm)).orientation :=
      hneg.trans (((b.reindex (finCongr hE.symm)).orientation_ne_iff_eq_neg _).1 hcomm.symm).symm
    exact ⟨b', hb0', by rw [key (-1) b' (by simp) hb0' hb1' hpos', hb1'], hpos'⟩

/-- **The chart at a double point.**  At every small scale `a` there is a chart at a double point
in which the two branches are the axes, the second one with the sign of the crossing. -/
theorem IsDiagram.exists_crossingChart [FiniteDimensional ℝ E] [T2Space F]
    (o : Manifold.Orientation J F) (h : IsDiagram J γ) (hE : finrank ℝ E = 2) {i₁ i₂ : Fin n}
    {t₁ t₂ : ℝ} (heq : γ i₁ t₁ = γ i₂ t₂) (hne : ¬ SameParam i₁ t₁ i₂ t₂) :
    ∃ a₀ > 0, ∀ a, 0 < a → a ≤ a₀ → ∃ Γ, IsCrossingChart o γ i₁ t₁ i₂ t₂
      (crossSign o (γ i₁ t₁) (pathVelocity J (γ i₁) t₁) (pathVelocity J (γ i₂) t₂)) a Γ := by
  set p := γ i₁ t₁ with hp
  set v := pathVelocity J (γ i₁) t₁ with hv
  set w := pathVelocity J (γ i₂) t₂ with hw
  set σ := crossSign o p v w with hσdef
  have hσ : |σ| = 1 := abs_crossSign o p v w
  have hσ0 : σ ≠ 0 := by
    intro h0
    rw [h0] at hσ
    simp at hσ
  have hσσ : σ * σ = 1 := by
    rcases (abs_eq zero_le_one).1 hσ with h' | h' <;> rw [h'] <;> norm_num
  have hvw : LinearIndependent ℝ ![v, w] := h.transverse i₁ t₁ i₂ t₂ heq hne
  obtain ⟨η, Φ, hη, hΦs, hΦi, hΦd, hd0, hax0, hax1⟩ := h.exists_axesMap hE heq hne hσ0
  obtain ⟨δw, hδw, hwin⟩ := exists_windows_disjoint hne
  obtain ⟨N, hNo, hpN, hN⟩ := h.exists_nhds_windows heq hne hη
  set e := extChartAt J p with he
  set C : Set (EuclideanSpace ℝ (Fin 2)) := {q | ∀ k, |q k| < η} with hC
  have hCo : IsOpen C := by
    simp only [hC, ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt ((EuclideanSpace.proj k :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.abs) continuous_const
  have htgt : MapsTo Φ C e.target := fun q hq => interior_subset (hΦd q hq).2
  have hg : ContMDiffOn (𝓡 2) J ∞ (e.symm ∘ Φ) C :=
    (contMDiffOn_extChartAt_symm p).comp hΦs.contMDiffOn htgt
  have h0C : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C := fun k => by simpa using hη
  have hg0 : e.symm (Φ 0) = p := by
    have h00 := hax0 0 (by simpa using hη)
    rw [add_zero, ← hp] at h00
    rw [h00, show (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 by ext k; fin_cases k <;> simp]
  obtain ⟨ε, hε, hεN⟩ : ∃ ε > 0, ∀ q : EuclideanSpace ℝ (Fin 2), (∀ k, |q k| < ε) →
      e.symm (Φ q) ∈ N := by
    have hopen := hg.continuousOn.isOpen_inter_preimage hCo hNo
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0
      ⟨h0C, by rw [mem_preimage, comp_apply, hg0]; exact hpN⟩
    refine ⟨ε / 2, by positivity, fun q hq => (hball ?_).2⟩
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_lt' hε,
      Fin.sum_univ_two]
    have hk : ∀ k, ‖q k‖ ^ 2 < (ε / 2) ^ 2 := fun k => by
      rw [Real.norm_eq_abs]
      exact pow_lt_pow_left₀ (hq k) (abs_nonneg _) (by norm_num)
    nlinarith [hk 0, hk 1]
  refine ⟨min (min (η / 6) (ε / 6)) (min (δw / 6) (1 / 24)), by positivity,
    fun a ha haa => ?_⟩
  have haη : 5 * a < η := by
    linarith [haa.trans ((min_le_left _ _).trans (min_le_left _ _))]
  have haε : 5 * a < ε := by
    linarith [haa.trans ((min_le_left _ _).trans (min_le_right _ _))]
  have haw : 5 * a < δw := by
    linarith [haa.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hasm : 5 * a < 1 / 4 := by
    linarith [haa.trans ((min_le_right _ _).trans (min_le_right _ _))]
  set S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q => WithLp.toLp 2 fun k => a * Skein.Homotopy.squashLine (q k) with hS
  have hSk : ∀ q k, S q k = a * Skein.Homotopy.squashLine (q k) := fun q k => rfl
  have hSlt : ∀ q k, |S q k| < 5 * a := fun q k => by
    rw [hSk, abs_mul, abs_of_pos ha, mul_comm]
    exact mul_lt_mul_of_pos_right (Skein.Homotopy.abs_squashLine_lt _) ha
  have hSC : ∀ q, S q ∈ C := fun q k => (hSlt q k).trans haη
  set Γ : EuclideanSpace ℝ (Fin 2) → F := fun q => e.symm (Φ (S q)) with hΓ
  have hSle : ∀ q : EuclideanSpace ℝ (Fin 2), (∀ k, |q k| ≤ 4) →
      S q = !₂[a * q 0, a * q 1] := by
    intro q hq
    ext k
    fin_cases k <;> simp [hSk, Skein.Homotopy.squashLine_of_abs_le (hq _)]
  have hSs : ContDiff ℝ ∞ S := by
    rw [contDiff_euclidean]
    intro k
    exact contDiff_const.mul
      (Skein.Homotopy.contDiff_squashLine.comp (contDiff_euclidean.1 contDiff_id k))
  have hΓs : ContMDiff (𝓡 2) J ∞ Γ := hg.comp_contMDiff hSs.contMDiff hSC
  have hΓsrc : ∀ q, Γ q ∈ e.source := fun q => e.map_target (htgt (hSC q))
  have heΓ : e ∘ Γ = Φ ∘ S := funext fun q => e.right_inv (htgt (hSC q))
  have hSd : ∀ q, HasFDerivAt S ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k => (a * deriv Skein.Homotopy.squashLine (q k)) •
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) q := by
    intro q
    refine hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun k => ?_)
    have hl : HasDerivAt (fun t => a * Skein.Homotopy.squashLine t)
        (a * deriv Skein.Homotopy.squashLine (q k)) (q k) :=
      ((Skein.Homotopy.contDiff_squashLine.differentiable (by simp) (q k)).hasDerivAt).const_mul a
    exact (hl.comp_hasFDerivAt q
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).hasFDerivWithinAt
  have hΦS : ∀ q, HasFDerivAt (Φ ∘ S) ((fderiv ℝ Φ (S q)).comp (fderiv ℝ S q)) q := fun q =>
    (((hΦs.differentiableOn (by simp)).differentiableAt
      (hCo.mem_nhds (hSC q))).hasFDerivAt).comp q (hSd q).differentiableAt.hasFDerivAt
  have hchain : ∀ q (u : EuclideanSpace ℝ (Fin 2)),
      mfderiv J 𝓘(ℝ, E) e (Γ q) (mfderiv (𝓡 2) J Γ q u) =
        fderiv ℝ Φ (S q) (fderiv ℝ S q u) := by
    intro q u
    have hsrc : Γ q ∈ (chartAt H p).source := by rw [← extChartAt_source J]; exact hΓsrc q
    have h1 := mfderiv_comp q (mdifferentiableAt_extChartAt hsrc)
      ((hΓs.mdifferentiable (by simp)) q)
    rw [heΓ, mfderiv_eq_fderiv, (hΦS q).fderiv] at h1
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L u) h1).symm
  have hbij : ∀ q, Bijective (mfderiv (𝓡 2) J Γ q) := by
    intro q
    have hinj : Injective (mfderiv (𝓡 2) J Γ q) := by
      intro (u : EuclideanSpace ℝ (Fin 2)) (u' : EuclideanSpace ℝ (Fin 2)) huu
      have h1 := hchain q u
      rw [huu, hchain q u'] at h1
      have h2 := (hΦd (S q) (hSC q)).1.injective h1
      rw [(hSd q).fderiv] at h2
      refine PiLp.ext fun k => ?_
      have h3 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z k) h2
      simpa [ha.ne', (Skein.Homotopy.deriv_squashLine_pos (q k)).ne'] using h3.symm
    refine ⟨hinj, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (V := EuclideanSpace ℝ (Fin 2)) (V₂ := E)
      (f := (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E from mfderiv (𝓡 2) J Γ q).toLinearMap)
      (by rw [finrank_euclideanSpace_fin, hE])).1 hinj
  have hS0 : S 0 = 0 := by
    rw [hSle 0 (by simp)]
    ext k
    fin_cases k <;> simp
  have hΓ0 : Γ 0 = p := by rw [hΓ]; simp only [hS0, hg0]
  have hD0 : ∀ u : EuclideanSpace ℝ (Fin 2),
      mfderiv (𝓡 2) J Γ 0 u = (a * u 0) • v + (a * u 1 * σ) • w := by
    intro u
    have h1 := hchain 0 u
    rw [hΓ0, he, mfderiv_extChartAt_self, hS0, hd0.fderiv, (hSd 0).fderiv] at h1
    refine Eq.trans h1 ?_
    rw [pairMap_apply]
    simp [Skein.Homotopy.deriv_squashLine_zero, smul_smul]
    rfl
  have hpres0 : (Manifold.Orientation.euclidean 2).PreservesAt o Γ 0 := by
    obtain ⟨b, hb0, hb1, hbo⟩ := exists_crossSign_basis o (Γ 0) hE hvw
    rw [hΓ0] at hb1
    refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin hE
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis b (euclidean_two_toFun 0) hbo ?_
    have hvec : (fun i => mfderiv (𝓡 2) J Γ 0 ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) =
        fun i => ![a, a] i • b i := by
      funext i
      fin_cases i
      · exact (hD0 _).trans (by simp [hb0]; rfl)
      · exact (hD0 _).trans (by simp [hb1, smul_smul, hσdef]; rfl)
    refine lt_of_lt_of_eq ?_ (congrArg b.det hvec).symm
    have hmul := b.det.toMultilinearMap.map_smul_univ ![a, a] b
    rw [AlternatingMap.coe_multilinearMap] at hmul
    refine lt_of_lt_of_eq ?_ hmul.symm
    rw [Basis.det_self, smul_eq_mul, mul_one, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    positivity
  have hpres : (Manifold.Orientation.euclidean 2).Preserves o Γ := fun q =>
    Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
      isPreconnected_univ (hΓs.of_le (by simp)).contMDiffOn (fun x _ => hbij x) (mem_univ 0)
      hpres0 (mem_univ q)
  have hsym : ∀ q q', q ∈ C → q' ∈ C → e.symm (Φ q) = e.symm (Φ q') → q = q' := by
    intro q q' hq hq' hqq
    exact hΦi hq hq' (e.symm.injOn (htgt hq) (htgt hq') hqq)
  have hC0 : ∀ x, |x| < η → (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) ∈ C := fun x hx k => by
    fin_cases k <;> simpa using by assumption
  have hC1 : ∀ x, |x| < η → (!₂[0, x] : EuclideanSpace ℝ (Fin 2)) ∈ C := fun x hx k => by
    fin_cases k <;> simpa using by assumption
  have hback : ∀ d, t₂ + σ * (σ * d) = t₂ + d := fun d => by rw [← mul_assoc, hσσ, one_mul]
  have hσabs : ∀ d, |σ * d| = |d| := fun d => by rw [abs_mul, hσ, one_mul]
  -- A point of the system near `p` is the point of one axis.
  have hnear : ∀ j s q, q ∈ C → γ j s = e.symm (Φ q) → γ j s ∈ N →
      (q 1 = 0 ∧ SameParam i₁ (t₁ + q 0) j s) ∨
        (q 0 = 0 ∧ SameParam i₂ (t₂ + σ * q 1) j s) := by
    intro j s q hq hjs hjN
    rcases hN j s hjN with ⟨d, hd, hsp⟩ | ⟨d, hd, hsp⟩
    · have h1 : e.symm (Φ q) = e.symm (Φ !₂[d, 0]) := by
        rw [← hjs, ← hax0 d hd, h.apply_eq_of_sameParam hsp]
      have h2 := hsym _ _ hq (hC0 d hd) h1
      exact Or.inl ⟨by rw [h2]; simp, by rw [h2]; simpa using hsp⟩
    · have hd' : |σ * d| < η := by rwa [hσabs]
      have h1 : e.symm (Φ q) = e.symm (Φ !₂[0, σ * d]) := by
        rw [← hjs, ← hax1 _ hd', hback, h.apply_eq_of_sameParam hsp]
      have h2 := hsym _ _ hq (hC1 _ hd') h1
      exact Or.inr ⟨by rw [h2]; simp, by rw [h2]; simpa [hback] using hsp⟩
  refine ⟨Γ, ⟨hΓs, ?_, hpres, ha, hasm, hσ, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro q q' hqq
    have h1 := hsym _ _ (hSC q) (hSC q') hqq
    ext k
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z k) h1
    simp only [hSk] at h2
    exact Skein.Homotopy.injective_squashLine (mul_left_cancel₀ ha.ne' h2)
  · intro x hx
    have hsmall : |a * x| < η := by
      rw [abs_mul, abs_of_pos ha]
      linarith [mul_le_mul_of_nonneg_left hx ha.le]
    rw [hax0 _ hsmall, hΓ]
    simp only [hSle !₂[x, 0] (fun k => by fin_cases k <;> simp [hx])]
    simp
  · intro y hy
    have hsmall : |a * y| < η := by
      rw [abs_mul, abs_of_pos ha]
      linarith [mul_le_mul_of_nonneg_left hy ha.le]
    rw [mul_assoc, hax1 _ hsmall, hΓ]
    simp only [hSle !₂[0, y] (fun k => by fin_cases k <;> simp [hy])]
    simp
  · intro j s q hq hjs
    have hjs' : γ j s = e.symm (Φ (S q)) := hjs
    rcases hnear j s (S q) (hSC q) hjs' (hjs' ▸ hεN _ fun k => (hSlt q k).trans haε) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [hSle q hq] at h1 h2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      exact ⟨(mul_eq_zero.1 h1).resolve_left ha.ne', h2⟩
    · right
      rw [hSle q hq] at h1 h2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      exact ⟨(mul_eq_zero.1 h1).resolve_left ha.ne', by rwa [mul_assoc]⟩
  · intro d d' hd hd'
    exact hwin d d' (by linarith) (by linarith)
  · intro d j s hd hds hsp
    have hdη : |d| < η := by linarith
    have hdε : ∀ k, |(!₂[d, 0] : EuclideanSpace ℝ (Fin 2)) k| < ε := fun k => by
      fin_cases k
      · simpa using (show |d| < ε by linarith)
      · simpa using hε
    have hval : γ j s = e.symm (Φ !₂[d, 0]) := by rw [← hds, hax0 d hdη]
    rcases hnear j s _ (hC0 d hdη) hval (hval ▸ hεN _ hdε) with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact absurd (by simpa using h2) hsp
    · exact ⟨by simpa using h1, by simpa using h2⟩
  · intro d j s hd hds hsp
    have hdη : |σ * d| < η := by rw [hσabs]; linarith
    have hdε : ∀ k, |(!₂[0, σ * d] : EuclideanSpace ℝ (Fin 2)) k| < ε := fun k => by
      fin_cases k
      · simpa using hε
      · simpa [hσabs] using (show |d| < ε by linarith)
    have hval : γ j s = e.symm (Φ !₂[0, σ * d]) := by rw [← hds, ← hax1 _ hdη, hback]
    rcases hnear j s _ (hC1 _ hdη) hval (hval ▸ hεN _ hdε) with ⟨h1, h2⟩ | ⟨-, h2⟩
    · have hd0' : d = 0 := by simpa [hσ0] using h1
      exact ⟨hd0', by simpa [hd0'] using h2⟩
    · exact absurd (by simpa [hback] using h2) hsp

end Goldman
