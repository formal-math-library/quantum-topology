/-
Metrics on curve bundles and torus bundles.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Conjugate
import Canon.Lemmas.GromovWitten.FixedMaps.TorusBundle

/-!
# Metrics on torus bundles

Vectors of a torus bundle over converging curves have coordinates, along a subsequence, and converge
when these do so.  Every torus bundle has a metric.

## Main definition

* `GromovWitten.FixedMaps.TorusBundle.IsMetric`: metrics.

## Main results

* `GromovWitten.FixedMaps.TorusBundle.exists_coordinates`: the coordinates.
* `GromovWitten.FixedMaps.TorusBundle.tendsToVector_of_smul`: a criterion for convergence.
* `GromovWitten.FixedMaps.TorusBundle.exists_isMetric`: the metrics.
-/

open ComplexOrder Filter Finset Function StableMappingClass.Moduli Topology

noncomputable section

namespace GromovWitten

/-- Vectors of a normed space converge when all limits of their multiples are multiples of one
vector. -/
theorem tendsto_of_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    {y : ℕ → E} {y₀ : E} (hy : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (c : ℕ → ℂ) (c₀ : ℂ) (t : E),
      Tendsto c atTop (𝓝 c₀) → Tendsto (fun k => c k • y (φ k)) atTop (𝓝 t) → t = c₀ • y₀) :
    Tendsto y atTop (𝓝 y₀) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, hφ, hnφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  -- multiples that are bounded
  let x (k : ℕ) : E := y (ns (φ k))
  let c (k : ℕ) : ℂ := ((1 + ‖x k‖)⁻¹ : ℝ)
  have hc (k : ℕ) : ‖c k‖ = (1 + ‖x k‖)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hcx (k : ℕ) : ‖c k • x k‖ = 1 - ‖c k‖ := by
    rw [norm_smul, hc]
    have : 1 + ‖x k‖ ≠ 0 := by positivity
    field_simp
    ring
  have hcx' (k : ℕ) : (c k, c k • x k) ∈ Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall 0 1 :=
    ⟨mem_closedBall_zero_iff.2 (by linarith [hcx k, norm_nonneg (c k • x k)]),
      mem_closedBall_zero_iff.2 (by linarith [hcx k, norm_nonneg (c k)])⟩
  obtain ⟨⟨c₀, t⟩, -, j, hj, ht⟩ :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).tendsto_subseq hcx'
  have h1 : Tendsto (fun k => c (j k)) atTop (𝓝 c₀) := ht.fst_nhds
  have h2 : Tendsto (fun k => c (j k) • x (j k)) atTop (𝓝 t) := ht.snd_nhds
  have h3 := hy _ (hnφ.comp hj) _ _ t h1 h2
  have hc₀ : c₀ ≠ 0 := by
    rintro rfl
    have h4 : ‖t‖ = 1 - ‖(0 : ℂ)‖ := tendsto_nhds_unique (h2.norm.congr fun k => hcx _)
      (tendsto_const_nhds.sub h1.norm)
    rw [h3, zero_smul, norm_zero, norm_zero, sub_zero] at h4
    exact one_ne_zero h4.symm
  refine ⟨fun k => φ (j k), ?_⟩
  have h5 := (h1.inv₀ hc₀).smul h2
  rw [h3, inv_smul_smul₀ hc₀] at h5
  refine h5.congr fun k => inv_smul_smul₀ (fun h => ?_) (x (j k))
  have h6 := hc (j k)
  rw [h, norm_zero] at h6
  exact (inv_pos.2 (by positivity : 0 < 1 + ‖x (j k)‖)).ne h6

/-- Along a subsequence of converging curves the fibres of a curve bundle have coordinates for which
vectors converge when their coordinates do so. -/
theorem CurveBundle.exists_coordinates {g n : ℕ} {ι : Type} [Fintype ι] {w : ι → ℕ}
    (V : CurveBundle g n w) {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
    {h : ∀ k, C.carrier → (D k).carrier} (H : IsNearLimit C D h) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (A : ∀ k, V.fibre (D (φ k)) ≃ₗ[ℂ] (ι → ℂ))
      (A₀ : V.fibre C ≃ₗ[ℂ] (ι → ℂ)), ∀ ψ : ℕ → ℕ, StrictMono ψ →
        ∀ (x : ∀ k, V.fibre (D (φ (ψ k)))) x₀, V.TendsToVector (fun k => h (φ (ψ k))) x x₀ ↔
          Tendsto (fun k => A (ψ k) (x k)) atTop (𝓝 (A₀ x₀)) := by
  obtain ⟨φ, E, F, hN, a, p, h', e, γ, hφ, rfl, H', he, hγ, hl, hl'⟩ := H.exists_model
  have h0 := V.zero_mem_domain F hN
  exact ⟨φ, hφ, fun k => V.map (e k) (he k) ≪≫ₗ V.frame F hN (p k),
    V.map γ hγ ≪≫ₗ V.frame F hN 0, fun ψ hψ x x₀ => ⟨fun hx => hx E F hN 0 h0 _ _ (H'.comp hψ) id
      strictMono_id _ (fun k => he (ψ k)) γ hγ (hl.comp_strictMono hψ),
      tendsToVector_of_frame h0 (H'.comp hψ) (fun k => he (ψ k)) hγ (hl'.comp_strictMono hψ)⟩⟩

/-- **A metric on a curve bundle**: there are positive forms on the fibres which isomorphisms of the
curves respect and whose values at converging vectors converge. -/
theorem CurveBundle.exists_metric {g n : ℕ} {ι : Type} [Fintype ι] {w : ι → ℕ}
    (V : CurveBundle g n w) : ∃ s : ∀ C, V.fibre C →ₗ⋆[ℂ] V.fibre C →ₗ[ℂ] ℂ,
      (∀ C x, x ≠ 0 → 0 < s C x x) ∧
      (∀ {C C'} (e) (he : IsNodalIso C C' e) x y, s C' (V.map e he x) (V.map e he y) = s C x y) ∧
      ∀ {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
        {h : ∀ k, C.carrier → (D k).carrier}, IsNearLimit C D h → ∀ {x y : ∀ k, V.fibre (D k)}
          {x₀ y₀ : V.fibre C}, V.TendsToVector h x x₀ → V.TendsToVector h y y₀ →
            Tendsto (fun k => s (D k) (x k) (y k)) atTop (𝓝 (s C x₀ y₀)) := by
  classical
  obtain ⟨s', hs, hpos⟩ := V.exists_positive_section
  let s : ∀ C, V.fibre C →ₗ⋆[ℂ] V.fibre C →ₗ[ℂ] ℂ := s'
  have hmap {C C'} (e) (he : IsNodalIso C C' e) (x y) :
      s C' (V.map e he x) (V.map e he y) = s C x y := by
    have h : s C' (V.map e he x) (V.map e he y) =
        s C ((V.map e he).symm (V.map e he x)) ((V.map e he).symm (V.map e he y)) :=
      congrArg (fun B : V.fibre C' →ₗ⋆[ℂ] V.fibre C' →ₗ[ℂ] ℂ =>
        B (V.map e he x) (V.map e he y)) (hs.map_eq e he (Set.mem_univ _)).symm
    rwa [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h
  refine ⟨s, fun C => (hpos C).1, hmap, fun {C D h} H x y x₀ y₀ hx hy => ?_⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, hψ, hnψ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨φ, E, F, hN, a, p, h', e, γ, hφ, rfl, H', he, hγ, hl, hl'⟩ := (H.comp hnψ).exists_model
  have h0 := V.zero_mem_domain F hN
  have hX := hx E F hN 0 h0 _ _ H' _ (hnψ.comp hφ) e he γ hγ hl
  have hY := hy E F hN 0 h0 _ _ H' _ (hnψ.comp hφ) e he γ hγ hl
  have hS := (hs.continuousAt F hN 0 ⟨h0, by simp⟩ (Set.mem_univ _)).tendsto.comp H'.tendsto
  -- the value of the form in the coordinates of a model family
  have key {C'} {b} (e) (he : IsNodalIso C' (F.curveFamily hN b) e) (x y : V.fibre C') :
      ∑ i, ∑ j, starRingEnd ℂ (V.frame F hN b (V.map e he x) i) •
        V.frame F hN b (V.map e he y) j • V.forms.frame F hN b (s' _) (i, j) = s C' x y := by
    have h1 := Matrix.toLinearMapₛₗ₂_apply (σ₁ := starRingEnd ℂ) (V.frameBasis F hN b)
      (V.frameBasis F hN b) (LinearMap.toMatrix₂ (V.frameBasis F hN b) (V.frameBasis F hN b)
        (s (F.curveFamily hN b))) (V.map e he x) (V.map e he y)
    rw [← LinearMap.toMatrix₂_symm', LinearEquiv.symm_apply_apply, hmap] at h1
    exact h1.symm
  refine ⟨fun k => ψ (φ k), ?_⟩
  rw [← key γ hγ]
  refine Tendsto.congr (fun k => key (e k) (he k) _ _) ?_
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    ((Complex.continuous_conj.tendsto _).comp (tendsto_pi_nhds.1 hX i)).smul
      ((tendsto_pi_nhds.1 hY j).smul (tendsto_pi_nhds.1 hS (i, j)))

namespace FixedMaps.TorusBundle

variable {V : Type} {g n : V → ℕ} {B B' : TorusBundle g n} {C : ∀ v, StableNodalCurve (g v) (n v)}
  {D : ℕ → ∀ v, StableNodalCurve (g v) (n v)} {h : ∀ v k, (C v).carrier → (D k v).carrier}

variable (B) in
/-- Along a subsequence of converging curves the fibres of a torus bundle have coordinates for which
vectors converge when their coordinates do so. -/
theorem exists_coordinates (H : ∀ v, IsNearLimit (C v) (fun k => D k v) (h v)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (A : ∀ k, B.fibre (D (φ k)) ≃ₗ[ℂ] ∀ i, B.coord i → ℂ)
      (A₀ : B.fibre C ≃ₗ[ℂ] ∀ i, B.coord i → ℂ), ∀ ψ : ℕ → ℕ, StrictMono ψ →
        ∀ (x : ∀ k, B.fibre (D (φ (ψ k)))) x₀, B.TendsToVector (fun v k => h v (φ (ψ k))) x x₀ ↔
          Tendsto (fun k => A (ψ k) (x k)) atTop (𝓝 (A₀ x₀)) := by
  classical
  suffices ∀ S : Finset B.index, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ S,
      ∃ (A : ∀ k, (B.bundle i).fibre (D (φ k) (B.vertex i)) ≃ₗ[ℂ] (B.coord i → ℂ))
        (A₀ : (B.bundle i).fibre (C (B.vertex i)) ≃ₗ[ℂ] (B.coord i → ℂ)), ∀ ψ : ℕ → ℕ,
          StrictMono ψ → ∀ (x : ∀ k, (B.bundle i).fibre (D (φ (ψ k)) (B.vertex i))) x₀,
            (B.bundle i).TendsToVector (fun k => h (B.vertex i) (φ (ψ k))) x x₀ ↔
              Tendsto (fun k => A (ψ k) (x k)) atTop (𝓝 (A₀ x₀)) by
    obtain ⟨φ, hφ, hA⟩ := this univ
    choose A A₀ hA using fun i => hA i (mem_univ i)
    exact ⟨φ, hφ, fun k => .piCongrRight fun i => A i k, .piCongrRight A₀, fun ψ hψ x x₀ =>
      (forall_congr' fun i => hA i ψ hψ (fun k => x k i) (x₀ i)).trans tendsto_pi_nhds.symm⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert i S _ ih =>
    obtain ⟨φ, hφ, hS⟩ := ih
    obtain ⟨χ, hχ, A, A₀, hA⟩ := (B.bundle i).exists_coordinates ((H (B.vertex i)).comp hφ)
    refine ⟨φ ∘ χ, hφ.comp hχ, fun j hj => ?_⟩
    obtain rfl | hj := Finset.mem_insert.1 hj
    · exact ⟨A, A₀, hA⟩
    · obtain ⟨A, A₀, hA⟩ := hS j hj
      exact ⟨fun k => A (χ k), A₀, fun ψ hψ => hA _ (hχ.comp hψ)⟩

namespace TendsToVector

variable {x y : ∀ k, B.fibre (D k)} {x₀ y₀ : B.fibre C}

/-- A subsequence has the same limit. -/
theorem comp (hx : B.TendsToVector h x x₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    B.TendsToVector (fun v k => h v (φ k)) (fun k => x (φ k)) x₀ :=
  fun i => CurveBundle.TendsToVector.comp (hx i) hφ

theorem sub (hx : B.TendsToVector h x x₀) (hy : B.TendsToVector h y y₀) :
    B.TendsToVector h (fun k => x k - y k) (x₀ - y₀) :=
  fun i E F hN a ha p h' H φ hφ e he γ hγ hl => by
    have h1 := (hx i E F hN a ha p h' H φ hφ e he γ hγ hl).sub
      (hy i E F hN a ha p h' H φ hφ e he γ hγ hl)
    simp only [← map_sub] at h1
    exact h1

theorem smul (hx : B.TendsToVector h x x₀) {c : ℕ → ℂ} {c₀ : ℂ} (hc : Tendsto c atTop (𝓝 c₀)) :
    B.TendsToVector h (fun k => c k • x k) (c₀ • x₀) :=
  fun i E F hN a ha p h' H φ hφ e he γ hγ hl => by
    have h1 := (hc.comp hφ.tendsto_atTop).smul (hx i E F hN a ha p h' H φ hφ e he γ hγ hl)
    simp only [comp_apply, ← map_smul] at h1
    exact h1

end TendsToVector

/-- Every vector is a limit of vectors over converging curves, along a subsequence. -/
theorem exists_subseq_tendsToVector (H : ∀ v, IsNearLimit (C v) (fun k => D k v) (h v))
    (x₀ : B.fibre C) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : ∀ k, B.fibre (D (φ k)),
      B.TendsToVector (fun v k => h v (φ k)) x x₀ := by
  obtain ⟨φ, hφ, A, A₀, hA⟩ := B.exists_coordinates H
  exact ⟨φ, hφ, fun k => (A k).symm (A₀ x₀), (hA id strictMono_id _ _).2 (by simp)⟩

/-- **Vectors converge** when all limits of their multiples are multiples of one vector. -/
theorem tendsToVector_of_smul (H : ∀ v, IsNearLimit (C v) (fun k => D k v) (h v))
    {x : ∀ k, B.fibre (D k)} {x₀ : B.fibre C}
    (hx : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (c : ℕ → ℂ) (c₀ : ℂ) (x' : B.fibre C),
      Tendsto c atTop (𝓝 c₀) → B.TendsToVector (fun v k => h v (φ k)) (fun k => c k • x (φ k)) x' →
        x' = c₀ • x₀) : B.TendsToVector h x x₀ := by
  suffices ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      B.TendsToVector (fun v k => h v (φ (ψ k))) (fun k => x (φ (ψ k))) x₀ from
    fun i => CurveBundle.tendsToVector_of_subseq fun φ hφ =>
      (this φ hφ).imp fun ψ h => ⟨h.1, h.2 i⟩
  intro φ hφ
  obtain ⟨χ, hχ, A, A₀, hA⟩ := B.exists_coordinates (fun v => (H v).comp hφ)
  refine ⟨χ, hχ, (hA id strictMono_id _ _).2 (tendsto_of_smul fun ψ hψ c c₀ t hc ht => ?_)⟩
  have h1 := hx _ (hφ.comp (hχ.comp hψ)) c c₀ (A₀.symm t) hc ((hA ψ hψ _ _).2 (by
    rw [LinearEquiv.apply_symm_apply]
    exact ht.congr fun k => (map_smul (A (ψ k)) _ _).symm))
  rw [← map_smul, ← h1, LinearEquiv.apply_symm_apply]

/-- Positive forms `s C` on the fibres are a **metric** on the torus bundle: isomorphisms of the
curves respect them, vectors of different weights are orthogonal, and the values at converging
vectors converge. -/
structure IsMetric (s : ∀ C, B.fibre C →ₗ⋆[ℂ] B.fibre C →ₗ[ℂ] ℂ) : Prop where
  pos : ∀ C x, x ≠ 0 → 0 < s C x x
  map : ∀ {C C'} (e : ∀ v, RiemannSurface.Biholomorph (C v).carrier (C' v).carrier)
    (he : ∀ v, IsNodalIso (C v) (C' v) (e v)) x y, s C' (B.map e he x) (B.map e he y) = s C x y
  torusAction : ∀ C w x y, B.torusAction C x = w • x → s C x (B.torusAction C y) = w * s C x y
  tendsto : ∀ {C} {D : ℕ → ∀ v, StableNodalCurve (g v) (n v)}
    {h : ∀ v k, (C v).carrier → (D k v).carrier},
    (∀ v, IsNearLimit (C v) (fun k => D k v) (h v)) → ∀ {x y x₀ y₀}, B.TendsToVector h x x₀ →
      B.TendsToVector h y y₀ → Tendsto (fun k => s (D k) (x k) (y k)) atTop (𝓝 (s C x₀ y₀))

variable (B) in
/-- **Every torus bundle has a metric.** -/
theorem exists_isMetric : ∃ s : ∀ C, B.fibre C →ₗ⋆[ℂ] B.fibre C →ₗ[ℂ] ℂ, B.IsMetric s := by
  choose s h1 h2 h3 using fun i => (B.bundle i).exists_metric
  refine ⟨fun C => LinearMap.mk₂'ₛₗ _ _ (fun x y => ∑ i, s i (C (B.vertex i)) (x i) (y i))
    (fun x x' y => by simp [sum_add_distrib]) (fun c x y => by simp [mul_sum, LinearMap.map_smulₛₗ])
    (fun x y y' => by simp [sum_add_distrib]) (fun c x y => by simp [mul_sum]), fun C x hx => ?_,
    fun {C C'} e he x y => sum_congr rfl fun i _ => h2 i (e (B.vertex i)) (he (B.vertex i)) _ _,
    fun C w x y hx => ?_,
    fun {C D h} H x y x₀ y₀ hx hy => tendsto_finsetSum _ fun i _ => h3 i (H _) (hx i) (hy i)⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    refine sum_pos' (fun j _ => ?_) ⟨i, mem_univ i, h1 i _ _ hi⟩
    obtain hj | hj := eq_or_ne (x j) 0
    · simp [hj]
    · exact (h1 j _ _ hj).le
  · refine Eq.trans (sum_congr rfl fun i _ => ?_) (mul_sum _ _ _).symm
    obtain hi | hi := eq_or_ne (x i) 0
    · simp [hi]
    · have h4 : B.weight i = w := smul_left_injective ℂ hi (congrFun hx i)
      exact ((s i _ (x i)).map_smul (B.weight i) (y i)).trans (by rw [h4, smul_eq_mul])

end FixedMaps.TorusBundle

end GromovWitten
