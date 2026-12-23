/-
Insertions on a half of a manifold with a long neck, carried to the manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfForms
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Gauge
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.InsertionImage
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Span

/-!
# Insertions on halves

Insertions on a half of a manifold with a long neck, whose paths run before a time of the neck, are
carried to the manifold if the neck is long.  The insertions on both halves are put together.

## Main definitions

* `FurtherProofs.PropertyP.PathSystem.map`: the images of paths.
* `FurtherProofs.PropertyP.extendHalf`: functions on a half, cut off and extended by zero.
* `FurtherProofs.PropertyP.Insertions.map`: the images of insertions.
* `FurtherProofs.PropertyP.Insertions.sum`: two families of insertions together.

## Main results

* `FurtherProofs.PropertyP.Insertions.IsAdmissible.map`: the images are admissible.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : L) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] {q : G → ℍ[ℝ]}
  {j : OpenPartialHomeomorph L M}

namespace PathSystem

variable {x₀ : L}

/-- The images of paths under an identification. -/
def map (γ : PathSystem e' G x₀) (hj : IsFrameIdentification e' e j)
    (hg : ∀ (g : G), ∀ x ∈ j.source, j (g • x) = g • j x) (hs : γ.source ⊆ j.source)
    (hγ : γ.RunsIn j.source) : PathSystem e G (j x₀) where
  source := j '' γ.source
  element := γ.element
  point p := j (γ.point (p.1, j.symm p.2))
  velocity k p := γ.velocity k (p.1, j.symm p.2)
  isOpen_source := j.isOpen_image_of_subset_source γ.isOpen_source hs
  contMDiffOn_point := by
    refine hj.contMDiffOn.comp (γ.contMDiffOn_point.comp (contMDiffOn_fst.prodMk
      (hj.contMDiffOn_symm.comp contMDiffOn_snd ?_)) ?_) ?_
    all_goals
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
    · exact j.map_source (hs hx)
    · exact ⟨mem_univ _, (congrArg (· ∈ γ.source) (j.left_inv (hs hx))).mpr hx⟩
    · exact (congrArg (fun y => γ.point (s, y) ∈ j.source) (j.left_inv (hs hx))).mpr (hγ x hx s)
  contMDiffOn_velocity k := by
    refine (γ.contMDiffOn_velocity k).comp (contMDiffOn_fst.prodMk
      (hj.contMDiffOn_symm.comp contMDiffOn_snd ?_)) ?_
    all_goals
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
    · exact j.map_source (hs hx)
    · exact ⟨mem_univ _, (congrArg (· ∈ γ.source) (j.left_inv (hs hx))).mpr hx⟩
  hasVelocityAt := by
    rintro _ ⟨x, hx, rfl⟩ s
    simp only [j.left_inv (hs hx)]
    have h1 := (hj.mdifferentiableAt (hγ x hx s)).hasMFDerivAt.comp s (γ.hasVelocityAt hx s)
    refine h1.congr_mfderiv (ContinuousLinearMap.ext fun r : ℝ => ?_)
    show mfderiv I I j (γ.point (s, x)) (r • ∑ i, γ.velocity i (s, x) • e' i (γ.point (s, x))) =
      r • ∑ i, γ.velocity i (s, x) • e i (j (γ.point (s, x)))
    rw [map_smul, map_sum]
    simp only [map_smul, hj.mfderiv_eq _ (hγ x hx s)]
  point_zero := by
    rintro _ ⟨x, hx, rfl⟩
    rw [j.left_inv (hs hx), γ.point_zero hx]
  point_one := by
    rintro _ ⟨x, hx, rfl⟩
    rw [j.left_inv (hs hx), γ.point_one hx, hg _ _ (hs hx)]

theorem isImage_map (γ : PathSystem e' G x₀) (hj : IsFrameIdentification e' e j)
    (hg : ∀ (g : G), ∀ x ∈ j.source, j (g • x) = g • j x) (hs : γ.source ⊆ j.source)
    (hγ : γ.RunsIn j.source) : γ.IsImage j (γ.map hj hg hs hγ) where
  element_eq := rfl
  point_eq hx s := congrArg (fun y => j (γ.point (s, y))) (j.left_inv (hs hx))
  velocity_eq hx k s := congrArg (fun y => γ.velocity k (s, y)) (j.left_inv (hs hx))

end PathSystem

section Extension

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : L → V} {s : L → ℝ} {σ : M → ℝ}
  {T c : ℝ} {x : L}

/-- A function on a half, cut off before the end of the neck and extended by zero. -/
def extendHalf (j : OpenPartialHomeomorph L M) (s : L → ℝ) (c : ℝ) (f : L → V) : M → V :=
  j.target.indicator fun y => halfCut (s (j.symm y) - c) • f (j.symm y)

theorem extendHalf_eq (hx : x ∈ j.source) (hc : s x ≤ c + 1) : extendHalf j s c f (j x) = f x := by
  rw [extendHalf, indicator_of_mem (j.map_source hx), j.left_inv hx, halfCut_eq_one (by linarith),
    one_smul]

/-- Points on the other side of the middle of the neck. -/
private theorem extendHalf_eq_zero_of_lt (h : IsNeckHalf G e' e j s σ T) {y : M}
    (hy : c + 3 / 2 - T ≤ σ y) : extendHalf j s c f y = 0 := by
  by_cases hyt : y ∈ j.target
  · have h1 : s (j.symm y) < 2 * T := by simpa [h.source_eq] using j.map_target hyt
    have h2 := h.apply_eq _ h1
    rw [j.right_inv hyt] at h2
    rw [extendHalf, indicator_of_mem hyt, halfCut_eq_zero (by linarith), zero_smul]
  · exact indicator_of_notMem hyt _

/-- The support of a function which is extended by zero. -/
theorem tsupport_extendHalf_subset (h : IsNeckHalf G e' e j s σ T) (hσ : Continuous σ)
    (hc : c + 3 / 2 < 2 * T) : tsupport (extendHalf j s c f) ⊆ j '' tsupport f := by
  intro y hy
  have h1 : σ y ≤ c + 3 / 2 - T :=
    closure_minimal (s := Function.support (extendHalf j s c f)) (fun z hz => le_of_not_ge fun h1 =>
      hz (extendHalf_eq_zero_of_lt h h1)) (isClosed_le hσ continuous_const) hy
  have h2 : y ∈ j.target := by
    rw [h.target_eq]
    show σ y < T
    linarith
  refine ⟨j.symm y, mem_closure_of_frequently_of_tendsto (b := 𝓝 y) ?_ (j.continuousAt_symm h2),
    j.right_inv h2⟩
  refine (mem_closure_iff_frequently.1 hy).mono fun z hz h3 => hz ?_
  by_cases hzt : z ∈ j.target
  · rw [extendHalf, indicator_of_mem hzt, h3, smul_zero]
  · exact indicator_of_notMem hzt _

/-- **Functions which are extended by zero** are smooth. -/
theorem contMDiff_extendHalf (h : IsNeckHalf G e' e j s σ T) (hs : IsNeckTimeFunction G e' s)
    (hσ : Continuous σ) (hc : c + 3 / 2 < 2 * T) (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    ContMDiff I 𝓘(ℝ, V) ∞ (extendHalf j s c f) := by
  intro y
  by_cases hy : y ∈ j.target
  · have h1 : ContMDiff I 𝓘(ℝ, V) ∞ fun x => halfCut (s x - c) • f x :=
      (contDiff_halfCut.comp_contMDiff (hs.contMDiff.sub contMDiff_const)).smul hf
    refine (h1.contMDiffAt.comp y (h.identification.contMDiffOn_symm.contMDiffAt
      (j.open_target.mem_nhds hy))).congr_of_eventuallyEq ?_
    filter_upwards [j.open_target.mem_nhds hy] with z hz using indicator_of_mem hz _
  · have h1 : T ≤ σ y := by
      rw [h.target_eq] at hy
      exact not_lt.1 hy
    refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hσ).mem_nhds (show c + 3 / 2 - T < σ y by
      linarith)] with z hz using extendHalf_eq_zero_of_lt h (le_of_lt hz)

/-- The part before a time of the neck belongs to the half. -/
theorem IsNeckHalf.setOf_le_subset (h : IsNeckHalf G e' e j s σ T) (hc : c + 3 / 2 < 2 * T) :
    {x | s x ≤ c + 1} ⊆ j.source := fun x (hx : s x ≤ c + 1) => by
  rw [h.source_eq]
  show s x < 2 * T
  linarith

/-- Paths which run before a time of the neck start from points of the half. -/
theorem IsNeckHalf.source_subset (h : IsNeckHalf G e' e j s σ T) (hs : IsNeckTimeFunction G e' s)
    (hc : c + 3 / 2 < 2 * T) {x₀ : L} {γ : PathSystem e' G x₀} (hγ : γ.RunsIn {x | s x ≤ c + 1}) :
    γ.source ⊆ j.source := fun x hx => by
  have h1 : s (γ.point (1, x)) ≤ c + 1 := hγ x hx 1
  rw [γ.point_one hx, hs.smul] at h1
  exact h.setOf_le_subset hc h1

end Extension

namespace Insertions

variable {ι ι' κ Φ : Type*}

/-- Two families of insertions together. -/
def sum (C : Insertions e G ι κ Φ) (C' : Insertions e G ι' κ Φ) : Insertions e G (ι ⊕ ι') κ Φ where
  base := Sum.elim C.base C'.base
  path := Sum.rec C.path C'.path
  region := Sum.elim C.region C'.region
  domain := Sum.elim C.domain C'.domain
  weight := Sum.elim C.weight C'.weight
  place := Sum.elim C.place C'.place

theorem IsImage.sum_left {C : Insertions e' G ι κ Φ} {C₁ : Insertions e G ι κ Φ} {i : L → M}
    (h : C.IsImage i id C₁) (C₂ : Insertions e G ι' κ Φ) : C.IsImage i .inl (C₁.sum C₂) :=
  ⟨h.path, h.weight_eq, h.place_eq, h.region_eq, h.domain_eq⟩

theorem IsImage.sum_right {C : Insertions e' G ι' κ Φ} {C₂ : Insertions e G ι' κ Φ} {i : L → M}
    (h : C.IsImage i id C₂) (C₁ : Insertions e G ι κ Φ) : C.IsImage i .inr (C₁.sum C₂) :=
  ⟨h.path, h.weight_eq, h.place_eq, h.region_eq, h.domain_eq⟩

variable [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {s : L → ℝ} {σ : M → ℝ} {T c : ℝ}

section Map

variable (C : Insertions e' G ι κ Φ) (h : IsNeckHalf G e' e j s σ T)
  (hs : IsNeckTimeFunction G e' s) (hc : c + 3 / 2 < 2 * T)
  (hC : ∀ a k, (C.path a k).RunsIn {x | s x ≤ c + 1})

/-- The images of insertions on a half. -/
def map : Insertions e G ι κ Φ where
  base a := j (C.base a)
  path a k := (C.path a k).map h.identification
    (fun g x hx => h.map_smul g x (h.source_eq.subset hx)) (h.source_subset hs hc (hC a k))
    fun x hx t => h.setOf_le_subset hc (hC a k x hx t)
  region a := j '' C.region a
  domain a := j '' C.domain a
  weight a k := extendHalf j s c (C.weight a k)
  place a := extendHalf j s c (C.place a)

theorem isImage_map (hr : ∀ a, C.region a ⊆ {x | s x ≤ c + 1}) :
    C.IsImage j id (C.map h hs hc hC) where
  path a k := (C.path a k).isImage_map h.identification
    (fun g x hx => h.map_smul g x (h.source_eq.subset hx)) (h.source_subset hs hc (hC a k))
    fun x hx t => h.setOf_le_subset hc (hC a k x hx t)
  weight_eq a _ _ hx := extendHalf_eq (h.setOf_le_subset hc (hr a hx)) (hr a hx)
  place_eq a _ hx := extendHalf_eq (h.setOf_le_subset hc (hr a hx)) (hr a hx)
  region_eq _ := rfl
  domain_eq _ := rfl

end Map

section Admissible

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ L] [MeasurableSpace L] [BorelSpace L]
  {P : Perturbation (I := I) e q} {P' : Perturbation (I := I) e' q} {C : Insertions e' G ι κ Φ}

theorem IsAdmissible.sum {C₁ : Insertions e G ι κ Φ} {C₂ : Insertions e G ι' κ Φ}
    (h₁ : C₁.IsAdmissible P) (h₂ : C₂.IsAdmissible P) : (C₁.sum C₂).IsAdmissible P where
  isOpen_region := Sum.rec h₁.isOpen_region h₂.isOpen_region
  isOpen_domain := Sum.rec h₁.isOpen_domain h₂.isOpen_domain
  domain_subset := Sum.rec h₁.domain_subset h₂.domain_subset
  disjoint_support := Sum.rec h₁.disjoint_support h₂.disjoint_support
  isTransportWeight := Sum.rec h₁.isTransportWeight h₂.isTransportWeight
  point_mem := Sum.rec (fun i => h₁.point_mem i) fun i => h₂.point_mem i
  contMDiff_place := Sum.rec h₁.contMDiff_place h₂.contMDiff_place

/-- **Insertions on a half are admissible** on the manifold. -/
theorem IsAdmissible.map (hCP : C.IsAdmissible P') (h : IsNeckHalf G e' e j s σ T)
    (hs : IsNeckTimeFunction G e' s) (hσ : Continuous σ) (hc : c + 3 / 2 < 2 * T)
    (hC : ∀ a k, (C.path a k).RunsIn {x | s x ≤ c + 1}) (hr : ∀ a, C.region a ⊆ {x | s x ≤ c + 1})
    (hP : ∀ a, ∀ x ∈ C.region a, j x ∉ P.support) :
    (C.map h hs hc hC).IsAdmissible P where
  isOpen_region a := j.isOpen_image_of_subset_source (hCP.isOpen_region a)
    ((hr a).trans (h.setOf_le_subset hc))
  isOpen_domain a := j.isOpen_image_of_subset_source (hCP.isOpen_domain a)
    ((hCP.domain_subset a).trans ((hr a).trans (h.setOf_le_subset hc)))
  domain_subset a := image_mono (hCP.domain_subset a)
  disjoint_support a := disjoint_left.2 (by
    rintro _ ⟨x, hx, rfl⟩
    exact hP a x hx)
  isTransportWeight a :=
    ⟨fun k => contMDiff_extendHalf h hs hσ hc ((hCP.isTransportWeight a).contMDiff k), fun k =>
      (tsupport_extendHalf_subset h hσ hc).trans
        (image_mono ((hCP.isTransportWeight a).tsupport_subset k))⟩
  point_mem a k x hx hxw t ht := by
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, hxy⟩ := tsupport_extendHalf_subset h hσ hc hxw
    have h1 : y ∈ j.source := h.source_subset hs hc (hC a k)
      ((hCP.isTransportWeight a).tsupport_subset k hy)
    have h2 : x ∈ j.source := h.setOf_le_subset hc (hr a hx)
    obtain rfl := j.injOn h1 h2 hxy
    exact ⟨_, hCP.point_mem a k hx hy t ht,
      (congrArg (fun z => j ((C.path a k).point (t, z))) (j.left_inv h1)).symm⟩
  contMDiff_place a := contMDiff_extendHalf h hs hσ hc (hCP.contMDiff_place a)

end Admissible

end Insertions

end FurtherProofs.PropertyP
