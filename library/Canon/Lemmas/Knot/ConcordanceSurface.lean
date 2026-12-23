/-
The surface swept by a concordance in a normed space, with an orienting coframe and charts.
-/
import Canon.Knot.Cobordism
import Canon.Knot.Concordance
import Canon.Knot.Complement
import Canon.Lemmas.Knot.Cobordism.Charts
import Canon.Lemmas.Knot.Concordance
import Canon.Lemmas.Knot.Concordance.Perturbation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The surface of a concordance

A concordance `G : ℝ × ℝ → E × ℝ` in a finite-dimensional space sweeps the closed surface
`range G`.  This file gives that surface an orienting pair of fields of linear forms, positive on
(`∂G/∂u`, `∂G/∂t`), and shows that the maps `(u, t) ↦ G (t, u)` are positive parametrizations of
it.  It also lifts smooth maps of the plane into the surface through `G`, so that second
derivatives and local maxima of the height may be read on the parameter plane.

## Main definitions

* `Knot.annulusCoframe G`: the pair of forms.

## Main results

* `Knot.IsConcordance.isPositiveChart_annulus`: the parametrizations.
* `Knot.IsConcordance.exists_contDiffAt_lift`: lifting maps of the plane into the surface.
* `Knot.IsConcordance.injective_fderiv_fderiv_snd_comp`: a non-degenerate height stays
  non-degenerate in every parametrization.
* `Knot.IsConcordance.isLocalMaxOn_snd_range_iff`: local maxima of the height.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- The pair of forms that reads, at a point of the image of `G`, the second and the first
coordinate of a tangent vector through a left inverse of the differential of `G`. -/
def annulusCoframe (G : ℝ × ℝ → E × ℝ) (p : E × ℝ) :
    ((E × ℝ) →L[ℝ] ℝ) × ((E × ℝ) →L[ℝ] ℝ) :=
  if h : ∃ r, G r = p ∧
      ∃ P : E × ℝ →L[ℝ] ℝ × ℝ, P.comp (fderiv ℝ G r) = ContinuousLinearMap.id ℝ (ℝ × ℝ) then
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp h.choose_spec.2.choose,
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp h.choose_spec.2.choose)
  else 0

/-- An injective continuous linear map from the plane has a continuous left inverse. -/
theorem exists_leftInverse_of_injective_plane [FiniteDimensional ℝ E]
    {A : ℝ × ℝ →L[ℝ] E × ℝ} (hA : Function.Injective A) :
    ∃ P : E × ℝ →L[ℝ] ℝ × ℝ, P.comp A = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  obtain ⟨P, hP⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hA)
  exact ⟨LinearMap.toContinuousLinearMap P,
    ContinuousLinearMap.ext fun v => LinearMap.congr_fun hP v⟩

/-- The second derivative of a function of the plane with its two arguments exchanged. -/
theorem fderiv_fderiv_comp_swap {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (r v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ fun x => g x.swap) r v w =
      fderiv ℝ (fderiv ℝ g) r.swap v.swap w.swap := by
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ) with hL
  have hg1 : Differentiable ℝ g := hg.differentiable (by simp)
  have hg2 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hd : fderiv ℝ (fun x => g x.swap) = fun x => (fderiv ℝ g (L x)).comp L :=
    funext fun x => ((hg1 (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  have h : HasFDerivAt (fun x => fderiv ℝ g (L x)) ((fderiv ℝ (fderiv ℝ g) (L r)).comp L) r :=
    (hg2 (L r)).hasFDerivAt.comp r L.hasFDerivAt
  rw [hd, fderiv_clm_comp h.differentiableAt (differentiableAt_const L), h.fderiv,
    (hasFDerivAt_const L r).fderiv]
  simp [hL, Prod.swap]

namespace IsConcordance

variable [FiniteDimensional ℝ E] {k₀ k₁ : Link 𝓘(ℝ, E) E 1} {G : ℝ × ℝ → E × ℝ}

omit [FiniteDimensional ℝ E] in
/-- Two parameters of one point of a concordance carry the same differential. -/
theorem fderiv_eq_of_apply_eq (h : IsConcordance k₀ k₁ G) {r r' : ℝ × ℝ} (he : G r' = G r) :
    fderiv ℝ G r' = fderiv ℝ G r := by
  obtain ⟨-, hper, -, -, -, hinj, -⟩ := h
  obtain ⟨hu, k, hk⟩ := hinj r'.1 r.1 r'.2 r.2 he
  have hdeck : r' = r + deck k := by
    ext
    · simp [deck]
      linarith
    · simp [deck, hu]
  rw [hdeck]
  exact fderiv_add_deck_of_forall (fun p => by
    have := hper p.1 p.2
    simpa [deck, Prod.add_def] using this) r k

/-- The coframe takes the value `1` on the two partial derivatives, height parameter first. -/
theorem wedge_annulusCoframe (h : IsConcordance k₀ k₁ G) (r : ℝ × ℝ) :
    wedge (annulusCoframe G (G r)) (fderiv ℝ G r (0, 1)) (fderiv ℝ G r (1, 0)) = 1 := by
  have hex : ∃ r', G r' = G r ∧
      ∃ P : E × ℝ →L[ℝ] ℝ × ℝ, P.comp (fderiv ℝ G r') = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    ⟨r, rfl, exists_leftInverse_of_injective_plane ((isConcordance_iff_fderiv.1 h).2.2.2.2.2.2 r)⟩
  have hd := h.fderiv_eq_of_apply_eq hex.choose_spec.1
  have hP : ∀ v, hex.choose_spec.2.choose (fderiv ℝ G r v) = v := fun v => by
    rw [← DFunLike.congr_fun hd v]
    exact DFunLike.congr_fun hex.choose_spec.2.choose_spec v
  have h1 := hP (0, 1)
  have h2 := hP (1, 0)
  rw [annulusCoframe, dif_pos hex]
  simp [wedge, h1, h2]

omit [FiniteDimensional ℝ E] in
/-- The induced map of the cylinder is a closed embedding. -/
theorem isClosedEmbedding_descent' (h : IsConcordance k₀ k₁ G) :
    Topology.IsClosedEmbedding (Annulus.descent G) := by
  obtain ⟨hs, hp, ⟨ε₀, hε₀, h0⟩, ⟨ε₁, hε₁, h1⟩, -, hi, -⟩ := h
  refine Annulus.isClosedEmbedding_descent (Annulus.contMDiff_descent hs hp).continuous
    (Annulus.descent_injective hi) (fun t u hu => ?_) fun t u hu => ?_
  · rw [h0 t u (by linarith)]
  · rw [h1 t u (by linarith)]

omit [FiniteDimensional ℝ E] in
/-- A concordance is continuous and maps open sets of parameters onto relatively open parts of
its surface. -/
theorem exists_isOpen_image_range (h : IsConcordance k₀ k₁ G) {V : Set (ℝ × ℝ)} (hV : IsOpen V) :
    ∃ U : Set (E × ℝ), IsOpen U ∧ G '' V = Set.range G ∩ U := by
  have hW : IsOpen (Prod.map Circle.exp id '' V : Set (Circle × ℝ)) :=
    (isLocalHomeomorph_circleExp.isOpenMap.prodMap IsOpenMap.id) V hV
  have hd : ∀ r : ℝ × ℝ, Annulus.descent G (Prod.map Circle.exp id r) = G r := fun r =>
    Annulus.descent_exp h.2.1 r.1 r.2
  obtain ⟨U, hU, hUeq⟩ :=
    h.isClosedEmbedding_descent'.isEmbedding.isInducing.isOpen_iff.1 hW
  refine ⟨U, hU, ?_⟩
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨⟨r, rfl⟩, ?_⟩
    rw [← hd r, ← Set.mem_preimage, hUeq]
    exact ⟨r, hr, rfl⟩
  · rintro ⟨⟨r, rfl⟩, hy⟩
    have : Prod.map Circle.exp id r ∈ Annulus.descent G ⁻¹' U := by
      rw [Set.mem_preimage, hd r]
      exact hy
    rw [hUeq] at this
    obtain ⟨r', hr', he⟩ := this
    exact ⟨r', hr', by rw [← hd r', he, hd r]⟩

/-- For parameters in a strip of width at most `2π` the map `(u, t) ↦ G (t, u)` is a positive
parametrization of the surface of the concordance. -/
theorem isPositiveChart_annulus (h : IsConcordance k₀ k₁ G) (t₀ : ℝ) :
    IsPositiveChart (Set.range G) (annulusCoframe G)
      (Prod.swap ⁻¹' (Set.Ioo (t₀ - Real.pi) (t₀ + Real.pi) ×ˢ Set.univ)) (G ∘ Prod.swap) := by
  obtain ⟨hsm, -, -, -, -, hinj, -⟩ := isConcordance_iff_fderiv.1 h
  refine isPositiveChart_comp_swap (isOpen_Ioo.prod isOpen_univ) hsm.contDiffOn ?_
    (fun V' _ hV' => h.exists_isOpen_image_range hV') fun q _ => ?_
  · rintro ⟨s, u⟩ ⟨hs, -⟩ ⟨t, v⟩ ⟨ht, -⟩ he
    obtain ⟨hu, k, hk⟩ := hinj s t u v he
    have hk1 : |(k : ℝ)| < 1 := by
      have hlt : |s - t| < 2 * Real.pi := by
        rw [abs_lt]
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
      by_contra hcon
      nlinarith [abs_nonneg (k : ℝ), Real.pi_pos]
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
    rw [hk0] at hk
    simp only [Int.cast_zero, zero_mul] at hk
    ext <;> simp only <;> linarith
  · rw [h.wedge_annulusCoframe q]
    exact one_pos

/-- Every point of the surface lies in one of these parametrizations. -/
theorem exists_isPositiveChart (h : IsConcordance k₀ k₁ G) {p : E × ℝ} (hp : p ∈ Set.range G) :
    ∃ V φ, IsPositiveChart (Set.range G) (annulusCoframe G) V φ ∧ p ∈ φ '' V := by
  obtain ⟨r, rfl⟩ := hp
  refine ⟨_, _, h.isPositiveChart_annulus r.1, r.swap, ⟨?_, trivial⟩, by simp⟩
  constructor <;> simp [Real.pi_pos]

/-- Near and below height `0` the surface is the cylinder over the first knot, near and above
height `1` that over the second, and the coframe is positive there on (upward vector, velocity). -/
theorem exists_surface_ends (h : IsConcordance k₀ k₁ G) :
    ∃ ε > 0, (∀ t < ε, (∀ x, (x, t) ∈ Set.range G ↔ x ∈ k₀.carrier) ∧
      ∀ s, 0 < wedge (annulusCoframe G (k₀ 0 s, t)) (0, 1) (deriv (k₀ 0) s, 0)) ∧
      ∀ t > 1 - ε, (∀ x, (x, t) ∈ Set.range G ↔ x ∈ k₁.carrier) ∧
        ∀ s, 0 < wedge (annulusCoframe G (k₁ 0 s, t)) (0, 1) (deriv (k₁ 0) s, 0) := by
  obtain ⟨hsm, hper, ⟨ε₀, hε₀, h0⟩, ⟨ε₁, hε₁, h1⟩, hmem, -, -⟩ := isConcordance_iff_fderiv.1 h
  have hg : Continuous fun q : ℝ × ℝ => (G q).2 := hsm.continuous.snd
  -- away from the two ends the height is bounded away from `0` and from `1`
  have hbound : ∃ δ > 0, ∀ t, ∀ u ∈ Set.Icc (min ε₀ 1 / 2) (1 - min ε₁ 1 / 2),
      δ ≤ (G (t, u)).2 ∧ (G (t, u)).2 ≤ 1 - δ := by
    set B : Set (ℝ × ℝ) :=
      Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (min ε₀ 1 / 2) (1 - min ε₁ 1 / 2) with hB
    have hpos : ∀ q ∈ B, (0 : ℝ) < min (G q).2 (1 - (G q).2) := by
      intro q hq
      have ha : 0 < q.2 := lt_of_lt_of_le (half_pos (lt_min hε₀ one_pos)) hq.2.1
      have hb : q.2 < 1 := by linarith [hq.2.2, half_pos (lt_min hε₁ one_pos)]
      obtain ⟨e0, e1⟩ := hmem q.1 q.2 ha hb
      exact lt_min e0 (by linarith)
    obtain ⟨δ, hδ, hδ'⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le'
      (f := fun q => min (G q).2 (1 - (G q).2))
      ((hg.min (continuous_const.sub hg)).continuousOn) (a := 0) hpos
    refine ⟨δ, hδ, fun t u hu => ?_⟩
    obtain ⟨t', ht', he⟩ := h.exists_mem_Ico t u
    have h' := hδ' (t', u) ⟨⟨ht'.1, ht'.2.le⟩, hu⟩
    rw [he]
    exact ⟨h'.trans (min_le_left _ _), by linarith [h'.trans (min_le_right _ _)]⟩
  obtain ⟨δ, hδ, hδ'⟩ := hbound
  have m0 := min_le_left ε₀ 1
  have m0' := min_le_right ε₀ 1
  have m1 := min_le_left ε₁ 1
  have m1' := min_le_right ε₁ 1
  have p0 := lt_min hε₀ one_pos
  have p1 := lt_min hε₁ one_pos
  set η : ℝ := min δ (min (min ε₀ 1) (min ε₁ 1) / 2) with hη
  have hη0 : 0 < η := lt_min hδ (half_pos (lt_min p0 p1))
  have e1 : η ≤ δ := min_le_left _ _
  have e2 : η ≤ min ε₀ 1 / 2 := (min_le_right _ _).trans (by
    linarith [min_le_left (min ε₀ 1) (min ε₁ 1)])
  have e3 : η ≤ min ε₁ 1 / 2 := (min_le_right _ _).trans (by
    linarith [min_le_right (min ε₀ 1) (min ε₁ 1)])
  refine ⟨η, hη0, fun t ht => ⟨fun x => ?_, fun s => ?_⟩,
    fun t ht => ⟨fun x => ?_, fun s => ?_⟩⟩
  · constructor
    · rintro ⟨⟨s, u⟩, he⟩
      have hu : u < ε₀ := by
        by_contra hcon
        rw [not_lt] at hcon
        have hu2 : (G (s, u)).2 = t := congrArg Prod.snd he
        rcases le_or_gt u (1 - min ε₁ 1 / 2) with hle | hgt
        · linarith [(hδ' s u ⟨by linarith, hle⟩).1]
        · rw [h1 s u (by linarith)] at hu2
          linarith
      rw [h0 s u hu] at he
      exact Set.mem_iUnion.2 ⟨0, s, congrArg Prod.fst he⟩
    · intro hx
      obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hx
      rw [Subsingleton.elim i 0]
      exact ⟨(s, t), h0 s t (by linarith)⟩
  · have hlt : t < ε₀ := by linarith
    have hev : G =ᶠ[𝓝 (s, t)] fun q : ℝ × ℝ => (k₀ 0 q.1, q.2) := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hlt] with q hq
      exact h0 q.1 q.2 hq
    have h' := h.wedge_annulusCoframe (s, t)
    rw [hev.fderiv_eq, k₀.fderiv_cylinderMap_fst, k₀.fderiv_cylinderMap_snd, h0 s t hlt] at h'
    linarith
  · constructor
    · rintro ⟨⟨s, u⟩, he⟩
      have hu : 1 - ε₁ < u := by
        by_contra hcon
        rw [not_lt] at hcon
        have hu2 : (G (s, u)).2 = t := congrArg Prod.snd he
        rcases le_or_gt (min ε₀ 1 / 2) u with hle | hgt
        · linarith [(hδ' s u ⟨hle, by linarith⟩).2]
        · rw [h0 s u (by linarith)] at hu2
          linarith
      rw [h1 s u hu] at he
      exact Set.mem_iUnion.2 ⟨0, s, congrArg Prod.fst he⟩
    · intro hx
      obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hx
      rw [Subsingleton.elim i 0]
      exact ⟨(s, t), h1 s t (by linarith)⟩
  · have hlt : 1 - ε₁ < t := by linarith
    have hev : G =ᶠ[𝓝 (s, t)] fun q : ℝ × ℝ => (k₁ 0 q.1, q.2) := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hlt] with q hq
      exact h1 q.1 q.2 hq
    have h' := h.wedge_annulusCoframe (s, t)
    rw [hev.fderiv_eq, k₁.fderiv_cylinderMap_fst, k₁.fderiv_cylinderMap_snd, h1 s t hlt] at h'
    linarith

omit [FiniteDimensional ℝ E] in
/-- A point of the surface has height in `[0, 1]` exactly when its parameter has. -/
theorem snd_mem_Icc_iff (h : IsConcordance k₀ k₁ G) (r : ℝ × ℝ) :
    (G r).2 ∈ Set.Icc (0 : ℝ) 1 ↔ r.2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hg := h.isAnnulusHeight
  obtain ⟨-, -, ⟨ε₀, hε₀, h0⟩, ⟨ε₁, hε₁, h1⟩, hmem, -, -⟩ := h
  constructor
  · intro hr
    constructor
    · by_contra hlt
      rw [not_le] at hlt
      rw [h0 r.1 r.2 (by linarith)] at hr
      linarith [hr.1]
    · by_contra hlt
      rw [not_le] at hlt
      rw [h1 r.1 r.2 (by linarith)] at hr
      linarith [hr.2]
  · intro hr
    rcases eq_or_lt_of_le hr.1 with e | e
    · rw [(hg.apply_eq_zero_iff r).2 e.symm]
      simp
    rcases eq_or_lt_of_le hr.2 with e' | e'
    · rw [(hg.apply_eq_one_iff r).2 e']
      simp
    exact ⟨(hmem r.1 r.2 e e').1.le, (hmem r.1 r.2 e e').2.le⟩

omit [FiniteDimensional ℝ E] in
/-- The part of the surface between the heights `0` and `1` is an annulus. -/
theorem nonempty_homeomorph_slab (h : IsConcordance k₀ k₁ G) :
    Nonempty (Circle × unitInterval ≃ₜ ↥(Set.range G ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1})) := by
  have hce := h.isClosedEmbedding_descent'
  have hd : ∀ r : ℝ × ℝ, Annulus.descent G (Circle.exp r.1, r.2) = G r := fun r =>
    Annulus.descent_exp h.2.1 r.1 r.2
  have hf : Topology.IsEmbedding
      fun q : Circle × unitInterval => Annulus.descent G (q.1, (q.2 : ℝ)) :=
    hce.isEmbedding.comp (Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal)
  refine ⟨hf.toHomeomorph.trans (Homeomorph.setCongr ?_)⟩
  ext p
  constructor
  · rintro ⟨⟨z, u⟩, rfl⟩
    exact ⟨⟨_, rfl⟩, (h.snd_mem_Icc_iff _).2 u.2⟩
  · rintro ⟨⟨r, rfl⟩, hr⟩
    exact ⟨(Circle.exp r.1, ⟨r.2, (h.snd_mem_Icc_iff r).1 hr⟩), hd r⟩

omit [FiniteDimensional ℝ E] in
/-- The part of the surface between the heights `0` and `1` is compact. -/
theorem isCompact_slab (h : IsConcordance k₀ k₁ G) :
    IsCompact (Set.range G ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_slab
  exact isCompact_iff_compactSpace.2 e.compactSpace

/-- A smooth map of the plane into the surface lifts smoothly through the concordance near each
point. -/
theorem exists_contDiffAt_lift (h : IsConcordance k₀ k₁ G) {Φ : ℝ × ℝ → E × ℝ} {q r : ℝ × ℝ}
    (hΦ : ContDiffAt ℝ ∞ Φ q) (hS : ∀ᶠ x in 𝓝 q, Φ x ∈ Set.range G) (hr : Φ q = G r) :
    ∃ ψ : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ ψ q ∧ ψ q = r ∧ Φ =ᶠ[𝓝 q] G ∘ ψ := by
  obtain ⟨hsm, -, -, -, -, -, hd⟩ := isConcordance_iff_fderiv.1 h
  obtain ⟨P, hP⟩ := exists_leftInverse_of_injective_plane (hd r)
  have hg : ContDiffAt ℝ ∞ (P ∘ G) r := P.contDiff.contDiffAt.comp r hsm.contDiffAt
  have hg' : HasFDerivAt (P ∘ G)
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)) r := by
    have h1 : HasFDerivAt (P ∘ G) (P.comp (fderiv ℝ G r)) r :=
      P.hasFDerivAt.comp r (hsm.differentiable (by simp)).differentiableAt.hasFDerivAt
    rwa [hP] at h1
  set e := hg.toOpenPartialHomeomorph (P ∘ G) hg' (by simp) with he
  have hcoe : ∀ x, e x = P (G x) := fun x => rfl
  have hmem : r ∈ e.source := hg.mem_toOpenPartialHomeomorph_source hg' (by simp)
  have hinv : ContDiffAt ℝ ∞ e.symm (P (G r)) := hg.to_localInverse hg' (by simp)
  obtain ⟨U, hU, hUeq⟩ := h.exists_isOpen_image_range e.open_source
  have hqU : Φ q ∈ U := by
    have hin : G r ∈ G '' e.source := ⟨r, hmem, rfl⟩
    rw [hUeq, ← hr] at hin
    exact hin.2
  refine ⟨fun x => e.symm (P (Φ x)), ?_, ?_, ?_⟩
  · refine ContDiffAt.comp q ?_ (P.contDiff.contDiffAt.comp q hΦ)
    show ContDiffAt ℝ ∞ e.symm (P (Φ q))
    rw [hr]
    exact hinv
  · show e.symm (P (Φ q)) = r
    rw [hr, ← hcoe, e.left_inv hmem]
  · filter_upwards [hΦ.continuousAt.preimage_mem_nhds (hU.mem_nhds hqU), hS] with x hxU hxS
    have hin : Φ x ∈ G '' e.source := by
      rw [hUeq]
      exact ⟨hxS, hxU⟩
    obtain ⟨w, hw, hwx⟩ := hin
    show Φ x = G (e.symm (P (Φ x)))
    rw [← hwx, ← hcoe, e.left_inv hw]

/-- A critical point of the height read in an immersed parametrization of the surface comes from
a critical point on the parameter plane, and the two second derivatives correspond under an
invertible linear map. -/
theorem exists_hessian_eq (h : IsConcordance k₀ k₁ G)
    {Φ : ℝ × ℝ → E × ℝ} {q : ℝ × ℝ} (hΦ : ContDiffAt ℝ ∞ Φ q)
    (hS : ∀ᶠ x in 𝓝 q, Φ x ∈ Set.range G) (hinj : Function.Injective (fderiv ℝ Φ q))
    (hcrit : fderiv ℝ (fun x => (Φ x).2) q = 0) :
    ∃ (r : ℝ × ℝ) (A : ℝ × ℝ →L[ℝ] ℝ × ℝ), G r = Φ q ∧ Function.Bijective A ∧
      fderiv ℝ (fun p => (G p).2) r = 0 ∧ ∀ v w, fderiv ℝ (fderiv ℝ fun x => (Φ x).2) q v w =
        fderiv ℝ (fderiv ℝ fun p => (G p).2) r (A v) (A w) := by
  obtain ⟨r, hr⟩ := hS.self_of_nhds
  obtain ⟨ψ, hψ, hψq, hev⟩ := h.exists_contDiffAt_lift hΦ hS hr.symm
  have hsm : ContDiff ℝ ∞ G := (isConcordance_iff_fderiv.1 h).1
  set g : ℝ × ℝ → ℝ := fun p => (G p).2 with hg_def
  have hg : ContDiff ℝ ∞ g := contDiff_snd.comp hsm
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  set A := fderiv ℝ ψ q with hA
  have hψd : DifferentiableAt ℝ ψ q := hψ.differentiableAt (by simp)
  -- the change of parameters has an invertible differential
  have hΦd : fderiv ℝ Φ q = (fderiv ℝ G r).comp A := by
    rw [hev.fderiv_eq, fderiv_comp q (hsm.differentiable (by simp) _) hψd, hψq]
  have hAinj : Function.Injective A := fun v w hvw => hinj (by
    rw [hΦd]
    simp [hvw])
  have hAsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hAinj
  have hev' : (fun x => (Φ x).2) =ᶠ[𝓝 q] fun x => g (ψ x) := by
    filter_upwards [hev] with x hx
    simp [hg_def, hx]
  have h1 : fderiv ℝ (fun x => (Φ x).2) q = (fderiv ℝ g r).comp A := by
    rw [hev'.fderiv_eq, ← hψq]
    exact fderiv_comp q (hgd _) hψd
  have hgr : fderiv ℝ g r = 0 := by
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := hAsurj w
    have := DFunLike.congr_fun (h1.symm.trans hcrit) v
    simpa using this
  -- the chain rule for the second derivative at a critical point
  have hev2 : fderiv ℝ (fun x => (Φ x).2) =ᶠ[𝓝 q]
      fun x => (fderiv ℝ g (ψ x)).comp (fderiv ℝ ψ x) := by
    refine hev'.fderiv.trans ?_
    filter_upwards [(hψ.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).eventually (by simp)]
      with x hx
    exact fderiv_comp x (hgd _) (hx.differentiableAt (by simp))
  have hc : DifferentiableAt ℝ (fun x => fderiv ℝ g (ψ x)) q :=
    (((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) _).comp q hψd
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) q :=
    (hψ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hc' : fderiv ℝ (fun x => fderiv ℝ g (ψ x)) q =
      (fderiv ℝ (fderiv ℝ g) r).comp A := by
    rw [← hψq]
    exact fderiv_comp q (((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) _) hψd
  have hH : ∀ v w, fderiv ℝ (fderiv ℝ fun x => (Φ x).2) q v w =
      fderiv ℝ (fderiv ℝ g) r (A v) (A w) := by
    intro v w
    rw [hev2.fderiv_eq, fderiv_clm_comp hc hd, hc', hψq, hgr]
    simp [hA]
  exact ⟨r, A, hr, ⟨hAinj, hAsurj⟩, hgr, hH⟩

/-- If every critical point of the height of a concordance is non-degenerate, then so is every
critical point of the height read in any immersed parametrization of its surface. -/
theorem injective_fderiv_fderiv_snd_comp (h : IsConcordance k₀ k₁ G)
    (hnd : ∀ r, fderiv ℝ (fun p => (G p).2) r = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ fun p => (G p).2) r))
    {Φ : ℝ × ℝ → E × ℝ} {q : ℝ × ℝ} (hΦ : ContDiffAt ℝ ∞ Φ q)
    (hS : ∀ᶠ x in 𝓝 q, Φ x ∈ Set.range G) (hinj : Function.Injective (fderiv ℝ Φ q))
    (hcrit : fderiv ℝ (fun x => (Φ x).2) q = 0) :
    Function.Injective (fderiv ℝ (fderiv ℝ fun x => (Φ x).2) q) := by
  obtain ⟨r, A, -, hA, hr, hH⟩ := h.exists_hessian_eq hΦ hS hinj hcrit
  intro v v' hvv'
  apply hA.1
  apply hnd r hr
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨u, rfl⟩ := hA.2 w
  rw [← hH, ← hH, hvv']


omit [FiniteDimensional ℝ E] in
/-- The height has a local maximum on the surface at `G r` exactly when it has one at `r` on the
parameter plane. -/
theorem isLocalMaxOn_snd_range_iff (h : IsConcordance k₀ k₁ G) (r : ℝ × ℝ) :
    IsLocalMaxOn Prod.snd (Set.range G) (G r) ↔ IsLocalMax (fun p => (G p).2) r := by
  have hc : Continuous G := (isConcordance_iff_fderiv.1 h).1.continuous
  constructor
  · intro hmax
    have ht : Tendsto G (𝓝 r) (𝓝[Set.range G] (G r)) :=
      tendsto_nhdsWithin_iff.2 ⟨hc.tendsto r, Eventually.of_forall fun x => ⟨x, rfl⟩⟩
    exact ht.eventually hmax
  · intro hmax
    obtain ⟨N, hN, hNo, hrN⟩ := eventually_nhds_iff.1 hmax
    obtain ⟨U, hU, hUeq⟩ := h.exists_isOpen_image_range hNo
    have hrU : G r ∈ U := by
      have hin : G r ∈ G '' N := ⟨r, hrN, rfl⟩
      rw [hUeq] at hin
      exact hin.2
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [hU.mem_nhds hrU] with y hyU hyS
    have hin : y ∈ G '' N := by
      rw [hUeq]
      exact ⟨hyS, hyU⟩
    obtain ⟨w, hw, rfl⟩ := hin
    exact hN w hw

end IsConcordance

end Knot

end
