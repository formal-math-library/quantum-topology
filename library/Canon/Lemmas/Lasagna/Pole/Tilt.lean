/-
Cobordisms tilted so that all their slices are covered by curves.
-/
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Knot.TranslationFamily
import Canon.Lemmas.Lasagna.Pole.Image
import Canon.Lemmas.Lasagna.Pole.LevelPath
import Canon.Lemmas.Lasagna.Pole.ThinSlab
import Canon.Lemmas.Lasagna.Pole.TiltCritical
import Canon.Lemmas.Manifold.InverseDiffeomorph

/-!
# Tilted cobordisms and paths of poles

A link cobordism is isotopic, by moving its points vertically only, to one whose slices are
covered by countably many curves and whose regular levels fill all but countably many heights.
So the vertical lines that it misses stay missed, and from each such line a path to the pole of
the sphere avoids all slices of some slab about each height.

* `Lasagna.Pole.IsRegularLevel S c`: the height has no critical point on the level `c`.
* `Lasagna.Pole.exists_tilted`: the tilt.
* `Lasagna.Pole.exists_slabs_of_missed`: regular cuts and paths from a missed point to the pole.
-/

open Knot MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Lasagna.Pole

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- At the level `c` the height of the cobordism has no critical point. -/
def IsRegularLevel (S : LinkCobordism L₀ L₁) (c : ℝ) : Prop :=
  ∀ V φ, IsPositiveChart S.carrier S.coframe V φ → ∀ q ∈ V, (φ q).2 = c →
    fderiv ℝ (fun r => (φ r).2) q ≠ 0

/-- In a collar some direction of a parametrisation is vertical. -/
theorem exists_vertical {S : LinkCobordism L₀ L₁} {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hφ : IsPositiveChart S.carrier S.coframe V φ)
    {I : Set ℝ} (hI : IsOpen I) {m : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hcol : IsCollarOn S.carrier S.coframe I L) {q : ℝ × ℝ} (hq : q ∈ V) (hqI : (φ q).2 ∈ I) :
    ∃ e, fderiv ℝ φ q e = (0, 1) := by
  obtain ⟨i, s₀, hs⟩ := mem_iUnion.1 (((hcol _ hqI).1 (φ q).1).1 (hφ.mapsTo hq))
  have hch : IsPositiveChart {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ L.carrier} S.coframe
      (Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ I) (fun z : ℝ × ℝ => (L i z.1, z.2)) := by
    refine isPositiveChart_cylinderMap L S.coframe i hI s₀ le_rfl fun τ hτ s => ?_
    rw [(hcol τ hτ).2 i s]
    exact wedge_collarCoframe_pos (L.deriv_ne_zero i s)
  have hξ : IsPositiveChart S.carrier S.coframe (Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ I)
      (fun z : ℝ × ℝ => (L i z.1, z.2)) := by
    refine hch.of_inter_eq (U₀ := {p | p.2 ∈ I}) (hI.preimage continuous_snd) ?_
      (fun z hz => hz.2) fun _ _ => rfl
    ext p
    exact ⟨fun h => ⟨((hcol _ h.2).1 p.1).2 h.1, h.2⟩,
      fun h => ⟨((hcol _ h.2).1 p.1).1 h.1, h.2⟩⟩
  have hr : (s₀, (φ q).2) ∈ Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ I :=
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hqI⟩
  obtain ⟨e, he⟩ := hξ.fderiv_mem_range hφ hr hq (Prod.ext hs rfl) (0, 1)
  exact ⟨e, he.trans (L.fderiv_cylinderMap_snd i _)⟩

/-- **Tilting.**  Inside any open set of space that holds the projection of a link cobordism the
cobordism is isotopic, by diffeomorphisms that move points only vertically, only over a compact
part of that set and not near the ends, to one all whose slices are covered by curves and whose
irregular levels are countable. -/
theorem exists_tilted (S : LinkCobordism L₀ L₁) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (hSU : ∀ p ∈ S.carrier, p.1 ∈ U) :
    ∃ (S' : LinkCobordism L₀ L₁)
      (ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ))
      (δ : ℝ) (K : Set (EuclideanSpace ℝ (Fin 3))),
      S.IsotopicB S' ∧ S'.carrier = ψ 1 '' S.carrier ∧
      (∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
        IsPositiveChart S'.carrier S'.coframe V (ψ 1 ∘ φ)) ∧
      ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2) ∧
      (∀ p, ψ 0 p = p) ∧ (∀ u p, (ψ u p).1 = p.1) ∧
      0 < δ ∧ (∀ u p, p.2 < δ ∨ 1 - δ < p.2 → ψ u p = p) ∧
      IsCompact K ∧ K ⊆ U ∧ (∀ u p, p.1 ∉ K → ψ u p = p) ∧
      (∀ c, IsCurvy {x | (x, c) ∈ S'.carrier}) ∧
      {c | ¬ IsRegularLevel S' c}.Countable := by
  obtain ⟨ε₀, hε₀, hbot⟩ := S.exists_isCollarOn_bottom
  obtain ⟨ε₁, hε₁, htop⟩ := S.exists_isCollarOn_top
  set ε := min (min ε₀ ε₁) (1 / 2) with hεdef
  have hε : 0 < ε := lt_min (lt_min hε₀ hε₁) (by norm_num)
  have hεh : ε ≤ 1 / 2 := min_le_right _ _
  have hbot' : IsCollarOn S.carrier S.coframe (Iio ε) L₀ :=
    hbot.mono (Iio_subset_Iio ((min_le_left _ _).trans (min_le_left _ _)))
  have htop' : IsCollarOn S.carrier S.coframe (Ioi (1 - ε)) L₁ :=
    htop.mono (Ioi_subset_Ioi (sub_le_sub_left ((min_le_left _ _).trans (min_le_right _ _)) _))
  -- the profile in time
  set β : ℝ → ℝ := fun t => smoothStep (ε / 4) (ε / 2) t * smoothStep (ε / 4) (ε / 2) (1 - t)
    with hβdef
  have hβs : ContDiff ℝ ∞ β :=
    (contDiff_smoothStep _ _).mul ((contDiff_smoothStep _ _).comp (contDiff_const.sub contDiff_id))
  have hq4 : ε / 4 < ε / 2 := by linarith
  have hβ0 : ∀ t, t ≤ ε / 4 ∨ 1 - ε / 4 ≤ t → β t = 0 := by
    rintro t (ht | ht)
    · simp [β, smoothStep_of_le hq4 ht]
    · simp [β, smoothStep_of_le hq4 (show 1 - t ≤ ε / 4 by linarith)]
  have hβ1 : ∀ t ∈ Icc (ε / 2) (1 - ε / 2), β t = 1 := fun t ht => by
    simp [β, smoothStep_of_ge hq4 ht.1,
      smoothStep_of_ge hq4 (show ε / 2 ≤ 1 - t by linarith [ht.2])]
  -- the profile in space
  set Y := Prod.fst '' (S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1})
  have hY : IsCompact Y := S.isCompact'.image continuous_fst
  have hproj : ∀ p ∈ S.carrier, p.1 ∈ Y := by
    intro p hp
    by_cases h : 0 ≤ p.2 ∧ p.2 ≤ 1
    · exact ⟨p, ⟨hp, h⟩, rfl⟩
    · rcases not_and_or.1 h with h | h
      · exact ⟨(p.1, 0), ⟨((hbot' 0 hε).1 p.1).2 (((hbot' p.2 (by simp; linarith)).1 p.1).1 hp),
          by simp⟩, rfl⟩
      · exact ⟨(p.1, 1), ⟨((htop' 1 (by simp; linarith)).1 p.1).2
          (((htop' p.2 (by simp; linarith)).1 p.1).1 hp), by simp⟩, rfl⟩
  obtain ⟨K, hK, hYK, hKU⟩ := exists_compact_between hY hU fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hx
    exact hSU p hp.1
  obtain ⟨χ, hχs, hχc, -, hχ1, hχ0⟩ :=
    exists_contDiff_hasCompactSupport_cutoff hY isOpen_interior hYK
  -- a bound for the tilts
  set D : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    (deriv β p.2 * χ p.1) • p.1
  have hDc : Continuous D :=
    (((hβs.continuous_deriv (by simp)).comp continuous_snd).mul
      (hχs.continuous.comp continuous_fst)).smul continuous_fst
  obtain ⟨C, hC⟩ := (hχc.isCompact.prod (isCompact_Icc (a := -1) (b := 2))).exists_bound_of_continuousOn
    hDc.continuousOn
  have hDb : ∀ p, ‖D p‖ ≤ max C 0 := by
    intro p
    by_cases hx : p.1 ∈ tsupport χ
    · by_cases ht : p.2 ∈ Icc (-1 : ℝ) 2
      · exact (hC p ⟨hx, ht⟩).trans (le_max_left _ _)
      · have hd : deriv β p.2 = 0 := by
          have hev : β =ᶠ[𝓝 p.2] fun _ => (0 : ℝ) := by
            rcases not_and_or.1 ht with ht | ht
            · exact Filter.eventually_of_mem (Iio_mem_nhds (show p.2 < ε / 4 by linarith))
                fun y hy => hβ0 y (Or.inl (le_of_lt hy))
            · exact Filter.eventually_of_mem (Ioi_mem_nhds (show 1 - ε / 4 < p.2 by linarith))
                fun y hy => hβ0 y (Or.inr (le_of_lt hy))
          rw [hev.deriv_eq, deriv_const]
        simp [D, hd]
    · simp [D, image_eq_zero_of_notMem_tsupport hx]
  set ρ := 1 / (2 * (max C 0 + 1))
  have hρ : 0 < ρ := by positivity
  have hsmall : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ≤ ρ → ∀ x t,
      1 / 2 ≤ 1 + deriv β t * (χ x * ⟪v, x⟫_ℝ) := by
    intro v hv x t
    have h1 : |⟪v, D (x, t)⟫_ℝ| ≤ 1 / 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      refine (mul_le_mul hv (hDb _) (norm_nonneg _) hρ.le).trans ?_
      rw [show ρ * max C 0 = (1 / 2) * (max C 0 / (max C 0 + 1)) by simp only [ρ]; field_simp]
      refine mul_le_of_le_one_right (by norm_num) ((div_le_one (by positivity)).2 (by linarith))
    rw [show ⟪v, D (x, t)⟫_ℝ = deriv β t * (χ x * ⟪v, x⟫_ℝ) by
      simp [D, real_inner_smul_right]; ring] at h1
    linarith [(abs_le.1 h1).1]
  -- countably many charts
  have hcharts : ∀ p ∈ S.carrier, ∃ (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ),
      IsPositiveChart S.carrier S.coframe V φ ∧ φ '' V ∈ 𝓝[S.carrier] p := by
    intro p hp
    obtain ⟨V, φ, hφ, hpV⟩ := S.exists_chart' p hp
    obtain ⟨U, hU, hUe⟩ := hφ.exists_isOpen_image subset_rfl hφ.isOpen
    refine ⟨V, φ, hφ, hUe ▸ inter_mem_nhdsWithin _ (hU.mem_nhds ?_)⟩
    exact (hUe ▸ hpV : p ∈ S.carrier ∩ U).2
  choose! Vf φf hφf hnhds using hcharts
  obtain ⟨T, hTS, hTc, hT⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun p => φf p '' Vf p) (s := S.carrier) hnhds
  set bad := ⋃ p ∈ T, {v : EuclideanSpace ℝ (Fin 3) |
    ¬ {q | q ∈ Vf p ∧ fderiv ℝ (tiltHeight (φf p) v) q = 0}.Countable}
  have hbad : volume bad = 0 := (measure_biUnion_null_iff hTc).2 fun p hp =>
    null_setOf_uncountable_critical (hφf p (hTS hp)).isOpen (hφf p (hTS hp)).contDiffOn
      fun q hq => (hφf p (hTS hp)).injective_fderiv hq
  obtain ⟨v, hvρ, hvbad⟩ : ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ρ, v ∉ bad := by
    by_contra hcon
    push Not at hcon
    exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 3)) hρ).ne'
      (measure_mono_null hcon hbad)
  have hv : ‖v‖ ≤ ρ := (mem_ball_zero_iff.1 hvρ).le
  -- the vertical diffeomorphisms
  set g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun u x t =>
    t + Real.smoothTransition u * (β t * (χ x * ⟪v, x⟫_ℝ))
  have hgd : ∀ u x t, HasDerivAt (g u x)
      (1 + Real.smoothTransition u * (deriv β t * (χ x * ⟪v, x⟫_ℝ))) t := fun u x t =>
    (hasDerivAt_id t).add
      ((((hβs.differentiable (by simp)) t).hasDerivAt.mul_const _).const_mul _)
  have hgpos : ∀ u x t, 0 < deriv (g u x) t := by
    intro u x t
    rw [(hgd u x t).deriv]
    have h1 := hsmall v hv x t
    nlinarith [Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u]
  have hg0 : ∀ u x t, t ≤ ε / 4 ∨ 1 - ε / 4 ≤ t → g u x t = t := fun u x t ht => by
    simp [g, hβ0 t ht]
  have hgc : ∀ u x, ContDiff ℝ ∞ (g u x) := fun u x =>
    contDiff_id.add (contDiff_const.mul (hβs.mul contDiff_const))
  have hgsurj : ∀ u x, Function.Surjective (g u x) := fun u x =>
    surjective_of_eq_id_outside (hgc u x).continuous
      (fun t ht => hg0 u x t (Or.inl (by linarith))) fun t ht => hg0 u x t (Or.inr (by linarith))
  set G : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun u p =>
    (p.1, g u p.1 p.2)
  have hin : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => χ p * ⟪v, p⟫_ℝ :=
    hχs.mul (contDiff_const.inner ℝ contDiff_id)
  have hGs : ContDiff ℝ ∞ fun z : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => G z.1 z.2 :=
    (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        ((hβs.comp (contDiff_snd.comp contDiff_snd)).mul
          (hin.comp (contDiff_fst.comp contDiff_snd)))))
  have hGu : ∀ u, ContDiff ℝ ∞ (G u) := fun u => hGs.comp (contDiff_const.prodMk contDiff_id)
  have hbij : ∀ u, Function.Bijective (G u) := by
    refine fun u => ⟨?_, ?_⟩
    · rintro ⟨x, t⟩ ⟨x', t'⟩ h
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      exact Prod.ext rfl ((strictMono_of_deriv_pos (hgpos u x)).injective h2)
    · rintro ⟨x, t⟩
      obtain ⟨t', ht'⟩ := hgsurj u x t
      exact ⟨(x, t'), Prod.ext rfl ht'⟩
  have hdiff : ∀ u, ∃ e : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ), ⇑e = G u := by
    refine fun u => Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp) (hGu u).contMDiff
      (hbij u) fun p => ?_
    rw [mfderiv_eq_fderiv]
    show Function.Bijective (fderiv ℝ (G u) p)
    have hd : DifferentiableAt ℝ (G u) p := (hGu u).differentiable (by simp) p
    have hinj : Function.Injective (fderiv ℝ (G u) p) := by
      refine (injective_iff_map_eq_zero _).2 ?_
      rintro ⟨a, b⟩ hab
      have h1 : HasFDerivAt (fun z => (G u z).1) (ContinuousLinearMap.fst ℝ _ ℝ) p := hasFDerivAt_fst
      have h2 := ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp p
        hd.hasFDerivAt).unique h1
      have ha : a = 0 := by
        have := DFunLike.congr_fun h2 (a, b)
        simp [hab] at this
        exact this.symm
      subst ha
      have h3 : HasDerivAt (fun t => (G u (p.1, t)).2)
          (fderiv ℝ (G u) p (0, 1)).2 p.2 := by
        have hc := ((hd.hasFDerivAt).comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)))
        exact (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp_hasDerivAt
          p.2 hc
      have h4 : (fderiv ℝ (G u) p (0, 1)).2 ≠ 0 := by
        rw [← h3.deriv]
        exact (hgpos u p.1 p.2).ne'
      have h5 : fderiv ℝ (G u) p (0, b) = b • fderiv ℝ (G u) p (0, 1) := by
        rw [← map_smul]
        congr 1
        simp
      rw [h5] at hab
      exact Prod.ext rfl ((smul_eq_zero.1 hab).resolve_right fun h => h4 (by rw [h]; rfl))
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  choose ψ hψ using hdiff
  have hψs : ContDiff ℝ ∞ fun z : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ z.1 z.2 := by
    simpa [hψ] using hGs
  have hψ0 : ∀ p, ψ 0 p = p := fun p => by simp [hψ, G, g, Real.smoothTransition.zero]
  have hfix : ∀ u p, p.2 < ε / 4 ∨ 1 - ε / 4 < p.2 → ψ u p = p := fun u p hp => by
    simp only [hψ, G, hg0 u p.1 p.2 (hp.imp le_of_lt le_of_lt)]
  obtain ⟨S', hS', hS'ch, hiso⟩ :=
    LinkCobordism.exists_isotopic_image S ψ hψs hψ0 (δ := ε / 4) (by positivity) hfix
  have hfixK : ∀ u p, p.1 ∉ K → ψ u p = p := fun u p hp => by
    simp [hψ, G, g, hχ0 p.1 fun h => hp (interior_subset h)]
  -- the height of the tilted surface in the parametrisations of `S`
  have hh : ∀ p ∈ S.carrier, (ψ 1 p).2 = p.2 + β p.2 * ⟪v, p.1⟫_ℝ := fun p hp => by
    simp [hψ, G, g, Real.smoothTransition.one, hχ1 p.1 (hproj p hp)]
  have hcrit : ∀ p ∈ T, ∀ q ∈ Vf p,
      fderiv ℝ (fun r => (ψ 1 (φf p r)).2) q = 0 →
        fderiv ℝ (tiltHeight (φf p) v) q = 0 := by
    intro p hp q hq hd
    have hφ := hφf p (hTS hp)
    have hev0 : (fun r => (ψ 1 (φf p r)).2) =ᶠ[𝓝 q]
        fun r => (φf p r).2 + β (φf p r).2 * ⟪v, (φf p r).1⟫_ℝ :=
      Filter.eventually_of_mem (hφ.isOpen.mem_nhds hq) fun r hr => hh _ (hφ.mapsTo hr)
    rw [hev0.fderiv_eq] at hd
    have hcq : ContinuousAt (fun r => (φf p r).2) q :=
      ((hφ.contDiffOn.continuousOn.continuousAt (hφ.isOpen.mem_nhds hq))).snd
    by_cases hmid : (φf p q).2 ∈ Ioo (ε / 2) (1 - ε / 2)
    · have hev : tiltHeight (φf p) v =ᶠ[𝓝 q]
          fun r => (φf p r).2 + β (φf p r).2 * ⟪v, (φf p r).1⟫_ℝ :=
        Filter.eventually_of_mem (hcq.preimage_mem_nhds (isOpen_Ioo.mem_nhds hmid)) fun r hr => by
          simp [tiltHeight, hβ1 _ ⟨(hr : _ ∈ Ioo _ _).1.le, (hr : _ ∈ Ioo _ _).2.le⟩]
      rw [hev.fderiv_eq, hd]
    · exfalso
      obtain ⟨e, he⟩ : ∃ e, fderiv ℝ (φf p) q e = (0, 1) := by
        rcases le_or_gt (φf p q).2 (ε / 2) with h | h
        · exact exists_vertical hφ isOpen_Iio hbot' hq (by simp; linarith)
        · exact exists_vertical hφ isOpen_Ioi htop' hq
            (by
              have : 1 - ε / 2 ≤ (φf p q).2 := le_of_not_gt fun h2 => hmid ⟨h, h2⟩
              simp
              linarith)
      have hA := (hφ.differentiableAt hq).hasFDerivAt
      have ht : HasFDerivAt (fun r => (φf p r).2)
          ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp (fderiv ℝ (φf p) q)) q :=
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp q hA
      have hx : HasFDerivAt (fun r => ⟪v, (φf p r).1⟫_ℝ)
          (((innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).comp
            (fderiv ℝ (φf p) q)) q :=
        ((innerSL ℝ v).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).hasFDerivAt.comp q hA
      have hb := ((hβs.differentiable (by simp)) (φf p q).2).hasDerivAt.comp_hasFDerivAt q ht
      have htot : HasFDerivAt (fun r => (φf p r).2 + β (φf p r).2 * ⟪v, (φf p r).1⟫_ℝ) _ q :=
        ht.add (hb.mul hx)
      rw [htot.fderiv] at hd
      have h1 := DFunLike.congr_fun hd e
      simp [he] at h1
      have h2 := hsmall v hv (φf p q).1 (φf p q).2
      rw [hχ1 _ (hproj _ (hφ.mapsTo hq)), one_mul] at h2
      nlinarith
  have hcount : ∀ p ∈ T, {q | q ∈ Vf p ∧ fderiv ℝ (fun r => (ψ 1 (φf p r)).2) q = 0}.Countable :=
    fun p hp => by
      refine Set.Countable.mono (s₂ := {q | q ∈ Vf p ∧ fderiv ℝ (tiltHeight (φf p) v) q = 0})
        (fun q hq => ⟨hq.1, hcrit p hp q hq.1 hq.2⟩) ?_
      by_contra h
      exact hvbad (mem_biUnion hp h)
  have hψ1 : ∀ u p, (ψ u p).1 = p.1 := fun u p => by simp [hψ, G]
  refine ⟨S', ψ, ε / 4, K, hiso, hS', hS'ch, hψs, hψ0, hψ1, by positivity, hfix, hK, hKU, hfixK,
    fun c => ?_, ?_⟩
  · have hsl : ∀ p ∈ T, IsCurvy ((fun q => (φf p q).1) ''
        {q | q ∈ Vf p ∧ (ψ 1 (φf p q)).2 = c}) := fun p hp => by
      have hφ := hφf p (hTS hp)
      refine IsCurvy.image (V := Vf p) ?_ hφ.isOpen (hφ.contDiffOn.fst.of_le (by simp))
        fun q hq => hq.1
      exact isCurvy_level hφ.isOpen
        ((((ψ 1).contMDiff.contDiff).snd.of_le (by simp)).comp_contDiffOn
          (hφ.contDiffOn.of_le (by simp))) (hcount p hp) c
    refine (IsCurvy.biUnion hTc hsl).mono fun x hx => ?_
    rw [mem_ofPred_eq, hS'] at hx
    obtain ⟨y, hy, hye⟩ := hx
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (hT hy)
    obtain ⟨q, hq, rfl⟩ := hyp
    exact mem_biUnion hp ⟨q, ⟨hq, congrArg Prod.snd hye⟩,
      ((hψ1 1 _).symm.trans (congrArg Prod.fst hye))⟩
  · refine (hTc.biUnion fun p hp => (hcount p hp).image
      fun q => (ψ 1 (φf p q)).2).mono fun c hc => ?_
    simp only [IsRegularLevel, mem_ofPred_eq, not_forall, not_not] at hc
    obtain ⟨W, ξ, hξ, r, hr, hrc, hd⟩ := hc
    have hmem : ξ r ∈ ψ 1 '' S.carrier := hS' ▸ hξ.mapsTo hr
    obtain ⟨y, hy, hye⟩ := hmem
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (hT hy)
    obtain ⟨q, hq, rfl⟩ := hyp
    refine mem_biUnion hp ⟨q, ⟨hq, ?_⟩, by show (ψ 1 (φf p q)).2 = c; rw [hye, hrc]⟩
    have hφ := hφf p (hTS hp)
    have hd1 : DifferentiableAt ℝ (fun z => ψ 1 (φf p z)) q :=
      ((ψ 1).contMDiff.contDiff.differentiable (by simp) _).comp q (hφ.differentiableAt hq)
    have hsub : ∀ᶠ z in 𝓝 q, ψ 1 (φf p z) ∈ S'.carrier :=
      Filter.eventually_of_mem (hφ.isOpen.mem_nhds hq) fun z hz =>
        hS' ▸ mem_image_of_mem _ (hφ.mapsTo hz)
    have h0 : (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp (fderiv ℝ ξ r) = 0 :=
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp r
        (hξ.differentiableAt hr).hasFDerivAt).fderiv.symm.trans hd
    refine ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp q
      hd1.hasFDerivAt).fderiv.trans (ContinuousLinearMap.ext fun w => ?_)
    obtain ⟨z, hz⟩ := hξ.fderiv_mem_range_of_eventually_mem hd1 hsub hr hye w
    rw [ContinuousLinearMap.comp_apply, ← hz]
    exact DFunLike.congr_fun h0 z

/-- **Cuts and paths.**  For a cobordism in tilted position and a point `a` whose vertical line it
misses there are regular cutting heights with slabs so thin that in each a smooth path of the
sphere from the point to the pole avoids all slices of the cobordism. -/
theorem exists_slabs_of_missed (S : LinkCobordism L₀ L₁)
    (hcurvy : ∀ c, IsCurvy {x | (x, c) ∈ S.carrier})
    (hreg : {c | ¬ IsRegularLevel S c}.Countable) {a : EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ t, (a, t) ∉ S.carrier) :
    ∃ (n : ℕ) (c : ℕ → ℝ), 0 < n ∧ c 0 = 0 ∧ c n = 1 ∧ (∀ j < n, c j < c (j + 1)) ∧
      (∀ j, 0 < j → j < n → IsRegularLevel S (c j)) ∧
      ∀ j < n, ∃ γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ ∧ (∀ s ≤ 0, γ s = stereoInv a) ∧ (∀ s, 1 ≤ s → γ s = pole) ∧
        ∀ s, ∀ x t, (x, t) ∈ S.carrier → t ∈ Icc (c j) (c (j + 1)) → γ s ≠ stereoInv x := by
  set K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) :=
    Prod.map stereoInv id '' S.surface
  have hK : IsClosed K :=
    (S.isCompact'.image (continuous_stereoInv.prodMap continuous_id)).isClosed
  have hG : Dense {c | IsRegularLevel S c} := by
    have h := hreg.dense_compl ℝ
    simpa [compl_ofPred] using h
  obtain ⟨n, c, hn, h0, h1, hmono, hG', hγ⟩ := exists_thin_slabs (K := K) hK
    (P := fun γ => ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ ∧ (∀ s ≤ 0, γ s = stereoInv a) ∧
      ∀ s, 1 ≤ s → γ s = pole)
    (fun γ h => h.1.continuous.continuousOn)
    (fun t ht => by
      obtain ⟨d, hd, hray⟩ := exists_ray_avoiding (hcurvy t) (x := a) (ha t)
      refine ⟨fun s => rayPath a hd (Real.smoothTransition s),
        ⟨(contMDiff_rayPath a hd).comp Real.smoothTransition.contDiff.contMDiff,
          fun s hs => by simp [Real.smoothTransition.zero_of_nonpos hs, rayPath_zero],
          fun s hs => by simp [Real.smoothTransition.one_of_one_le hs, rayPath_one]⟩,
        fun s _ => ?_⟩
      rintro ⟨⟨x, t'⟩, hx, he⟩
      obtain ⟨he1, rfl⟩ := Prod.mk.inj he
      dsimp only at he1
      rcases (Real.smoothTransition.le_one s).eq_or_lt with h | h
      · rw [h, rayPath_one] at he1
        exact stereoInv_ne_pole x (congrArg Subtype.val he1)
      · rw [rayPath_of_lt a hd h] at he1
        obtain rfl := stereoInv_injective he1
        exact hray _ (div_nonneg (Real.smoothTransition.nonneg s) (by linarith)) hx.1) hG
  refine ⟨n, c, hn, h0, h1, hmono, hG', fun j hj => ?_⟩
  obtain ⟨γ, ⟨hγs, hγ0, hγ1⟩, hav⟩ := hγ j hj
  refine ⟨γ, hγs, hγ0, hγ1, fun s x t hx ht he => ?_⟩
  have hinc : ∀ i k, i ≤ k → k ≤ n → c i ≤ c k := by
    intro i k hik hk
    induction hik with
    | refl => exact le_rfl
    | step _ ih => exact (ih (Nat.le_of_succ_le hk)).trans (hmono _ hk).le
  have hmem : (stereoInv x, t) ∈ K :=
    ⟨(x, t), ⟨hx, h0 ▸ (hinc 0 j (Nat.zero_le _) hj.le).trans ht.1,
      (ht.2.trans (hinc (j + 1) n hj le_rfl)).trans_eq h1⟩, rfl⟩
  rcases le_or_gt s 0 with hs | hs
  · exact hav 0 (left_mem_Icc.2 zero_le_one) t ht (by rw [hγ0 0 le_rfl, ← hγ0 s hs, he]; exact hmem)
  rcases le_or_gt 1 s with hs1 | hs1
  · rw [hγ1 s hs1] at he
    exact stereoInv_ne_pole x (congrArg Subtype.val he.symm)
  · exact hav s ⟨hs.le, hs1.le⟩ t ht (he ▸ hmem)

end Lasagna.Pole
