/-
An isotopy of bands is a composite of isotopies inside the members of an open cover.
-/
import Canon.Lemmas.Skein.Fibred.Shadow
import Canon.Lemmas.Skein.IsotopyExtension.Links
import Canon.Lemmas.Skein.IsotopyExtension.Local
import Canon.Lemmas.Skein.TwistedBandFamily
import Mathlib.Algebra.Group.End

/-!
# Fragmentation of an isotopy of bands

Let `𝒰` be a family of subsets of a Hausdorff three-manifold `M` whose interiors cover `M`.  The
bands of the times `0` and `1` of a smooth family are joined by a composite of ends of isotopies of
`M`, each with compact support inside one member of `𝒰`.

The proof follows `Skein.isotopyCarries_family`: near a time `u₀` the moving bands are covered by
finitely many charts in which the bands of the time `u₀` are a plane, and the bands move inside
one chart at a time.  The charts are taken so small that each lies in a member of `𝒰`.

## Main definitions

* `FurtherNotions.KirbyIsotopy.IsIsotopyEnd I U f`: the map `f` is the end of an isotopy of `M` with
  compact support inside `U`.

## Main results

* `FurtherNotions.KirbyIsotopy.exists_bandChart_subset`: a flat chart of a band inside a given
  neighbourhood.
* `FurtherNotions.KirbyIsotopy.exists_mem_closure_of_isGermFamily`: the fragmentation.
-/

open scoped Manifold ContDiff Topology

open Set Metric Skein BallStandard Fibred

noncomputable section

namespace FurtherNotions.KirbyIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- The map `f` is the end of an isotopy of `M` with compact support inside `U`: there is a
diffeomorphism `Φ` of `ℝ × M` which preserves the first coordinate (the time), is the identity at
time `0` and outside a compact subset of `U`, and is `f` at time `1`. -/
def IsIsotopyEnd (U : Set M) (f : M → M) : Prop :=
  ∃ Φ : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M),
    (∀ p, (Φ p).1 = p.1) ∧ (∀ x, Φ (0, x) = (0, x)) ∧
    (∃ K ⊆ U, IsCompact K ∧ ∀ t, ∀ x ∉ K, Φ (t, x) = (t, x)) ∧ ∀ x, Φ (1, x) = (1, f x)

namespace IsIsotopyEnd

variable {U V : Set M} {f g : M → M}

/-- An isotopy with support inside a set has support inside every larger set. -/
theorem mono (h : IsIsotopyEnd I U f) (hUV : U ⊆ V) : IsIsotopyEnd I V f := by
  obtain ⟨Φ, h1, h0, ⟨K, hKU, hK⟩, hf⟩ := h
  exact ⟨Φ, h1, h0, ⟨K, hKU.trans hUV, hK⟩, hf⟩

/-- The identity is the end of the constant isotopy. -/
protected theorem id (U : Set M) : IsIsotopyEnd I U id :=
  ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl,
    ⟨∅, empty_subset _, isCompact_empty, fun _ _ _ => rfl⟩, fun _ => rfl⟩

/-- The inverse of the end of an isotopy is the end of the inverse isotopy. -/
theorem exists_inverse (h : IsIsotopyEnd I U f) :
    ∃ g, IsIsotopyEnd I U g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f := by
  obtain ⟨Φ, h1, h0, ⟨K, hKU, hK, hKΦ⟩, hf⟩ := h
  have h1' : ∀ p, (Φ.symm p).1 = p.1 := fun p => by
    have := h1 (Φ.symm p)
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  have h2 : ∀ x, Φ.symm (1, x) = (1, (Φ.symm (1, x)).2) := fun x => Prod.ext (h1' (1, x)) rfl
  refine ⟨fun x => (Φ.symm (1, x)).2,
    ⟨Φ.symm, h1', fun x => ?_, ⟨K, hKU, hK, fun t x hx => ?_⟩, h2⟩, fun x => ?_, fun x => ?_⟩
  · rw [← h0 x, Φ.symm_apply_apply, h0]
  · rw [← hKΦ t x hx, Φ.symm_apply_apply, hKΦ t x hx]
  · show (Φ.symm (1, f x)).2 = x
    rw [← hf, Φ.symm_apply_apply]
  · have h3 : Φ (1, (Φ.symm (1, x)).2) = (1, x) := by rw [← h2, Φ.apply_symm_apply]
    exact congrArg Prod.snd ((hf _).symm.trans h3)

/-- The end of an isotopy is injective. -/
theorem injective (h : IsIsotopyEnd I U f) : Function.Injective f := by
  obtain ⟨g, -, hg, -⟩ := h.exists_inverse
  exact hg.injective

/-- The end of an isotopy is the identity outside a compact subset of `U`. -/
theorem exists_isCompact (h : IsIsotopyEnd I U f) :
    ∃ K ⊆ U, IsCompact K ∧ ∀ x ∉ K, f x = x := by
  obtain ⟨Φ, -, -, ⟨K, hKU, hK, hKΦ⟩, hf⟩ := h
  exact ⟨K, hKU, hK, fun x hx => congrArg Prod.snd ((hf x).symm.trans (hKΦ 1 x hx))⟩

/-- Ends of isotopies with support in disjoint sets commute. -/
theorem comp_comm (hf : IsIsotopyEnd I U f) (hg : IsIsotopyEnd I V g) (h : Disjoint U V) :
    f ∘ g = g ∘ f := by
  obtain ⟨K, hKU, -, hfK⟩ := hf.exists_isCompact
  obtain ⟨K', hKV, -, hgK⟩ := hg.exists_isCompact
  have hd := h.mono hKU hKV
  have key : ∀ {f : M → M} {K : Set M}, Function.Injective f → (∀ x ∉ K, f x = x) →
      ∀ x ∈ K, f x ∈ K := fun hf hK x hx => by
    by_contra hn
    exact hn ((hf (hK _ hn)).symm ▸ hx)
  funext x
  by_cases hx : x ∈ K
  · rw [Function.comp_apply, Function.comp_apply, hgK x (disjoint_left.1 hd hx),
      hgK _ (disjoint_left.1 hd (key hf.injective hfK x hx))]
  · rw [Function.comp_apply, Function.comp_apply, hfK x hx]
    by_cases hx' : x ∈ K'
    · exact hfK _ (disjoint_right.1 hd (key hg.injective hgK x hx'))
    · rw [hgK x hx', hfK x hx]

end IsIsotopyEnd

variable [T2Space M] [IsManifold I ∞ M]

/-- A flat chart of a moving band, as in `Skein.exists_bandChart`, inside a given neighbourhood of
the point. -/
theorem exists_bandChart_subset (hE : Module.finrank ℝ E = 3) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsTwistedBandFamily I (G u)) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (i₀ : Fin n) (q₀ : ℝ × ℝ) (hq₀ : q₀.1 ∈ Ico 0 (2 * Real.pi))
    (hq₀' : |q₀.2| ≤ 1) {V : Set M} (hV : V ∈ 𝓝 (G u₀ i₀ q₀)) :
    ∃ (χ : E3 → M) (κ : ℝ × ℝ → ℝ × ℝ), Function.Injective χ ∧
      IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ ∧ range χ ⊆ V ∧ ContDiff ℝ ∞ κ ∧
      χ 0 = G u₀ i₀ q₀ ∧ (∀ a : ℝ × ℝ, χ (planeIncl a) = G u₀ i₀ (κ a)) ∧
      ∀ (i : Fin n) (q : ℝ × ℝ), |q.2| ≤ 1 → G u₀ i q ∈ range χ →
        ∃ a : ℝ × ℝ, G u₀ i q = χ (planeIncl a) ∧
          ∀ u ∈ Icc (0 : ℝ) 1, G u i q = G u i₀ (κ a) := by
  obtain ⟨χ, κ, hχinj, hχloc, hκ, hχ0, hflat, hsep⟩ :=
    exists_bandChart hE hG hband hu₀ i₀ q₀ hq₀ hq₀'
  -- the compression of `ℝ³` into a small cube
  have hV' : χ ⁻¹' V ∈ 𝓝 (0 : E3) :=
    hχloc.contMDiff.continuous.continuousAt.preimage_mem_nhds (by rwa [hχ0])
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1 hV'
  obtain ⟨c, hc, hcV⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y : E3, χ (c • ballCompress 1 y) ∈ V := by
    refine ⟨ρ / 8, by positivity, fun y => hρV ?_⟩
    have h1 : ‖ballCompress 1 y‖ < 8 := by
      have hk : ∀ k, ‖ballCompress 1 y k‖ ^ 2 < 16 := fun k => by
        have := abs_ballCompress_lt one_pos y k
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (ballCompress 1 y k)]
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_lt' (by norm_num)]
      linarith [hk 0, hk 1, hk 2]
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have hcl0 : compressLine 1 0 = 0 := compressLine_of_abs_le one_pos (by simp)
  have hclinj : Function.Injective (compressLine 1) :=
    (strictMono_of_deriv_pos fun t => deriv_compressLine_pos one_pos t).injective
  -- the compression on the plane
  have hplane : ∀ a : ℝ × ℝ, c • ballCompress 1 (planeIncl a) =
      planeIncl (c • (compressLine 1 a.1, compressLine 1 a.2)) := by
    intro a
    ext k
    fin_cases k
    · simp
    · simp
    · simp [hcl0]
  refine ⟨fun y => χ (c • ballCompress 1 y),
    fun a => κ (c • (compressLine 1 a.1, compressLine 1 a.2)), fun y y' h => ?_, fun y => ?_, ?_,
    ?_, ?_, fun a => ?_, fun i q hq hr => ?_⟩
  · exact injective_ballCompress one_pos (smul_right_injective E3 hc.ne' (hχinj h))
  · have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (ballCompress 1) y :=
      isLocalDiffeomorph_of_preserves (contDiff_ballCompress 1).contMDiff
        (preserves_ballCompress one_pos) y
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞
        (ContinuousLinearEquiv.smulLeft (M₁ := E3) (Units.mk0 c hc.ne')).toDiffeomorph
        (ballCompress 1 y) :=
      (ContinuousLinearEquiv.smulLeft (M₁ := E3) (Units.mk0 c hc.ne')).toDiffeomorph
        |>.isLocalDiffeomorph _
    exact (h1.comp 𝓘(ℝ, E3) E3 h2).comp I M (hχloc _)
  · rintro _ ⟨y, rfl⟩
    exact hcV y
  · have h1 : ContDiff ℝ ∞ fun a : ℝ × ℝ => (compressLine 1 a.1, compressLine 1 a.2) :=
      ((contDiff_compressLine 1).comp contDiff_fst).prodMk
        ((contDiff_compressLine 1).comp contDiff_snd)
    exact hκ.comp (h1.const_smul c)
  · have h1 : ballCompress 1 (0 : E3) = 0 := by
      ext k
      simp [hcl0]
    simp only [h1, smul_zero, hχ0]
  · simp only [hplane, hflat]
  · obtain ⟨y, hy⟩ := hr
    have hy' : χ (c • ballCompress 1 y) = G u₀ i q := hy
    obtain ⟨a, ha, hau⟩ := hsep i q hq ⟨_, hy'⟩
    have h1 : c • ballCompress 1 y = planeIncl a := hχinj (hy'.trans ha)
    have hy2 : y 2 = 0 := by
      have h4 := congrArg (fun z : E3 => z 2) h1
      simp only [PiLp.smul_apply, ballCompress_apply, planeIncl_apply_two, smul_eq_mul,
        mul_eq_zero] at h4
      rcases h4 with h4 | h4
      · exact absurd h4 hc.ne'
      · exact hclinj (h4.trans hcl0.symm)
    have h2 : a = c • (compressLine 1 (planeProj y).1, compressLine 1 (planeProj y).2) := by
      rw [← planeIncl_planeProj hy2, hplane] at h1
      have h3 := congrArg planeProj h1
      rw [planeProj_planeIncl, planeProj_planeIncl] at h3
      exact h3.symm
    refine ⟨planeProj y, ?_, fun u hu => ?_⟩
    · simp only [planeIncl_planeProj hy2]
      exact hy'.symm
    · rw [hau u hu, h2]

omit [T2Space M] [IsManifold I ∞ M] in
/-- An isotopy which fixes the complement of a compact subset of `U` ends in a map with support
inside `U`. -/
theorem exists_isIsotopyEnd {α : Type*} {U K : Set M} (hKU : K ⊆ U) (hK : IsCompact K) {Z : Set M}
    (hZ : Kᶜ ⊆ Z) {A : Set α} {f f' : α → M} (h : IsotopyCarriesFixing I Z A f f') :
    ∃ g, IsIsotopyEnd I U g ∧ ∀ a ∈ A, g (f a) = f' a := by
  obtain ⟨Φ, h1, h0, -, hΦZ, hA⟩ := h
  exact ⟨fun x => (Φ (1, x)).2, ⟨Φ, h1, h0, ⟨K, hKU, hK, fun t x hx => hΦZ t x (hZ hx)⟩,
    fun x => Prod.ext (h1 (1, x)) rfl⟩, fun a ha => congrArg Prod.snd (hA a ha)⟩

/-- The parameters of the bands: a closed fundamental domain of the strips. -/
def stripDomain (n : ℕ) : Set (Fin n × ℝ × ℝ) :=
  univ ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (-1 : ℝ) 1)

/-- **Fragmentation near one time.**  For a smooth family of families of bands, the band of a time
`u₀ ∈ [0, 1]` is carried to the band of every nearby time of `[0, 1]` by a composite of ends of
isotopies, each with compact support inside a member of the cover. -/
theorem eventually_exists_mem_closure (hE : Module.finrank ℝ E = 3) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsTwistedBandFamily I (G u)) {𝒰 : Set (Set M)}
    (h𝒰 : ∀ x, ∃ U ∈ 𝒰, U ∈ 𝓝 x) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ v in 𝓝 (0 : ℝ), u₀ + v ∈ Icc (0 : ℝ) 1 →
      ∃ f ∈ Submonoid.closure {f : Function.End M | ∃ U ∈ 𝒰, IsIsotopyEnd I U f},
        ∀ x ∈ stripDomain n, f (G u₀ x.1 x.2) = G (u₀ + v) x.1 x.2 := by
  classical
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hnf := exists_mem_Ico_forall_apply_eq hG hband
  have hCc : IsCompact (stripDomain n) :=
    isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  have hGc : Continuous fun z : ℝ × Fin n × ℝ × ℝ => G z.1 z.2.1 z.2.2 := by
    have h1 : Continuous fun z : Fin n × ℝ × ℝ × ℝ => G z.2.1 z.1 z.2.2 :=
      continuous_prod_of_discrete_left.2 fun i => (hG i).continuous
    exact h1.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))
  have hG0c : Continuous fun x : Fin n × ℝ × ℝ => G u₀ x.1 x.2 :=
    hGc.comp (continuous_const.prodMk continuous_id)
  -- a small chart and a bump function at every point of the domain
  have key : ∀ c : stripDomain n, ∃ (i₀ : Fin n) (χ : E3 → M) (κ : ℝ × ℝ → ℝ × ℝ) (ρ : M → ℝ)
      (U K : Set M), U ∈ 𝒰 ∧ K ⊆ U ∧ IsCompact K ∧ range χ ⊆ K ∧
      Function.Injective χ ∧ IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ ∧ ContDiff ℝ ∞ κ ∧
      (∀ a : ℝ × ℝ, χ (planeIncl a) = G u₀ i₀ (κ a)) ∧
      (∀ (i : Fin n) (q : ℝ × ℝ), |q.2| ≤ 1 → G u₀ i q ∈ range χ →
        ∃ a : ℝ × ℝ, G u₀ i q = χ (planeIncl a) ∧
          ∀ u ∈ Icc (0 : ℝ) 1, G u i q = G u i₀ (κ a)) ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ x, ρ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, x ∉ χ '' closedBall 0 2 → ρ x = 0) ∧ (∀ y : E3, ‖y‖ ≤ 1 → ρ (χ y) = 1) ∧
      χ 0 = G u₀ c.1.1 c.1.2 := by
    rintro ⟨⟨i, q⟩, -, -, hq2⟩
    obtain ⟨q₁, hq₁, hq₁', hq₁eq⟩ := hnf i q (abs_le.2 hq2)
    obtain ⟨U, hU, hUx⟩ := h𝒰 (G u₀ i q₁)
    obtain ⟨K, hKx, hKU, hK⟩ := local_compact_nhds hUx
    obtain ⟨χ, κ, h1, h2, h3, h4, h5, h6, h7⟩ :=
      exists_bandChart_subset hE hG hband hu₀ i q₁ hq₁ hq₁' hKx
    obtain ⟨ρ, hρ1, hρ2, hρ3, hρ4⟩ := exists_contMDiff_chartBump (I := I) h1 h2
    exact ⟨i, χ, κ, ρ, U, K, hU, hKU, hK, h3, h1, h2, h4, h6, h7, hρ1, hρ2, hρ4, hρ3,
      by rw [h5, hq₁eq u₀ hu₀]⟩
  choose i₀ χ κ ρ U K hU hKU hK hχK hχinj hχloc hκ hflat hsep hρs hρ01 hρ0 hρ1 hχ0 using key
  -- a finite subcover
  obtain ⟨t, ht⟩ := hCc.elim_nhds_subcover'
    (fun c hc => (fun x : Fin n × ℝ × ℝ => G u₀ x.1 x.2) ⁻¹' (χ ⟨c, hc⟩ '' ball 0 1))
    (fun c hc => (((hχloc ⟨c, hc⟩).isOpenMap _ isOpen_ball).preimage hG0c).mem_nhds
      ⟨0, mem_ball_self one_pos, hχ0 ⟨c, hc⟩⟩)
  -- the bands with the time functions of the finite sets of charts
  have step : ∀ s : Finset (stripDomain n),
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => 1 - ∏ c ∈ s, (1 - ρ c x)) ∧
      (∀ x, (1 - ∏ c ∈ s, (1 - ρ c x)) ∈ Icc (0 : ℝ) 1) ∧
      ∀ᶠ v in 𝓝 (0 : ℝ), u₀ + v ∈ Icc (0 : ℝ) 1 →
        ∃ f ∈ Submonoid.closure {f : Function.End M | ∃ U ∈ 𝒰, IsIsotopyEnd I U f},
          ∀ x ∈ stripDomain n, f (G u₀ x.1 x.2) =
            G (u₀ + v * (1 - ∏ c ∈ s, (1 - ρ c (G u₀ x.1 x.2)))) x.1 x.2 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨?_, fun x => ?_, Filter.Eventually.of_forall fun v _ => ?_⟩
      · simp only [Finset.prod_empty, sub_self]
        exact contMDiff_const
      · simp only [Finset.prod_empty, sub_self]
        exact ⟨le_refl 0, zero_le_one⟩
      · simp only [Finset.prod_empty, sub_self, mul_zero, add_zero]
        exact ⟨1, one_mem _, fun _ _ => rfl⟩
    | insert c s hcs ih =>
      obtain ⟨ihs, ih01, ihev⟩ := ih
      have hprod : ∀ x, (1 - ∏ c' ∈ insert c s, (1 - ρ c' x)) =
          (1 - ∏ c' ∈ s, (1 - ρ c' x)) + ρ c x * (1 - (1 - ∏ c' ∈ s, (1 - ρ c' x))) := by
        intro x
        rw [Finset.prod_insert hcs]
        ring
      have hs' : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => 1 - ∏ c' ∈ insert c s, (1 - ρ c' x)) := by
        have e : (fun x => 1 - ∏ c' ∈ insert c s, (1 - ρ c' x)) = fun x =>
            (1 - ∏ c' ∈ s, (1 - ρ c' x)) + ρ c x * (1 - (1 - ∏ c' ∈ s, (1 - ρ c' x))) :=
          funext hprod
        rw [e]
        exact ihs.add ((hρs c).mul (contMDiff_const.sub ihs))
      have h01' : ∀ x, (1 - ∏ c' ∈ insert c s, (1 - ρ c' x)) ∈ Icc (0 : ℝ) 1 := by
        intro x
        rw [hprod]
        obtain ⟨a0, a1⟩ := ih01 x
        obtain ⟨b0, b1⟩ := hρ01 c x
        constructor
        · nlinarith
        · nlinarith
      have hg₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun z : ℝ × ℝ × ℝ =>
          G (u₀ + z.1) (i₀ c) (κ c z.2) :=
        (hG (i₀ c)).comp (contMDiff_iff_contDiff.2
          ((contDiff_const.add contDiff_fst).prodMk ((hκ c).comp contDiff_snd)))
      have hstep := isotopyCarriesFixing_step (I := I) hCc
        (G := fun u (x : Fin n × ℝ × ℝ) => G u x.1 x.2) hGc.continuousOn hu₀ (hχinj c) (hχloc c)
        (Z := (range (χ c))ᶜ) disjoint_compl_right hg₀ (fun a => by rw [hflat, add_zero])
        (fun x hx hxr => by
          obtain ⟨a, ha, hau⟩ := hsep c x.1 x.2 (abs_le.2 hx.2.2) hxr
          exact ⟨a, ha, fun u hu => by rw [hau u hu, add_sub_cancel]⟩)
        ihs hs' ih01 h01' (fun x hx => by rw [hprod, hρ0 c x hx]; ring)
      refine ⟨hs', h01', ?_⟩
      filter_upwards [ihev, hstep] with v h1 h2 huv
      obtain ⟨f, hf, hfx⟩ := h1 huv
      obtain ⟨g, hg, hgx⟩ := exists_isIsotopyEnd (hKU c) (hK c) (compl_subset_compl.2 (hχK c))
        (h2 huv)
      exact ⟨_, mul_mem (Submonoid.subset_closure ⟨_, hU c, hg⟩) hf,
        fun x hx => (congrArg g (hfx x hx)).trans (hgx x hx)⟩
  obtain ⟨-, -, hev⟩ := step t
  filter_upwards [hev] with v hv huv
  obtain ⟨f, hf, hfx⟩ := hv huv
  refine ⟨f, hf, fun x hx => (hfx x hx).trans ?_⟩
  obtain ⟨c, hct, y, hy, hyx⟩ := mem_iUnion₂.1 (ht hx)
  have hyx' : χ c y = G u₀ x.1 x.2 := hyx
  have h1 : ρ c (G u₀ x.1 x.2) = 1 := by
    rw [← hyx']
    exact hρ1 c y (mem_ball_zero_iff.1 hy).le
  have h2 : ∏ c' ∈ t, (1 - ρ c' (G u₀ x.1 x.2)) = 0 :=
    Finset.prod_eq_zero hct (by rw [h1, sub_self])
  rw [h2, sub_zero, mul_one]

/-- **Fragmentation of a family of bands.**  The bands of the time `0` of a smooth family of
families of bands are carried to those of the time `1` by a composite of ends of isotopies, each
with compact support inside a member of the cover. -/
theorem exists_mem_closure_family (hE : Module.finrank ℝ E = 3) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsTwistedBandFamily I (G u)) {𝒰 : Set (Set M)}
    (h𝒰 : ∀ x, ∃ U ∈ 𝒰, U ∈ 𝓝 x) :
    ∃ f ∈ Submonoid.closure {f : Function.End M | ∃ U ∈ 𝒰, IsIsotopyEnd I U f},
      ∀ x ∈ stripDomain n, f (G 0 x.1 x.2) = G 1 x.1 x.2 := by
  have hinv : ∀ f ∈ Submonoid.closure {f : Function.End M | ∃ U ∈ 𝒰, IsIsotopyEnd I U f},
      ∃ g ∈ Submonoid.closure {f : Function.End M | ∃ U ∈ 𝒰, IsIsotopyEnd I U f}, g * f = 1 := by
    intro f hf
    induction hf using Submonoid.closure_induction with
    | mem f hf =>
      obtain ⟨U, hU, hf⟩ := hf
      obtain ⟨g, hg, hgf, -⟩ := hf.exists_inverse
      exact ⟨g, Submonoid.subset_closure ⟨U, hU, hg⟩, funext hgf⟩
    | one => exact ⟨1, one_mem _, one_mul 1⟩
    | mul f f' _ _ ih ih' =>
      obtain ⟨g, hg, hgf⟩ := ih
      obtain ⟨g', hg', hgf'⟩ := ih'
      exact ⟨g' * g, mul_mem hg' hg, by rw [mul_assoc, ← mul_assoc g, hgf, one_mul, hgf']⟩
  refine isPreconnected_Icc.induction₂ (s := Icc (0 : ℝ) 1) (fun u u' =>
    ∃ f ∈ Submonoid.closure {f : Function.End M | ∃ U ∈ 𝒰, IsIsotopyEnd I U f},
      ∀ x ∈ stripDomain n, f (G u x.1 x.2) = G u' x.1 x.2) (fun u₀ hu₀ => ?_)
    (fun _ _ _ _ _ _ h h' => ?_) (fun _ _ _ _ h => ?_)
    ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩
  · have h := eventually_exists_mem_closure hE hG hband h𝒰 hu₀
    have ht : Filter.Tendsto (fun u : ℝ => u - u₀) (𝓝[Icc 0 1] u₀) (𝓝 0) := by
      have h1 : Filter.Tendsto (fun u : ℝ => u - u₀) (𝓝 u₀) (𝓝 (u₀ - u₀)) :=
        (continuous_id.sub continuous_const : Continuous fun u : ℝ => u - u₀).tendsto u₀
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually h, self_mem_nhdsWithin] with u hu huI
    rw [add_sub_cancel] at hu
    exact hu huI
  · obtain ⟨f, hf, hfx⟩ := h
    obtain ⟨g, hg, hgx⟩ := h'
    exact ⟨g * f, mul_mem hg hf, fun x hx => (congrArg g (hfx x hx)).trans (hgx x hx)⟩
  · obtain ⟨f, hf, hfx⟩ := h
    obtain ⟨g, hg, hgf⟩ := hinv f hf
    exact ⟨g, hg, fun x hx => by
      rw [← hfx x hx]
      exact congrFun hgf _⟩

/-- **Fragmentation of a family of band germs.**  Let `𝒰` be a family of subsets of a Hausdorff
three-manifold whose interiors cover it.  Near the cores the band germs of the time `0` of a smooth
family are carried to those of the time `1` by a composite of ends of isotopies, each with compact
support inside a member of `𝒰`. -/
theorem exists_mem_closure_of_isGermFamily (hE : Module.finrank ℝ E = 3) {𝒰 : Set (Set M)}
    (h𝒰 : ∀ x, ∃ U ∈ 𝒰, U ∈ 𝓝 x) {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) :
    ∃ f ∈ Submonoid.closure {f : Function.End M | ∃ U ∈ 𝒰, IsIsotopyEnd I U f},
      ∀ i s, f ∘ G 0 i =ᶠ[𝓝 (s, 0)] G 1 i := by
  obtain ⟨w, hw, hband⟩ := exists_pos_forall_isBandFamily_thinBand hG.1 hG.2
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨f, hf, hfx⟩ := exists_mem_closure_family hE
    (G := fun u i (x : ℝ × ℝ) => thinBand w (G u) i (x.1 / (2 * Real.pi), x.2))
    (fun i => by
      simp only [thinBand_apply]
      exact (hG.1 i).comp (contMDiff_iff_contDiff.2 (by fun_prop :
        ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, (p.2.1 / (2 * Real.pi), w * p.2.2)))))
    (fun u hu => (hband u hu w hw le_rfl).isTwistedBandFamily) h𝒰
  refine ⟨f, hf, fun i s => ?_⟩
  have hI : Ioo (-w) w ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 hw) hw
  filter_upwards [prod_mem_nhds Filter.univ_mem hI] with p hp
  obtain ⟨s, t⟩ := p
  have ht := hp.2
  have h1 := hfx (i, 2 * Real.pi * Int.fract s, t / w) ⟨mem_univ _,
    ⟨mul_nonneg hpi.le (Int.fract_nonneg s), mul_le_of_le_one_right hpi.le (Int.fract_lt_one s).le⟩,
    ⟨by rw [le_div_iff₀ hw]; linarith [ht.1], by rw [div_le_one₀ hw]; exact ht.2.le⟩⟩
  have hper : ∀ u ∈ Icc (0 : ℝ) 1, G u i (Int.fract s, t) = G u i (s, t) := fun u hu => by
    rw [← apply_add_int_of_periodic ((hG.2 u hu).2.1 i) ⌊s⌋, Int.fract_add_floor]
  simp only [thinBand_apply, mul_div_cancel_left₀ _ hpi.ne', mul_div_cancel₀ _ hw.ne'] at h1
  rw [hper 0 ⟨le_rfl, zero_le_one⟩, hper 1 ⟨zero_le_one, le_rfl⟩] at h1
  exact h1

end FurtherNotions.KirbyIsotopy
