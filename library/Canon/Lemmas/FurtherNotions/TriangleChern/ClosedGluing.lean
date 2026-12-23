/-
Glued resultants of a family of tuples with a family of closed paths, closed along the paths.
-/
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TriangleSelfIncidence

/-!
# Closed gluings

For a family of tuples of points and a family of closed paths on a surface, over a star-shaped
compact set, the resultants of the tuples with the points of the paths glue to one function of the
parameter and the time.  It may be chosen closed: with the same values at the two ends of each path.
Two choices then differ by a factor without zeros that is closed as well.

## Main definitions

* `FurtherNotions.TriangleChern.IsClosedFamily`: tuples and closed paths with a parameter.
* `FurtherNotions.TriangleChern.IsClosedGluing`: a glued resultant closed along the paths.

## Main results

* `FurtherNotions.TriangleChern.exists_isClosedGluing`: existence.
* `FurtherNotions.TriangleChern.IsClosedGluing.exists_unit`: two choices.
-/

noncomputable section

open Set FloerAnalysis FloerAnalysis.IND SymmetricProductSpace
open scoped Manifold ContDiff Topology

namespace FurtherNotions.TriangleChern

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {E : Type*} {K : Set E}
  {f : E → SymmetricProductSpace S d} {δ : E → ℝ → S}

section Family

variable [TopologicalSpace E]

/-- The tuples `f z` and the closed paths `δ z`, on the times from `0` to `1`, depend continuously
on the parameter `z` in `K`. -/
structure IsClosedFamily (K : Set E) (f : E → SymmetricProductSpace S d) (δ : E → ℝ → S) :
    Prop where
  /-- The tuples are continuous. -/
  tuple : ContinuousOn f K
  /-- The paths are continuous. -/
  path : ContinuousOn (fun a : E × ℝ => δ a.1 a.2) (K ×ˢ Icc 0 1)
  /-- The paths are closed. -/
  closed : ∀ z ∈ K, δ z 0 = δ z 1

namespace IsClosedFamily

/-- The restriction of a family along a map of the parameters. -/
theorem comp {E' : Type*} [TopologicalSpace E'] {K' : Set E'} {g : E' → E}
    (h : IsClosedFamily K f δ) (hg : ContinuousOn g K') (hm : MapsTo g K' K) :
    IsClosedFamily K' (f ∘ g) (δ ∘ g) where
  tuple := h.tuple.comp hg hm
  path := h.path.comp (f := fun a : E' × ℝ => (g a.1, a.2)) ((hg.comp continuous_fst.continuousOn
    fun _ ha => ha.1).prodMk continuous_snd.continuousOn) fun _ ha => ⟨hm ha.1, ha.2⟩
  closed _ hz := h.closed _ (hm hz)

/-- The points of the paths, as tuples of one point. -/
theorem continuousOn_single (h : IsClosedFamily K f δ) :
    ContinuousOn (fun a : E × ℝ => single (δ a.1 a.2)) (K ×ˢ Icc 0 1) :=
  (IND.continuous_single continuous_id).comp_continuousOn h.path

/-- The tuples, as functions of the parameter and the time. -/
theorem continuousOn_fst (h : IsClosedFamily K f δ) :
    ContinuousOn (fun a : E × ℝ => f a.1) (K ×ˢ Icc 0 1) :=
  h.tuple.comp continuous_fst.continuousOn fun _ ha => ha.1

end IsClosedFamily

end Family

variable [ChartedSpace ℂ S]

/-- The parameters and times at which the points of the tuple and of the path lie in a chart. -/
def pathDomain (f : E → SymmetricProductSpace S d) (δ : E → ℝ → S)
    (φ : IsManifold.maximalAtlas 𝓘(ℂ) ω S) : Set (E × ℝ) :=
  chartDomain (fun z : E × ℝ => f z.1) (fun z => single (δ z.1 z.2)) φ

/-- The function `F` of a parameter in `K` and a time in `[0, 1]` is glued, by the factors `s`, from
the resultants of the tuples `f` with the points of the paths `δ`, and the factors agree at the two
ends of each path. -/
structure IsClosedGluing [TopologicalSpace E] (K : Set E) (f : E → SymmetricProductSpace S d)
    (δ : E → ℝ → S) (s : IsManifold.maximalAtlas 𝓘(ℂ) ω S → E × ℝ → ℂ) (F : E × ℝ → ℂ) : Prop where
  /-- The function is continuous. -/
  continuousOn : ContinuousOn F (K ×ˢ Icc 0 1)
  /-- The factors are continuous. -/
  continuousWithinAt : ∀ φ, ∀ a ∈ K ×ˢ Icc (0 : ℝ) 1, a ∈ pathDomain f δ φ →
    ContinuousWithinAt (s φ) (K ×ˢ Icc 0 1) a
  /-- They have no zeros. -/
  ne_zero : ∀ φ, ∀ a ∈ K ×ˢ Icc (0 : ℝ) 1, a ∈ pathDomain f δ φ → s φ a ≠ 0
  /-- They trivialise the transitions. -/
  transition : ∀ φ ψ, ∀ a ∈ K ×ˢ Icc (0 : ℝ) 1, a ∈ pathDomain f δ φ → a ∈ pathDomain f δ ψ →
    s φ a = s ψ a * pairSlope (fun z : E × ℝ => f z.1) (fun z => single (δ z.1 z.2)) φ ψ a
  /-- The function is their product with the resultants. -/
  eq_mul : ∀ φ, ∀ a ∈ K ×ˢ Icc (0 : ℝ) 1, a ∈ pathDomain f δ φ →
    F a = s φ a * resultant φ.1 (f a.1) (single (δ a.1 a.2))
  /-- They agree at the ends. -/
  closed : ∀ φ, ∀ z ∈ K, (z, (0 : ℝ)) ∈ pathDomain f δ φ → s φ (z, 1) = s φ (z, 0)

variable {s s' : IsManifold.maximalAtlas 𝓘(ℂ) ω S → E × ℝ → ℂ} {F F' : E × ℝ → ℂ}

/-- The domain of a chart at the end of a closed path. -/
theorem mem_pathDomain_one {φ : IsManifold.maximalAtlas 𝓘(ℂ) ω S} {z : E} (h : δ z 0 = δ z 1) :
    (z, (1 : ℝ)) ∈ pathDomain f δ φ ↔ (z, (0 : ℝ)) ∈ pathDomain f δ φ := by
  simp only [pathDomain, chartDomain, mem_ofPred_eq, h]

/-- A closed gluing is a gluing. -/
theorem IsClosedGluing.isGlued [TopologicalSpace E] (h : IsClosedGluing K f δ s F) :
    IsGlued (K ×ˢ Icc 0 1) (fun z : E × ℝ => f z.1) (fun z => single (δ z.1 z.2))
      (fun φ z => resultant φ.1 (f z.1) (single (δ z.1 z.2))) F :=
  ⟨s, fun φ a ha hd => ⟨h.continuousWithinAt φ a ha hd, h.ne_zero φ a ha hd⟩, h.transition,
    h.eq_mul⟩

/-- **Pullback** along a map of the parameters. -/
theorem IsClosedGluing.comp [TopologicalSpace E] {E' : Type*} [TopologicalSpace E'] {K' : Set E'}
    {g : E' → E} (h : IsClosedGluing K f δ s F) (hg : ContinuousOn g K') (hm : MapsTo g K' K) :
    IsClosedGluing K' (f ∘ g) (δ ∘ g) (fun φ a => s φ (g a.1, a.2)) fun a => F (g a.1, a.2) := by
  have hc : ContinuousOn (fun a : E' × ℝ => (g a.1, a.2)) (K' ×ˢ Icc 0 1) :=
    (hg.comp continuous_fst.continuousOn fun a ha => ha.1).prodMk continuous_snd.continuousOn
  have hm' : MapsTo (fun a : E' × ℝ => (g a.1, a.2)) (K' ×ˢ Icc 0 1) (K ×ˢ Icc 0 1) :=
    fun a ha => ⟨hm ha.1, ha.2⟩
  exact ⟨h.continuousOn.comp hc hm',
    fun φ a ha hd => ContinuousWithinAt.comp (f := fun a : E' × ℝ => (g a.1, a.2))
      (h.continuousWithinAt φ _ (hm' ha) hd) (hc a ha) hm',
    fun φ a ha hd => h.ne_zero φ _ (hm' ha) hd,
    fun φ ψ a ha hφ hψ => h.transition φ ψ _ (hm' ha) hφ hψ,
    fun φ a ha hd => h.eq_mul φ _ (hm' ha) hd, fun φ z hz hd => h.closed φ _ (hm hz) hd⟩

variable [RiemannSurface S] [Nonempty S]

/-- Every parameter and time lie in the domain of a chart. -/
theorem exists_mem_pathDomain (f : E → SymmetricProductSpace S d) (δ : E → ℝ → S) (a : E × ℝ) :
    ∃ φ, a ∈ pathDomain f δ φ := by
  obtain ⟨φ, hφ, h⟩ := exists_chart_two (f a.1) (single (δ a.1 a.2))
  exact ⟨⟨φ, hφ⟩, h⟩

section Values

variable [TopologicalSpace E]

/-- The function is closed along the paths. -/
theorem IsClosedGluing.apply_one (h : IsClosedGluing K f δ s F) {z : E} (hz : z ∈ K)
    (hδ : δ z 0 = δ z 1) : F (z, 1) = F (z, 0) := by
  obtain ⟨φ, hφ⟩ := exists_mem_pathDomain f δ (z, 0)
  rw [h.eq_mul φ (z, 1) ⟨hz, by simp⟩ ((mem_pathDomain_one hδ).2 hφ),
    h.eq_mul φ (z, 0) ⟨hz, by simp⟩ hφ, h.closed φ z hz hφ, hδ]

/-- The function has no zero where the path is off the tuple. -/
theorem IsClosedGluing.apply_ne_zero (h : IsClosedGluing K f δ s F) {a : E × ℝ}
    (ha : a ∈ K ×ˢ Icc (0 : ℝ) 1) (hδ : δ a.1 a.2 ∉ points (f a.1)) : F a ≠ 0 :=
  glued_resultant_ne_zero h.isGlued ha fun p hp q hq e =>
    hδ (by rwa [← mem_points_single.1 hq, ← e])

end Values

variable [NormedAddCommGroup E]

/-- **Two closed gluings** differ by a continuous factor without zeros that is closed along the
paths. -/
theorem IsClosedGluing.exists_unit (hfam : IsClosedFamily K f δ) (h : IsClosedGluing K f δ s F)
    (h' : IsClosedGluing K f δ s' F') :
    ∃ U : E × ℝ → ℂ, ContinuousOn U (K ×ˢ Icc 0 1) ∧ (∀ a ∈ K ×ˢ Icc (0 : ℝ) 1, U a ≠ 0) ∧
      (∀ a ∈ K ×ˢ Icc (0 : ℝ) 1, F' a = U a * F a) ∧ ∀ z ∈ K, U (z, 1) = U (z, 0) := by
  have hcoc := isCocycle_pairSlope hfam.continuousOn_fst hfam.continuousOn_single
  choose i hi using fun a : E × ℝ => exists_mem_pathDomain f δ a
  set U : E × ℝ → ℂ := fun a => s' (i a) a / s (i a) a with hU
  have hU_eq : ∀ a ∈ K ×ˢ Icc (0 : ℝ) 1, ∀ φ, a ∈ pathDomain f δ φ → s' φ a = U a * s φ a := by
    intro a ha φ hφ
    rw [h.transition φ (i a) a ha hφ (hi a), h'.transition φ (i a) a ha hφ (hi a), hU]
    have := h.ne_zero (i a) a ha (hi a)
    field_simp
  refine ⟨U, fun a ha => ?_, fun a ha => div_ne_zero (h'.ne_zero _ a ha (hi a))
    (h.ne_zero _ a ha (hi a)), fun a ha => ?_, fun z hz => ?_⟩
  · refine ((h'.continuousWithinAt _ a ha (hi a)).div (h.continuousWithinAt _ a ha (hi a))
      (h.ne_zero _ a ha (hi a))).congr_of_eventuallyEq ?_ rfl
    filter_upwards [eventually_mem_nhdsWithin, hcoc.mem_nhdsWithin _ a ha (hi a)] with b hbK hb
    show U b = s' (i a) b / s (i a) b
    rw [hU_eq b hbK _ hb, mul_div_cancel_right₀ _ (h.ne_zero _ b hbK hb)]
  · rw [h.eq_mul _ a ha (hi a), h'.eq_mul _ a ha (hi a), hU_eq a ha _ (hi a), mul_assoc]
  · have h₀ := hi (z, 0)
    have h₁ := (mem_pathDomain_one (hfam.closed z hz)).2 h₀
    have e₀ := hU_eq (z, 0) ⟨hz, by simp⟩ _ h₀
    have e₁ := hU_eq (z, 1) ⟨hz, by simp⟩ _ h₁
    rw [h'.closed _ z hz h₀, h.closed _ z hz h₀, e₀] at e₁
    exact (mul_right_cancel₀ (h.ne_zero _ _ ⟨hz, by simp⟩ h₀) e₁).symm

variable [NormedSpace ℝ E]

/-- **Closed gluings exist** over compact star-shaped sets. -/
theorem exists_isClosedGluing (hK : IsCompact K) (hray : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K)
    (hfam : IsClosedFamily K f δ) : ∃ s F, IsClosedGluing K f δ s F := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨fun _ _ => 1, fun _ => 0, by simp, by simp, by simp, by simp, by simp, by simp⟩
  have h0 : (0 : E) ∈ K := by simpa using hray z₀ hz₀ 0 (by simp)
  obtain ⟨F, hFc, s, hs, hsg, hFs⟩ := exists_isGlued_resultant (K := K ×ˢ Icc (0 : ℝ) 1)
    (hK.prod isCompact_Icc)
    (fun z hz t ht => ⟨hray _ hz.1 t ht, by
      simpa using ⟨mul_nonneg ht.1 hz.2.1, mul_le_one₀ ht.2 hz.2.1 hz.2.2⟩⟩)
    hfam.continuousOn_fst hfam.continuousOn_single
  choose i hi using fun z : E => exists_mem_pathDomain f δ (z, (0 : ℝ))
  have hmem : ∀ {z}, z ∈ K → (z, (0 : ℝ)) ∈ K ×ˢ Icc (0 : ℝ) 1 ∧
      (z, (1 : ℝ)) ∈ K ×ˢ Icc (0 : ℝ) 1 := fun hz => ⟨⟨hz, by simp⟩, hz, by simp⟩
  have hone : ∀ {z φ}, z ∈ K → (z, (0 : ℝ)) ∈ pathDomain f δ φ → (z, (1 : ℝ)) ∈ pathDomain f δ φ :=
    fun hz h => (mem_pathDomain_one (hfam.closed _ hz)).2 h
  -- the factor from the start of the path to its end
  set u : E → ℂ := fun z => s (i z) (z, 1) / s (i z) (z, 0) with hu
  have hu_eq : ∀ z ∈ K, ∀ φ, (z, (0 : ℝ)) ∈ pathDomain f δ φ →
      s φ (z, 1) = u z * s φ (z, 0) := fun z hz φ hφ => by
    have e₀ := hsg φ (i z) (z, 0) (hmem hz).1 hφ (hi z)
    have e₁ := hsg φ (i z) (z, 1) (hmem hz).2 (hone hz hφ) (hone hz (hi z))
    have hp : pairSlope (fun z : E × ℝ => f z.1) (fun z => single (δ z.1 z.2)) φ (i z) (z, 1) =
        pairSlope (fun z : E × ℝ => f z.1) (fun z => single (δ z.1 z.2)) φ (i z) (z, 0) := by
      simp only [pairSlope, hfam.closed z hz]
    rw [e₀, e₁, hp, hu]
    have := (hs (i z) (z, 0) (hmem hz).1 (hi z)).2
    field_simp
  have hu0 : ∀ z ∈ K, u z ≠ 0 := fun z hz =>
    div_ne_zero (hs _ _ (hmem hz).2 (hone hz (hi z))).2 (hs _ _ (hmem hz).1 (hi z)).2
  have hcoc := isCocycle_pairSlope hfam.continuousOn_fst hfam.continuousOn_single
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ K,
      Filter.Tendsto (fun w => (w, t)) (𝓝[K] z) (𝓝[K ×ˢ Icc 0 1] (z, t)) := fun t ht z hz =>
    tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun w : E => (w, t)).tendsto z).mono_left
      nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with w hw using ⟨hw, ht⟩⟩
  have huc : ContinuousOn u K := fun z hz => by
    have c₀ := (hs (i z) _ (hmem hz).1 (hi z)).1.tendsto.comp (hline 0 (by simp) z hz)
    have c₁ := (hs (i z) _ (hmem hz).2 (hone hz (hi z))).1.tendsto.comp (hline 1 (by simp) z hz)
    refine (c₁.div c₀ (hs (i z) _ (hmem hz).1 (hi z)).2).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      (hline 0 (by simp) z hz) (hcoc.mem_nhdsWithin (i z) _ (hmem hz).1 (hi z))] with w hw hwd
    show s (i z) (w, 1) / s (i z) (w, 0) = u w
    rw [hu_eq w hw (i z) hwd, mul_div_cancel_right₀ _ (hs (i z) _ (hmem hw).1 hwd).2]
  obtain ⟨L, hL, hLu⟩ := Complex.exists_continuousOn_log_of_starConvex
    (starConvex_zero_iff.2 fun z hz t ht₀ ht₁ => hray z hz t ⟨ht₀, ht₁⟩) h0 huc hu0
  set r : E × ℝ → ℂ := fun a => Complex.exp (-(a.2 * L a.1))
  have hrc : ContinuousOn r (K ×ˢ Icc 0 1) :=
    (((Complex.continuous_ofReal.comp continuous_snd).continuousOn.mul
      (hL.comp continuous_fst.continuousOn fun a ha => ha.1)).neg).cexp
  refine ⟨fun φ a => s φ a * r a, fun a => F a * r a, hFc.mul hrc,
    fun φ a ha hd => (hs φ a ha hd).1.mul (hrc a ha),
    fun φ a ha hd => mul_ne_zero (hs φ a ha hd).2 (Complex.exp_ne_zero _),
    fun φ ψ a ha hφ hψ => ?_, fun φ a ha hd => ?_, fun φ z hz hd => ?_⟩
  · simp only [hsg φ ψ a ha hφ hψ]
    ring
  · simp only [hFs φ a ha hd]
    ring
  · have r₀ : r (z, 0) = 1 := by simp [r]
    have r₁ : u z * r (z, 1) = 1 := by simp [r, ← hLu z hz, ← Complex.exp_add]
    show s φ (z, 1) * r (z, 1) = s φ (z, 0) * r (z, 0)
    rw [hu_eq z hz φ hd, r₀, mul_right_comm, r₁, one_mul, mul_one]

end FurtherNotions.TriangleChern

end
