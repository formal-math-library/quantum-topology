/-
The ends of a set of discs with conditions where a disc with conditions of its own moves off.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SumFormula

/-!
# Ends where a disc with conditions moves off

Let a set of discs be cut out by conditions `D` and by conditions `G` that do not change under
translations.  Near a disc with the conditions `D` and another one with the conditions `G` that has
moved off, these are the conditions of the two discs.  So the set has an end there, with the sign of
the two discs, of which the second one has the time as a further condition.

## Main results

* `SeidelSmith.HasCutSign.hasFreeSign`: the sign of the disc that moves off.
* `SeidelSmith.exists_isSignedEnd_laterDiscs_append`,
  `SeidelSmith.exists_isSignedEnd_earlierDiscs_append`: the ends.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.GLUB (stripCurve IsSplicedAt translate_stripPointIn)

noncomputable section

namespace SeidelSmith

variable {d k l : ℕ} {X E : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [MetricSpace E] {e : X → E} {u v : C(closedBall (0 : ℂ) 1, X)}
  {M S S' : Set C(closedBall (0 : ℂ) 1, X)} {D : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ}
  {G : C(closedBall (0 : ℂ) 1, X) → Fin l → ℝ} {f : MeanCondition d X k} {h : MeanCondition d X l}

/-- Translating a disc that is near two discs moves the times of these. -/
theorem isSplicedAt_stripCurve_translate {ε a b : ℝ} {w : C(closedBall (0 : ℂ) 1, X)} (t : ℝ)
    (hw : IsSplicedAt (stripCurve e u) (stripCurve e v) ε a b (stripCurve e w)) :
    IsSplicedAt (stripCurve e u) (stripCurve e v) ε (a - t) (b - t)
      (stripCurve e (translate t w)) := by
  have h1 := hw.shift t
  have h2 : (fun s τ => stripCurve e w s (τ + t)) = stripCurve e (translate t w) := by
    funext s τ
    simp only [stripCurve, translate_stripPointIn]
  rwa [h2] at h1

/-- Conditions on the disc that stays and conditions on the disc that moves off to late times, which
do not change under translations, near the two discs. -/
theorem exists_forall_append_later (hf : f.IsGermBefore e M D S u v)
    (hh : h.IsGermAfter e M G S' u v) (hM : ∀ w ∈ M, ∀ t, translate t w ∈ M ∧
      G (translate t w) = G w ∧ (translate t w ∈ S' ↔ w ∈ S'))
    (hu : D u = f.value (stripForm u)) (hv : G v = h.value (stripForm v)) :
    ∃ ε > 0, ∀ b : ℝ, ∀ w ∈ M,
      IsSplicedAt (stripCurve e u) (stripCurve e v) ε 0 b (stripCurve e w) →
        Fin.append (D w) (G w) =
          Fin.append (f.value (stripForm w)) ((h.moved b).value (stripForm w)) ∧
        (w ∈ S ∩ S' ↔ Fin.append (D w) (G w) =
          Fin.append (f.value (stripForm u)) (h.value (stripForm v))) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := hf
  obtain ⟨ε₂, hε₂, h₂⟩ := hh
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun b w hw hs => ?_⟩
  have h0 := lt_min hε₁ hε₂
  obtain ⟨hD, hS⟩ := h₁ b w hw (hs.mono h0 (min_le_left _ _))
  obtain ⟨hwM, hwG, hwS⟩ := hM w hw b
  have h3 := isSplicedAt_stripCurve_translate b (hs.mono h0 (min_le_right _ _))
  rw [zero_sub, sub_self] at h3
  obtain ⟨hG, hS'⟩ := h₂ b _ hwM h3
  have h4 := (Fin.appendEquiv (α := ℝ) k l).injective.eq_iff (a := (D w, G w)) (b := (D u, G v))
  rw [Prod.mk_inj, ← hS, ← hwG, ← hS', hwS] at h4
  refine ⟨?_, ?_⟩
  · rw [hD, ← hwG, hG, MeanCondition.value_translate]
  · rw [← hu, ← hv, ← hwG]
    exact h4.symm

/-- Conditions on the disc that stays and conditions on the disc that moves off to early times,
which do not change under translations, near the two discs. -/
theorem exists_forall_append_earlier (hf : f.IsGermAfter e M D S u v)
    (hh : h.IsGermBefore e M G S' u v) (hM : ∀ w ∈ M, ∀ t, translate t w ∈ M ∧
      G (translate t w) = G w ∧ (translate t w ∈ S' ↔ w ∈ S'))
    (hu : G u = h.value (stripForm u)) (hv : D v = f.value (stripForm v)) :
    ∃ ε > 0, ∀ b : ℝ, ∀ w ∈ M,
      IsSplicedAt (stripCurve e u) (stripCurve e v) ε (-b) 0 (stripCurve e w) →
        Fin.append (D w) (G w) =
          Fin.append (f.value (stripForm w)) ((h.moved (-b)).value (stripForm w)) ∧
        (w ∈ S ∩ S' ↔ Fin.append (D w) (G w) =
          Fin.append (f.value (stripForm v)) (h.value (stripForm u))) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := hf
  obtain ⟨ε₂, hε₂, h₂⟩ := hh
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun b w hw hs => ?_⟩
  have h0 := lt_min hε₁ hε₂
  obtain ⟨hD, hS⟩ := h₁ b w hw (hs.mono h0 (min_le_left _ _))
  obtain ⟨hwM, hwG, hwS⟩ := hM w hw (-b)
  have h3 := isSplicedAt_stripCurve_translate (-b) (hs.mono h0 (min_le_right _ _))
  rw [sub_self, zero_sub, neg_neg] at h3
  obtain ⟨hG, hS'⟩ := h₂ b _ hwM h3
  have h4 := (Fin.appendEquiv (α := ℝ) k l).injective.eq_iff (a := (D w, G w)) (b := (D v, G u))
  rw [Prod.mk_inj, ← hS, ← hwG, ← hS', hwS] at h4
  refine ⟨?_, ?_⟩
  · rw [hD, ← hwG, hG, MeanCondition.value_translate]
  · rw [← hu, ← hv, ← hwG]
    exact h4.symm

section Sign

variable {d k l : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {E : Type*} [MetricSpace E] {e : X → E} {u v : C(closedBall (0 : ℂ) 1, X)}
  {G : C(closedBall (0 : ℂ) 1, X) → Fin l → ℝ} {T : C(closedBall (0 : ℂ) 1, X) → ℝ}
  (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
include hp hp' hα hβ hT hJ hF

/-- **The sign of the disc that moves off.**  A disc that is cut out by conditions which do not
change under translation and by its time has the same sign up to translation. -/
theorem HasCutSign.hasFreeSign {a a' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
    (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' v (l + 1)) {ε : ℤ}
    (hs : HasCutSign o J φ (fun w => Fin.append (G w) fun _ : Fin 1 => T w) v ε)
    {g : MeanCondition d X l}
    (hg : g.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G v)
    (htr : ∀ t, G (translate t v) = G v ∧ T (translate t v) = T v + t) :
    HasFreeSign o J φ v g ε := by
  obtain ⟨h, c, hh, hc, hs⟩ := hs.exists_append hp hp' hα hβ hT hJ hF hv
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ
  obtain ⟨Φ, Ψ, V, W, ρ, R, hD, ξ, hξ⟩ := hT.exists_sectionChart hJ p a.2 a'.2 hv.2.1 hv.2.2.2
  have htend : Tendsto (fun t => translate t v) (𝓝 0)
      (𝓝[moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ] v) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun t => translate_mem_moduliSpace hv t⟩
    have h1 : Tendsto (fun t => translate t v) (𝓝 0) (𝓝 (translate 0 v)) :=
      (continuous_comp_diskShift.tendsto ((0 : ℝ), v)).comp
        (tendsto_id.prodMk_nhds tendsto_const_nhds)
    rwa [FarFloer.Signs.translate_zero_eq] at h1
  refine ⟨hg.1, (hasDerivAt_const (0 : ℝ) (G v)).congr_of_eventuallyEq ?_, c, hc.1,
    ⟨1, one_pos, ((hasDerivAt_id (0 : ℝ)).const_add (T v)).congr_of_eventuallyEq ?_⟩,
    HasFieldSign.congr hT hJ hS hD hv hξ hs fun κ hκ => ?_⟩
  · filter_upwards [htend.eventually hg.2] with t ht
    rw [← ht, (htr t).1]
  · filter_upwards [htend.eventually hc.2] with t ht
    rw [← ht, (htr t).2]
    rfl
  · rw [hh.slope_eq hT hJ hS hD hv hξ hreg hg hκ]

variable (he : Topology.IsEmbedding e) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
  {a a' a'' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'} {ψ : WhitneyClass Tα Tβ (a' : X) a''}
  {χ : WhitneyClass Tα Tβ (a : X) a''} (hχ : juxtapose φ ψ = χ)
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (hneu : ∃ z z', u z ≠ u z')
  (hv : v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a' : X) a'' ψ) (hnev : ∃ z z', v z ≠ v z')
  {D : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {S S' : Set C(closedBall (0 : ℂ) 1, X)}
  (hG : IsCutOut J χ (fun w => Fin.append (D w) (G w))
    (S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ))
  (hreg : ∀ w ∈ S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ,
    IsRegularOfIndex p Tα Tβ J (a : X) a'' w (k + l + 1))
  (htr : ∀ w t, G (translate t w) = G w ∧ (translate t w ∈ S' ↔ w ∈ S'))
include he h𝒥 hχ hu hneu hv hnev hG hreg htr

/-- **The end where a disc with conditions moves off later.** -/
theorem exists_isSignedEnd_laterDiscs_append (hcu : cutSign o J φ D u ≠ 0)
    (hcv : cutSign o J ψ (fun w => Fin.append (G w) fun _ : Fin 1 => T w) v ≠ 0)
    (hTv : ∀ t, T (translate t v) = T v + t) {f : MeanCondition d X k} {h : MeanCondition d X l}
    (hf : f.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) D u)
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a' : X) a'' ψ) G v)
    (hfn : f.IsGermBefore e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ) D S u v)
    (hhn : h.IsGermAfter e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ) G S' u v) :
    ∃ L, IsSignedEnd (positiveCoordinates o J χ (fun w => Fin.append (D w) (G w))
        (S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ))
      (laterDiscs e (S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ) u v) L
        (-(cutSign o J φ D u *
          cutSign o J ψ (fun w => Fin.append (G w) fun _ : Fin 1 => T w) v)) := by
  subst hχ
  have hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X) := hJ.complex.1
  obtain ⟨h1, h2⟩ := hasCutSign_cutSign hcu
  obtain ⟨h3, h4⟩ := hasCutSign_cutSign hcv
  have hru := hT.isRegularOfIndex hJ hI a.2 a'.2 hu hp hp' h2.choose_spec.2.isCutOutWithIndex
  have hrv := hT.isRegularOfIndex hJ hI a'.2 a''.2 hv hp hp' h4.choose_spec.2.isCutOutWithIndex
  have hsu := h2.hasFieldSign hp hp' hα hβ hT hJ hF hu hru hf
  have hsv := h4.hasFreeSign hp hp' hα hβ hT hJ hF hv hrv hh fun t => ⟨(htr v t).1, hTv t⟩
  have hDu := hf.2.self_of_nhdsWithin hu
  have hGv := hh.2.self_of_nhdsWithin hv
  obtain ⟨hu', rfl⟩ := (mem_moduliSpace_iff hJ.1 a.2 a'.2).1 hu
  obtain ⟨hv', rfl⟩ := (mem_moduliSpace_iff hJ.1 a'.2 a''.2).1 hv
  obtain ⟨ε, hε, hn⟩ := exists_forall_append_later hfn hhn
    (fun w hw t => ⟨translate_mem_moduliSpace hw t, htr w t⟩) hDu hGv
  exact exists_isSignedEnd_laterDiscs he hp hp' hα hβ hT hJ hF h𝒥 hG hreg hu' hv' rfl hneu hnev h1
    h3 hru hrv hf.1 hsu hsv ⟨ε, hε, 0, fun b _ w hw hs => (hn b w hw hs).imp_right fun h =>
      (and_iff_left hw).trans h⟩

/-- **The end where a disc with conditions moves off earlier.** -/
theorem exists_isSignedEnd_earlierDiscs_append (hcv : cutSign o J ψ D v ≠ 0)
    (hcu : cutSign o J φ (fun w => Fin.append (G w) fun _ : Fin 1 => T w) u ≠ 0)
    (hTu : ∀ t, T (translate t u) = T u + t) {f : MeanCondition d X k} {h : MeanCondition d X l}
    (hf : f.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a' : X) a'' ψ) D v)
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G u)
    (hfn : f.IsGermAfter e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ) D S u v)
    (hhn : h.IsGermBefore e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ) G S' u v) :
    ∃ L, IsSignedEnd (positiveCoordinates o J χ (fun w => Fin.append (D w) (G w))
        (S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ))
      (earlierDiscs e (S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ) u v) L
        ((-1) ^ (k * (l + 1)) * (cutSign o J φ (fun w => Fin.append (G w) fun _ : Fin 1 => T w) u *
          cutSign o J ψ D v)) := by
  subst hχ
  have hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X) := hJ.complex.1
  obtain ⟨h1, h2⟩ := hasCutSign_cutSign hcv
  obtain ⟨h3, h4⟩ := hasCutSign_cutSign hcu
  have hrv := hT.isRegularOfIndex hJ hI a'.2 a''.2 hv hp hp' h2.choose_spec.2.isCutOutWithIndex
  have hru := hT.isRegularOfIndex hJ hI a.2 a'.2 hu hp hp' h4.choose_spec.2.isCutOutWithIndex
  have hsv := h2.hasFieldSign hp hp' hα hβ hT hJ hF hv hrv hf
  have hsu := h4.hasFreeSign hp hp' hα hβ hT hJ hF hu hru hh fun t => ⟨(htr u t).1, hTu t⟩
  have hDv := hf.2.self_of_nhdsWithin hv
  have hGu := hh.2.self_of_nhdsWithin hu
  obtain ⟨hu', rfl⟩ := (mem_moduliSpace_iff hJ.1 a.2 a'.2).1 hu
  obtain ⟨hv', rfl⟩ := (mem_moduliSpace_iff hJ.1 a'.2 a''.2).1 hv
  obtain ⟨ε, hε, hn⟩ := exists_forall_append_earlier hfn hhn
    (fun w hw t => ⟨translate_mem_moduliSpace hw t, htr w t⟩) hGu hDv
  exact exists_isSignedEnd_earlierDiscs he hp hp' hα hβ hT hJ hF h𝒥 hG hreg hu' hv' rfl hneu hnev h3
    h1 hru hrv hsu hf.1 hsv ⟨ε, hε, 0, fun b _ w hw hs => (hn b w hw hs).imp_right fun h =>
      (and_iff_left hw).trans h⟩

end Sign

end SeidelSmith
