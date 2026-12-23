/-
Ratios of systems of orientations of a straight pair multiply under juxtaposition.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Glue
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Gluing
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Representatives
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.StaticFrames
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Transports

/-!
# Ratios multiply

Two classes of discs between closed straight subsets that follow each other have representatives
that stand still at their ends, with one frame where they meet.  Framings of their operators for a
tamed path frame the glued operator, so the ratio of two systems of orientations multiplies.

## Main results

* `SeidelSmith.IsStraightPair.exists_sign_ratio`: two systems have a ratio over every class.
* `SeidelSmith.IsStraightPair.hasSignRatio_juxtapose`: ratios multiply.
-/

open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith.IsStraightPair

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The coefficients of a strip for a tamed path are Fredholm. -/
theorem isFredholmField (h : IsStraightPair (d := d) Tα Tβ)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hJ : IsTamedPath Tα Tβ J) {x y : X} {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X}
    (hr : r.IsOver φ) : IsFredholmField 4 two_lt_four four_ne_top (lead r J) r.potential := by
  obtain ⟨hA, hB⟩ := hasUniformDerivBounds_coefficients hr hJ.1
  obtain ⟨C, -, hC⟩ := hA.exists_norm_le
  obtain ⟨C', -, hC'⟩ := hB.exists_norm_le
  exact ⟨(hA.1 ()).continuousOn, (hB.1 ()).continuousOn,
    ⟨max C C', fun p hp => ⟨(hC () p hp).trans (le_max_left _ _),
      (hC' () p hp).trans (le_max_right _ _)⟩⟩,
    operator_eq_fieldOperator r J ▸ (h.realises_operator hI hJ hr).1,
    (h.realises_operator hI hJ hr).2⟩

variable [T2Space X] {x y z : ↥(Tα ∩ Tβ)}
  {o o' : CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) Tα Tβ}

/-- Two systems have a ratio over every class. -/
theorem exists_sign_ratio (h : IsStraightPair (d := d) Tα Tβ) (hα : IsClosed Tα)
    (hβ : IsClosed Tβ)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hJ : IsTamedPath Tα Tβ J)
    (o o' : CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) Tα Tβ)
    (φ : WhitneyClass Tα Tβ (x : X) y) : ∃ ε : ℤˣ, HasSignRatio o o' φ ε :=
  exists_hasSignRatio (h.hasFlatCharts hα hβ) (h.hasTransports hI hJ)
    (fun K hK => by rw [mem_singleton_iff.1 hK]; exact hJ.1)
    (fun K hK K' hK' => ⟨fun _ => J, fun _ _ => rfl, continuousOn_const,
      (mem_singleton_iff.1 hK).symm, (mem_singleton_iff.1 hK').symm⟩) o o' φ

/-- **Ratios multiply under juxtaposition.** -/
theorem hasSignRatio_juxtapose (h : IsStraightPair (d := d) Tα Tβ)
    (hα : IsClosed Tα) (hβ : IsClosed Tβ)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hJ : IsTamedPath Tα Tβ J) {φ : WhitneyClass Tα Tβ (x : X) y}
    {φ' : WhitneyClass Tα Tβ (y : X) z}
    {ε ε' : ℤˣ} (hφ : HasSignRatio o o' φ ε) (hφ' : HasSignRatio o o' φ' ε') :
    HasSignRatio o o' (juxtapose φ φ') (ε * ε') := by
  obtain ⟨r₀, R₀, hR₀, hr₀, he₀⟩ := h.exists_isOver_still hα hβ hJ x.2 y.2 φ
  obtain ⟨r₁, R₁, hR₁, hr₁, he₁⟩ := h.exists_isOver_still hα hβ hJ y.2 z.2 φ'
  set R := max R₀ R₁
  have hR : 0 ≤ R := hR₀.trans (le_max_left _ _)
  obtain ⟨l1, l2, l3, l4⟩ := frame_of_map_eq hr₀ (t := -R) fun s hs =>
    (he₀ (s, -R) ⟨hs, mem_univ _⟩).1 (neg_le_neg (le_max_left _ _))
  obtain ⟨r, hr, hst, hend⟩ := exists_isStaticBeyond hr₀ hR (fun p hp =>
    ⟨fun ht => (he₀ p hp).1 (ht.trans (neg_le_neg (le_max_left _ _))),
      fun ht => (he₀ p hp).2 ((le_max_left _ _).trans ht)⟩) l1 l2 l3 l4
  obtain ⟨m1, m2, m3, m4⟩ := frame_of_map_eq hr (t := R + 1) fun s hs => (hend s hs).2.1
  obtain ⟨r', hr', hst', hend'⟩ := exists_isStaticBeyond hr₁ hR (fun p hp =>
    ⟨fun ht => (he₁ p hp).1 (ht.trans (neg_le_neg (le_max_right _ _))),
      fun ht => (he₁ p hp).2 ((le_max_right _ _).trans ht)⟩) m1 m2 m3 m4
  have habs : |R + 1| = R + 1 := abs_of_nonneg (by linarith)
  have hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R + 1|) = r'.frame (s, -|R + 1|) := fun s hs => by
    rw [habs, (hend' s hs).1]
  have hover : ∀ T, |R + 1| < T → (r.glue r' T).IsOver (juxtapose φ φ') := fun T hT =>
    isOver_glue_juxtapose x.2 y.2 z.2 hr hr' hst hst' hT fun s hs =>
      ⟨hseam s hs, (eq_at_seam hr hr' hst hst' hseam hs le_rfl le_rfl).2.2.2⟩
  obtain ⟨f, hf⟩ := h.exists_framing hI hJ hr
  obtain ⟨f', hf'⟩ := h.exists_framing hI hJ hr'
  have hsup : ∀ S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      IsSupContinuous (fun _ : Unit => S) univ := fun S _ _ δ hδ =>
    Eventually.of_forall fun _ p _ => by simpa using hδ.le
  obtain ⟨T₁, hT₁⟩ := exists_isFraming_gluedBorder_field (K := (univ : Set Unit)) isCompact_univ
    (R := R + 1) (A := fun _ => lead r J) (B := fun _ => r.potential) (A' := fun _ => lead r' J)
    (B' := fun _ => r'.potential) (fun _ _ => h.isFredholmField hI hJ hr)
    (fun _ _ => h.isFredholmField hI hJ hr') (hsup _) (hsup _) (hsup _) (hsup _)
    (fun _ _ => ⟨fun s hs t t' ht ht' => by
        obtain ⟨e1, e2, e3, -⟩ := eq_at_seam hr hr' hst hst' hseam hs ht ht'
        simp only [lead, e1, e2, e3],
      fun s hs t t' ht ht' => (eq_at_seam hr hr' hst hst' hseam hs ht ht').2.2.2⟩)
    (fun T hT _ _ => by
      rw [← lead_glue]
      exact h.isFredholmField hI hJ (hover T hT))
    (f := f) (f' := f') (fun _ _ => by rwa [← operator_eq_fieldOperator])
    fun _ _ => by rwa [← operator_eq_fieldOperator]
  have hJ' : J ∈ ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) := mem_singleton J
  obtain ⟨T₀, hT₀⟩ := (hφ J r hJ' hr).glue (hφ' J r' hJ' hr') hJ' hr hr' hst hst' hseam hf hf'
  set T := max (max T₀ T₁) (|R + 1| + 1)
  have hψ := hover T (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
  have hg : (gluedBorder f f' T).IsFraming ((r.glue r' T).operator J) (stripSections d)
      (stripTargets d) (stripForms d) := by
    rw [operator_glue]
    exact hT₁ T ((le_max_right _ _).trans (le_max_left _ _)) () (mem_univ _)
  obtain ⟨δ, hδ⟩ := h.exists_sign_ratio hα hβ hI hJ o o' (juxtapose φ φ')
  exact (hδ J _ hJ' hψ).unique
    (hT₀ T ((le_max_left _ _).trans (le_max_left _ _)) _ hψ hg) hJ' hψ hg ▸ hδ

end SeidelSmith.IsStraightPair
