import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Orientation

/-!
# Separation for a generator

In general position the only corners on a stem are its two ends, where the stem is tangent to the
direction at the basepoint or to its circle, and the same holds for the moved stems.  So the pushes
of two index data for one generator and one choice of orientations keep, at all small times, the
corners apart from the circles and the stems.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsTangentTo.image`: a diffeomorphism carries
  tangent lines.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.eventually_pushApartTwo_pair`:
  the separation. -/

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.TransverseField

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- **A diffeomorphism carries tangent lines** by its derivative. -/
theorem IsTangentTo.image {A : Set S} {p : S} {w : ℂ} (h : IsTangentTo A p w)
    (s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) :
    IsTangentTo (s '' A) (s p) ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s p : ℂ →L[ℝ] ℂ) w) := by
  intro η hη
  set φ := chartAt ℂ p
  set ψ := chartAt ℂ (s p)
  set f : ℂ → ℂ := fun z => ψ (s (φ.symm z)) with hf
  set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s p
  have hD : HasFDerivAt f D (φ p) := by
    have h' := ((s.contMDiff.mdifferentiable (by simp)) p).hasMFDerivAt.2
    simp [writtenInExtChartAt, f, φ, ψ, Function.comp_def] at h' ⊢
    exact h'.hasFDerivAt Filter.univ_mem
  set η₁ := min 1 (η / (2 * (‖D‖ + 1)))
  set η₂ := η / (2 * (‖w‖ + 1))
  have h₂ := Asymptotics.isLittleO_iff.1 hD.isLittleO (show 0 < η₂ by positivity)
  have htend : Tendsto φ (𝓝[A] p) (𝓝 (φ p)) :=
    (φ.continuousAt (mem_chart_source ℂ p)).tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ a in 𝓝[A] p, ∃ r : ℝ, ‖ψ (s a) - ψ (s p) -
      r • D w‖ ≤ η * |r| := by
    filter_upwards [h η₁ (lt_min one_pos (by positivity)), htend.eventually h₂,
      nhdsWithin_le_nhds (φ.open_source.mem_nhds (mem_chart_source ℂ p))] with a ⟨r, hr⟩ ha hsrc
    refine ⟨r, ?_⟩
    set u := φ a - φ p
    have hfa : f (φ a) = ψ (s a) := by simp only [hf, φ.left_inv hsrc]
    have hfp : f (φ p) = ψ (s p) := by simp only [hf, φ.left_inv (mem_chart_source ℂ p)]
    rw [hfa, hfp] at ha
    have hu : ‖u‖ ≤ (‖w‖ + 1) * |r| := by
      have := norm_le_norm_add_norm_sub' u (r • w)
      rw [norm_smul, Real.norm_eq_abs] at this
      nlinarith [mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (η / (2 * (‖D‖ + 1))))
        (abs_nonneg r)]
    have hDr : ‖D (u - r • w)‖ ≤ η / 2 * |r| := by
      refine (D.le_opNorm _).trans ?_
      have h1 : η₁ * (2 * (‖D‖ + 1)) ≤ η :=
        (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      have hη₁ : 0 ≤ η₁ := le_min zero_le_one (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hr (norm_nonneg D),
        mul_le_mul_of_nonneg_right h1 (abs_nonneg r), mul_nonneg hη₁ (abs_nonneg r)]
    have h2 : η₂ * ‖u‖ ≤ η / 2 * |r| := by
      refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans (le_of_eq ?_)
      simp only [η₂]
      field_simp
    have e : ψ (s a) - ψ (s p) - r • D w = (ψ (s a) - ψ (s p) - D u) + D (u - r • w) := by
      simp only [map_sub, map_smul]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (by linarith)
  have hmap : Filter.map s (𝓝[A] p) = 𝓝[s '' A] (s p) :=
    s.toHomeomorph.isEmbedding.map_nhdsWithin_eq A p
  rw [← hmap, eventually_map]
  exact hev

omit [RiemannSurface S] in
/-- Sets that agree near a point have the same tangent lines there. -/
theorem IsTangentTo.of_inter {A B U : Set S} {p : S} {w : ℂ} (h : IsTangentTo B p w) (hU : U ∈ 𝓝 p)
    (hAB : A ∩ U ⊆ B) : IsTangentTo A p w := fun η hη =>
  (h η hη).filter_mono <| by
    rw [← nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hU)]
    exact nhdsWithin_mono p hAB

namespace GradingModel

variable {n : ℕ} {M : GradingModel n} {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
  {x : SymmetricProductSpace M.Surface n} {ε ε' : Fin n → Bool} {I J : IndexData M.Surface}

/-- A standard circle meets a stem only in its end. -/
theorem eq_basePoint_of_mem {p : M.Surface} {i j : Fin n} (hp : p ∈ range (M.circle i))
    (h : p ∈ range (M.stem j)) : p = M.basePoint j := by
  obtain ⟨t, rfl⟩ := h
  rcases lt_or_ge t 1 with ht | ht
  · exact absurd (mem_iUnion.2 ⟨i, hp⟩) (M.stem_off j t ht)
  · exact M.stem_of_one_le j t ht

/-- The range of a stem is compact. -/
theorem isCompact_range_stem (M : GradingModel n) (j : Fin n) : IsCompact (range (M.stem j)) := by
  rw [show range (M.stem j) = M.stem j '' Icc 0 1 from (image_subset_range _ _).antisymm' ?_]
  · exact isCompact_Icc.image (M.stem_continuous j)
  rintro _ ⟨t, rfl⟩
  rcases le_total t 0 with ht | ht
  · exact ⟨0, left_mem_Icc.2 zero_le_one,
      by rw [M.stem_of_nonpos j t ht, M.stem_of_nonpos j 0 le_rfl]⟩
  · rcases le_total t 1 with ht' | ht'
    · exact ⟨t, ⟨ht, ht'⟩, rfl⟩
    · exact ⟨1, right_mem_Icc.2 zero_le_one,
        by rw [M.stem_of_one_le j t ht', M.stem_of_one_le j 1 le_rfl]⟩

/-- The moved circles are a curve family. -/
theorem isCurveFamily_movedCircle (M : GradingModel n)
    (s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface) : IsCurveFamily (M.movedCircle s) := by
  have hg := M.circle_attaching.isCurveFamily
  refine ⟨fun i => s.injective.comp (hg.injective i), fun i j hij => ?_,
    fun i => ((s.contMDiff.comp (M.circle_attaching.1 i).contMDiff).comp
      contMDiff_circleExp).of_le (by simp), fun i t => ?_⟩
  · show Disjoint (range (M.movedCircle s i)) (range (M.movedCircle s j))
    simp only [movedCircle, range_comp]
    exact (disjoint_image_iff s.injective).2 (hg.disjoint hij)
  · rw [movedCircle, MOV.velocity_comp (M.circle_attaching.1 i).contMDiff s.contMDiff]
    exact fun e => hg.velocity_ne_zero i t
      (MOV.injective_mfderiv s _ (e.trans (map_zero _).symm))

/-- **Separation**: two index data keep the corners apart from circles and stems at small times. -/
theorem eventually_pushApartTwo_pair (hs : M.IsGeneral s) {θ θ' : Fin n → ℝ}
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) = x)
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) = x)
    (hI : M.IsPairData s x ε ε' I) (hJ : M.IsPairData s x ε ε' J) {U : Set M.Surface}
    (hU : U = (⋃ k, range (M.circle k) ∪ range (M.stem k)) ∪
      ⋃ k, range (M.movedCircle s k) ∪ range (s ∘ M.stem k)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), PushApartTwo I.push J.push (M.cornerSet s x) U t ∧
      PushApartTwo I.push J.push U (M.cornerSet s x) t := by
  classical
  have hg := M.circle_attaching.isCurveFamily
  have hg' := M.isCurveFamily_movedCircle s
  have hsbase : s M.base = M.base := hs.mem.2 (mem_of_mem_nhds M.disc_mem)
  let A : (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) → Set M.Surface :=
    Sum.elim (Sum.elim (fun k => range (M.circle k)) fun k => range (M.stem k))
      (Sum.elim (fun k => range (M.movedCircle s k)) fun k => range (s ∘ M.stem k))
  have hUA : U = ⋃ i, A i := by
    rw [hU, iUnion_sum, iUnion_sum, iUnion_sum, iUnion_union_distrib, iUnion_union_distrib]
    rfl
  -- the corners lie on the standard or on the moved circles
  have hW : ∀ p ∈ M.cornerSet s x, p = M.base ∨
      (∀ j, p ∈ range (M.stem j) → p = M.basePoint j) ∧
        ∀ j, p ∈ range (s ∘ M.stem j) → p = s (M.basePoint j) := by
    have hmoved : ∀ {p : M.Surface} {i j : Fin n}, p ∈ range (M.movedCircle s i) →
        p ∈ range (s ∘ M.stem j) → p = s (M.basePoint j) := by
      rintro p i j ⟨t, rfl⟩ ⟨u, hu⟩
      exact congrArg s (eq_basePoint_of_mem (mem_range_self t) ⟨u, s.injective hu⟩)
    rintro p (rfl | (⟨i, rfl⟩ | ⟨i, rfl⟩) | hp)
    · exact Or.inl rfl
    · exact Or.inr ⟨fun j => eq_basePoint_of_mem (mem_range_self _),
        fun j h => absurd (Or.inr h) (hs.base_off i j)⟩
    · exact Or.inr ⟨fun j h => absurd (Or.inr h) (hs.moved_off i j),
        fun j => hmoved (mem_range_self _)⟩
    · obtain ⟨i, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hx.symm ▸ hp)
      obtain ⟨l, hl⟩ := SymmetricProductSpace.mem_points_mk.1 (hx'.symm ▸ hp)
      exact Or.inr ⟨fun j => eq_basePoint_of_mem (mem_range_self _),
        fun j => hmoved ⟨_, hl⟩⟩
  have hfin : (M.cornerSet s x).Finite :=
    Finite.insert _ (((finite_range _).union (finite_range _)).union
      ((finite_range fun k => M.circle k (Circle.exp (θ k))).subset fun p hp =>
        SymmetricProductSpace.mem_points_mk.1 (hx.symm ▸ hp)))
  have hcompact : ∀ i, IsCompact (A i) := by
    rintro ((k | k) | (k | k))
    · exact isCompact_range (hg.continuous k)
    · exact M.isCompact_range_stem k
    · exact isCompact_range (hg'.continuous k)
    · show IsCompact (range (s ∘ M.stem k))
      rw [range_comp]
      exact (M.isCompact_range_stem k).image s.continuous
  -- both fields are to the left of every oriented circle
  have hcirc : ∀ {g : Fin n → Circle → M.Surface} {δ : Fin n → Bool}, IsCurveFamily g →
      IsSystemData I (M.cornerSet s x) M.base (orient δ g) →
      IsSystemData J (M.cornerSet s x) M.base (orient δ g) → ∀ k t,
        0 < (conj (velocity (g k) t) * I.field (g k t)).im *
          (conj (velocity (g k) t) * J.field (g k t)).im := by
    intro g δ hg hgI hgJ k t
    obtain ⟨u, hu⟩ : ∃ u, (if δ k then u else u⁻¹) = t :=
      ⟨if δ k then t else t⁻¹, by cases δ k <;> simp⟩
    have h₁ := hgI.pointsTo k u
    have h₂ := hgJ.pointsTo k u
    simp only [one_mul, velocity_orient hg, orient, hu] at h₁ h₂
    cases h : δ k <;>
      simp only [signOf, h, Bool.false_eq_true, if_false, if_true, Int.cast_neg, Int.cast_one, one_mul, map_neg, neg_mul, Complex.neg_im, neg_pos] at h₁ h₂
    · exact mul_pos_of_neg_of_neg h₁ h₂
    · exact mul_pos h₁ h₂
  have hside : ∀ p ∈ M.cornerSet s x, ∀ i, p ∈ A i →
      ∃ w, IsTangentTo (A i) p w ∧ 0 < (conj w * I.field p).im * (conj w * J.field p).im := by
    intro p hp i hpi
    rcases i with (k | k) | (k | k) <;> simp only [A, Sum.elim_inl, Sum.elim_inr] at hpi ⊢
    · obtain ⟨t, rfl⟩ := hpi
      exact ⟨_, isTangentTo_circle hg k t, hcirc hg hI.standard hJ.standard k t⟩
    · rcases hW p hp with rfl | ⟨h, -⟩
      · exact ⟨_, M.stem_start k, mul_pos hI.stem_side hJ.stem_side⟩
      · rw [h k hpi]
        exact ⟨_, M.stem_tangent k, hcirc hg hI.standard hJ.standard k _⟩
    · obtain ⟨t, rfl⟩ := hpi
      exact ⟨_, isTangentTo_circle hg' k t, hcirc hg' hI.moved hJ.moved k t⟩
    · rcases hW p hp with rfl | ⟨-, h⟩
      · refine ⟨_, (M.stem_start k).of_inter M.disc_mem ?_, mul_pos hI.stem_side hJ.stem_side⟩
        rintro q ⟨⟨t, rfl⟩, hq⟩
        exact ⟨t, (s.injective (hs.mem.2 hq)).symm⟩
      · rw [h k hpi, range_comp]
        refine ⟨_, (M.stem_tangent k).image s, ?_⟩
        have e := hcirc hg' hI.moved hJ.moved k (Circle.exp (M.baseAngle k))
        rwa [movedCircle, MOV.velocity_comp (M.circle_attaching.1 k).contMDiff s.contMDiff] at e
  rw [hUA]
  exact eventually_pushApartTwo hI.index.push hJ.index.push hfin hcompact hside

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
