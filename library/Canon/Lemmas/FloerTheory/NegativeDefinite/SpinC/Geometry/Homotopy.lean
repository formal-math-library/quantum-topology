/-
Homotopic maps and joinings give one structure on a trace.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.NormalForm

/-!
# Homotopies of glued data

A homotopy of the maps on the two ends and of the joinings, without zeros off finitely many whole
orbits, glues to a homotopy of independent fields off a one-manifold, so it keeps the structure.

## Main results

* `FloerTheory.NegativeDefinite.SpinC.TraceModel.gluedFields_spinC_eq_of_manifold`: the invariance.
* `FloerTheory.NegativeDefinite.SpinC.TraceModel.gluedFields_spinC_eq`: with the lines of a regular
  model as the one-manifold.
-/

open Module Set Filter Bundle FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.NegativeDefinite.SpinC.TraceModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {g : Metric4 X}
  {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {D : TraceModel X M N}

/-- **Homotopic data give one structure.**  The homotopies may have zeros or breaks over finitely
many feet, `E` on `M` and `E'` on `N`, whose orbits lie with the centre on a one-manifold `C`. -/
theorem gluedFields_spinC_eq_of_manifold [T2Space X] [T1Space M] [T1Space N]
    {P₀ P₁ : Finset (ℝ × M)} (F₀ : D.JoinData (P₀ : Set (ℝ × M)))
    (F₁ : D.JoinData (P₁ : Set (ℝ × M)))
    (hP₀ : ∀ q ∈ P₀, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q))
    (hP₁ : ∀ q ∈ P₁, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q))
    (E : Finset M)
    (hE₀ : ∀ q ∈ P₀, q.2 ∉ D.core → q.2 ∈ E) (hE₁ : ∀ q ∈ P₁, q.2 ∉ D.core → q.2 ∈ E)
    (E' : Finset N) {C : Set X} (hC : IsEmbeddedOneManifold C) (hcC : D.centre ∈ C)
    (hline : ∀ x ∈ D.lower.domain, D.lower.base x ∈ E → x ∈ C)
    (hline' : ∀ x ∈ D.upper.domain, D.upper.base x ∈ E' → x ∈ C)
    {a : ℝ → M → ℝ × ℂ} {b : ℝ → N → ℝ × ℂ} {H : ℝ → ℝ → M → ℝ × ℂ}
    (ha : ContinuousOn (fun p : ℝ × M => a p.1 p.2) (Icc 0 1 ×ˢ (E : Set M)ᶜ))
    (hb : ContinuousOn (fun p : ℝ × N => b p.1 p.2) (Icc 0 1 ×ˢ (E' : Set N)ᶜ))
    (hH : ContinuousOn (fun p : ℝ × ℝ × M => H p.1 p.2.1 p.2.2)
      (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ (D.core ∪ (E : Set M))ᶜ)))
    (ha0 : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∉ E, a σ y ≠ 0)
    (hb0 : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∉ E', b σ y ≠ 0)
    (hH0 : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, y ∉ D.core → y ∉ E → H σ s y ≠ 0)
    (hstart : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y, y ∉ D.core → y ∉ E → H σ 0 y = a σ y)
    (hend : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y, y ∉ D.core → y ∉ E →
      D.transfer y (H σ 1 y) = b σ (D.across y))
    (h₀ : (∀ y ∉ E, a 0 y = F₀.lowerMap y) ∧ (∀ y ∉ E', b 0 y = F₀.upperMap y) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, y ∉ D.core → y ∉ E → H 0 s y = F₀.joining s y)
    (h₁ : (∀ y ∉ E, a 1 y = F₁.lowerMap y) ∧ (∀ y ∉ E', b 1 y = F₁.upperMap y) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, y ∉ D.core → y ∉ E → H 1 s y = F₁.joining s y) :
    (pairOfFields oX g (gluedFields F₀ hP₀)).spinC =
      (pairOfFields oX g (gluedFields F₁ hP₁)).spinC := by
  classical
  have hout : ∀ {x}, x ∉ C → x ∈ D.lower.domain → D.lower.base x ∉ E := fun hx hl h =>
    hx (hline _ hl h)
  have hout' : ∀ {x}, x ∉ C → x ∈ D.upper.domain → D.upper.base x ∉ E' := fun hx hu h =>
    hx (hline' _ hu h)
  have hcx : ∀ x ∉ C, x ≠ D.centre := fun x hx e => hx (e ▸ hcC)
  have hsub : ∀ {P : Finset (ℝ × M)} (F : D.JoinData (P : Set (ℝ × M)))
      (hP : ∀ q ∈ P, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)),
      (∀ q ∈ P, q.2 ∉ D.core → q.2 ∈ E) → ((gluedFields F hP).points : Set X) ⊆ C := by
    intro P F hP hEP x hx
    simp only [gluedFields, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨q, ⟨hq, hy⟩, rfl⟩
    · exact hcC
    · obtain ⟨h, hbase, -⟩ := D.phase_phasePoint (Ioo_subset_Icc_self (F.mem_Ioo q hq)) hy
      exact hline _ h.1 (by rw [hbase]; exact hEP q hq hy)
  let W : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x := fun σ x => D.glue (a σ) (b σ) (H σ) x
  have hmem : ∀ {σ : ℝ} {x}, σ ∈ Icc (0 : ℝ) 1 → x ∉ C → x ∈ D.lower.domain → x ∈ D.upper.domain →
      (σ, D.phase x, D.lower.base x) ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ (D.core ∪ (E : Set M))ᶜ) :=
    fun hσ hx hl hu => ⟨hσ, D.phase_mem _, fun h =>
      h.elim ((D.mem_upper_iff _ hl).1 hu) (hout hx hl)⟩
  refine pairOfFields_spinC_eq hC (hsub F₀ hP₀ hE₀) (hsub F₁ hP₁ hE₁) (T := fun _ => D.T) (v := W)
    (D.continuousOn_T.comp continuous_snd.continuousOn fun q hq => hcx _ hq.2) ?_
    (fun σ hσ x hx => ?_) fun x hx => ⟨rfl, ?_, rfl, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro z
    let Z := ↥(Icc (0 : ℝ) 1 ×ˢ Cᶜ : Set (ℝ × X))
    have hp : Continuous fun z : Z => z.1.2 := continuous_snd.comp continuous_subtype_val
    have hs : Continuous fun z : Z => z.1.1 := continuous_fst.comp continuous_subtype_val
    have hH' : z.1.2 ∈ D.lower.domain → z.1.2 ∈ D.upper.domain →
        ContinuousAt (fun z : Z => H z.1.1 (D.phase z.1.2) (D.lower.base z.1.2)) z := fun hl hu => by
      have hpair : ContinuousAt (fun z : Z => (z.1.1, D.phase z.1.2, D.lower.base z.1.2)) z :=
        hs.continuousAt.prodMk (((D.continuousAt_phase hl hu).prodMk
          (D.lower.continuousOn_base.continuousAt (D.lower.isOpen_domain.mem_nhds hl))).comp
            (f := fun z : Z => z.1.2) hp.continuousAt)
      refine (hH _ (hmem z.2.1 z.2.2 hl hu)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hpair, ?_⟩)
      filter_upwards [hp.continuousAt.preimage_mem_nhds
        ((D.lower.isOpen_domain.inter D.upper.isOpen_domain).mem_nhds ⟨hl, hu⟩)] with w hw
      exact hmem w.2.1 w.2.2 hw.1 hw.2
    refine D.continuousAt_mixed (b := fun z : Z => z.1.2)
      (u := fun z : Z => D.lowerValue (a z.1.1) (H z.1.1) z.1.2)
      (u' := fun z : Z => D.upperValue (b z.1.1) (H z.1.1) z.1.2) hp.continuousAt
      (hcx _ z.2.2) (fun hl => ?_) fun hu => ?_
    · by_cases hu : z.1.2 ∈ D.upper.domain
      · refine (hH' hl hu).congr ?_
        filter_upwards [hp.continuousAt.preimage_mem_nhds (D.upper.isOpen_domain.mem_nhds hu)] with w hw
        rw [lowerValue, if_pos (mem_preimage.1 hw)]
      · have hn := D.lower.isOpen_domain.mem_nhds hl
        have hpair : ContinuousAt (fun z : Z => (z.1.1, D.lower.base z.1.2)) z :=
          hs.continuousAt.prodMk ((D.lower.continuousOn_base.continuousAt hn).comp
            (f := fun z : Z => z.1.2) hp.continuousAt)
        have hc : ContinuousAt (fun w : Z => a w.1.1 (D.lower.base w.1.2)) z := by
          refine (ha (z.1.1, D.lower.base z.1.2) ⟨z.2.1, hout z.2.2 hl⟩).tendsto.comp
            (tendsto_nhdsWithin_iff.2 ⟨hpair, ?_⟩)
          filter_upwards [hp.continuousAt.preimage_mem_nhds hn] with w hw
          exact ⟨w.2.1, hout w.2.2 hw⟩
        refine hc.congr ?_
        filter_upwards [hp.continuousAt.eventually (D.eventually_phase_eq_zero hl hu)] with w ⟨hwl, hw⟩
        by_cases hwu : w.1.2 ∈ D.upper.domain
        · rw [lowerValue, if_pos hwu, hw hwu,
            hstart _ w.2.1 _ ((D.mem_upper_iff _ hwl).1 hwu) (hout w.2.2 hwl)]
        · rw [lowerValue, if_neg hwu]
    · by_cases hl : z.1.2 ∈ D.lower.domain
      · refine ((((D.continuousOn_transfer.continuousAt (D.isClosed_core.isOpen_compl.mem_nhds
          ((D.mem_upper_iff _ hl).1 hu))).comp
          (D.lower.continuousOn_base.continuousAt (D.lower.isOpen_domain.mem_nhds hl))).comp
          (f := fun z : Z => z.1.2) hp.continuousAt).clm_apply (hH' hl hu)).congr ?_
        filter_upwards [hp.continuousAt.preimage_mem_nhds (D.lower.isOpen_domain.mem_nhds hl)] with w hw
        rw [upperValue, if_pos (mem_preimage.1 hw)]
        rfl
      · have hn := D.upper.isOpen_domain.mem_nhds hu
        have hpair : ContinuousAt (fun z : Z => (z.1.1, D.upper.base z.1.2)) z :=
          hs.continuousAt.prodMk ((D.upper.continuousOn_base.continuousAt hn).comp
            (f := fun z : Z => z.1.2) hp.continuousAt)
        have hc : ContinuousAt (fun w : Z => b w.1.1 (D.upper.base w.1.2)) z := by
          refine (hb (z.1.1, D.upper.base z.1.2) ⟨z.2.1, hout' z.2.2 hu⟩).tendsto.comp
            (tendsto_nhdsWithin_iff.2 ⟨hpair, ?_⟩)
          filter_upwards [hp.continuousAt.preimage_mem_nhds hn] with w hw
          exact ⟨w.2.1, hout' w.2.2 hw⟩
        refine hc.congr ?_
        filter_upwards [hp.continuousAt.eventually (D.eventually_phase_eq_one hu hl)] with w ⟨hwu, hw⟩
        by_cases hwl : w.1.2 ∈ D.lower.domain
        · rw [upperValue, if_pos hwl, hw hwl,
            hend _ w.2.1 _ ((D.mem_upper_iff _ hwl).1 hwu) (hout w.2.2 hwl),
            ← D.base_eq _ ⟨hwl, hwu⟩]
        · rw [upperValue, if_neg hwl]
  · refine D.linearIndependent_mixed (hcx x hx)
      (fun hl hu => by rw [upperValue, if_pos hl, lowerValue, if_pos hu]) (fun hl => ?_) fun hl => ?_
    · unfold lowerValue
      split
      · next hu =>
        exact hH0 σ hσ _ (D.phase_mem x) _ ((D.mem_upper_iff x hl).1 hu) (hout hx hl)
      · exact ha0 σ hσ _ (hout hx hl)
    · rw [upperValue, if_neg hl]
      exact hb0 σ hσ _ (hout' hx ((D.mem_or x (hcx x hx)).resolve_left hl))
  all_goals
    show D.glue _ _ _ x = D.glue _ _ _ x
    by_cases hl : x ∈ D.lower.domain
    · by_cases hu : x ∈ D.upper.domain
      · have hy := (D.mem_upper_iff x hl).1 hu
        simp only [glue, lowerValue, upperValue, if_pos hl, if_pos hu]
        first
          | rw [h₀.2.2 _ (D.phase_mem x) _ hy (hout hx hl)]
          | rw [h₁.2.2 _ (D.phase_mem x) _ hy (hout hx hl)]
      · simp only [glue, lowerValue, mixed, if_pos hl, if_neg hu]
        first
          | rw [h₀.1 _ (hout hx hl)]
          | rw [h₁.1 _ (hout hx hl)]
    · have hu := (D.mem_or x (hcx x hx)).resolve_left hl
      simp only [glue, mixed, upperValue, if_neg hl]
      first
        | rw [h₀.2.1 _ (hout' hx hu)]
        | rw [h₁.2.1 _ (hout' hx hu)]

/-- **Homotopic data give one structure.**  The homotopies may have zeros or breaks over the
finitely many feet `E` off the core and, on `N`, over `E'`, which only the whole orbits reach. -/
theorem gluedFields_spinC_eq [T2Space X] [T1Space M] [T1Space N] (hD : D.IsRegular)
    {P₀ P₁ : Finset (ℝ × M)} (F₀ : D.JoinData (P₀ : Set (ℝ × M)))
    (F₁ : D.JoinData (P₁ : Set (ℝ × M)))
    (hP₀ : ∀ q ∈ P₀, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q))
    (hP₁ : ∀ q ∈ P₁, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q))
    (E : Finset M) (hE : ∀ y ∈ E, y ∉ D.core)
    (hE₀ : ∀ q ∈ P₀, q.2 ∉ D.core → q.2 ∈ E) (hE₁ : ∀ q ∈ P₁, q.2 ∉ D.core → q.2 ∈ E)
    (E' : Finset N) (hE' : ∀ x ∈ D.upper.domain, D.upper.base x ∈ E' →
      x ∈ D.lower.domain ∧ D.lower.base x ∈ E)
    {a : ℝ → M → ℝ × ℂ} {b : ℝ → N → ℝ × ℂ} {H : ℝ → ℝ → M → ℝ × ℂ}
    (ha : ContinuousOn (fun p : ℝ × M => a p.1 p.2) (Icc 0 1 ×ˢ (E : Set M)ᶜ))
    (hb : ContinuousOn (fun p : ℝ × N => b p.1 p.2) (Icc 0 1 ×ˢ (E' : Set N)ᶜ))
    (hH : ContinuousOn (fun p : ℝ × ℝ × M => H p.1 p.2.1 p.2.2)
      (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ (D.core ∪ (E : Set M))ᶜ)))
    (ha0 : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∉ E, a σ y ≠ 0)
    (hb0 : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∉ E', b σ y ≠ 0)
    (hH0 : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, y ∉ D.core → y ∉ E → H σ s y ≠ 0)
    (hstart : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y, y ∉ D.core → y ∉ E → H σ 0 y = a σ y)
    (hend : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y, y ∉ D.core → y ∉ E →
      D.transfer y (H σ 1 y) = b σ (D.across y))
    (h₀ : (∀ y ∉ E, a 0 y = F₀.lowerMap y) ∧ (∀ y ∉ E', b 0 y = F₀.upperMap y) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, y ∉ D.core → y ∉ E → H 0 s y = F₀.joining s y)
    (h₁ : (∀ y ∉ E, a 1 y = F₁.lowerMap y) ∧ (∀ y ∉ E', b 1 y = F₁.upperMap y) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, y ∉ D.core → y ∉ E → H 1 s y = F₁.joining s y) :
    (pairOfFields oX g (gluedFields F₀ hP₀)).spinC =
      (pairOfFields oX g (gluedFields F₁ hP₁)).spinC := by
  obtain ⟨C, hC, hcC, hline⟩ := hD.lines E hE
  exact gluedFields_spinC_eq_of_manifold F₀ F₁ hP₀ hP₁ E hE₀ hE₁ E' hC hcC hline
    (fun x hu h => hline x (hE' x hu h).1 (hE' x hu h).2) ha hb hH ha0 hb0 hH0 hstart hend h₀ h₁

end FloerTheory.NegativeDefinite.SpinC.TraceModel

end
