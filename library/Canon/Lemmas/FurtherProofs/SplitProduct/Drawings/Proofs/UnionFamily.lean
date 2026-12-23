/-
The union of two families of links with disjoint projections.
-/
import Canon.Lemmas.FloerLinks.PlanarStep.Motion
import Canon.Lemmas.Knot.Beside.Frame
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Beside
import Canon.Lemmas.FurtherProofs.SplitProduct.JointStates
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Unions of families

Two smooth families of links whose projections are regular and do not meet between the times `0`
and `1` have a family of unions, and where diagrams side by side draw two links their union is
drawn by the whole.

* `FurtherProofs.SplitProduct.exists_clock`: a clock that stays near the unit interval.
* `FurtherProofs.SplitProduct.exists_unionFamily`: **the family of unions.**
* `FurtherProofs.SplitProduct.Beside.draws_append`: the drawing of a union.
-/

open GlFoam FoamCat Set Diagram Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3

/-- A smooth clock that keeps the unit interval and stays in an open set about it. -/
theorem exists_clock {O : Set ℝ} (hO : IsOpen O) (hsub : Icc (0 : ℝ) 1 ⊆ O) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ t, σ t ∈ O) ∧ ∀ t ∈ Icc (0 : ℝ) 1, σ t = t := by
  obtain ⟨δ, hδ, hth⟩ := isCompact_Icc.exists_thickening_subset_open hO hsub
  let β : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1 / 2 + δ / 2, by norm_num, by linarith⟩
  refine ⟨fun t => t * β t, contDiff_id.mul β.contDiff, fun t => ?_, fun t ht => ?_⟩
  · by_cases h : β.rOut ≤ dist t (1 / 2)
    · show t * β t ∈ O
      rw [β.zero_of_le_dist h, mul_zero]
      exact hsub ⟨le_rfl, zero_le_one⟩
    · have h' : |t - 1 / 2| < 1 / 2 + δ / 2 := Real.dist_eq t (1 / 2) ▸ not_le.1 h
      rw [abs_lt] at h'
      have h₀ := β.nonneg (x := t)
      have h₁ := β.le_one (x := t)
      refine hth (Metric.mem_thickening_iff.2 ⟨max 0 (min 1 (t * β t)),
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩)
      rw [Real.dist_eq, abs_lt]
      rcases le_total 0 t with ht | ht
      · rw [max_eq_right (le_min zero_le_one (mul_nonneg ht h₀))]
        have := mul_le_of_le_one_right ht h₁
        constructor <;> rcases min_choice 1 (t * β t) with e | e <;> rw [e] <;>
          nlinarith [min_le_left 1 (t * β t), min_le_right 1 (t * β t)]
      · have h2 : t * β t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht h₀
        rw [min_eq_right (h2.trans zero_le_one), max_eq_left h2]
        have := le_mul_of_le_one_right ht h₁
        constructor <;> linarith
  · show t * β t = t
    rw [β.one_of_mem_closedBall, mul_one]
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    obtain ⟨h₀, h₁⟩ := ht
    constructor <;> show _ ≤ _ <;> linarith

variable {m n : ℕ}

/-- Links with disjoint projections have disjoint points. -/
theorem ne_of_disjoint_proj
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hd : Disjoint (planeProj '' L.carrier) (planeProj '' L'.carrier)) (i j s t) :
    L i s ≠ L' j t := fun e =>
  Set.disjoint_left.1 hd ⟨_, mem_iUnion.2 ⟨i, s, rfl⟩, rfl⟩
    ⟨_, mem_iUnion.2 ⟨j, t, rfl⟩, congrArg planeProj e.symm⟩

/-- Two links with regular projections that do not meet have a union with a regular projection. -/
theorem exists_isProjectionOf_append
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : ∃ P : PlaneDiagram m, P.IsProjectionOf L)
    (hL' : ∃ P : PlaneDiagram n, P.IsProjectionOf L')
    (hd : Disjoint (planeProj '' L.carrier) (planeProj '' L'.carrier))
    (hne : ∀ i j s t, L i s ≠ L' j t) :
    ∃ P : PlaneDiagram (m + n), P.IsProjectionOf (L.append L' hne) := by
  obtain ⟨P, hP⟩ := hL
  obtain ⟨P', hP'⟩ := hL'
  have happ : P.Apart P' := fun i j s t e => by
    rw [hP.1, hP'.1] at e
    replace e := congrArg FloerLinks.PlanarStep.planeHomeo e
    rw [FloerLinks.PlanarStep.planeHomeo_vertProj,
      FloerLinks.PlanarStep.planeHomeo_vertProj] at e
    exact Set.disjoint_left.1 hd ⟨_, mem_iUnion.2 ⟨i, s, rfl⟩, rfl⟩
      ⟨_, mem_iUnion.2 ⟨j, t, rfl⟩, e.symm⟩
  exact ⟨_, PlaneDiagram.isProjectionOf_beside (h := happ) hP hP' hne⟩

variable {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {Ψ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Moving links are disjoint at nearby times. -/
theorem isOpen_setOf_disjoint (hΦ : ∀ i, Continuous fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hΨ : ∀ j, Continuous fun p : ℝ × ℝ => Ψ p.1 j p.2) :
    IsOpen {t : ℝ | ∀ i j s u, Φ t i s ≠ Ψ t j u} := by
  refine isOpen_iff_eventually.2 fun t₀ ht₀ => ?_
  have hper : ∀ {l : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l)
      (i : Fin l) (s : ℝ), ∃ s' ∈ Icc (0 : ℝ) (2 * Real.pi), L i s' = L i s := fun L i s => by
    have hmem : L i s ∈ range (L i) := mem_range_self s
    rw [← (L.periodic i).image_Icc (by positivity : (0 : ℝ) < 2 * Real.pi) 0, zero_add] at hmem
    exact hmem
  have key : ∀ᶠ t in 𝓝 t₀, ∀ q ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      ∀ i j, Φ t i q.1 ≠ Ψ t j q.2 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q _ => ?_
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    exact (isOpen_ne_fun
      ((hΦ i).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      ((hΨ j).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).mem_nhds
      (show (t₀, q) ∈ _ from ht₀ i j q.1 q.2)
  refine key.mono fun t ht i j s u e => ?_
  obtain ⟨s', hs', es⟩ := hper (Φ t) i s
  obtain ⟨u', hu', eu⟩ := hper (Ψ t) j u
  exact ht (s', u') ⟨hs', hu'⟩ i j (es.trans (e.trans eu.symm))

/-- **The family of unions.** -/
theorem exists_unionFamily (hΦc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hΨc : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => Ψ p.1 j p.2)
    (hΦ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ P : PlaneDiagram m, P.IsProjectionOf (Φ t))
    (hΨ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ P : PlaneDiagram n, P.IsProjectionOf (Ψ t))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1,
      Disjoint (planeProj '' (Φ t).carrier) (planeProj '' (Ψ t).carrier))
    {l : ℕ} (hl : m + n = l) :
    ∃ (W : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l)
      (ι : Fin m → Fin l) (κ : Fin n → Fin l),
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => W p.1 i p.2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (W t).carrier = (Φ t).carrier ∪ (Ψ t).carrier ∧
        (∃ P : PlaneDiagram l, P.IsProjectionOf (W t)) ∧
        (∀ i s, W t (ι i) s = Φ t i s) ∧ ∀ j s, W t (κ j) s = Ψ t j s) ∧
      ∀ (D : DrawnDiagram) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
        (∀ hne, Draws D ((Φ 0).append (Ψ 0) hne) h) → Draws D (W 0) h := by
  subst hl
  obtain ⟨σ, hσ, hσO, hσt⟩ := exists_clock
    (isOpen_setOf_disjoint (fun i => (hΦc i).continuous) fun j => (hΨc j).continuous)
    fun t ht => ne_of_disjoint_proj (hd t ht)
  have he : ∀ t ∈ Icc (0 : ℝ) 1, ∀ h, (Φ (σ t)).append (Ψ (σ t)) (hσO t) =
      (Φ t).append (Ψ t) h := by
    intro t ht
    generalize hσO t = h'
    revert h'
    rw [hσt t ht]
    intros; rfl
  refine ⟨fun t => (Φ (σ t)).append (Ψ (σ t)) (hσO t), Fin.castAdd n, Fin.natAdd m, fun i => ?_,
    fun t ht => ?_, fun D h H => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Knot.Link.append_castAdd]
      exact (hΦc i).comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)
    · simp only [Knot.Link.append_natAdd]
      exact (hΨc j).comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)
  · have hne := ne_of_disjoint_proj (hd t ht)
    simp only [he t ht hne]
    exact ⟨Knot.Link.carrier_append _ _ hne,
      exists_isProjectionOf_append (hΦ t ht) (hΨ t ht) (hd t ht) hne,
      fun i s => Knot.Link.append_castAdd _ _ hne i s,
      fun j s => Knot.Link.append_natAdd _ _ hne j s⟩
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hne := ne_of_disjoint_proj (hd 0 h0)
    show Draws D ((Φ (σ 0)).append (Ψ (σ 0)) (hσO 0)) h
    rw [he 0 h0 hne]
    exact H hne

/-- **Diagrams side by side draw the union of what they draw.** -/
theorem Beside.draws_append {D D' D'' : DrawnDiagram} (B : Beside D D' D'')
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h₁ h₂ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hD : Draws D L h₁) (hD' : Draws D' L' h₂)
    (hne : ∀ i j s t, L i s ≠ L' j t) (hh : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = h x)
    (hP : ∃ P : PlaneDiagram (m + n), P.IsProjectionOf (L.append L' hne))
    (e₁ : EqOn h h₁ (diagramSupport D)) (e₂ : EqOn h h₂ (diagramSupport D')) :
    Draws D'' (L.append L' hne) h := by
  obtain ⟨-, -, comp, u, hu, hjoin, hall, hover⟩ := hD
  obtain ⟨-, -, comp', u', hu', hjoin', hall', hover'⟩ := hD'
  let C : Fin D.numEdges ⊕ Fin D'.numEdges → Fin (m + n) :=
    Sum.elim (fun a => Fin.castAdd _ (comp a)) fun b => Fin.natAdd _ (comp' b)
  have hmem : ∀ {E : DrawnDiagram} e, ∀ s ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap (E.tail e) (E.head e) s ∈ diagramSupport E := fun {E} e s hs =>
    mem_iUnion.2 ⟨e, by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ hs⟩
  refine ⟨hh, hP, fun e => C (B.edge.symm e), fun e => Sum.elim u u' (B.edge.symm e), fun e => ?_,
    fun e e' he => ?_, fun i θ => ?_, fun c s hs s' hs' he => ?_⟩
  · obtain ⟨x, rfl⟩ := B.edge.surjective e
    simp only [Equiv.symm_apply_apply, B.tail_eq, B.head_eq]
    rcases x with e | e <;> simp only [C, Sum.elim_inl, Sum.elim_inr, Knot.Link.append_castAdd,
      Knot.Link.append_natAdd]
    · exact ⟨(hu e).1, (hu e).2.1, fun s hs => by rw [(hu e).2.2 s hs, e₁ (hmem e s hs)]⟩
    · exact ⟨(hu' e).1, (hu' e).2.1, fun s hs => by rw [(hu' e).2.2 s hs, e₂ (hmem e s hs)]⟩
  · obtain ⟨x, rfl⟩ := B.edge.surjective e
    obtain ⟨y, rfl⟩ := B.edge.surjective e'
    rw [B.tail_eq, B.head_eq] at he
    simp only [Equiv.symm_apply_apply]
    rcases x with e | e <;> rcases y with e' | e' <;>
      simp only [C, Sum.elim_inl, Sum.elim_inr, Knot.Link.append_castAdd,
        Knot.Link.append_natAdd] at he ⊢
    · exact hjoin e e' he
    · exact absurd (congrArg Prod.fst he) (ne_of_gt ((B.left e).2.trans (B.right e').1))
    · exact absurd (congrArg Prod.fst he) (ne_of_lt ((B.left e').1.trans (B.right e).2))
    · exact hjoin' e e' he
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain ⟨e, s, hs, he⟩ := hall i θ
      exact ⟨B.edge (.inl e), s, hs, by simpa [C] using he⟩
    · obtain ⟨e, s, hs, he⟩ := hall' i θ
      exact ⟨B.edge (.inr e), s, hs, by simpa [C] using he⟩
  · obtain ⟨x, rfl⟩ := B.cross.surjective c
    simp only [B.over_eq, B.under_eq, B.tail_eq, B.head_eq, Equiv.symm_apply_apply] at he ⊢
    rcases x with c | c <;>
      simp only [C, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Knot.Link.append_castAdd,
        Knot.Link.append_natAdd] at he ⊢
    exacts [hover c s hs s' hs' he, hover' c s hs s' hs' he]

end FurtherProofs.SplitProduct
