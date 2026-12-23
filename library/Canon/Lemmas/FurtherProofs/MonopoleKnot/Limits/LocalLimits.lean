/-
Local limits of monopoles for families of metrics and perturbations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.FormLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckLimit

/-!
# Local limits in families

Monopoles for parameters of a family which converge have local limits if their energy on every
compact set is bounded.  Near a point either the metric is that of a neck and does not change, or at
most forms perturb the equations.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.hasLocalLimit`: local limits.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {S : SpincBundle T} (P : S.Family Λ)
  {l₀ : Λ}

omit [NormedSpace ℝ Λ] in
/-- A property which holds near the points of a slice holds near the slice. -/
private theorem eventually_slice {N : S.Neck} {p : Λ → M → Prop} {t₀ : ℝ} (ht : t₀ ∈ N.times)
    (h : ∀ y, ∀ᶠ z in 𝓝 (l₀, N.map (t₀, y)), p z.1 z.2) :
    ∀ᶠ z in 𝓝 (l₀, t₀), ∀ y, p z.1 (N.map (z.2, y)) := by
  have h1 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (l₀, t₀))
    (P := fun z y => p z.1 (N.map (z.2, y))) fun y _ => by
      have h2 : ContinuousAt (fun z : (Λ × ℝ) × N.datum.Slice => (z.1.1, N.map (z.1.2, z.2)))
          ((l₀, t₀), y) := by
        refine ContinuousAt.prodMk (by fun_prop) (ContinuousAt.comp (g := N.map)
          (f := fun z : (Λ × ℝ) × N.datum.Slice => (z.1.2, z.2)) (N.map.continuousAt ?_)
            (by fun_prop))
        rw [N.source_map]
        exact ⟨ht, mem_univ _⟩
      exact h2.eventually (h y)
  exact h1.mono fun z hz y => hz y (mem_univ y)

/-- The perturbations which act on one neck. -/
private theorem term_eq {N : S.Neck} {κ : Type*} [Fintype κ] {j : κ → P.Index}
    (hj : Function.Injective j)
    {q : κ → MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice}
    {hq : ∀ m, IsTame N.datum.isLocalFrameOn N.datum.field (q m)}
    (hN : ∀ m, (P.neckTerm (j m)).toNeck = N.perturb (hq m)) (l : Λ) (v : M → PairSpace) {x : M}
    (h : ∀ m ∉ range j, x ∉ (P.neckTerm m).support) :
    P.term l v x = P.form l x + ∑ m, (N.perturb (hq m)).term
      (fun t => P.coefficient (j m) l * (P.neckTerm (j m)).weight t) v x := by
  refine congrArg (P.form l x + ·) (Fintype.sum_of_injective j hj _ _ (fun m hm => ?_)
    fun m => ?_).symm
  · rw [(P.neckTerm m).term_eq_zero v (h m hm), smul_zero]
  · rw [← hN, Neck.smul_term]

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M]

/-- **Local limits**: monopoles for parameters which converge, with bounded energy on every compact
set, converge near each point, after gauge transformations and for a subsequence. -/
theorem hasLocalLimit (hN : ∀ m m', (P.neckTerm m).toNeck.IsPerturbation (P.neckTerm m').toNeck ∨
      Disjoint (P.neckTerm m).support (P.neckTerm m').support) {l : ℕ → Λ}
    (hl : Tendsto l atTop (𝓝 l₀)) {v : ℕ → M → PairSpace} (hv : ∀ n, S.pairs.IsSmooth (v n))
    (heq : ∀ K, IsCompact K → ∀ᶠ n in atTop, ∀ y ∈ K,
      S.theory.equation (P.metric (l n)) (v n) y + P.term (l n) (v n) y = 0)
    (hB : ∀ K, IsCompact K → ∃ B, ∀ᶠ n in atTop, ∫ y in K,
      (S.energyDensity (fun y => (v n y).fst) y + ‖(v n y).snd‖ ^ 4) ∂T.volume ≤ B) (x : M) :
    S.HasLocalLimit v x := by
  classical
  have hclosed (m : P.Index) : IsClosed (P.neckTerm m).support := (P.neckTerm m).isClosed_image
  by_cases hcase : ∀ m, x ∈ (P.neckTerm m).support → ∀ᶠ l in 𝓝 l₀, P.coefficient m l = 0
  · -- only forms act near the point
    have h1 : ∀ᶠ z in 𝓝 (l₀, x), ∀ m, P.coefficient m z.1 = 0 ∨ z.2 ∉ (P.neckTerm m).support := by
      refine eventually_all.2 fun m => ?_
      by_cases hx : x ∈ (P.neckTerm m).support
      · exact (continuousAt_fst.eventually (hcase m hx)).mono fun z hz => Or.inl hz
      · have h2 : ∀ᶠ y in 𝓝 x, y ∉ (P.neckTerm m).support := (hclosed m).isOpen_compl.mem_nhds hx
        exact ((continuousAt_snd (p := (l₀, x))).eventually h2).mono fun z hz => Or.inr hz
    rw [nhds_prod_eq] at h1
    obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 h1
    have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
    obtain ⟨K, hK, hKq, hKc⟩ := local_compact_nhds hq
    obtain ⟨B, hB⟩ := hB K hKc
    refine hasLocalLimit_of_form P.isSmoothFamily_metric hl P.contMDiffOn_form P.isForm hv hKc hK
      ?_ hB
    filter_upwards [heq K hKc, hl.eventually hp] with n h2 h3 y hy
    refine (congrArg (_ + ·) ?_).trans (h2 y hy)
    refine (add_zero (P.form (l n) y)).symm.trans
      (congrArg _ (Finset.sum_eq_zero fun m _ => ?_).symm)
    rcases hpq h3 (hKq hy) m with h4 | h4
    · exact (congrArg (· • _) h4).trans (zero_smul _ _)
    · rw [(P.neckTerm m).term_eq_zero (v n) h4, smul_zero]
  · -- the metric does not change near the slice of the neck
    push Not at hcase
    obtain ⟨m, ⟨⟨t₀, y₀⟩, ⟨ht₀, -⟩, rfl⟩, hm⟩ := hcase
    let N := (P.neckTerm m).toNeck
    have hsub (y : N.datum.Slice) : N.map (t₀, y) ∈ (P.neckTerm m).support :=
      mem_image_of_mem _ ⟨ht₀, mem_univ y⟩
    have ht : t₀ ∈ N.times := (P.neckTerm m).tsupport_weight_subset ht₀
    have h1 (y : N.datum.Slice) : ∀ᶠ z in 𝓝 (l₀, N.map (t₀, y)),
        (∀ᶠ y' in 𝓝 z.2, (P.metric z.1).toFun y' = 1) ∧
          ∀ m', N.IsPerturbation (P.neckTerm m').toNeck ∨ z.2 ∉ (P.neckTerm m').support := by
      refine Eventually.and ?_ (eventually_all.2 fun m' => ?_)
      · rcases P.isSeparated l₀ (N.map (t₀, y)) with h | h
        · exact h.eventually_nhds.mono fun z hz =>
            (Continuous.prodMk_right z.1).continuousAt.eventually hz
        · refine absurd ?_ hm
          filter_upwards [(Continuous.prodMk_left (N.map (t₀, y))).continuousAt.eventually h]
            with l hl using not_not.2 ((hl m).resolve_right (not_not.2 (hsub y)))
      · rcases hN m m' with h | h
        · exact Eventually.of_forall fun _ => Or.inl h
        · have h2 : ∀ᶠ y' in 𝓝 (N.map (t₀, y)), y' ∉ (P.neckTerm m').support :=
            (hclosed m').isOpen_compl.mem_nhds (disjoint_left.1 h (hsub y))
          exact ((continuousAt_snd (p := (l₀, N.map (t₀, y)))).eventually h2).mono
            fun z hz => Or.inr hz
    have h2 := eventually_slice (p := fun l x => (∀ᶠ y in 𝓝 x, (P.metric l).toFun y = 1) ∧
      ∀ m', N.IsPerturbation (P.neckTerm m').toNeck ∨ x ∉ (P.neckTerm m').support) ht h1
    rw [nhds_prod_eq] at h2
    obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 h2
    have h3 : ∀ᶠ t in 𝓝 t₀, t ∈ N.times := by
      have h4 : ∀ᶠ z in 𝓝 (t₀, y₀), z ∈ N.map.source :=
        N.map.open_source.mem_nhds (N.source_map ▸ ⟨ht, mem_univ _⟩)
      filter_upwards [(Continuous.prodMk_left y₀).continuousAt.eventually h4] with t h5
      exact (N.source_map ▸ h5 : (t, y₀) ∈ N.times ×ˢ univ).1
    obtain ⟨δ, hδ, hδq⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hq.and h3)
    rw [Real.closedBall_eq_Icc] at hδq
    have hs : Icc (t₀ - δ) (t₀ + δ) ×ˢ univ ⊆ N.map.source :=
      N.source_map ▸ prod_mono (fun t ht => (hδq ht).2) subset_rfl
    have hK : IsCompact (N.map '' (Icc (t₀ - δ) (t₀ + δ) ×ˢ univ)) :=
      (isCompact_Icc.prod isCompact_univ).image_of_continuousOn (N.map.continuousOn.mono hs)
    obtain ⟨B, hB⟩ := hB _ hK
    choose q' hq' hqN using fun m' : {m' // N.IsPerturbation (P.neckTerm m').toNeck} => m'.2
    refine N.hasLocalLimit (fun t ht => (hδq ht).2) hq' (β := fun m' l t =>
      P.coefficient m' l * (P.neckTerm m').weight t) (fun m' => ((P.contDiff_coefficient m').comp
        contDiff_fst).mul ((P.neckTerm m').contDiff_weight.comp contDiff_snd)) hl P.contMDiffOn_form
      P.isForm hv ?_ hB ⟨sub_lt_self t₀ hδ, lt_add_of_pos_right t₀ hδ⟩ y₀
    filter_upwards [heq _ hK, hl.eventually hp] with n h4 h5 t ht y
    have h6 := hpq h5 (hδq ht).1 y
    have hty : (t, y) ∈ Icc (t₀ - δ) (t₀ + δ) ×ˢ univ := ⟨ht, mem_univ y⟩
    have h7 := h4 _ (mem_image_of_mem N.map hty)
    rwa [S.theory_equation_eq (hv n) h6.1, P.term_eq Subtype.val_injective hqN _ _ fun m' hm' =>
      (h6.2 m').resolve_left fun h8 => hm' ⟨⟨m', h8⟩, rfl⟩, ← add_assoc] at h7

end FurtherProofs.MonopoleKnot.SpincBundle.Family
