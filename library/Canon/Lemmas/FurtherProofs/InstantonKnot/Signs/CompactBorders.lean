/-
Further unknowns and equations in a compact set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Bordered
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Jets

/-!
# Further unknowns and equations in a compact set

A Fredholm operator becomes invertible with finitely many further unknowns and equations.  They can
be moved a little, so they may live in a compact set.

## Main definition

* `FurtherProofs.InstantonKnot.LivesIn K S`: the further unknowns and equations of `S` live in
  `K`.

## Main results

* `FurtherProofs.InstantonKnot.exists_mem_of_dense`: they may live in dense sets.
* `FurtherProofs.InstantonKnot.exists_livesIn`: they may live in a compact set.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open ContinuousLinearMap MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The further unknowns and equations of an invertible operator can be moved to dense sets. -/
theorem exists_mem_of_dense {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p q : ℕ}
    {S : X × (Fin p → ℝ) →L[ℝ] Y × (Fin q → ℝ)} (hS : S.IsInvertible) {A : Set Y} (hA : Dense A)
    {B : Set X} (hB : Dense B) : ∃ (S' : X × (Fin p → ℝ) →L[ℝ] Y × (Fin q → ℝ)) (f : Fin p → Y)
      (g : Fin q → X), corner S' = corner S ∧ S'.IsInvertible ∧ (∀ i, f i ∈ A) ∧ (∀ j, g j ∈ B) ∧
        (∀ u, (S' (0, u)).1 = ∑ i, u i • f i) ∧ ∀ x j, (S' (x, 0)).2 j = ⟪g j, x⟫ := by
  let f (i : Fin p) : Y := (S (0, Pi.single i 1)).1
  let g' (j : Fin q) : X →L[ℝ] ℝ := .proj j ∘L .snd ℝ _ _ ∘L S ∘L .inl ℝ _ _
  let g (j : Fin q) : X := (InnerProductSpace.toDual ℝ X).symm (g' j)
  have hf (u : Fin p → ℝ) : (S (0, u)).1 = ∑ i, u i • f i := by
    have h := (fst ℝ _ _ ∘L S ∘L inr ℝ X (Fin p → ℝ)).toLinearMap.pi_apply_eq_sum_univ u
    refine h.trans (Finset.sum_congr rfl fun i _ => congrArg (fun w => u i • (S (0, w)).1) ?_)
    exact funext fun j => by simp [Pi.single_apply, eq_comm]
  have hg (x : X) (j : Fin q) : (S (x, 0)).2 j = ⟪g j, x⟫ :=
    (InnerProductSpace.toDual_symm_apply (y := g' j)).symm
  let Φ (v : (Fin p → Y) × (Fin q → X)) : X × (Fin p → ℝ) →L[ℝ] Y × (Fin q → ℝ) :=
    S + ∑ i, smulRightL ℝ (X × (Fin p → ℝ)) _ (.proj i ∘L .snd ℝ _ _)
        (v.1 i - f i, (0 : Fin q → ℝ)) +
      ∑ j, smulRightL ℝ _ _ (innerSL ℝ (v.2 j - g j) ∘L .fst ℝ X (Fin p → ℝ))
        ((0 : Y), (Pi.single j 1 : Fin q → ℝ))
  have hΦ : Continuous Φ := by fun_prop
  have h0 : Φ (f, g) = S := by simp [Φ, Prod.mk_zero_zero]
  obtain ⟨v, hv, hv1, hv2⟩ := ((dense_pi univ fun _ _ => hA).prod
    (dense_pi univ fun _ _ => hB)).inter_open_nonempty _
      (ContinuousLinearEquiv.isOpen.preimage hΦ) ⟨_, h0.symm ▸ hS⟩
  refine ⟨Φ v, v.1, v.2, ?_, hv, fun i => hv1 i trivial, fun j => hv2 j trivial, fun u => ?_,
    fun x j => ?_⟩
  · ext x
    simp [Φ, Prod.fst_sum]
  · simp [Φ, Prod.fst_sum, hf, smul_sub]
  · simp [Φ, Prod.snd_sum, hg, Pi.single_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : MetricBundle T V} {p q : ℕ}
  {K K' : Set M}

/-- The further unknowns and equations of the operator `S` live in the set `K`: the values which the
unknowns add vanish off `K`, and the equations do not see sections which vanish on `K`. -/
structure LivesIn (K : Set M) (S : F.jets × (Fin p → ℝ) →L[ℝ] Lp W 2 T.volume × (Fin q → ℝ)) :
    Prop where
  ae_eq_zero (u : Fin p → ℝ) : ∀ᵐ x ∂T.volume, x ∉ K → (S (0, u)).1 x = 0
  apply_eq_zero (J : F.jets) : J ∈ F.supportedJets Kᶜ → (S (J, 0)).2 = 0

theorem LivesIn.mono {S : F.jets × (Fin p → ℝ) →L[ℝ] Lp W 2 T.volume × (Fin q → ℝ)}
    (h : LivesIn K S) (hK : K ⊆ K') : LivesIn K' S where
  ae_eq_zero u := (h.ae_eq_zero u).mono fun _ hx hx' => hx fun hxK => hx' (hK hxK)
  apply_eq_zero J hJ :=
    h.apply_eq_zero J (MetricBundle.supportedJets_mono (compl_subset_compl.2 hK) hJ)

/-- Sections which live in different places are orthogonal. -/
private theorem inner_eq_zero {J J' : F.jets} (hJ : J ∈ F.supportedJets K)
    (hJ' : J' ∈ F.supportedJets Kᶜ) : ⟪J, J'⟫ = 0 := by
  have h1 : ⟪F.jetValue J, F.jetValue J'⟫ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hJ, hJ'] with x h1 h2
    by_cases hx : x ∈ K
    · rw [(h2 (not_not.2 hx)).1, inner_zero_right, Pi.zero_apply]
    · rw [(h1 hx).1, inner_zero_left, Pi.zero_apply]
  have h2 : ⟪F.jetGradient J, F.jetGradient J'⟫ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hJ, hJ'] with x h1 h2
    by_cases hx : x ∈ K
    · rw [(h2 (not_not.2 hx)).2, inner_zero_right, Pi.zero_apply]
    · rw [(h1 hx).2, inner_zero_left, Pi.zero_apply]
  exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- **Further unknowns and equations may live in a compact set.** -/
theorem exists_livesIn {S : F.jets × (Fin p → ℝ) →L[ℝ] Lp W 2 T.volume × (Fin q → ℝ)}
    (hS : S.IsInvertible) : ∃ (K : Set M)
      (S' : F.jets × (Fin p → ℝ) →L[ℝ] Lp W 2 T.volume × (Fin q → ℝ)),
        IsCompact K ∧ corner S' = corner S ∧ S'.IsInvertible ∧ LivesIn K S' := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have := Manifold.metrizableSpace I M
  have h1 : Dense {f : Lp W 2 T.volume | ∃ K, IsCompact K ∧ ∀ᵐ x ∂T.volume, x ∉ K → f x = 0} := by
    intro f
    refine EMetric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨ε', hε', hlt⟩ := exists_between hε
    obtain ⟨g, hg, hgε, -, hg'⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
      ENNReal.ofNat_ne_top hε'.ne'
    refine ⟨hg'.toLp g, ⟨tsupport g, hg, hg'.coeFn_toLp.mono fun x hx hx' =>
      hx.trans (image_eq_zero_of_notMem_tsupport hx')⟩, lt_of_le_of_lt ?_ hlt⟩
    rw [← Lp.toLp_coeFn f (Lp.memLp f), Lp.edist_toLp_toLp]
    exact hgε
  have h2 : Dense {J : F.jets | ∃ K, IsCompact K ∧ J ∈ F.supportedJets K} :=
    MetricBundle.jets_induction isClosed_closure fun J w hw hJ =>
      subset_closure ⟨_, hw, hJ.mem_supportedJets subset_rfl⟩
  obtain ⟨S', f, g, hc, hi, hf, hg, hf', hg'⟩ := exists_mem_of_dense hS h1 h2
  choose K₁ hK₁ hf using hf
  choose K₂ hK₂ hg using hg
  refine ⟨(⋃ i, K₁ i) ∪ ⋃ j, K₂ j, S', (isCompact_iUnion hK₁).union (isCompact_iUnion hK₂), hc, hi,
    fun u => ?_, fun J hJ => ?_⟩
  · rw [hf']
    refine Finset.sum_induction _ (fun f : Lp W 2 T.volume => ∀ᵐ x ∂T.volume, x ∉ _ → f x = 0)
      (fun f g hf hg => ?_) ((Lp.coeFn_zero W 2 T.volume).mono fun _ hx _ => hx) fun i _ => ?_
    · filter_upwards [hf, hg, Lp.coeFn_add f g] with x h1 h2 h3 hx
      rw [h3, Pi.add_apply, h1 hx, h2 hx, add_zero]
    · filter_upwards [hf i, Lp.coeFn_smul (u i) (f i)] with x h1 h2 hx
      rw [h2, Pi.smul_apply, h1 fun h => hx (.inl (mem_iUnion_of_mem i h)), smul_zero]
  · ext j
    rw [hg']
    exact inner_eq_zero (hg j) (MetricBundle.supportedJets_mono (compl_subset_compl.2
      ((subset_iUnion K₂ j).trans subset_union_right)) hJ)

end FurtherProofs.InstantonKnot
