/-
Families of monopole equations with further perturbations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.One
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.AddForm

/-!
# Further perturbations

Finitely many perturbations with compact support may be added to a family of Seiberg-Witten
equations for a fixed metric, with coefficients which depend on the parameter.  Each of them is the
sum of a perturbation of slices and a self-dual form.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.addTerms`: the new family.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.addTerms_term`: its perturbations.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- A perturbation which acts for some time only has compact support. -/
theorem NeckTerm.isCompact_support {Q : S.NeckTerm} (h : HasCompactSupport Q.weight) :
    IsCompact Q.support :=
  (h.isCompact.prod isCompact_univ).image_of_continuousOn
    (Q.map.continuousOn.mono (Q.source_map ▸ prod_mono_left Q.tsupport_weight_subset))

namespace Family

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : S.Family Λ)
  (hP : ∀ l, P.metric l = 1) {J : Type} [Fintype J] {R : J → S.NeckTerm}
  (hR : ∀ j, HasCompactSupport (R j).weight) {η : J → M → PairSpace} (hη : ∀ j, S.IsForm (η j))
  {b : J → Λ → ℝ} (hb : ∀ j, ContDiff ℝ ∞ (b j))

/-- The family with the sums of the perturbations `R j` of slices and the self-dual forms `η j` as
further perturbations, with the coefficients `b j`. -/
@[simps metric Index neckTerm coefficient]
def addTerms : S.Family Λ where
  metric := P.metric
  isSmoothFamily_metric := P.isSmoothFamily_metric
  core := P.core ∪ ⋃ j, (R j).support ∪ tsupport (η j)
  isCompact_core := P.isCompact_core.union
    (isCompact_iUnion fun j => (NeckTerm.isCompact_support (hR j)).union (hη j).hasCompactSupport)
  metric_eq_one l _ hx := P.metric_eq_one l fun h => hx (.inl h)
  form l x := P.form l x + ∑ j, b j l • η j x
  contMDiffOn_form k := by
    have h1 (j : J) : ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace) ∞
        (fun z : Λ × M => b j z.1 • S.targets.read k (η j) z.2) (univ ×ˢ T.source k) :=
      ((hb j).contMDiff.comp contMDiff_fst).contMDiffOn.smul
        (((hη j).isSmooth k).comp contMDiffOn_snd fun _ hz => hz.2)
    refine ((P.contMDiffOn_form k).add (contMDiffOn_finsetSum (t := Finset.univ) fun j _ =>
      h1 j)).congr fun z _ => (map_add _ _ _).trans (congrArg _ ((map_sum _ _ _).trans ?_))
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  isForm l x := by
    have h1 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (ℓ : PairSpace →L[ℝ] V)
        (hP : ℓ (P.form l x) = 0) (hη : ∀ j, ℓ (η j x) = 0) :
        ℓ (P.form l x + ∑ j, b j l • η j x) = 0 := by simp [hP, hη]
    exact ⟨h1 ((PiLp.proj 2 fun _ : Fin 4 => ℝ) 0 ∘L WithLp.fstL 2 ℝ _ _) (P.isForm l x).1
      fun j => ((hη j).eq_zero x).1, h1 (WithLp.sndL 2 ℝ _ _) (P.isForm l x).2
        fun j => ((hη j).eq_zero x).2⟩
  form_eq_zero l x hx := by
    rw [P.form_eq_zero l fun h => hx (.inl h), zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (.inr (mem_iUnion.2 ⟨j, .inr h⟩)), smul_zero]
  Index := P.Index ⊕ J
  neckTerm := Sum.elim P.neckTerm R
  coefficient := Sum.elim P.coefficient b
  contDiff_coefficient := Sum.rec P.contDiff_coefficient hb
  support_subset := by
    rintro (m | j)
    · exact (P.support_subset m).imp_left fun h => h.trans subset_union_left
    · exact .inl fun x hx => .inr (mem_iUnion.2 ⟨j, .inl hx⟩)
  isSeparated _ _ :=
    .inl (.of_forall fun z => congrArg (fun G : T.Stretch => G.toFun z.2) (hP z.1))

/-- **The perturbations of the new family.** -/
theorem addTerms_term (l : Λ) (v : M → PairSpace) (x : M) :
    (P.addTerms hP hR hη hb).term l v x =
      P.term l v x + ∑ j, b j l • (η j x + (R j).term (R j).weight v x) := by
  simp only [smul_add, Finset.sum_add_distrib]
  refine (congrArg (P.form l x + ∑ j, b j l • η j x + ·) (Fintype.sum_sum_type _)).trans ?_
  exact add_add_add_comm _ _ _ _

end Family

end FurtherProofs.MonopoleKnot.SpincBundle
