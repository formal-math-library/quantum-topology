/-
Collars of domains from two-sided collars.
-/
import Canon.Lemmas.FactorizationHomology.OpensEmbedding
import Canon.Lemmas.Manifold.DomainChart
import Canon.Lemmas.Manifold.HalfLine

/-!
# Half of a two-sided collar

A two-sided collar of the boundary of a domain in a vector space, negative on the side of the
domain, restricts to a collar of the domain as a manifold with boundary.

## Main results

* `HandleCalculus.exists_halfCollar`: the collar of the domain.
-/

noncomputable section

open Set Filter Function Topology Manifold
open scoped ContDiff Manifold

namespace HandleCalculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type} [TopologicalSpace N] [ChartedSpace G N]

/-- The nonpositive half of a collar in space is a collar of the domain. -/
theorem exists_halfCollar (h : ∀ x : K, ∃ c : DomainChart I K, (x : V) ∈ c.source)
    {c : N × ℝ → V} (hc : IsLocalDiffeomorph (J.prod 𝓘(ℝ)) 𝓘(ℝ, V) ∞ c) (hci : Injective c)
    (hK : ∀ y t, c (y, t) ∈ K ↔ t ≤ 0) :
    letI := DomainChart.chartedSpace h
    ∃ b : EuclideanHalfSpace 1 × N → K,
      IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ b ∧ Injective b ∧
        ∀ s y, (b (s, y) : V) = c (y, -halfLineCoord s) := by
  let _ := DomainChart.chartedSpace h
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨isEmptyElim, fun p => isEmptyElim p, fun p => isEmptyElim p, fun _ y => isEmptyElim y⟩
  have hmem : ∀ q : EuclideanHalfSpace 1 × N, c (q.2, -halfLineCoord q.1) ∈ K := fun q =>
    (hK _ _).2 (neg_nonpos.2 (halfLineCoord_nonneg _))
  refine ⟨fun q => ⟨_, hmem q⟩, ?_, fun p q e => ?_, fun s y => rfl⟩
  swap
  · have e' := hci (congrArg Subtype.val e)
    simp only [Prod.mk.injEq, neg_inj] at e'
    exact Prod.ext (halfLine_ext e'.2) e'.1
  set b : EuclideanHalfSpace 1 × N → K := fun q => ⟨_, hmem q⟩
  set flip : EuclideanHalfSpace 1 × N → N × ℝ := fun q => (q.2, -halfLineCoord q.1)
  have hflip : ContMDiff ((𝓡∂ 1).prod J) (J.prod 𝓘(ℝ)) ∞ flip :=
    contMDiff_snd.prodMk
      ((contDiff_neg.contMDiff.comp contMDiff_halfLineCoord).comp contMDiff_fst)
  have hbs : ContMDiff ((𝓡∂ 1).prod J) I ∞ b := fun q =>
    DomainChart.contMDiffAt_of_comp_val h _ b q
      ((hc (flip q)).contMDiffAt.comp q (hflip q))
  set g : K → EuclideanHalfSpace 1 × N := fun x =>
    (halfLineMk (-(invFun c (x : V)).2), (invFun c (x : V)).1)
  have hgb : ∀ q, g (b q) = q := fun q => by
    simp only [g, b, leftInverse_invFun hci _]
    simp
  have hopen : IsOpenMap b := fun U hU => by
    -- an open set of the half collar is the trace of one of the collar
    have ho : IsOpen ((fun p : N × ℝ => (halfLineMk (-p.2), p.1)) ⁻¹' U) :=
      hU.preimage ((continuous_halfLineMk.comp continuous_snd.neg).prodMk continuous_fst)
    have hco : IsOpen (c '' ((fun p : N × ℝ => (halfLineMk (-p.2), p.1)) ⁻¹' U)) :=
      hc.isOpenMap _ ho
    convert hco.preimage continuous_subtype_val using 1
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨flip q, by simpa [flip] using hq, rfl⟩
    · rintro ⟨⟨y, t⟩, hp, e⟩
      have ht : t ≤ 0 := (hK y t).1 (e ▸ x.2)
      refine ⟨(halfLineMk (-t), y), hp, Subtype.ext ?_⟩
      simp [b, ← e, ht]
  refine FactorizationHomology.isLocalDiffeomorph_of_contMDiffOn_inverse hbs hopen (g := g)
    (fun x hx => ?_) hgb
  obtain ⟨q, rfl⟩ := hx
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hloc := hc (flip q)
  -- near the point the inverse of the collar is its local inverse
  have hinv : ∀ᶠ v in 𝓝 (c (flip q)), invFun c v = hloc.localInverse v := by
    filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source] with v hv
    exact hci ((invFun_eq ⟨_, hloc.localInverse_right_inv hv⟩).trans
      (hloc.localInverse_right_inv hv).symm)
  have hi : ContMDiffAt I (J.prod 𝓘(ℝ)) ∞ (fun x : K => invFun c (x : V)) (b q) :=
    ((hloc.localInverse_contMDiffAt.congr_of_eventuallyEq hinv).comp (b q)
      (DomainChart.contMDiff_val h (b q)))
  refine ContMDiffAt.prodMk ?_ (contMDiffAt_fst.comp _ hi)
  rw [contMDiffAt_iff_halfLineCoord_comp]
  refine ((contDiff_neg.contMDiff.contMDiffAt).comp _
    (contMDiffAt_snd.comp _ hi)).congr_of_eventuallyEq ?_
  have hev : ∀ᶠ x : K in 𝓝 (b q), (x : V) ∈ range c :=
    continuous_subtype_val.continuousAt.eventually_mem
      (hc.isOpen_range.mem_nhds (mem_range_self (flip q)))
  filter_upwards [hev] with x ⟨⟨y, t⟩, e⟩
  have ht : t ≤ 0 := (hK y t).1 (e ▸ x.2)
  simp [← e, leftInverse_invFun hci _, ht]

end HandleCalculus

end
