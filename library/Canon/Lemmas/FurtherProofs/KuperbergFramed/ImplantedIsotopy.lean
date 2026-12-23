/-
Isotopies of a manifold which run in disjoint charts.
-/
import Canon.Lemmas.Manifold.ImplantOn

/-!
# Isotopies in disjoint charts

An isotopy of a vector space with compact support is implanted into a manifold along a chart, and
finitely many isotopies with disjoint supports run at the same time.

## Main results

* `FurtherProofs.KuperbergFramed.exists_implanted_isotopy`: the isotopy in one chart.
* `FurtherProofs.KuperbergFramed.exists_isotopy_of_pairwise_disjoint`: disjoint supports.
-/

open Set Function Manifold
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **An isotopy with compact support runs in a chart.** -/
theorem exists_implanted_isotopy [T2Space M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : OpenPartialHomeomorph V M} (he : ContMDiffOn 𝓘(ℝ, V) I ∞ e e.source)
    (he' : ContMDiffOn I 𝓘(ℝ, V) ∞ e.symm e.target) {K : Set V} (hK : IsCompact K)
    (hKe : K ⊆ e.source) {σ : ℝ × V → V} (hσ : ContDiff ℝ ∞ σ) (hσK : ∀ t, ∀ p ∉ K, σ (t, p) = p)
    (hσ0 : ∀ p, σ (0, p) = p)
    (hσi : ∀ t, ∃ k : V → V, ContDiff ℝ ∞ k ∧ LeftInverse k (fun p => σ (t, p)) ∧
      RightInverse k fun p => σ (t, p)) :
    ∃ Φ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ t, ∀ x ∉ e '' K, Φ t x = x) ∧
      ∀ t, ∀ p ∈ e.source, Φ t (e p) = e (σ (t, p)) := by
  choose k hk hkl hkr using hσi
  have hloc : ∀ p ∈ e.source, IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ e p := fun p hp =>
    ⟨{ toPartialEquiv := e.toPartialEquiv
       open_source := e.open_source
       open_target := e.open_target
       contMDiffOn_toFun := he
       contMDiffOn_invFun := he' }, hp, fun _ _ => rfl⟩
  have hinj : InjOn e e.source := e.injOn
  have hkK : ∀ t, ∀ p ∉ K, k t p = p := fun t p hp =>
    (congrArg (k t) (hσK t p hp)).symm.trans (hkl t p)
  have hmaps : ∀ t, ∀ p ∈ e.source, σ (t, p) ∈ e.source := fun t p hp => by
    by_cases h : σ (t, p) ∈ K
    · exact hKe h
    · rwa [(hkK t _ h).symm.trans (hkl t p)]
  have hmaps' : ∀ t, ∀ p ∈ e.source, k t p ∈ e.source := fun t p hp => by
    by_cases h : k t p ∈ K
    · exact hKe h
    · rwa [(hσK t _ h).symm.trans (hkr t p)]
  have hinv : ∀ {a b : V → V}, LeftInverse a b → (∀ p ∈ e.source, b p ∈ e.source) →
      LeftInverse (implantOn e e.source a) (implantOn e e.source b) := fun {a b} hab hb x => by
    by_cases hx : x ∈ e '' e.source
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [implantOn_apply hinj b hp, implantOn_apply hinj a (hb p hp), hab p]
    · rw [implantOn_of_notMem b hx, implantOn_of_notMem a hx]
  have hsm := contMDiff_implantOn e.open_source hloc hinj hK hKe hσ hσK hmaps
  refine ⟨fun t => ⟨⟨implantOn e e.source fun p => σ (t, p), implantOn e e.source (k t),
    hinv (hkl t) (hmaps t), hinv (hkr t) (hmaps' t)⟩,
    hsm.comp (contMDiff_const.prodMk contMDiff_id), ?_⟩, hsm, fun x => ?_, fun t x hx => ?_,
    fun t p hp => implantOn_apply hinj (fun p => σ (t, p)) hp⟩
  · exact (contMDiff_implantOn (V := ℝ) (h := fun q => k t q.2) e.open_source hloc hinj hK hKe
      ((hk t).comp contDiff_snd) (fun _ => hkK t) fun _ => hmaps' t).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  · exact implantOn_of_notMem_image hinj (C := ∅) (h := fun p => σ (0, p)) (fun p _ => hσ0 p)
      (by simp)
  · exact implantOn_of_notMem_image hinj (hσK t) hx

/-- **Isotopies with disjoint supports** run at the same time. -/
theorem exists_isotopy_of_pairwise_disjoint {ι : Type*} [Finite ι] {L : ι → Set M}
    (hL : Pairwise (Disjoint on L)) {Φ : ι → ℝ → M ≃ₘ^∞⟮I, I⟯ M}
    (hΦ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => Φ i q.1 q.2)
    (h0 : ∀ i x, Φ i 0 x = x) (hfix : ∀ i t, ∀ x ∉ L i, Φ i t x = x) :
    ∃ Ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Ψ q.1 q.2) ∧
      (∀ x, Ψ 0 x = x) ∧ (∀ t x, (∀ i, x ∉ L i) → Ψ t x = x) ∧
      ∀ i t, ∀ x ∈ L i, Ψ t x = Φ i t x := by
  classical
  have hmem : ∀ i t, ∀ x ∈ L i, Φ i t x ∈ L i := fun i t x hx => by
    by_contra h
    have h1 : Φ i t x = x := (Φ i t).injective (hfix i t _ h)
    exact h (h1.symm ▸ hx)
  have key : ∀ s : Finset ι, ∃ Ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Ψ q.1 q.2) ∧ (∀ x, Ψ 0 x = x) ∧
        (∀ t x, (∀ i ∈ s, x ∉ L i) → Ψ t x = x) ∧ ∀ i ∈ s, ∀ t, ∀ x ∈ L i, Ψ t x = Φ i t x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => Diffeomorph.refl I M ∞, contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
        by simp⟩
    | insert i s hi ih =>
      obtain ⟨Ψ, hΨ, hΨ0, hΨs, hΨL⟩ := ih
      have hne : ∀ j ∈ s, ∀ x ∈ L i, x ∉ L j := fun j hj x hx =>
        disjoint_left.1 (hL (ne_of_mem_of_not_mem hj hi).symm) hx
      refine ⟨fun t => (Φ i t).trans (Ψ t), hΨ.comp (contMDiff_fst.prodMk (hΦ i)), fun x => ?_,
        fun t x hx => ?_, fun j hj t x hx => ?_⟩
      · exact (hΨ0 _).trans (h0 i x)
      · rw [Diffeomorph.coe_trans, comp_apply, hfix i t x (hx i (Finset.mem_insert_self i s)),
          hΨs t x fun j hj => hx j (Finset.mem_insert_of_mem hj)]
      · rw [Diffeomorph.coe_trans, comp_apply]
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hΨs t _ fun j' hj' => hne j' hj' _ (hmem j t x hx)
        · rw [hfix i t x fun h => hne j hj x h hx, hΨL j hj t x hx]
  cases nonempty_fintype ι
  obtain ⟨Ψ, hΨ, hΨ0, hΨs, hΨL⟩ := key Finset.univ
  exact ⟨Ψ, hΨ, hΨ0, fun t x hx => hΨs t x fun i _ => hx i, fun i => hΨL i (Finset.mem_univ i)⟩

end FurtherProofs.KuperbergFramed
