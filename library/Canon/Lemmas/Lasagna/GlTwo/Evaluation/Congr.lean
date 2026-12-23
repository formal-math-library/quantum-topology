/-
Systems with one surface have one value.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.AgreeAt
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Agree

/-!
# Congruence of values

When two capped systems agree at parameters `p` and `p'`, a schedule through heights in both caps
runs in both, so their values below one height agree, up to the comparisons of parametrisations
and moves of the classes along the caps.  Systems over one space of parameters agree everywhere
when their families and sections agree on the intersections of their parameters.

## Main results

* `CappedSystem.AgreeAt.of_agreeOn`: agreement from that of the families.
* `CappedSystem.AgreeAt.exists_heights`: heights in both caps.
* `CappedSystem.AgreeAt.value_congr`, `CappedSystem.AgreeAt.value_congr_sectMove`: one value.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo.CappedSystem.AgreeAt

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {ι : Type} [DecidableEq ι]

/-- Systems over one space agree where their families and sections do. -/
theorem of_agreeOn [FiniteDimensional ℝ P] {X Y : CappedSystem P ι}
    (hh : ∀ i p, X.height i p = Y.height i p) (hc : ∀ i p, X.centre i p = Y.centre i p)
    (hf : ∀ J, LevelFamily.AgreeOn (X.family J) (Y.family J)
      ((X.family J).dom ∩ (Y.family J).dom))
    (hs : ∀ i, LevelFamily.AgreeOn (X.sect i) (Y.sect i) ((X.sect i).dom ∩ (Y.sect i).dom))
    (p : P) : X.AgreeAt Y p p :=
  ⟨fun i => hh i p, fun i => hc i p,
    fun J _ hg h₁ h₂ => (hf J).symm.agreeAlong (fun t => ⟨h₁ t, h₂ t⟩) (contDiff_const.prodMk hg),
    fun i _ hg h₁ h₂ => (hs i).symm.agreeAlong (fun t => ⟨h₁ t, h₂ t⟩) (contDiff_const.prodMk hg)⟩

variable {X : CappedSystem P ι} {Y : CappedSystem P' ι} {p : P} {p' : P'} (h : X.AgreeAt Y p p')
  {τ : ℝ}
include h

/-- There are heights in both caps. -/
theorem exists_heights :
    ∃ c : ι → ℝ, ∀ i, (p, c i) ∈ (X.sect i).dom ∧ (p', c i) ∈ (Y.sect i).dom := by
  refine ⟨fun i => X.height i p + min (X.cap i p) (Y.cap i p') / 2, fun i => ?_⟩
  have h₁ := X.cap_pos' i p
  have h₂ := Y.cap_pos' i p'
  have h₃ := lt_min h₁ h₂
  rw [X.dom_sect', Y.dom_sect']
  simp only [mem_ofPred_eq, ← h.height i]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith [min_le_left (X.cap i p) (Y.cap i p'), min_le_right (X.cap i p) (Y.cap i p')]

/-- **The two systems have a common run.** -/
theorem exists_common_run [Fintype ι] [FiniteDimensional ℝ P] [FiniteDimensional ℝ P']
    (hτ : X.IsLevel ∅ (p, τ)) :
    ∃ (c : ι → ℝ) (t : ℝ) (l : List ι), (∀ i, (p, c i) ∈ (X.sect i).dom) ∧
      (∀ i, (p', c i) ∈ (Y.sect i).dom) ∧ X.IsRun p τ c t l ∧ Y.IsRun p' τ c t l := by
  have hlow := ((X.dom_family' ∅ _).1 hτ.mem).2
  have hint : ∀ i, X.height i p < min τ (X.height i p + min (X.cap i p) (Y.cap i p')) := fun i =>
    lt_min (hlow i (by simp)) (lt_add_of_pos_right _ (lt_min (X.cap_pos' i p) (Y.cap_pos' i p')))
  choose c hc hgood using fun i => X.exists_isGood p (hint i)
  have hcX : ∀ i, (p, c i) ∈ (X.sect i).dom := fun i => by
    rw [X.dom_sect']
    exact ⟨(hc i).1, (hc i).2.trans_le ((min_le_right _ _).trans
      (add_le_add le_rfl (min_le_left _ _)))⟩
  have hcY : ∀ i, (p', c i) ∈ (Y.sect i).dom := fun i => by
    rw [Y.dom_sect']
    refine ⟨?_, ?_⟩
    · exact (h.height i) ▸ (hc i).1
    · exact (hc i).2.trans_le ((min_le_right _ _).trans
        (h.height i ▸ add_le_add le_rfl (min_le_right _ _)))
  obtain ⟨U, hU, t₀, ht₀⟩ := X.exists_empty' p
  obtain ⟨b, hb⟩ := (Set.finite_range fun i => X.height i p).bddBelow
  set t := min t₀ (min b τ)
  have hle : ∀ i, ∀ s ≤ t, s ≤ X.height i p := fun i s hs =>
    (hs.trans ((min_le_right _ _).trans (min_le_left _ _))).trans (hb ⟨i, rfl⟩)
  have hdom : ∀ s ≤ t, (p, s) ∈ (X.family Finset.univ).dom := fun s hs => (X.dom_family' _ _).2
    ⟨fun i _ => (hle i s hs).trans_lt (lt_add_of_pos_right _ (X.cap_pos' i p)),
      fun i hi => absurd (Finset.mem_univ i) hi⟩
  have hdom' : ∀ s ≤ t, (p', s) ∈ (Y.family Finset.univ).dom := fun s hs =>
    (Y.dom_family' _ _).2 ⟨fun i _ => ((h.height i) ▸ hle i s hs).trans_lt
      (lt_add_of_pos_right _ (Y.cap_pos' i p')), fun i hi => absurd (Finset.mem_univ i) hi⟩
  have hempty : ∀ s ≤ t, ∀ x, ((p, s), x) ∉ (X.family Finset.univ).carrier := fun s hs x =>
    ht₀ p (mem_of_mem_nhds hU) s (hs.trans (min_le_left _ _)) _ x (hdom s hs)
  obtain ⟨l, hl⟩ := X.exists_isSchedule_of_heights hcX hτ Finset.univ (t := t)
    ⟨hdom t le_rfl, hdom t le_rfl, fun U g _ x hx => absurd hx.2 (hempty t le_rfl x)⟩
    ((min_le_right _ _).trans (min_le_right _ _))
    fun i _ => ⟨hgood i, (hle i t le_rfl).trans (hc i).1.le,
      ((hc i).2.trans_le (min_le_left _ _)).le⟩
  exact ⟨c, t, l, hcX, hcY, ⟨hl, hempty⟩, h.isSchedule hcY hl (hdom' t le_rfl), fun s hs x hx =>
    hempty s hs x ((((h.family Finset.univ (fun _ => s) contDiff_const (fun _ => hdom s hs)
      fun _ => hdom' s hs).1 (x, 0)).1 hx))⟩

variable [Fintype ι] [FiniteDimensional ℝ P] [FiniteDimensional ℝ P'] {k : Type} [Field k]
  {A : SpaceTheory k} (B : BallProduct A) {d : ι → ℤ} {r : ι → ℕ} {m : ℤ}

/-- **Systems that agree have one value**, for classes at heights in both caps. -/
theorem value_congr {a : ι → ℝ} (ha : ∀ i, (p, a i) ∈ (X.sect i).dom)
    (hb : ∀ i, (p', a i) ∈ (Y.sect i).dom) (hX : X.IsLevel ∅ (p, τ))
    (hY : Y.IsLevel ∅ (p', τ)) (hr : Function.Injective r) (e : ∑ i, d i = m)
    (v : ∀ i, A.space (X.sectLink (ha i)) (d i)) :
    Y.value B hb hY r e (fun i => h.sectMap A (ha i) (hb i) (d i) (v i)) =
      h.linkMap A hX hY m (X.value B ha hX r e v) := by
  obtain ⟨c, t, l, hcX, hcY, hl, hl'⟩ := h.exists_common_run hX
  rw [Y.value_eq B hb hY hr e hcY hl', X.value_eq B ha hX hr e hcX hl]
  simp only [runValue, MultilinearMap.coe_mk, map_smul]
  congr 1
  have hv : (fun i => Y.sectMove A (hb i) (hcY i) (d i) (h.sectMap A (ha i) (hb i) (d i) (v i))) =
      fun i => h.sectMap A (hcX i) (hcY i) (d i) (X.sectMove A (ha i) (hcX i) (d i) (v i)) :=
    funext fun i =>
      LinearMap.congr_fun (h.sectMove_sectMap A (ha i) (hcX i) (hb i) (hcY i) (d i)) (v i)
  have h1 : h.linkMap A hl.1.start hl'.1.start 0 (B.one _ hl.link_fst_eq_zero) =
      B.one _ hl'.link_fst_eq_zero := by
    unfold linkMap SpaceTheory.relabel
    exact B.pathMap_one _ (fun _ x => hl'.2 t le_rfl x) _ _ _ _
  rw [hv, ← h1]
  exact LinearMap.congr_fun (h.fold_linkMap B hcX hcY _ hl.1 hl'.1 _) _

/-- **Systems that agree have one value**, for classes at any heights, moved to common ones. -/
theorem value_congr_sectMove {a b c : ι → ℝ} (ha : ∀ i, (p, a i) ∈ (X.sect i).dom)
    (hb : ∀ i, (p', b i) ∈ (Y.sect i).dom) (hcX : ∀ i, (p, c i) ∈ (X.sect i).dom)
    (hcY : ∀ i, (p', c i) ∈ (Y.sect i).dom) (hX : X.IsLevel ∅ (p, τ)) (hY : Y.IsLevel ∅ (p', τ))
    (hr : Function.Injective r) (e : ∑ i, d i = m)
    (v : ∀ i, A.space (X.sectLink (ha i)) (d i)) :
    Y.value B hb hY r e (fun i => Y.sectMove A (hcY i) (hb i) (d i)
        (h.sectMap A (hcX i) (hcY i) (d i) (X.sectMove A (ha i) (hcX i) (d i) (v i)))) =
      h.linkMap A hX hY m (X.value B ha hX r e v) := by
  rw [Y.value_sectMove B hcY hY hr e hb, h.value_congr B hcX hcY hX hY hr e,
    X.value_sectMove B ha hX hr e hcX]

end Lasagna.GlTwo.CappedSystem.AgreeAt

end
