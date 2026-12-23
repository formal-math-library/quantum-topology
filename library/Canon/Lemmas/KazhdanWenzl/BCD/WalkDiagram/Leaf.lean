/-
The walk rule on a set of diagrams with one more diagram at a leaf.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.BoxLevel
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.Rule

/-!
# A walk rule with a leaf

Let `S` be regular inside and let `d` be a diagram outside with the single neighbour `e` in `S`,
one box below, where `e` is maximal in `S`. Suppose that every other diagram of `S` has an
effective family of steps in which those that leave `S` have gain zero, and that at `e` the
ratio of numerator and denominator is that at one box, with one effective step out of `S` of the
eigenvalue `conj 0` and gain `d⁻¹`. Then the pair `e`, `d` behaves like one box and the empty
diagram, and `S` with `d` has a walk rule, with the eigenvalues of the contents on `S` and
`conj 0` on the step to the new diagram.

## Main results

* `TubaWenzl.Param.IsRegularInside.exists_leafRule`: this walk rule.
* `TubaWenzl.Param.IsRegularInside.stepGain_oneBox`: the gain back from one box is `d⁻¹`.
-/

namespace TubaWenzl.Param

open Finset Filter

universe u

variable {k : Type u} [Field k] {P : Param k} {S : Set YoungDiagram}

/-- One box is the diagram with a box added to the empty one. -/
theorem addRow_bot_eq_oneBox : addRow ⊥ 0 = oneBox := by
  refine YoungDiagram.ext ?_
  rw [cells_addRow zero_mem_addRows_bot]
  rw [YoungDiagram.rowLen_bot]
  rfl

variable (P) in
open scoped Classical in
/-- The weight on a set with the leaf `d` at `e`. -/
noncomputable def leafDim (e d μ : YoungDiagram) : k :=
  if μ = d then P.dim e / P.d else P.dim μ

variable (P) in
open scoped Classical in
/-- The eigenvalue of a step on a set with the leaf `d` at `e`. -/
noncomputable def leafValue (e d μ ν : YoungDiagram) : k :=
  if μ = e ∧ ν = d then P.conj 0 else if μ = d ∧ ν = e then 0 else P.stepValue μ ν

namespace IsRegularInside

/-- The gain of the step back from one box to the empty diagram is `d⁻¹`. -/
theorem stepGain_oneBox (h : P.IsRegularInside S) (h2 : (2 : k) ≠ 0) (h1 : oneBox ∈ S) :
    P.stepGain oneBox (Sum.inr 0) = P.d⁻¹ := by
  rw [← addRow_bot_eq_oneBox] at h1 ⊢
  exact h.stepGain_addRow_bot h2 h1

/-- **The walk rule with a leaf.** -/
theorem exists_leafRule (h : P.IsRegularInside S) (h2 : (2 : k) ≠ 0) {e d : YoungDiagram}
    (he : e ∈ S) (hne : e ≠ ⊥) (hd : d ∉ S) (hed : TubaWenzl.Adjacent e d)
    (hcard : d.card = e.card + 1) (hadj : ∀ μ ∈ S, TubaWenzl.Adjacent d μ → μ = e)
    (htop : ∀ μ ∈ S, TubaWenzl.Adjacent e μ → μ.card + 1 = e.card)
    (hlow : ∀ μ ∈ S, TubaWenzl.Adjacent e μ → P.stepValue μ e ≠ P.conj 0 ∧
      P.Adjacent (P.stepValue μ e) (P.conj 0))
    (heff : ∀ μ ∈ S, μ ≠ e → ∃ T, P.IsEffective S μ T ∧
      ∀ s ∈ T, target μ s ∉ S → P.gain T (P.node μ) s = 0)
    (heffe : ∃ T, P.IsEffective S e T ∧ ∃ a ∈ T, target e a ∉ S ∧ P.node e a = P.conj 0 ∧
      P.gain T (P.node e) a = P.d⁻¹ ∧ ∀ s ∈ T, target e s ∉ S → s = a)
    (hratio : ∀ᶠ u in cofinite, P.ratio (steps e) (P.node e) u =
      P.ratio (steps oneBox) (P.node oneBox) u) :
    ∃ (Γ : WalkRule P) (f : Γ.V → YoungDiagram), Γ.IsBoxRule (insert d S) f ∧
      ∀ b c, f b ∈ S → f c ∈ S → Γ.val b c = P.stepValue (f b) (f c) := by
  classical
  have hde : d ≠ e := fun hh => hd (hh ▸ he)
  have hSd : ∀ μ ∈ S, μ ≠ d := fun μ hμ hh => hd (hh ▸ hμ)
  have hobS : addRow ⊥ 0 ∈ S := by
    refine h.lower e he _ (YoungDiagram.cells_subset_iff.1 ?_)
    rw [cells_addRow zero_mem_addRows_bot, insert_subset_iff]
    refine ⟨?_, fun x hx => absurd ((YoungDiagram.mem_cells _).1 hx)
      (YoungDiagram.notMem_bot _)⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      show YoungDiagram.rowLen ⊥ 0 = 0 by simp [rowLen_eq_zero_iff, YoungDiagram.colLen],
      rowLen_pos_iff]
    have := mem_range.1 (mem_filter.1 (last_mem_remRows hne)).1
    omega
  have hP := h.d_ne_zero h2 hobS
  have hDd : P.leafDim e d d = P.dim e / P.d := if_pos rfl
  have hDS : ∀ μ ∈ S, P.leafDim e d μ = P.dim μ := fun μ hμ => if_neg (hSd μ hμ)
  have hved : P.leafValue e d e d = P.conj 0 := if_pos ⟨rfl, rfl⟩
  have hvde : P.leafValue e d d e = 0 := by
    rw [leafValue, if_neg fun hh => hde hh.1, if_pos ⟨rfl, rfl⟩]
  have hvS : ∀ μ ∈ S, ∀ ν ∈ S, P.leafValue e d μ ν = P.stepValue μ ν := fun μ hμ ν hν => by
    rw [leafValue, if_neg fun hh => hSd ν hν hh.2, if_neg fun hh => hSd μ hμ hh.1]
  have hdd : ∀ μ ∈ insert d S, TubaWenzl.Adjacent d μ → μ = e := fun μ hμ hA => by
    rcases hμ with rfl | hμ
    · rcases hA with ⟨-, hh⟩ | ⟨-, hh⟩ <;> omega
    · exact hadj μ hμ hA
  have hnd : ∀ μ ∈ insert d S, TubaWenzl.Adjacent μ d → μ = e := fun μ hμ hA =>
    hdd μ hμ hA.symm
  have hdA : ∀ μ ν, μ = d → ν ∈ insert d S → TubaWenzl.Adjacent μ ν → ν = e := by
    rintro μ ν rfl hν hA
    exact hdd ν hν hA
  have hAd : ∀ μ ν, ν = d → μ ∈ insert d S → TubaWenzl.Adjacent μ ν → μ = e := by
    rintro μ ν rfl hμ hA
    exact hnd μ hμ hA
  have hbelow : ∀ μ ν, ν = e → μ ∈ S → TubaWenzl.Adjacent μ ν → P.stepValue μ e ≠ P.conj 0 ∧
      P.Adjacent (P.stepValue μ e) (P.conj 0) := by
    rintro μ ν rfl hμ hA
    exact hlow μ hμ hA.symm
  -- a step upwards starts in `S`
  have hlo : ∀ μ ∈ insert d S, ∀ ν ∈ insert d S, TubaWenzl.Adjacent μ ν →
      ν.card = μ.card + 1 → μ ∈ S := fun μ hμ ν hν hA hc => hμ.resolve_left fun hh => by
    subst hh
    rw [hdd ν hν hA] at hc
    omega
  -- the neighbours of `e` in `S` are below it
  have hup : ∀ μ ∈ S, ∀ ν ∈ insert d S, TubaWenzl.Adjacent μ ν →
      ν.card = μ.card + 1 → μ ≠ e → ν ∈ S := fun μ hμ ν hν hA _ hne' => hν.resolve_left fun hh =>
    hne' (hnd μ (Or.inr hμ) (hh ▸ hA))
  -- the weights of the neighbours and the gains
  have hbotT : ∃ T, P.IsEffective S ⊥ T ∧ T = {Sum.inl 0} ∧
      P.gain T (P.node ⊥) (Sum.inl 0) = P.d := by
    obtain ⟨T, hT, -⟩ := heff ⊥ h.bot_mem fun hh => hne hh.symm
    have hs : steps ⊥ = {Sum.inl 0} := by
      rw [steps, addRows_bot, remRows_bot, disjSum_empty, map_singleton]
      rfl
    obtain ⟨hm, hg⟩ := hT.gain_eq (Sum.inl 0) (inl_mem_steps.2 zero_mem_addRows_bot) hobS
    exact ⟨T, hT, Subset.antisymm (hs ▸ hT.subset) (singleton_subset_iff.2 hm),
      hg.trans stepGain_bot⟩
  have hsum : ∀ μ ∈ insert d S, ∃ T, P.IsEffective S (if μ = d then ⊥ else μ) T ∧
      ∀ φ : k → k,
        ∑ ν ∈ ((steps μ).image (target μ)).filter (· ∈ insert d S),
            P.leafDim e d ν * φ (P.leafValue e d μ ν) =
          P.leafDim e d μ * ∑ s ∈ T, P.gain T (P.node (if μ = d then ⊥ else μ)) s *
            φ (P.node (if μ = d then ⊥ else μ) s) := by
    rintro μ (rfl | hμ)
    · obtain ⟨T, hT, rfl, hg⟩ := hbotT
      refine ⟨{Sum.inl 0}, by rwa [if_pos rfl], fun φ => ?_⟩
      have hF : ((steps μ).image (target μ)).filter (· ∈ insert μ S) = {e} := by
        ext ν
        simp only [mem_filter, mem_image, mem_singleton]
        constructor
        · rintro ⟨⟨s, hs, rfl⟩, hν⟩
          refine hdd _ hν (adjacent_iff.2 ?_)
          rcases s with i | i
          · exact Or.inl ⟨i, inl_mem_steps.1 hs, rfl⟩
          · exact Or.inr ⟨i, inr_mem_steps.1 hs, rfl⟩
        · rintro rfl
          refine ⟨?_, Or.inr he⟩
          rcases adjacent_iff.1 hed.symm with ⟨i, hi, hh⟩ | ⟨i, hi, hh⟩
          · exact ⟨Sum.inl i, inl_mem_steps.2 hi, hh.symm⟩
          · exact ⟨Sum.inr i, inr_mem_steps.2 hi, hh.symm⟩
      have hn : P.node ⊥ (Sum.inl 0) = 0 := by
        rw [node, Sum.elim_inl, show addContent ⊥ 0 = 0 by
          simp [addContent, rowLen_eq_zero_iff, YoungDiagram.colLen], P.content_zero]
      rw [hF, sum_singleton, if_pos rfl, sum_singleton, hg, hn, hDS e he, hvde, hDd, ← mul_assoc,
        div_mul_cancel₀ _ hP]
    · rw [if_neg (hSd μ hμ)]
      have hfun : ∀ φ : k → k, ∀ ν ∈ ((steps μ).image (target μ)).filter (· ∈ S),
          P.leafDim e d ν * φ (P.leafValue e d μ ν) = P.dim ν * φ (P.stepValue μ ν) :=
        fun φ ν hν => by rw [hDS ν (mem_filter.1 hν).2, hvS μ hμ ν (mem_filter.1 hν).2]
      by_cases hμe : μ = e
      · subst hμe
        obtain ⟨T, hT, a, ha, haS, hna, hga, honly⟩ := heffe
        refine ⟨T, hT, fun φ => ?_⟩
        have hd' : d ∈ (steps μ).image (target μ) := by
          rcases adjacent_iff.1 hed with ⟨i, hi, hh⟩ | ⟨i, hi, hh⟩
          · exact mem_image.2 ⟨Sum.inl i, inl_mem_steps.2 hi, hh.symm⟩
          · exact mem_image.2 ⟨Sum.inr i, inr_mem_steps.2 hi, hh.symm⟩
        have hF : ((steps μ).image (target μ)).filter (· ∈ insert d S) =
            insert d (((steps μ).image (target μ)).filter (· ∈ S)) := by
          ext ν
          simp only [mem_filter, Finset.mem_insert, Set.mem_insert_iff]
          constructor
          · rintro ⟨hν, rfl | hν'⟩
            exacts [Or.inl rfl, Or.inr ⟨hν, hν'⟩]
          · rintro (rfl | ⟨hν, hν'⟩)
            exacts [⟨hd', Or.inl rfl⟩, ⟨hν, Or.inr hν'⟩]
        have hG : T.filter (fun s => ¬target μ s ∈ S) = {a} := by
          ext s
          simp only [mem_filter, mem_singleton]
          exact ⟨fun hs => honly s hs.1 hs.2, fun hs => hs ▸ ⟨ha, haS⟩⟩
        rw [hF, sum_insert fun hh => hd (mem_filter.1 hh).2, sum_congr rfl (hfun φ),
          h.sum_target h2 hμ hT φ, hDd, hved, hDS μ hμ,
          ← sum_filter_add_sum_filter_not T fun s => target μ s ∈ S, hG, sum_singleton, hga, hna]
        ring
      · obtain ⟨T, hT, h0⟩ := heff μ hμ hμe
        refine ⟨T, hT, fun φ => ?_⟩
        have hF : ((steps μ).image (target μ)).filter (· ∈ insert d S) =
            ((steps μ).image (target μ)).filter (· ∈ S) := by
          refine filter_congr fun ν hν => ⟨fun hh => hh.resolve_left fun hh' => hμe ?_, Or.inr⟩
          subst hh'
          obtain ⟨s, hs, hh⟩ := mem_image.1 hν
          refine hnd μ (Or.inr hμ) (adjacent_iff.2 ?_)
          rcases s with i | i
          · exact Or.inl ⟨i, inl_mem_steps.1 hs, hh.symm⟩
          · exact Or.inr ⟨i, inr_mem_steps.1 hs, hh.symm⟩
        rw [hF, sum_congr rfl (hfun φ), hDS μ hμ, h.sum_target_all h2 hμ hT h0 φ]
  have hD : ∀ μ ∈ insert d S, P.leafDim e d μ ≠ 0 := by
    rintro μ (rfl | hμ)
    · rw [hDd]
      exact div_ne_zero (h.dim_ne_zero h2 he) hP
    · rw [hDS μ hμ]
      exact h.dim_ne_zero h2 hμ
  -- the generating functions
  let nb : {μ // μ ∈ insert d S} → Finset {μ // μ ∈ insert d S} := IsRegular.neighbours
  have hnb : ∀ a, ∃ T, P.IsEffective S (if a.1 = d then ⊥ else a.1) T ∧ ∀ φ : k → k,
      ∑ b ∈ nb a, P.leafDim e d b.1 * φ (P.leafValue e d a.1 b.1) =
        P.leafDim e d a.1 * ∑ s ∈ T, P.gain T (P.node (if a.1 = d then ⊥ else a.1)) s *
          φ (P.node (if a.1 = d then ⊥ else a.1) s) := fun a => by
    obtain ⟨T, hT, hφ⟩ := hsum a.1 a.2
    refine ⟨T, hT, fun φ => Eq.trans ?_ (hφ φ)⟩
    show ∑ b ∈ IsRegular.neighbours a, _ = _
    rw [IsRegular.neighbours]
    convert sum_subtype_eq_sum_filter (p := (· ∈ insert d S))
      (fun ν => P.leafDim e d ν * φ (P.leafValue e d a.1 ν)) using 3
  have hgen : ∀ a, ∀ᶠ u : k in cofinite,
      (∑ c ∈ nb a, P.leafDim e d c.1 / (P.leafDim e d a.1 * (u - P.leafValue e d a.1 c.1))) +
          P.shift u =
        ((P.r : k) / P.scale u + 1 / P.loopDen u) *
          P.ratio (steps (if a.1 = d then ⊥ else a.1)) (P.node (if a.1 = d then ⊥ else a.1)) u :=
    fun a => by
    obtain ⟨T, hT, hφ⟩ := hnb a
    refine (hT.eventually_gen h2).mono fun u hu => ?_
    rw [← hu]
    congr 1
    refine mul_left_cancel₀ (hD a.1 a.2) ?_
    rw [← hφ fun x => (u - x)⁻¹, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ (hD a.1 a.2), div_eq_mul_inv]
  have hgenS : ∀ a : {μ // μ ∈ insert d S}, a.1 ∈ S → ∀ᶠ u : k in cofinite,
      (∑ c ∈ nb a, P.leafDim e d c.1 / (P.leafDim e d a.1 * (u - P.leafValue e d a.1 c.1))) +
          P.shift u =
        ((P.r : k) / P.scale u + 1 / P.loopDen u) * P.ratio (steps a.1) (P.node a.1) u :=
    fun a ha => by
    have := hgen a
    rwa [if_neg (hSd a.1 ha)] at this
  -- the recursion between the leaf and its neighbour
  have hleaf : ∀ a b : {μ // μ ∈ insert d S}, a.1 = d → b.1 = e → ∀ᶠ u : k in cofinite,
      (∑ c ∈ nb b, P.leafDim e d c.1 / (P.leafDim e d b.1 * (u - P.leafValue e d b.1 c.1))) +
            P.shift u =
          ((∑ c ∈ nb a, P.leafDim e d c.1 / (P.leafDim e d a.1 * (u - P.leafValue e d a.1 c.1))) +
            P.shift u) * P.factor 0 u ∧
        (∑ c ∈ nb a, P.leafDim e d c.1 / (P.leafDim e d a.1 * (u - P.leafValue e d a.1 c.1))) +
            P.shift u =
          ((∑ c ∈ nb b, P.leafDim e d c.1 / (P.leafDim e d b.1 * (u - P.leafValue e d b.1 c.1))) +
            P.shift u) * P.factor (P.conj 0) u := fun a b ea eb => by
    have hF := hgen a
    rw [if_pos ea] at hF
    have hG : ∀ᶠ u : k in cofinite,
        (∑ c ∈ nb b, P.leafDim e d c.1 / (P.leafDim e d b.1 * (u - P.leafValue e d b.1 c.1))) +
            P.shift u = ((P.r : k) / P.scale u + 1 / P.loopDen u) *
          P.ratio (steps (addRow ⊥ 0)) (P.node (addRow ⊥ 0)) u := by
      filter_upwards [hgenS b (eb ▸ he), hratio] with u hu hr
      rw [hu, addRow_bot_eq_oneBox, eb, hr]
    have := eventually_recursion zero_mem_addRows_bot hF hG
    rwa [show addContent ⊥ 0 = 0 by simp [addContent, rowLen_eq_zero_iff, YoungDiagram.colLen],
      P.content_zero] at this
  let Γ : WalkRule P :=
  { V := {μ // μ ∈ insert d S}
    nbr := nb
    root := ⟨⊥, Or.inr h.bot_mem⟩
    deg := fun a => a.1.card
    D := fun a => P.leafDim e d a.1
    val := fun a b => P.leafValue e d a.1 b.1
    mem_nbr_symm := fun hb => IsRegular.mem_neighbours.2 (IsRegular.mem_neighbours.1 hb).symm
    deg_nbr := fun hb => (IsRegular.mem_neighbours.1 hb).imp And.right And.right
    deg_root := YoungDiagram.card_bot
    eq_root_of_deg := fun ha => Subtype.ext (YoungDiagram.eq_bot_of_card_eq_zero ha)
    exists_lower := fun {a} ha => by
      rcases a.2 with hh | hh
      · refine ⟨⟨e, Or.inr he⟩, IsRegular.mem_neighbours.2 ?_, ?_⟩
        · show TubaWenzl.Adjacent a.1 e
          rw [show a.1 = d from hh]
          exact hed.symm
        · show e.card + 1 = a.1.card
          rw [show a.1 = d from hh]
          exact hcard.symm
      · have hj := last_mem_remRows fun e' : a.1 = ⊥ => ha (Subtype.ext e')
        exact ⟨⟨_, Or.inr (h.removeRow_mem hh hj)⟩,
          IsRegular.mem_neighbours.2 (adjacent_iff.2 (Or.inr ⟨_, hj, rfl⟩)), card_removeRow hj⟩
    D_ne := fun a => hD a.1 a.2
    D_root := by rw [hDS ⊥ h.bot_mem, dim, dif_pos YoungDiagram.card_bot]
    sum_D := fun a => by
      obtain ⟨T, hT, hφ⟩ := hnb a
      have := hφ fun _ => 1
      simp only [mul_one] at this
      rw [this, hT.sum_gain h2, mul_comm]
    val_root := fun {a} ha => by
      have hA := IsRegular.mem_neighbours.1 ha
      have haS : a.1 ∈ S := a.2.resolve_left fun hh => hne (hAd _ a.1 hh (Or.inr h.bot_mem) hA).symm
      show P.leafValue e d ⊥ a.1 = 0
      rw [hvS ⊥ h.bot_mem a.1 haS]
      rcases adjacent_iff.1 hA with ⟨i, hi, hh⟩ | ⟨i, hi, -⟩
      · rw [hh, stepValue_addRow hi]
        rw [addRows_bot, mem_singleton] at hi
        subst hi
        rw [show addContent ⊥ 0 = 0 by
          simp [addContent, rowLen_eq_zero_iff, YoungDiagram.colLen], P.content_zero]
      · simp only [remRows_bot, notMem_empty] at hi
    one_add_ne := fun {a b} hb => by
      have hA := IsRegular.mem_neighbours.1 hb
      rcases a.2 with ha | ha
      · rw [ha, hdA a.1 b.1 ha b.2 hA, hvde, mul_zero, add_zero]
        exact one_ne_zero
      rcases b.2 with hb' | hb'
      · rw [hb', hAd a.1 b.1 hb' a.2 hA, hved]
        exact P.scale_conj_ne_zero (P.content_zero ▸ P.scale_content_ne_zero 0)
      rw [hvS a.1 ha b.1 hb']
      rcases adjacent_iff.1 hA with ⟨i, hi, hh⟩ | ⟨i, hi, hh⟩
      · rw [hh, stepValue_addRow hi]
        exact P.scale_content_ne_zero _
      · rw [hh, stepValue_removeRow hi]
        exact P.scale_conj_ne_zero (P.scale_content_ne_zero _)
    val_back := fun {a b} hb => by
      have hA := IsRegular.mem_neighbours.1 hb
      rcases a.2 with ha | ha
      · rw [ha, hdA a.1 b.1 ha b.2 hA, hvde, hved]
      rcases b.2 with hb' | hb'
      · rw [hb', hAd a.1 b.1 hb' a.2 hA, hvde, hved,
          P.conj_conj (P.content_zero ▸ P.scale_content_ne_zero 0)]
      rw [hvS a.1 ha b.1 hb', hvS b.1 hb' a.1 ha]
      rcases adjacent_iff.1 hA with ⟨i, hi, hh⟩ | ⟨i, hi, hh⟩
      · have := stepValue_removeRow (P := P) (mem_remRows_addRow hi)
        rw [removeRow_addRow hi, remContent_addRow hi] at this
        rw [hh, stepValue_addRow hi, this]
      · have := stepValue_addRow (P := P) (mem_addRows_removeRow hi)
        rw [addRow_removeRow hi, addContent_removeRow hi] at this
        rw [hh, stepValue_removeRow hi, this, P.conj_conj (P.scale_content_ne_zero _)]
    val_injOn := fun {a b c} hb hc db dc hv => by
      have hA := IsRegular.mem_neighbours.1 hb
      have hA' := IsRegular.mem_neighbours.1 hc
      have ha := hlo a.1 a.2 b.1 b.2 hA db
      by_cases hae : a.1 = e
      · have hon : ∀ ν : {μ // μ ∈ insert d S}, TubaWenzl.Adjacent a.1 ν.1 →
            ν.1.card = a.1.card + 1 → ν.1 = d := fun ν hν hc' => ν.2.resolve_right fun hS => by
          have := htop ν.1 hS (hae ▸ hν)
          rw [hae] at hc'
          omega
        exact Subtype.ext ((hon b hA db).trans (hon c hA' dc).symm)
      have hb' := hup a.1 ha b.1 b.2 hA db hae
      have hc' := hup a.1 ha c.1 c.2 hA' dc hae
      obtain ⟨i, hi, eb⟩ := IsRegular.exists_of_mem_neighbours hb db
      obtain ⟨j, hj, ec⟩ := IsRegular.exists_of_mem_neighbours hc dc
      rw [hvS a.1 ha b.1 hb', hvS a.1 ha c.1 hc', eb, ec, stepValue_addRow hi,
        stepValue_addRow hj] at hv
      exact Subtype.ext (by rw [eb, ec, h.addRow_eq_of_content ha hi hj (ec ▸ hc') hv])
    recursion := fun {a b} hb => by
      have hA := IsRegular.mem_neighbours.1 hb
      rcases a.2 with ha | ha
      · have hbe := hdA a.1 b.1 ha b.2 hA
        rw [ha, hbe, hvde]
        exact (hleaf a b ha hbe).mono fun u hu => by
          have h1 := hu.1
          simp only [ha, hbe] at h1
          exact h1
      rcases b.2 with hb' | hb'
      · have hae := hAd a.1 b.1 hb' a.2 hA
        rw [hb', hae, hved]
        exact (hleaf b a hb' hae).mono fun u hu => by
          have h1 := hu.2
          simp only [hb', hae] at h1
          exact h1
      rw [hvS a.1 ha b.1 hb']
      rcases adjacent_iff.1 hA with ⟨i, hi, hh⟩ | ⟨i, hi, hh⟩
      · have := hgenS b hb'
        rw [hh] at this
        rw [hh, stepValue_addRow hi]
        exact (eventually_recursion hi (hgenS a ha) this).mono fun _ hu => hu.1
      · have hG := hgenS a ha
        rw [← addRow_removeRow hi] at hG
        have hF := hgenS b hb'
        rw [hh] at hF
        have := eventually_recursion (mem_addRows_removeRow hi) hF hG
        rw [addRow_removeRow hi, addContent_removeRow hi] at this
        rw [hh, stepValue_removeRow hi]
        exact this.mono fun _ hu => hu.2
    step := fun {a b c} hb hc db dc hv => by
      have hA := IsRegular.mem_neighbours.1 hb
      have hA' := IsRegular.mem_neighbours.1 hc
      have ha := hlo a.1 a.2 b.1 b.2 hA db
      have hbS := hlo b.1 b.2 c.1 c.2 hA' dc
      rcases c.2 with hc' | hc'
      · have hbe := hAd b.1 c.1 hc' b.2 hA'
        rw [hvS a.1 ha b.1 hbS, hbe, hc', hved] at hv
        exact (hbelow a.1 b.1 hbe ha hA).1 hv
      obtain ⟨i, hi, eb⟩ := IsRegular.exists_of_mem_neighbours hb db
      obtain ⟨j, hj, ec⟩ := IsRegular.exists_of_mem_neighbours hc dc
      rw [hvS a.1 ha b.1 hbS, hvS b.1 hbS c.1 hc', ec, stepValue_addRow hj, eb,
        stepValue_addRow hi] at hv
      rw [eb] at hj ec
      exact h.content_addRow_ne hi hj (ec ▸ hc') hv
    swap := fun {a b c} hb hc db dc hw => by
      have hA := IsRegular.mem_neighbours.1 hb
      have hA' := IsRegular.mem_neighbours.1 hc
      have ha := hlo a.1 a.2 b.1 b.2 hA db
      have hbS := hlo b.1 b.2 c.1 c.2 hA' dc
      rcases c.2 with hc' | hc'
      · have hbe := hAd b.1 c.1 hc' b.2 hA'
        rw [hvS a.1 ha b.1 hbS, hbe, hc', hved] at hw
        exact (hw (hbelow a.1 b.1 hbe ha hA).2).elim
      obtain ⟨i, hi, eb⟩ := IsRegular.exists_of_mem_neighbours hb db
      obtain ⟨j, hj, ec⟩ := IsRegular.exists_of_mem_neighbours hc dc
      rw [hvS a.1 ha b.1 hbS, hvS b.1 hbS c.1 hc', ec, stepValue_addRow hj, eb,
        stepValue_addRow hi] at hw
      rw [eb] at hj ec
      obtain ⟨ν, hS, h1, h3, hd', hv, hv'⟩ := h.exists_swap hi hj (ec ▸ hc') hw
      refine ⟨⟨ν, Or.inr hS⟩, IsRegular.mem_neighbours.2 h1,
        IsRegular.mem_neighbours.2 (ec ▸ h3), hd', ?_, ?_⟩
      · rw [hvS a.1 ha ν hS, hvS b.1 hbS c.1 hc', hv, ec, eb, stepValue_addRow hj]
      · rw [hvS ν hS c.1 hc', hvS a.1 ha b.1 hbS, ec, hv', eb, stepValue_addRow hi]
    diamond := fun {b b' c} hb hb' db db' hne' => by
      have hA := IsRegular.mem_neighbours.1 hb
      have hA' := IsRegular.mem_neighbours.1 hb'
      have hbS := hlo b.1 b.2 c.1 c.2 hA db
      have hbS' := hlo b'.1 b'.2 c.1 c.2 hA' db'
      rcases c.2 with hc' | hc'
      · exact (hne' (Subtype.ext ((hAd b.1 c.1 hc' b.2 hA).trans
          (hAd b'.1 c.1 hc' b'.2 hA').symm))).elim
      obtain ⟨i, hi, ec⟩ := IsRegular.exists_of_mem_neighbours hb db
      obtain ⟨j, hj, ec'⟩ := IsRegular.exists_of_mem_neighbours hb' db'
      have hri : i ∈ remRows c.1 := ec ▸ mem_remRows_addRow hi
      have hrj : j ∈ remRows c.1 := ec' ▸ mem_remRows_addRow hj
      have eb : b.1 = removeRow c.1 i := by rw [ec, removeRow_addRow hi]
      have eb' : b'.1 = removeRow c.1 j := by rw [ec', removeRow_addRow hj]
      have hij : i ≠ j := fun e' => hne' (Subtype.ext (by rw [eb, eb', e']))
      obtain ⟨ρ, hS, h1, h3, hd', hv, hv', hA''⟩ := h.exists_diamond hc' hri hrj hij
      have hvb : P.stepValue b.1 c.1 = P.content (remContent c.1 i) := by
        rw [ec, stepValue_addRow hi, remContent_addRow hi]
      have hvb' : P.stepValue b'.1 c.1 = P.content (remContent c.1 j) := by
        rw [ec', stepValue_addRow hj, remContent_addRow hj]
      rw [← eb] at h1 hd' hv'
      rw [← eb'] at h3 hv
      refine ⟨⟨ρ, Or.inr hS⟩, IsRegular.mem_neighbours.2 h1, IsRegular.mem_neighbours.2 h3,
        hd', ?_, ?_, ?_⟩
      · rw [hvS ρ hS b'.1 hbS', hvS b.1 hbS c.1 hc', hv, hvb]
      · rw [hvS ρ hS b.1 hbS, hvS b'.1 hbS' c.1 hc', hv', hvb']
      · rw [hvS ρ hS b.1 hbS, hvS b.1 hbS c.1 hc', hv', hvb]
        exact hA'' }
  exact ⟨Γ, Subtype.val,
    ⟨Subtype.val_injective, Subtype.range_coe_subtype.trans (Set.ofPred_mem_eq), rfl,
      fun _ _ => IsRegular.mem_neighbours⟩, fun b c hb hc => hvS b.1 hb c.1 hc⟩

end IsRegularInside

end TubaWenzl.Param
