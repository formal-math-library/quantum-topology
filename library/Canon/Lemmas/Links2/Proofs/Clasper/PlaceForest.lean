/-
The graph clasper and the forest clasper of a system of places.
-/
import Canon.Bridge.Proofs.Clasper.TreeIncidence
import Canon.Clasper.ForestClasper
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.TreeSurgery.AtlasPlaces

/-!
# The forest clasper of a system of places

The proofs on surgery along tree claspers use systems of places (`Clasper.TreeSurgery.PlaceSystem`):
the charts at the ends of the edges of a clasper in which every edge is a bridge.  With one or three
places at each constituent, such a system is that of an official forest clasper without leaves.

## Main definitions and results

* `Published2.Links.PlaceSystem.IsClasper`: a graph clasper has the discs and the bands of a system
  of places.
* `Published2.Links.PlaceSystem.exists_forestClasper`: every system has a forest clasper.

The converse is in `Canon.Lemmas.Links2.Proofs.Clasper.ForestPlaces`.
-/

open Clasper Clasper.TreeSurgery Set
open scoped Manifold ContDiff

namespace Published2.Links.PlaceSystem

/-- A finite set with an involution without fixed points is a set of numbered pairs that the
involution exchanges. -/
theorem exists_equiv_prod_bool {ι : Type*} [Finite ι] {f : ι → ι} (h : ∀ x, f (f x) = x)
    (h' : ∀ x, f x ≠ x) : ∃ (n : ℕ) (e : ι ≃ Fin n × Bool), ∀ x, e (f x) = ((e x).1, !(e x).2) := by
  classical
  obtain ⟨m, ⟨g⟩⟩ := Finite.exists_equiv_fin ι
  let R := {x // g x < g (f x)}
  have hR : ∀ x, ¬ g x < g (f x) → g (f x) < g (f (f x)) := fun x hx => by
    rw [h]
    exact lt_of_le_of_ne (not_lt.1 hx) fun e => h' x (g.injective e)
  let e : ι ≃ R × Bool :=
    { toFun := fun x => if hx : g x < g (f x) then (⟨x, hx⟩, true) else (⟨f x, hR x hx⟩, false)
      invFun := fun p => if p.2 then p.1.1 else f p.1.1
      left_inv := fun x => by
        by_cases hx : g x < g (f x) <;> simp [hx, h]
      right_inv := by
        rintro ⟨⟨x, hx⟩, _ | _⟩
        · simp [hx.asymm, h]
        · simp [hx] }
  refine ⟨Nat.card R, e.trans ((Finite.equivFin R).prodCongr (Equiv.refl _)), fun x => ?_⟩
  by_cases hx : g x < g (f x)
  · simp [e, hx, hx.asymm, h]
  · simp [e, hx, hR x hx]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {ι V : Type*}

/-- The places of a system are numbered like the places of a graph clasper without leaves: the
places that are alone at their constituent are those of the disk-leaves. -/
theorem exists_numbering [Finite ι] (S : PlaceSystem o ι V)
    (h : ∀ x y, S.con x = S.con y → x ≠ y → ∀ k, ∃ z, S.con z = S.con x ∧ S.slot z = k) :
    ∃ (nd nn : ℕ) (w : Fin 0 ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ ι),
      (∀ a b, endConstituent a = endConstituent b ↔ S.con (w a) = S.con (w b)) ∧
      (∀ a b, S.con (w a) = S.con (w b) → ∀ p q, slotRot (endSlot a) p = slotRot (endSlot b) q ↔
        slotRot (S.slot (w a)) p = slotRot (S.slot (w b)) q) ∧
      (∀ d, S.IsFree univ (w (.inr (.inl d)))) ∧ ∀ v, ¬ S.IsFree univ (w (.inr (.inr v))) := by
  classical
  let D := {x // S.IsFree univ x}
  let N := {x // ¬ S.IsFree univ x ∧ S.slot x = 0}
  have hN : ∀ (x : N) (k : Fin 3), ∃ z, S.con z = S.con x.1 ∧ S.slot z = k := by
    rintro ⟨x, hx, -⟩ k
    simp only [PlaceSystem.IsFree, mem_univ, true_and, forall_const, not_forall] at hx
    obtain ⟨y, hy, hne⟩ := hx
    obtain ⟨z, hz, hk⟩ := h y x hy hne k
    exact ⟨z, hz.trans hy, hk⟩
  choose g hg hgk using hN
  let dD := (Finite.equivFin D).symm
  let dN := (Finite.equivFin N).symm
  let w : Fin 0 ⊕ Fin (Nat.card D) ⊕ Fin (Nat.card N) × Fin 3 → ι :=
    Sum.elim Fin.elim0 (Sum.elim (fun d => (dD d).1) fun v => g (dN v.1) v.2)
  have hfree : ∀ v, ¬ S.IsFree univ (w (.inr (.inr v))) := by
    rintro ⟨v, k⟩ hf
    obtain ⟨k', hk'⟩ := exists_ne k
    have := hf.2 (g (dN v) k') (mem_univ _) ((hg _ _).trans (hg _ _).symm)
    exact hk' (by rw [← hgk (dN v) k', this]; exact hgk _ _)
  have hcon : ∀ a b, endConstituent a = endConstituent b ↔ S.con (w a) = S.con (w b) := by
    rintro (a | a | ⟨v, k⟩) (b | b | ⟨v', k'⟩)
    · exact a.elim0
    · exact a.elim0
    · exact a.elim0
    · exact b.elim0
    · refine ⟨fun e => ?_, fun e => ?_⟩
      · obtain rfl : a = b := by simpa [endConstituent] using e
        rfl
      · obtain rfl : a = b := dD.injective (Subtype.ext ((dD b).2.2 _ (mem_univ _) e))
        rfl
    · refine ⟨fun e => by simp [endConstituent] at e, fun e => ?_⟩
      exact absurd ((dD a).2.2 _ (mem_univ _) e.symm ▸ (dD a).2) (hfree (v', k'))
    · exact b.elim0
    · refine ⟨fun e => by simp [endConstituent] at e, fun e => ?_⟩
      exact absurd ((dD b).2.2 _ (mem_univ _) e ▸ (dD b).2) (hfree (v, k))
    · refine ⟨fun e => ?_, fun e => ?_⟩
      · obtain rfl : v = v' := by simpa [endConstituent] using e
        exact (hg _ _).trans (hg _ _).symm
      · have e' : S.con (dN v).1 = S.con (dN v').1 := (hg _ _).symm.trans (e.trans (hg _ _))
        obtain rfl : v = v' := dN.injective (Subtype.ext
          (S.eq_of_slot _ _ e' ((dN v).2.2.trans (dN v').2.2.symm)))
        rfl
  have hinj : Function.Injective w := by
    rintro (a | a | ⟨v, k⟩) (b | b | ⟨v', k'⟩) e
    · exact a.elim0
    · exact a.elim0
    · exact a.elim0
    · exact b.elim0
    · have := (hcon (.inr (.inl a)) (.inr (.inl b))).2 (congrArg S.con e)
      simpa [endConstituent] using this
    · have := (hcon (.inr (.inl a)) (.inr (.inr (v', k')))).2 (congrArg S.con e)
      simp [endConstituent] at this
    · exact b.elim0
    · have := (hcon (.inr (.inr (v, k))) (.inr (.inl b))).2 (congrArg S.con e)
      simp [endConstituent] at this
    · have := (hcon (.inr (.inr (v, k))) (.inr (.inr (v', k')))).2 (congrArg S.con e)
      obtain rfl : v = v' := by simpa [endConstituent] using this
      have hk : S.slot (g (dN v) k) = S.slot (g (dN v) k') := congrArg S.slot e
      rw [hgk, hgk] at hk
      rw [hk]
  have hsurj : Function.Surjective w := by
    intro x
    by_cases hx : S.IsFree univ x
    · exact ⟨.inr (.inl (dD.symm ⟨x, hx⟩)), by simp [w]⟩
    · have hx' := hx
      simp only [PlaceSystem.IsFree, mem_univ, true_and, forall_const, not_forall] at hx'
      obtain ⟨y, hy, hne⟩ := hx'
      obtain ⟨z, hz, hz0⟩ := h y x hy hne 0
      have hzf : ¬ S.IsFree univ z := fun hf => by
        have h1 := hf.2 x (mem_univ _) (hy.symm.trans hz.symm)
        exact hx (h1 ▸ hf)
      refine ⟨.inr (.inr (dN.symm ⟨z, hzf, hz0⟩, S.slot x)), ?_⟩
      have e1 : S.con (g ⟨z, hzf, hz0⟩ (S.slot x)) = S.con x := (hg _ _).trans (hz.trans hy)
      have e2 : S.slot (g ⟨z, hzf, hz0⟩ (S.slot x)) = S.slot x := hgk _ _
      simpa [w] using S.eq_of_slot _ _ e1 e2
  refine ⟨_, _, Equiv.ofBijective w ⟨hinj, hsurj⟩, hcon, ?_, fun d => (dD d).2, hfree⟩
  intro a b e p q
  change S.con (w a) = S.con (w b) at e
  change _ ↔ slotRot (S.slot (w a)) p = slotRot (S.slot (w b)) q
  have e' := (hcon a b).2 e
  rcases a with a | a | ⟨v, k⟩
  · exact a.elim0
  · rcases b with b | b | ⟨v', k'⟩
    · exact b.elim0
    · obtain rfl : a = b := by simpa [endConstituent] using e'
      exact (slotRot_injective _).eq_iff.trans (slotRot_injective _).eq_iff.symm
    · simp [endConstituent] at e'
  · rcases b with b | b | ⟨v', k'⟩
    · exact b.elim0
    · simp [endConstituent] at e'
    · exact iff_of_eq (by simp only [w, Sum.elim_inr, hgk]; rfl)

/-- The standard band lies in the domain of the charts. -/
theorem stdBand_subset_diskLeafDomain : stdBand ⊆ diskLeafDomain := fun p hp =>
  Or.inr ⟨by rw [hp.1]; simp, by linarith [hp.2.1], by linarith [hp.2.2.1],
    lt_of_le_of_lt hp.2.2.2 (by norm_num)⟩

/-- The edge at a place is the image of the standard band under the charts at both its ends. -/
theorem image_chart_partner (S : PlaceSystem o ι V) (x : ι) :
    S.chart (S.partner x) '' stdBand = S.chart x '' stdBand := by
  conv_lhs => rw [← stdFlip_image_stdBand (S.twist x), image_image]
  refine image_congr fun q hq => ((S.chart_eq_iff x _ q _ (stdBand_subset_diskLeafDomain hq)
    (stdBand_subset_diskLeafDomain (stdFlip_mem_stdBand _ hq))).2 (Or.inr ?_)).symm
  exact ⟨x, rfl, rfl, q, mem_stdOverlap_of_mem_stdBand hq, rfl, rfl⟩

/-- Every constituent has a place. -/
theorem surjective_endConstituent {nl nd nn : ℕ} (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    ∃ a, endConstituent a = c := by
  rcases c with c | c | c
  exacts [⟨.inl c, rfl⟩, ⟨.inr (.inl c), rfl⟩, ⟨.inr (.inr (c, 0)), rfl⟩]

/-- The atlas of star charts given by a system of places, with its incidences. -/
theorem exists_isAtlas [Finite ι] (S : PlaceSystem o ι V)
    (h : ∀ x y, S.con x = S.con y → x ≠ y → ∀ k, ∃ z, S.con z = S.con x ∧ S.slot z = k) :
    ∃ (nd nn ne : ℕ) (w : Fin 0 ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ ι) (e : ι ≃ Fin ne × Bool)
      (χ : Fin 0 ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M),
      (∀ a b, endConstituent a = endConstituent b ↔ S.con (w a) = S.con (w b)) ∧
      (∀ d, S.IsFree univ (w (.inr (.inl d)))) ∧ (∀ v, ¬ S.IsFree univ (w (.inr (.inr v)))) ∧
      (∀ x, e (S.partner x) = ((e x).1, !(e x).2)) ∧
      IsAtlas o (∅ : Set M) Fin.elim0 (fun d => S.chart (w (.inr (.inl d))) '' stdDisc)
        (fun v => S.chart (w (.inr (.inr (v, 0)))) '' stdDisc)
        (fun i => S.chart (e.symm (i, false)) '' stdBand) (w.trans e)
        (fun i => S.twist (e.symm (i, false))) χ := by
  obtain ⟨nd, nn, w, hcon, hslot, hd, hn⟩ := exists_numbering S h
  obtain ⟨ne, e, he⟩ := exists_equiv_prod_bool S.partner_partner S.partner_ne
  have key : ∀ (c : Fin 0 ⊕ Fin nd ⊕ Fin nn) (p : ℝ × ℂ), ∃ y : M, ∀ a q, endConstituent a = c →
      q ∈ diskLeafDomain → slotRot (endSlot a) q = p → y = S.chart (w a) q := by
    intro c p
    by_cases hp : ∃ a q, endConstituent a = c ∧ q ∈ diskLeafDomain ∧ slotRot (endSlot a) q = p
    · obtain ⟨a, q, rfl, hq, rfl⟩ := hp
      refine ⟨S.chart (w a) q, fun b r hb hr hbr => (S.chart_eq_iff _ _ _ _ hq hr).2 (Or.inl ?_)⟩
      have hab := (hcon a b).1 hb.symm
      exact ⟨hab, (hslot a b hab _ _).1 hbr.symm⟩
    · obtain ⟨a, ha⟩ := surjective_endConstituent c
      exact ⟨S.chart (w a) p, fun b r hb hr hbr => absurd ⟨b, r, hb, hr, hbr⟩ hp⟩
  choose χ hχ' using key
  have hχ : ∀ a, ∀ q ∈ diskLeafDomain, χ (endConstituent a) (slotRot (endSlot a) q) =
      S.chart (w a) q := fun a q hq => hχ' _ _ a q rfl hq rfl
  have hD : IsOpen diskLeafDomain :=
    isOpen_chartDomain (nl := 0) (nd := 1) (nn := 0) (Sum.inr (Sum.inl 0))
  have hev : ∀ a, ∀ q ∈ diskLeafDomain, S.chart (w a) ∘ slotRot (-endSlot a) =ᶠ[nhds
      (slotRot (endSlot a) q)] χ (endConstituent a) := by
    intro a q hq
    have hinv : ∀ (k : Fin 3) (p : ℝ × ℂ), slotRot k (slotRot (-k) p) = p := fun k p => by
      rw [slotRot_add, add_neg_cancel, slotRot_zero]
    have hinv' : slotRot (-endSlot a) (slotRot (endSlot a) q) = q := by
      rw [slotRot_add, neg_add_cancel, slotRot_zero]
    have hmem := (hD.preimage (contDiff_slotRot (-endSlot a)).continuous).mem_nhds
      (show slotRot (endSlot a) q ∈ _ by rw [mem_preimage, hinv']; exact hq)
    filter_upwards [hmem] with p hp
    rw [← hinv (endSlot a) p, hχ a _ hp, hinv]
    rfl
  have hinv' : ∀ (a : Fin 0 ⊕ Fin nd ⊕ Fin nn × Fin 3) (q : ℝ × ℂ),
      slotRot (-endSlot a) (slotRot (endSlot a) q) = q := fun a q => by
    rw [slotRot_add, neg_add_cancel, slotRot_zero]
  have hmd : ∀ a, ∀ q ∈ diskLeafDomain, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (S.chart (w a)) q :=
    fun a q hq => (S.contMDiffOn_chart _).contMDiffAt (hD.mem_nhds hq)
  have hdisc : ∀ a, endSlot a = 0 → χ (endConstituent a) '' stdDisc = S.chart (w a) '' stdDisc :=
    fun a ha => image_congr fun q hq => by
      have h1 := hχ a q (stdDisc_subset_diskLeafDomain hq)
      rwa [ha, slotRot_zero] at h1
  have hpart : ∀ x y, x ≠ y → (e (w x)).1 = (e (w y)).1 → w y = S.partner (w x) := by
    intro x y hne hxy
    refine e.injective (Prod.ext (by rw [he, hxy]) ?_)
    rw [he]
    have hb : (e (w x)).2 ≠ (e (w y)).2 := fun hb =>
      hne (w.injective (e.injective (Prod.ext hxy hb)))
    revert hb
    cases (e (w x)).2 <;> cases (e (w y)).2 <;> simp
  have htw : ∀ x, S.twist (e.symm ((e x).1, false)) = S.twist x := by
    intro x
    rcases hb : (e x).2 with _ | _
    · rw [← hb, Prod.mk.eta, Equiv.symm_apply_apply]
    · rw [← S.twist_partner x]
      congr 1
      exact (e.symm_apply_eq).2 (by rw [he, hb]; rfl)
  refine ⟨nd, nn, ne, w, e, χ, hcon, hd, hn, he, ?_, ?_, fun l => l.elim0, fun d => ?_, fun v => ?_,
    fun x => ?_, ?_, fun l => l.elim0, fun v p _ => notMem_empty _, fun d => ⟨∅, by simp, by simp⟩⟩
  · intro c p hp
    obtain ⟨a, rfl, q, hq, rfl⟩ := exists_slotRot_eq_of_mem_chartDomain rfl hp
    refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.congr_of_eventuallyEq ?_ (hev a q hq).symm)
    refine ContMDiffAt.comp _ ?_ (contDiff_slotRot _).contMDiff.contMDiffAt
    rw [hinv']
    exact hmd a q hq
  · intro c p hp
    obtain ⟨a, rfl, q, hq, rfl⟩ := exists_slotRot_eq_of_mem_chartDomain rfl hp
    refine ⟨by rw [hχ a q hq]; exact S.chart_mem_interior _ q hq, ?_⟩
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ (hev a q hq)
    refine Manifold.Orientation.PreservesAt.comp ?_ (preservesAt_slotRot _ _) ?_
      ((contDiff_slotRot _).contMDiff.mdifferentiableAt (by simp))
    · rw [hinv']
      exact S.preservesAt_chart _ q hq
    · rw [hinv']
      exact (hmd a q hq).mdifferentiableAt (by simp)
  · exact (hdisc (.inr (.inl d)) rfl).symm
  · exact (hdisc (.inr (.inr (v, 0))) rfl).symm
  · have h1 : χ (endConstituent x) '' (slotRot (endSlot x) '' stdBand) =
        S.chart (w x) '' stdBand := by
      rw [image_image]
      exact image_congr fun q hq => hχ x q (stdBand_subset_diskLeafDomain hq)
    rw [h1]
    show S.chart (e.symm ((e (w x)).1, false)) '' stdBand = _
    rcases hb : (e (w x)).2 with _ | _
    · rw [← hb, Prod.mk.eta, Equiv.symm_apply_apply]
    · rw [← image_chart_partner S (w x)]
      congr 2
      exact (e.symm_apply_eq).2 (by rw [he, hb]; rfl)
  · intro c c' p p' hp hp'
    obtain ⟨a, rfl, q, hq, rfl⟩ := exists_slotRot_eq_of_mem_chartDomain rfl hp
    obtain ⟨b, rfl, r, hr, rfl⟩ := exists_slotRot_eq_of_mem_chartDomain rfl hp'
    rw [hχ a q hq, hχ b r hr, S.chart_eq_iff _ _ _ _ hq hr]
    refine or_congr ⟨fun ⟨h1, h2⟩ => ⟨(hcon a b).2 h1, (hslot a b h1 _ _).2 h2⟩, fun ⟨h1, h2⟩ =>
      ⟨(hcon a b).1 h1, (hslot a b ((hcon a b).1 h1) _ _).1 h2⟩⟩ ⟨?_, ?_⟩
    · rintro ⟨z, hz, hz', t, ht, e1, e2⟩
      obtain ⟨x, rfl⟩ := w.surjective z
      obtain ⟨y, hy⟩ := w.surjective (S.partner (w x))
      rw [← hy] at hz' e2
      refine ⟨x, y, fun hxy => S.partner_ne (w x) (by rw [← hy, hxy]), ?_, (hcon _ _).2 hz,
        (hcon _ _).2 hz', t, ht, (hslot _ _ hz.symm _ _).2 e1, ?_⟩
      · show (e (w x)).1 = (e (w y)).1
        rw [hy, he]
      · show _ = slotRot _ (stdFlip (S.twist (e.symm ((e (w x)).1, false))) t)
        rw [htw]
        exact (hslot _ _ hz'.symm _ _).2 e2
    · rintro ⟨x, y, hxy, hxy', hx, hy, t, ht, e1, e2⟩
      have hw := hpart x y hxy hxy'
      have hx' := (hcon _ _).1 hx
      have hy' := (hcon _ _).1 hy
      change _ = slotRot _ (stdFlip (S.twist (e.symm ((e (w x)).1, false))) t) at e2
      rw [htw] at e2
      refine ⟨w x, hx', hw ▸ hy', t, ht, (hslot _ _ hx'.symm _ _).1 e1, ?_⟩
      rw [← hw]
      exact (hslot _ _ hy'.symm _ _).1 e2

/-- The rotations to the slots keep the standard disc. -/
theorem slotRot_mem_stdDisc (k : Fin 3) {p : ℝ × ℂ} (hp : p ∈ stdDisc) : slotRot k p ∈ stdDisc := by
  refine ⟨hp.1, ?_, fun j => ?_⟩
  · show ‖slotDir k * p.2‖ ≤ _
    rw [norm_mul, norm_slotDir, one_mul]
    exact hp.2.1
  · have h1 : slotDir j = slotDir (j - k) * slotDir k := by rw [← slotDir_add, sub_add_cancel]
    show ((starRingEnd ℂ) (slotDir j) * (slotDir k * p.2)).re ≤ 2
    rw [h1, map_mul, mul_assoc, conj_slotDir_mul_cancel]
    exact hp.2.2 (j - k)

/-- The charts at two places of one constituent have the same disc. -/
theorem image_chart_stdDisc (S : PlaceSystem o ι V) {x y : ι} (h : S.con x = S.con y) :
    S.chart x '' stdDisc = S.chart y '' stdDisc := by
  have key : ∀ {x y : ι}, S.con x = S.con y → S.chart y '' stdDisc ⊆ S.chart x '' stdDisc := by
    rintro x y h _ ⟨q, hq, rfl⟩
    have hq' := slotRot_mem_stdDisc (S.slot y - S.slot x) hq
    exact ⟨_, hq', (S.chart_eq_iff_of_con_eq h (stdDisc_subset_diskLeafDomain hq')
      (stdDisc_subset_diskLeafDomain hq)).2 rfl⟩
  exact (key h.symm).antisymm (key h)

/-- The graph clasper `G` without leaves is the one of the system of places `S`: its disk-leaves are
the discs at the places that are alone at their constituent, its nodes the discs at the other
places, and its edges the bands at the places. -/
def IsClasper (S : PlaceSystem o ι V) {γ : Set M} (G : GraphClasper o γ) : Prop :=
  G.numLeaves = 0 ∧
    range G.diskLeaf = (fun x => S.chart x '' stdDisc) '' {x | S.IsFree univ x} ∧
    range G.node = (fun x => S.chart x '' stdDisc) '' {x | ¬ S.IsFree univ x} ∧
    range G.edge = range fun x => S.chart x '' stdBand

/-- A finite system of places with one or three places at each constituent has a graph clasper, for
the empty link, which is a tree clasper if the places are connected. -/
theorem exists_graphClasper [Finite ι] (S : PlaceSystem o ι V)
    (h : ∀ x y, S.con x = S.con y → x ≠ y → ∀ k, ∃ z, S.con z = S.con x ∧ S.slot z = k) :
    ∃ G : GraphClasper o (∅ : Set M), IsClasper S G ∧ (T2Space M → Nonempty ι →
      (∀ T, S.IsClosedIn univ T → T.Nonempty → T = univ) → G.IsTree) := by
  obtain ⟨nd, nn, ne, w, e, χ, hcon, hd, hn, he, hat⟩ := exists_isAtlas S h
  let G : GraphClasper o (∅ : Set M) :=
    { numLeaves := 0
      numDiskLeaves := nd
      numNodes := nn
      numEdges := ne
      leaf := Fin.elim0
      diskLeaf := _
      node := _
      edge := _
      exists_atlas' := ⟨_, _, χ, hat⟩ }
  refine ⟨G, ⟨rfl, ?_, ?_, ?_⟩, fun _ hne hconn => ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun d => ⟨_, hd d, rfl⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a | a | a, rfl⟩ := w.surjective x
    · exact a.elim0
    · exact ⟨a, rfl⟩
    · exact absurd hx (hn a)
  · refine Subset.antisymm (range_subset_iff.2 fun v => ⟨_, hn (v, 0), rfl⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a | a | a, rfl⟩ := w.surjective x
    · exact a.elim0
    · exact absurd (hd a) hx
    · exact ⟨a.1, image_chart_stdDisc S ((hcon _ _).1 rfl)⟩
  · refine Subset.antisymm (range_subset_iff.2 fun i => ⟨_, rfl⟩) ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨(e x).1, ?_⟩
    show S.chart (e.symm ((e x).1, false)) '' stdBand = S.chart x '' stdBand
    rcases hb : (e x).2 with _ | _
    · rw [← hb, Prod.mk.eta, Equiv.symm_apply_apply]
    · rw [← image_chart_partner S x]
      congr 2
      exact (e.symm_apply_eq).2 (by rw [he, hb]; rfl)
  · have := hne
    have hadj : ∀ x, (incidenceGraph (w.trans e)).Adj (endConstituent (w.symm x))
        (endConstituent (w.symm (S.partner x))) := fun x => by
      refine ⟨fun h => S.con_partner_ne x ?_, w.symm x, w.symm (S.partner x), rfl, rfl, ?_⟩
      · simpa using ((hcon _ _).1 h).symm
      · simp [he]
    have hconn' : (incidenceGraph (w.trans e)).Connected := by
      obtain ⟨x₀⟩ := hne
      have hT := hconn {x | (incidenceGraph (w.trans e)).Reachable (endConstituent (w.symm x₀))
        (endConstituent (w.symm x))} ⟨subset_univ _, fun x hx => hx.trans (hadj x).reachable,
          fun x hx y _ hy => by
            have : endConstituent (w.symm y) = endConstituent (w.symm x) :=
              (hcon _ _).2 (by simpa using hy)
            show (incidenceGraph (w.trans e)).Reachable _ _
            rw [this]
            exact hx⟩ ⟨x₀, SimpleGraph.Reachable.refl _⟩
      have hall : ∀ c, (incidenceGraph (w.trans e)).Reachable (endConstituent (w.symm x₀)) c := by
        intro c
        obtain ⟨a, rfl⟩ := surjective_endConstituent c
        simpa using hT.symm.subset (mem_univ (w a))
      exact (SimpleGraph.connected_iff _).2 ⟨fun c c' => (hall c).symm.trans (hall c'),
        ⟨endConstituent (w.symm x₀)⟩⟩
    refine GraphClasper.isTree_of_incidence (G := G) hat hconn' (le_antisymm ?_ ?_)
    · choose a ha using surjective_endConstituent (nl := 0) (nd := nd) (nn := nn)
      have hwa : ∀ x, S.con (w (a (endConstituent (w.symm x)))) = S.con x := fun x => by
        simpa using (hcon _ _).1 (ha (endConstituent (w.symm x)))
      have : Nonempty (Fin 0 ⊕ Fin nd ⊕ Fin nn) := hconn'.nonempty
      have hcard := card_add_one_le_of_bridges (V := Fin 0 ⊕ Fin nd ⊕ Fin nn) (n := ne)
        (fun i => endConstituent (w.symm (e.symm (i, false))))
        (fun i => endConstituent (w.symm (S.partner (e.symm (i, false))))) fun i => ?_
      · simpa [G, Fintype.card_sum, add_assoc] using hcard
      · obtain ⟨f, hf, hf'⟩ := S.bridge (e.symm (i, false))
        set x := e.symm (i, false) with hx
        have hδ : f (S.con (S.partner x)) - f (S.con x) ≠ 0 := sub_ne_zero.2 hf.symm
        refine ⟨fun c => f (S.con (w (a c))) / (f (S.con (S.partner x)) - f (S.con x)), ?_,
          fun j hj => ?_⟩
        · simp only [hwa]
          rw [← sub_div, div_self hδ]
        · simp only [hwa]
          rw [hf' (e.symm (j, false))]
          · intro h1
            exact hj (by simpa [hx] using h1)
          · intro h1
            have h2 := congrArg e h1
            simp [he, hx] at h2
    · exact hat.card_le (hat.isConnected_of_incidenceGraph hconn')

/-- The surface of the graph clasper of a system of places is covered by the charts. -/
theorem carrier_subset {S : PlaceSystem o ι V} {γ : Set M} {G : GraphClasper o γ}
    (h : IsClasper S G) : G.carrier ⊆ ⋃ x, S.chart x '' diskLeafDomain := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  rintro y (((hy | hy) | hy) | hy)
  · obtain ⟨l, -⟩ := mem_iUnion.1 hy
    exact (h0 ▸ l).elim0
  · obtain ⟨d, hd⟩ := mem_iUnion.1 hy
    obtain ⟨x, -, hx⟩ := h1.subset (mem_range_self d)
    exact mem_iUnion.2 ⟨x, image_mono stdDisc_subset_diskLeafDomain (hx.symm.subset hd)⟩
  · obtain ⟨d, hd⟩ := mem_iUnion.1 hy
    obtain ⟨x, -, hx⟩ := h2.subset (mem_range_self d)
    exact mem_iUnion.2 ⟨x, image_mono stdDisc_subset_diskLeafDomain (hx.symm.subset hd)⟩
  · obtain ⟨d, hd⟩ := mem_iUnion.1 hy
    obtain ⟨x, hx⟩ := h3.subset (mem_range_self d)
    exact mem_iUnion.2 ⟨x, image_mono stdBand_subset_diskLeafDomain (hx.symm.subset hd)⟩

/-- The part of a system of places in a set of places that contains, with a place, its partner and
the other places at its constituent. -/
def restrict (S : PlaceSystem o ι V) (C : Set ι) (hp : ∀ x ∈ C, S.partner x ∈ C)
    (hc : ∀ x ∈ C, ∀ y, S.con y = S.con x → y ∈ C) : PlaceSystem o C V where
  con x := S.con x
  slot x := S.slot x
  partner x := ⟨S.partner x, hp x x.2⟩
  twist x := S.twist x
  chart x := S.chart x
  partner_partner x := Subtype.ext (S.partner_partner x)
  twist_partner x := S.twist_partner x
  eq_of_slot x y h h' := Subtype.ext (S.eq_of_slot x y h h')
  bridge x := by
    obtain ⟨f, hf, hf'⟩ := S.bridge x
    exact ⟨f, hf, fun y h h' => hf' y (fun e => h (Subtype.ext e)) fun e => h' (Subtype.ext e)⟩
  contMDiffOn_chart x := S.contMDiffOn_chart x
  preservesAt_chart x := S.preservesAt_chart x
  chart_mem_interior x := S.chart_mem_interior x
  chart_eq_iff x y p p' hp' hp'' := (S.chart_eq_iff x y p p' hp' hp'').trans (or_congr Iff.rfl
    ⟨fun ⟨z, hz, h⟩ => ⟨⟨z, hc x x.2 z hz⟩, hz, h⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, h⟩⟩)

/-- **The forest clasper of a system of places.**  A finite system of places with one or three
places at each constituent, in a Hausdorff 3-manifold, is the system of the places of a forest
clasper without leaves, for the empty link. -/
theorem exists_forestClasper [Finite ι] [T2Space M] (S : PlaceSystem o ι V)
    (h : ∀ x y, S.con x = S.con y → x ≠ y → ∀ k, ∃ z, S.con z = S.con x ∧ S.slot z = k) :
    ∃ F : ForestClasper o (∅ : Set M), IsClasper S F.toGraphClasper := by
  classical
  let r : Setoid ι := Relation.EqvGen.setoid fun x y => S.con x = S.con y ∨ y = S.partner x
  have hr : ∀ x y, (S.con x = S.con y ∨ y = S.partner x) → (Quotient.mk r x) = Quotient.mk r y :=
    fun x y hxy => Quotient.sound (Relation.EqvGen.rel _ _ hxy)
  let q : Fin (Nat.card (Quotient r)) ≃ Quotient r := (Finite.equivFin _).symm
  let C : Fin (Nat.card (Quotient r)) → Set ι := fun i => {x | Quotient.mk r x = q i}
  have hp : ∀ i, ∀ x ∈ C i, S.partner x ∈ C i := fun i x hx => (hr x _ (Or.inr rfl)).symm.trans hx
  have hc : ∀ i, ∀ x ∈ C i, ∀ y, S.con y = S.con x → y ∈ C i := fun i x hx y hy =>
    (hr y x (Or.inl hy)).trans hx
  have hG := fun i => exists_graphClasper (restrict S (C i) (hp i) (hc i)) fun x y hxy hne k => by
    obtain ⟨z, hz, hk⟩ := h x y hxy (fun e => hne (Subtype.ext e)) k
    exact ⟨⟨z, hc i x x.2 z hz⟩, hz, hk⟩
  choose G hG hT using hG
  obtain ⟨G₀, hG₀, -⟩ := exists_graphClasper S h
  have hconn : ∀ i, (G i).IsTree := fun i => hT i inferInstance (by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (q i)
    exact ⟨⟨x, hx⟩⟩) fun T ⟨_, hTp, hTc⟩ ⟨x₀, hx₀⟩ => by
      have key : ∀ x y, Relation.EqvGen (fun x y => S.con x = S.con y ∨ y = S.partner x) x y →
          ((∃ hx : x ∈ C i, (⟨x, hx⟩ : C i) ∈ T) ↔ ∃ hy : y ∈ C i, (⟨y, hy⟩ : C i) ∈ T) := by
        intro x y hxy
        induction hxy with
        | rel x y hxy =>
          rcases hxy with hxy | rfl
          · exact ⟨fun ⟨hx, hxT⟩ => ⟨hc i x hx y hxy.symm, hTc _ hxT _ (mem_univ _) hxy.symm⟩,
              fun ⟨hy, hyT⟩ => ⟨hc i y hy x hxy, hTc _ hyT _ (mem_univ _) hxy⟩⟩
          · refine ⟨fun ⟨hx, hxT⟩ => ⟨hp i x hx, hTp _ hxT⟩, fun ⟨hy, hyT⟩ => ?_⟩
            have h1 := hTp _ hyT
            have h2 : S.partner (S.partner x) = x := S.partner_partner x
            have hx : x ∈ C i := h2 ▸ hp i _ hy
            refine ⟨hx, ?_⟩
            convert h1
            exact h2.symm
        | refl x => exact Iff.rfl
        | symm x y _ ih => exact ih.symm
        | trans x y z _ _ ih ih' => exact ih.trans ih'
      refine eq_univ_of_forall fun y => ?_
      have hxy : Quotient.mk r x₀.1 = Quotient.mk r y.1 := x₀.2.trans y.2.symm
      obtain ⟨_, hy⟩ := (key x₀ y (Quotient.exact hxy)).1 ⟨x₀.2, hx₀⟩
      exact hy
  have hfree : ∀ i (x : C i), (restrict S (C i) (hp i) (hc i)).IsFree univ x ↔ S.IsFree univ x.1 :=
    fun i x => ⟨fun hx => ⟨mem_univ _, fun y _ hy => congrArg Subtype.val
      (hx.2 ⟨y, hc i x x.2 y hy⟩ (mem_univ _) hy)⟩, fun hx => ⟨mem_univ _, fun y _ hy =>
        Subtype.ext (hx.2 y (mem_univ _) hy)⟩⟩
  refine ⟨{ toGraphClasper := G₀
            numTrees := _
            tree := fun i => ⟨G i, hconn i⟩
            pairwise_disjoint := fun i j hij => ?_
            range_leaf := ?_
            range_diskLeaf := ?_
            range_node := ?_
            range_edge := ?_ }, hG₀⟩
  · refine disjoint_left.2 fun y hy hy' => hij (q.injective ?_)
    obtain ⟨x, p, hp, rfl⟩ := mem_iUnion.1 (carrier_subset (hG i) hy)
    obtain ⟨x', p', hp', he⟩ := mem_iUnion.1 (carrier_subset (hG j) hy')
    refine x.2.symm.trans (Eq.trans ?_ x'.2)
    rcases (S.chart_eq_iff _ _ _ _ hp' hp).1 he with ⟨h1, -⟩ | ⟨z, h1, h2, -⟩
    · exact hr _ _ (Or.inl h1.symm)
    · exact (hr _ _ (Or.inl h2.symm)).trans ((hr _ _ (Or.inr rfl)).symm.trans (hr _ _ (Or.inl h1)))
  · have h0 : IsEmpty (Fin G₀.numLeaves) := hG₀.1 ▸ inferInstance
    have h1 : ∀ i, IsEmpty (Fin (G i).numLeaves) := fun i => (hG i).1 ▸ inferInstance
    simp [range_eq_empty]
  · refine hG₀.2.1.trans (Eq.trans ?_ (iUnion_congr fun i => (hG i).2.1.symm))
    refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_iUnion.2 ⟨q.symm (Quotient.mk r x), ⟨x, (q.apply_symm_apply _).symm⟩,
        (hfree _ _).2 hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, (hfree i x).1 hx, rfl⟩
  · refine hG₀.2.2.1.trans (Eq.trans ?_ (iUnion_congr fun i => (hG i).2.2.1.symm))
    refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_iUnion.2 ⟨q.symm (Quotient.mk r x), ⟨x, (q.apply_symm_apply _).symm⟩,
        fun h' => hx ((hfree _ _).1 h'), rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, fun h' => hx ((hfree i x).2 h'), rfl⟩
  · refine hG₀.2.2.2.trans (Eq.trans ?_ (iUnion_congr fun i => (hG i).2.2.2.symm))
    refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
    · rintro _ ⟨x, rfl⟩
      exact mem_iUnion.2 ⟨q.symm (Quotient.mk r x), ⟨x, (q.apply_symm_apply _).symm⟩, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨x, rfl⟩

end Published2.Links.PlaceSystem
