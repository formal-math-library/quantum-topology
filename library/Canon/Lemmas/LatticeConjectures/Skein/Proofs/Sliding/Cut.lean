/-
The box of a passage cut at two heights, and the data outside it with a line inside.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Moves
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.Passage
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Sliding.CutLines

/-!
# Cutting a passage out of the data

The moving part of a passage lies in a box which is obtained from that of the passage by cutting
off thin slabs at the bottom and top.  The rest of the data is data outside this box, and both
graphs of the passage consist of it and of the image of a line `t ↦ (1 / 2, w t, t)`.  Lines that
pass the middle of the box on the same side give loosely isotopic graphs.

## Main results

* `LatticeConjectures.Removal.IsPassageData.exists_cut`: the box, the data outside it and the
  graphs of the lines.
-/

open CategoryTheory MonoidalCategory Set Filter Function RibbonGraphB RibbonGraphB.Exists
open RibbonDiagramB (boundary)
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Removal

open LatticeConjectures.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {o : Manifold.Orientation I M} {W A : Set M} {ψ : ℝ × ℝ × ℝ → M}
  {N : Set (ℝ × ℝ × ℝ)} {β : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {S : Shape C} {r : Fin S.graph.ribbons}
  {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ} {v v' : ℝ → ℝ} {c : ℝ}

/-- The box of a passage composed with a cut is a box, injective on the collared cube. -/
theorem IsPassageData.isBoxes_cutBox (h : IsPassageData o W A ψ N β S r γ a b v v' c) {e : ℝ}
    (he : e ∈ Ioc (0 : ℝ) (1 / 4)) :
    IsBoxes (fun _ : Unit => β ∘ cutBox e) ∧
      (∀ p ∈ collaredCube e, cutBox e p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      InjOn (β ∘ cutBox e) (collaredCube e) ∧
      ∀ p, fderiv ℝ (β ∘ cutBox e) p (c, 0, 0) = fderiv ℝ β (cutBox e p) (c, 0, 0) := by
  obtain ⟨he0, he4⟩ := he
  set τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := β ∘ cutBox e with hτdef
  have hd : ∀ p u, fderiv ℝ τ p u = fderiv ℝ β (cutBox e p) (boxLin 1 (1 - 2 * e) u) := by
    intro p u
    rw [hτdef, fderiv_comp p (f := cutBox e) (h.box_contDiff.differentiable (by simp) _)
      (differentiable_boxMap _ _ _ _ _),
      show fderiv ℝ (cutBox e) p = _ from fderiv_boxMap _ _ _ _ p]
    rfl
  have hdc : ∀ p, fderiv ℝ τ p (c, 0, 0) = fderiv ℝ β (cutBox e p) (c, 0, 0) := fun p => by
    rw [hd, boxLin_apply]
    simp
  have hmem : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, cutBox e p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun p hp =>
    cutBox_mem ⟨he0, by linarith⟩ hp
  have hboxes : IsBoxes fun _ : Unit => τ := by
    refine ⟨fun _ => h.box_contDiff.comp ?_, fun _ p => ?_, fun _ p hp p' hp' he' => ?_,
      fun j j' hne => absurd (Subsingleton.elim j j') hne⟩
    · exact contDiff_fst.prodMk (((contDiff_const.add (contDiff_const.mul
        (contDiff_fst.comp contDiff_snd)))).prodMk (contDiff_const.add (contDiff_const.mul
          (contDiff_snd.comp contDiff_snd))))
    · rw [hd, hd, hd, det3_map]
      refine mul_pos (h.box_det _) ?_
      simp [boxLin_apply, det3]
      linarith
    · have hh := h.box_injOn (hmem p hp) (hmem p' hp') he'
      simp only [cutBox, boxMap, Prod.mk.injEq, zero_add, one_mul] at hh
      refine Prod.ext hh.1 (Prod.ext hh.2.1 (mul_left_cancel₀ (by linarith : (1 - 2 * e) ≠ 0) ?_))
      linarith [hh.2.2]
  have hcollar : ∀ p ∈ collaredCube e, cutBox e p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun p hp => by
    refine mem_Icc_space_iff.2 ⟨hp.1, by simpa [cutBox, boxMap] using hp.2.1, ?_⟩
    obtain ⟨h1, h2⟩ := hp.2.2
    simp only [cutBox, boxMap, mem_Icc]
    constructor <;> nlinarith
  have hinj : InjOn τ (collaredCube e) := fun p hp p' hp' he' => by
    have hh := h.box_injOn (hcollar p hp) (hcollar p' hp') he'
    simp only [cutBox, boxMap, Prod.mk.injEq, zero_add, one_mul] at hh
    refine Prod.ext hh.1 (Prod.ext hh.2.1 (mul_left_cancel₀ (by linarith : (1 - 2 * e) ≠ 0) ?_))
    linarith [hh.2.2]
  exact ⟨hboxes, hcollar, hinj, hdc⟩

/-- If the changed strand of a passage agrees with the strand on `[a, b]` outside `(lo, hi)`, both
leave one figure when their parts over `(lo, hi)` are cut out. -/
theorem IsPassageData.cutFigure_replaceStrand (h : IsPassageData o W A ψ N β S r γ a b v v' c)
    {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hhi : hi < 1)
    (heq : ∀ t ∈ Icc a b, (t ≤ lo ∨ hi ≤ t) → γ t = S.strand r t) :
    cutFigure (replaceStrand S r γ) r lo hi = cutFigure S r lo hi := by
  have hγd : Differentiable ℝ γ := by
    have := (h.loose'.strand_contDiff r).differentiable (by simp)
    rwa [show (replaceStrand S r γ).strand r = γ from Function.update_self ..] at this
  have hsd : Differentiable ℝ (S.strand r) :=
    (h.loose.strand_contDiff r).differentiable (by simp)
  have heq' : ∀ t ∈ Icc (0 : ℝ) 1, (t ≤ lo ∨ hi ≤ t) → γ t = S.strand r t := fun t ht hor =>
    (em (t ∈ Ioo a b)).elim (fun hab' => heq t (Ioo_subset_Icc_self hab') hor)
      (h.eq_outside t ht)
  refine cutFigure_congr S r fun r' t ht hne => ?_
  by_cases hr : r' = r
  · subst hr
    rw [Function.update_self]
    have hor : t ≤ lo ∨ hi ≤ t := by
      by_contra hh
      push Not at hh
      exact hne.resolve_left (fun h' => h' rfl) hh
    refine ⟨heq' t ht hor, ?_, rfl⟩
    rcases hor with h' | h'
    · exact deriv_eq_of_eqOn_Icc hlo (hγd t) (hsd t)
        (fun y hy => heq' y ⟨hy.1, by linarith [hy.2, hlh, hhi]⟩ (Or.inl hy.2)) ⟨ht.1, h'⟩
    · exact deriv_eq_of_eqOn_Icc hhi (hγd t) (hsd t)
        (fun y hy => heq' y ⟨by linarith [hy.1, hlh, hlo], hy.2⟩ (Or.inr hy.1)) ⟨h', ht.2⟩
  · rw [Function.update_of_ne hr]
    exact ⟨rfl, rfl, rfl⟩

/-- Heights in a window of an interval in the coordinates of the box cut at the window. -/
theorem cutBox_window {e a b : ℝ} (he : 1 - 2 * e ≠ 0) (hba : b - a ≠ 0) (y x : ℝ) :
    cutBox e (1 / 2, y, (x - (a + e * (b - a))) / ((1 - 2 * e) * (b - a))) =
      (1 / 2, y, (x - a) / (b - a)) := by
  simp only [cutBox, boxMap, zero_add, one_mul, Prod.mk.injEq, true_and]
  rw [show x - (a + e * (b - a)) = (x - a) - e * (b - a) by ring, mul_div_assoc',
    mul_div_mul_left _ _ he, sub_div, mul_div_cancel_right₀ _ hba]
  ring

/-- What holds within `η` of the ends of an interval holds near the windows inside it there. -/
theorem eventually_ports {P : ℝ → Prop} {a b η p q p' q' : ℝ}
    (h : ∀ x ∈ Icc a b, x ≤ a + η ∨ b - η ≤ x → P x) (hp : a < p) (hq : q < min b (a + η))
    (hp' : max a (b - η) < p') (hq' : q' < b) :
    ∀ x₀ ∈ Icc p q ∪ Icc p' q', ∀ᶠ x in 𝓝 x₀, x ∈ Icc a b ∧ P x := by
  rintro x₀ (hx₀ | hx₀)
  · filter_upwards [Ioo_mem_nhds (hp.trans_le hx₀.1) (hx₀.2.trans_lt hq)] with x hx
    have hx' : x ∈ Icc a b := ⟨hx.1.le, hx.2.le.trans (min_le_left _ _)⟩
    exact ⟨hx', h x hx' (Or.inl (hx.2.le.trans (min_le_right _ _)))⟩
  · filter_upwards [Ioo_mem_nhds (hp'.trans_le hx₀.1) (hx₀.2.trans_lt hq')] with x hx
    have hx' : x ∈ Icc a b := ⟨(le_max_left _ _).trans hx.1.le, hx.2.le⟩
    exact ⟨hx', h x hx' (Or.inr ((le_max_right _ _).trans hx.1.le))⟩

/-- The box of a passage without thin slabs at the bottom and top meets the data there alone in
the moved strand, which runs vertically there. -/
theorem IsPassageData.exists_cutBox (h : IsPassageData o W A ψ N β S r γ a b v v' c) :
    ∃ e lo hi L : ℝ, e ∈ Ioo (0 : ℝ) (1 / 2) ∧ a < lo ∧ lo < hi ∧ hi < b ∧ hi - lo = L ∧
      lo + L * (1 / 2) = (a + b) / 2 ∧
      IsBoxes (fun _ : Unit => β ∘ cutBox e) ∧
      (0 ≤ lo - e * L ∧ hi + e * L ≤ 1 ∧ InjOn (β ∘ cutBox e) (collaredCube e)) ∧
      (∀ s ∈ Icc a b,
        (S.strand r s = (β ∘ cutBox e) (1 / 2, v s, (s - lo) / L) ∧ S.framing r s =
          fderiv ℝ (β ∘ cutBox e) (1 / 2, v s, (s - lo) / L) (c, 0, 0)) ∧
        (γ s = (β ∘ cutBox e) (1 / 2, v' s, (s - lo) / L) ∧ S.framing r s =
          fderiv ℝ (β ∘ cutBox e) (1 / 2, v' s, (s - lo) / L) (c, 0, 0))) ∧
      (∀ s ∈ Icc a b, s ≤ lo ∨ hi ≤ s → v s = 1 / 2 ∧ v' s = 1 / 2) ∧
      (∀ x₀ ∈ Icc (lo - e * L) lo ∪ Icc hi (hi + e * L), ∀ᶠ x in 𝓝 x₀,
        x ∈ Icc a b ∧ v x = 1 / 2 ∧ v' x = 1 / 2) ∧
      (∀ x₀ ∈ Icc (lo - e * L) lo ∪ Icc hi (hi + e * L), ∀ᶠ x in 𝓝 x₀,
        S.strand r x = (β ∘ cutBox e) (1 / 2, 1 / 2, (x - lo) / L) ∧
          S.framing r x = fderiv ℝ (β ∘ cutBox e) (1 / 2, 1 / 2, (x - lo) / L) (c, 0, 0)) ∧
      (∀ r', ∀ t ∈ Icc (0 : ℝ) 1, (r' ≠ r ∨ t ∉ Ioo lo hi) →
        S.strand r' t ∈ (β ∘ cutBox e) '' collaredCube e →
          r' = r ∧ t ∈ Icc (lo - e * L) lo ∪ Icc hi (hi + e * L)) ∧
      ∀ κ, ∀ q ∈ unitSquare, S.plaque κ q ∉ (β ∘ cutBox e) '' collaredCube e := by
  classical
  obtain ⟨η, hη, hports⟩ := h.graph_ports
  obtain ⟨ha, hab, hb⟩ := h.mem_Ioo
  obtain ⟨hc, hframe⟩ := h.framing_inside
  have hba : 0 < b - a := sub_pos.2 hab
  set e : ℝ := min (1 / 4) (η / (2 * (b - a))) with he
  have he0 : 0 < e := lt_min (by norm_num) (by positivity)
  have he4 : e ≤ 1 / 4 := min_le_left _ _
  have heη : e * (b - a) ≤ η / 2 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (b - a))).1
      (min_le_right (1 / 4) (η / (2 * (b - a))) : e ≤ η / (2 * (b - a)))
    linarith
  set lo : ℝ := a + e * (b - a) with hlo'
  set hi : ℝ := b - e * (b - a) with hhi'
  set L : ℝ := (1 - 2 * e) * (b - a) with hL'
  have hL : hi - lo = L := by rw [hlo', hhi', hL']; ring
  have hL0 : 0 < L := mul_pos (by linarith) hba
  have heab : 0 < e * (b - a) := mul_pos he0 hba
  have hlo : 0 < lo := by linarith
  have hlh : lo < hi := by linarith
  have hhi : hi < 1 := by linarith
  have hmid : lo + L * (1 / 2) = (a + b) / 2 := by rw [hlo', hL']; ring
  obtain ⟨hboxes, hcollar, hinj, hdc⟩ := h.isBoxes_cutBox (e := e) ⟨he0, he4⟩
  set τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := β ∘ cutBox e with hτdef
  have hcut : ∀ y x : ℝ, cutBox e (1 / 2, y, (x - lo) / L) = (1 / 2, y, (x - a) / (b - a)) :=
    cutBox_window (by linarith) hba.ne'
  -- the strands of the passage in the new box
  have hinside : ∀ s ∈ Icc a b,
      (S.strand r s = τ (1 / 2, v s, (s - lo) / L) ∧
        S.framing r s = fderiv ℝ τ (1 / 2, v s, (s - lo) / L) (c, 0, 0)) ∧
      (γ s = τ (1 / 2, v' s, (s - lo) / L) ∧
        S.framing r s = fderiv ℝ τ (1 / 2, v' s, (s - lo) / L) (c, 0, 0)) := by
    intro s hs
    simp only [hdc]
    simp only [hτdef, Function.comp_apply, hcut]
    exact ⟨⟨(h.strand_inside s hs).1, (hframe s hs).1⟩, (h.strand_inside s hs).2, (hframe s hs).2⟩
  have heL : e * L < e * (b - a) := mul_lt_mul_of_pos_left (by nlinarith) he0
  have heL0 : 0 < e * L := mul_pos he0 hL0
  have hends : ∀ x₀ ∈ Icc (lo - e * L) lo ∪ Icc hi (hi + e * L), ∀ᶠ x in 𝓝 x₀,
      x ∈ Icc a b ∧ v x = 1 / 2 ∧ v' x = 1 / 2 :=
    eventually_ports hports (by linarith) (lt_min (by linarith) (by linarith))
      (max_lt (by linarith) (by linarith)) (by linarith)
  have hline : ∀ x₀ ∈ Icc (lo - e * L) lo ∪ Icc hi (hi + e * L), ∀ᶠ x in 𝓝 x₀,
      S.strand r x = τ (1 / 2, 1 / 2, (x - lo) / L) ∧
        S.framing r x = fderiv ℝ τ (1 / 2, 1 / 2, (x - lo) / L) (c, 0, 0) := fun x₀ hx₀ =>
    (hends x₀ hx₀).mono fun x ⟨hx, hv, _⟩ => hv ▸ (hinside x hx).1
  have hbox : ∀ r', ∀ t ∈ Icc (0 : ℝ) 1, (r' ≠ r ∨ t ∉ Ioo lo hi) →
      S.strand r' t ∈ τ '' collaredCube e →
        r' = r ∧ t ∈ Icc (lo - e * L) lo ∪ Icc hi (hi + e * L) := by
    rintro r' t ht hne ⟨p, hp, hpt⟩
    by_cases hout : r' ≠ r ∨ t ∉ Icc a b
    · exact absurd (hpt ▸ mem_image_of_mem β (hcollar p hp)) (h.strand_outside r' t ht hout)
    obtain ⟨rfl, htab⟩ : r' = r ∧ t ∈ Icc a b := by simpa [not_or] using hout
    refine ⟨rfl, ?_⟩
    rw [(hinside t htab).1.1] at hpt
    simp only [hτdef, Function.comp_apply, hcut] at hpt
    have hm : ((1 / 2 : ℝ), v t, (t - a) / (b - a)) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
      have hv := (h.graph_mem t htab).1
      simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
      exact ⟨⟨by norm_num, hv.1.le, div_nonneg (by linarith [htab.1]) hba.le⟩, by norm_num,
        hv.2.le, (div_le_one hba).2 (by linarith [htab.2])⟩
    have hz : e + (1 - 2 * e) * p.2.2 = (t - a) / (b - a) :=
      congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (h.box_injOn (hcollar p hp) hm hpt)
    rw [eq_div_iff hba.ne'] at hz
    obtain ⟨-, -, z0, z1⟩ := hp
    have h1 : lo - e * L ≤ t := by nlinarith [mul_le_mul_of_nonneg_left z0 hL0.le]
    have h2 : t ≤ hi + e * L := by nlinarith [mul_le_mul_of_nonneg_left z1 hL0.le]
    by_cases h3 : t ≤ lo
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr ⟨not_lt.1 fun h4 => hne.resolve_left (fun h' => h' rfl) ⟨not_le.1 h3, h4⟩, h2⟩
  have hplaque : ∀ κ, ∀ q ∈ unitSquare, S.plaque κ q ∉ τ '' collaredCube e := by
    rintro κ q hq ⟨p, hp, hpq⟩
    exact h.plaque_outside κ q hq ⟨_, hcollar p hp, hpq⟩
  exact ⟨e, lo, hi, L, ⟨he0, by linarith⟩, by linarith, hlh, by linarith, hL, hmid, hboxes,
    ⟨by linarith, by linarith, hinj⟩,
    hinside, fun s hs hor => hports s hs (hor.imp (fun h' => by linarith) fun h' => by linarith),
    hends, hline, hbox, hplaque⟩

/-- A smooth family of lines through the cut box of a passage that miss its middle gives a family
of loose data off `A`. -/
theorem IsPassageData.exists_lineFamily (h : IsPassageData o W A ψ N β S r γ a b v v' c)
    {e lo hi L : ℝ} (he : e ∈ Ioo (0 : ℝ) (1 / 2)) (hlo : 0 < lo) (hlh : lo < hi) (hhi : hi < 1)
    (hL : hi - lo = L) (hboxes : IsBoxes fun _ : Unit => β ∘ cutBox e)
    (hline : ∀ x₀ ∈ ({lo, hi} : Set ℝ), ∀ᶠ x in 𝓝 x₀,
      S.strand r x = (β ∘ cutBox e) (1 / 2, 1 / 2, (x - lo) / L) ∧
        S.framing r x = fderiv ℝ (β ∘ cutBox e) (1 / 2, 1 / 2, (x - lo) / L) (c, 0, 0))
    (hbox : ∀ r', ∀ t ∈ Icc (0 : ℝ) 1, (r' ≠ r ∨ t ∉ Ioo lo hi) →
      S.strand r' t ∈ (β ∘ cutBox e) '' Icc 0 1 → r' = r ∧ (t = lo ∨ t = hi))
    (hplaque : ∀ κ, ∀ q ∈ unitSquare, S.plaque κ q ∉ (β ∘ cutBox e) '' Icc 0 1)
    {S₀ : Shape C} (hfig₀ : shapeFigure S₀ = cutFigure S r lo hi)
    (hpts₀ : shapePoints S₀ ⊆ shapePoints S) {W' : ℝ × ℝ → ℝ} (hW' : ContDiff ℝ ∞ W')
    (hWm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, W' (t, z) ∈ Ioo (0 : ℝ) 1)
    (hW0 : ∀ᶠ z in 𝓝 0, ∀ t, W' (t, z) = 1 / 2) (hW1 : ∀ᶠ z in 𝓝 1, ∀ t, W' (t, z) = 1 / 2)
    (hWne : ∀ t ∈ Icc (0 : ℝ) 1, W' (t, 1 / 2) ≠ 1 / 2) :
    ∃ F : LooseFamily C, ∀ t ∈ Icc (0 : ℝ) 1,
      shapeFigure (F.shapeAt t) = shapeFigure S₀ ⊔
        (lane (fun z => W' (t, z)) (S.colouring.ribbon r, S.graph.dir r) (Icc 0 1)).map
          (β ∘ cutBox e) ∧
      shapePoints (F.shapeAt t) ⊆ N ∧ ψ '' shapePoints (F.shapeAt t) ⊆ W \ A := by
  obtain ⟨hc, -⟩ := h.framing_inside
  have hmem : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, cutBox e p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun p hp =>
    cutBox_mem he hp
  have havoid : ∀ p ∈ shapePoints S₀, ψ p ∉ A := fun p hp => h.notMem p (hpts₀ hp)
  obtain ⟨F, hF⟩ :=
    exists_boxLineFamily h.loose hlo hlh hhi hL hc hboxes hline hbox hplaque hW' hWm hW0 hW1
  refine ⟨F, fun t ht => ?_⟩
  have hft := hF t ht
  rw [← hfig₀] at hft
  have hsub : shapePoints (F.shapeAt t) ⊆ {p | p ∈ N ∧ ψ p ∉ A} := by
    rw [shapePoints_eq_union_line hft]
    rintro p (hp | ⟨z, hz, rfl⟩)
    · exact ⟨h.points (hpts₀ hp), havoid p hp⟩
    have hm : ((1 / 2 : ℝ), W' (t, z), z) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
      have h2 := hWm t ht z hz
      simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
      exact ⟨⟨by norm_num, h2.1.le, hz.1⟩, by norm_num, h2.2.le, hz.2⟩
    refine ⟨h.box_mem _, fun hA => ?_⟩
    have hh := (h.box_axis _ (hmem _ hm)).1 hA
    simp only [cutBox, boxMap, zero_add, one_mul, Prod.mk.injEq] at hh
    have hz2 : z = 1 / 2 := by
      have := mul_left_cancel₀ (by linarith [he.2] : (1 - 2 * e) ≠ 0)
        (show (1 - 2 * e) * z = (1 - 2 * e) * (1 / 2) by linarith [hh.2])
      exact this
    exact hWne t ht (hz2 ▸ hh.1)
  exact ⟨hft, fun p hp => (hsub hp).1,
    image_subset_iff.2 fun p hp => ⟨h.mapsTo (hsub hp).1, (hsub hp).2⟩⟩

/-- A function on an interval that is one half near both ends gives a line profile. -/
theorem isLineProfile_comp_affine {lo hi L : ℝ} (hL : hi - lo = L) (hL0 : 0 < L) {u : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hum : ∀ s ∈ Icc lo hi, u s ∈ Ioo (0 : ℝ) 1)
    (hue : ∀ x₀ ∈ ({lo, hi} : Set ℝ), ∀ᶠ s in 𝓝 x₀, u s = 1 / 2) :
    IsLineProfile fun z => u (lo + L * z) := by
  have hcont : Continuous fun z : ℝ => lo + L * z := by fun_prop
  refine ⟨hu.comp (contDiff_const.add (contDiff_const.mul contDiff_id)), fun z hz =>
    hum _ ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩, ?_, ?_⟩
  · exact Tendsto.eventually (by simpa using hcont.tendsto 0) (hue lo (by simp))
  · exact Tendsto.eventually (by simpa [← hL] using hcont.tendsto 1) (hue hi (by simp))

/-- **The cut of a passage.** The box of a passage contains a box, outside which there are data
that, together with a line through it, give the two graphs of the passage; every line that misses
the middle gives a graph off `A`, and two lines on the same side loosely isotopic ones. -/
theorem IsPassageData.exists_cut (h : IsPassageData o W A ψ N β S r γ a b v v' c) :
    ∃ e ∈ Ioo (0 : ℝ) (1 / 2), ∃ (x : C × Bool) (S₀ : Shape C),
      IsBoxes (fun _ : Unit => β ∘ cutBox e) ∧
      IsOuter (fun _ : Unit => β ∘ cutBox e)
        (fun _ => boundary (FreeMonoidalCategory.of x))
        (fun _ => boundary (FreeMonoidalCategory.of x)) S₀ ∧
      shapePoints S₀ ⊆ N ∧ (∀ p ∈ shapePoints S₀, ψ p ∉ A) ∧
      (∀ w : ℝ → ℝ, IsLineProfile w → w (1 / 2) ≠ 1 / 2 → ∃ T : InManifold C o,
        T.figure = Figure.image I ψ (shapeFigure S₀ ⊔ (lane w x (Icc 0 1)).map (β ∘ cutBox e)) ∧
          T.support ⊆ W \ A) ∧
      (∀ w w' : ℝ → ℝ, IsLineProfile w → IsLineProfile w' →
        (w (1 / 2) < 1 / 2 ∧ w' (1 / 2) < 1 / 2 ∨ 1 / 2 < w (1 / 2) ∧ 1 / 2 < w' (1 / 2)) →
        ∀ T T' : InManifold C o,
          T.figure = Figure.image I ψ (shapeFigure S₀ ⊔ (lane w x (Icc 0 1)).map (β ∘ cutBox e)) →
          T'.figure = Figure.image I ψ (shapeFigure S₀ ⊔ (lane w' x (Icc 0 1)).map (β ∘ cutBox e)) →
          IsLooseIsotopic (W \ A) T T') ∧
      ∃ w w' : ℝ → ℝ, IsLineProfile w ∧ IsLineProfile w' ∧ w (1 / 2) < 1 / 2 ∧
        1 / 2 < w' (1 / 2) ∧
        shapeFigure S = shapeFigure S₀ ⊔ (lane w x (Icc 0 1)).map (β ∘ cutBox e) ∧
        shapeFigure (replaceStrand S r γ) =
          shapeFigure S₀ ⊔ (lane w' x (Icc 0 1)).map (β ∘ cutBox e) := by
  obtain ⟨e, lo, hi, L, he, halo, hlh, hhib, hL, hmid, hboxes, ⟨hlo', hhi', hinj⟩, hinside,
    hports, hends, hline', hbox', hplaque'⟩ := h.exists_cutBox
  obtain ⟨ha, hab, hb⟩ := h.mem_Ioo
  obtain ⟨hc, -⟩ := h.framing_inside
  have hlo : 0 < lo := by linarith
  have hhi : hi < 1 := by linarith
  have hL0 : 0 < L := by linarith
  have hwin : ∀ x₀ ∈ ({lo, hi} : Set ℝ),
      x₀ ∈ Icc (lo - e * L) lo ∪ Icc hi (hi + e * L) := fun x₀ hx₀ => by
    have : 0 ≤ e * L := mul_nonneg he.1.le hL0.le
    rcases hx₀ with e' | e' <;> rw [e']
    exacts [Or.inl ⟨by linarith, le_rfl⟩, Or.inr ⟨le_rfl, by linarith⟩]
  have hplaque : ∀ κ, ∀ q ∈ unitSquare, S.plaque κ q ∉ (β ∘ cutBox e) '' Icc 0 1 :=
    fun κ q hq h' => hplaque' κ q hq (image_mono (Icc_subset_collaredCube he.1.le) h')
  have hline := fun x₀ hx₀ => hline' x₀ (hwin x₀ hx₀)
  have hbox := ends_of_collar hlh hL he.1.le hinj hline' hbox'
  obtain ⟨S₀, hS₀, hfig₀⟩ := exists_cutOuter h.loose hlo hlh hhi hL hc he.1 hlo' hhi' hboxes hinj
    hline' hbox' hplaque'
  have hpts₀ : shapePoints S₀ ⊆ shapePoints S := shapePoints_subset_of_cutFigure hlo.le hhi.le hfig₀
  refine ⟨e, he, (S.colouring.ribbon r, S.graph.dir r), S₀, hboxes, hS₀,
    hpts₀.trans h.points, fun p hp => h.notMem p (hpts₀ hp),
    fun w hw hne => ?_, fun w w' hw hw' hside T T' hT hT' => ?_, ?_⟩
  · obtain ⟨F, hF⟩ := h.exists_lineFamily he hlo hlh hhi hL hboxes hline hbox hplaque
      hfig₀ hpts₀ (W' := fun p => w p.2) (hw.contDiff.comp contDiff_snd)
      (fun _ _ z hz => hw.mem_Ioo z hz) (hw.near_zero.mono fun z hz _ => hz)
      (hw.near_one.mono fun z hz _ => hz) (fun _ _ => hne)
    obtain ⟨hf, hN, hWA⟩ := hF 0 (left_mem_Icc.2 zero_le_one)
    obtain ⟨T, hT⟩ := exists_looseGraph h.chart (F.isLoose 0 (left_mem_Icc.2 zero_le_one)) hN
    exact ⟨T, hT.trans (congrArg (Figure.image I ψ) hf),
      (support_of_figure_eq hT).trans_subset hWA⟩
  · obtain ⟨F, hF⟩ := h.exists_lineFamily he hlo hlh hhi hL hboxes hline hbox hplaque
      hfig₀ hpts₀ (W' := fun p => (1 - p.1) * w p.2 + p.1 * w' p.2)
      (((contDiff_const.sub contDiff_fst).mul (hw.contDiff.comp contDiff_snd)).add
        (contDiff_fst.mul (hw'.contDiff.comp contDiff_snd)))
      (fun t ht z hz => (convex_Ioo 0 1) (hw.mem_Ioo z hz) (hw'.mem_Ioo z hz)
        (by linarith [ht.2]) ht.1 (by ring))
      ((hw.near_zero.and hw'.near_zero).mono fun z hz t => by rw [hz.1, hz.2]; ring)
      ((hw.near_one.and hw'.near_one).mono fun z hz t => by rw [hz.1, hz.2]; ring)
      (fun t ht => by
        rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ((convex_Iio (1 / 2 : ℝ)) h1 h2 (by linarith [ht.2]) ht.1 (by ring)).ne
        · exact ((convex_Ioi (1 / 2 : ℝ)) h1 h2 (by linarith [ht.2]) ht.1 (by ring)).ne')
    refine .rel _ _ ⟨ψ, N, F, h.chart, fun t ht => (hF t ht).2, ?_, ?_⟩
    · rw [hT, (hF 0 (left_mem_Icc.2 zero_le_one)).1]
      simp
    · rw [hT', (hF 1 (right_mem_Icc.2 zero_le_one)).1]
      simp
  -- the two graphs of the passage
  have hprof : ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → (∀ s ∈ Icc a b, u s ∈ Ioo (0 : ℝ) 1) →
      (∀ x₀ ∈ ({lo, hi} : Set ℝ), ∀ᶠ s in 𝓝 x₀, u s = 1 / 2) →
      IsLineProfile fun z => u (lo + L * z) := fun u hu hum =>
    isLineProfile_comp_affine hL hL0 hu fun s hs => hum s (Icc_subset_Icc halo.le hhib.le hs)
  have hval : ∀ (u : ℝ → ℝ) (s : ℝ), u (lo + L * ((s - lo) / L)) = u s := fun u s => by
    rw [mul_div_cancel₀ _ hL0.ne', add_sub_cancel]
  have hsub : ∀ s ∈ Icc lo hi, s ∈ Icc a b := fun s hs => Icc_subset_Icc halo.le hhib.le hs
  obtain ⟨hv, hv'⟩ := h.graph_contDiff
  refine ⟨fun z => v (lo + L * z), fun z => v' (lo + L * z),
    hprof v hv (fun s hs => (h.graph_mem s hs).1) fun x₀ hx₀ =>
      (hends x₀ (hwin x₀ hx₀)).mono fun _ p => p.2.1,
    hprof v' hv' (fun s hs => (h.graph_mem s hs).2) fun x₀ hx₀ =>
      (hends x₀ (hwin x₀ hx₀)).mono fun _ p => p.2.2,
    (congrArg v hmid).trans_lt h.graph_sides.1, h.graph_sides.2.trans_eq (congrArg v' hmid).symm,
    ?_, ?_⟩
  · rw [hfig₀]
    exact shapeFigure_eq_cutFigure_line S r hlo.le hlh hhi.le hL hc
      ((h.loose.strand_contDiff r).differentiable (by simp)) (hboxes.differentiable ())
      ((hv.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).differentiable (by simp))
      fun s hs => by simp only [hval]; exact (hinside s (hsub s hs)).1
  · have hcongr := h.cutFigure_replaceStrand hlo hlh hhi fun t htab hor => by
      obtain ⟨p1, p2⟩ := hports t htab hor
      rw [(hinside t htab).2.1, (hinside t htab).1.1, p1, p2]
    rw [hfig₀, ← hcongr]
    refine shapeFigure_eq_cutFigure_line (replaceStrand S r γ) r hlo.le hlh hhi.le hL hc
      ((h.loose'.strand_contDiff r).differentiable (by simp)) (hboxes.differentiable ())
      ((hv'.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).differentiable (by simp))
      fun s hs => ?_
    rw [show (replaceStrand S r γ).strand r = γ from Function.update_self ..]
    simp only [hval]
    exact (hinside s (hsub s hs)).2

end LatticeConjectures.Removal
