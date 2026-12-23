/-
The class of a braid of graphs in which some strands pass in front of others.
-/
import Canon.Lemmas.Tangle.Ribbon.CablePass

/-!
# Braids in layers

The strands of a braid of graphs over the height lie in layers when they can be listed from the
front to the back: a strand is in front of the later ones wherever it passes over them.  The class
of such a framed tangle, with the blackboard framing, depends only on the list and on the orders of
the ends.

## Main definitions

* `FurtherNotions.KirbySteps.IsLayered`: braids of graphs in layers.

## Main results

* `FurtherNotions.KirbySteps.freeEndIsotopic_graphBraid_of_orders`: braids of graphs with the same order
  of depths and the same orders of their ends are isotopic with free ends.
* `FurtherNotions.KirbySteps.IsLayered.isClassOf_braidSlabs`: the class of a braid in which some strands
  pass in front of a block of strands from left to right.
-/

open Set TangleB
open scoped ContDiff

namespace FurtherNotions.KirbySteps

section Orders

variable {n : ℕ} {W H : ℝ} {P P' : Fin n → ℝ → ℝ × ℝ}

/-- The braid with the abscissas `x` whose strands lie in vertical planes, the strand `i` at a depth
proportional to `e i`. -/
noncomputable def flat (H : ℝ) (e : Fin n → ℝ) (x : Fin n → ℝ → ℝ) (i : Fin n) (z : ℝ) : ℝ × ℝ :=
  (x i z, e i * (z * (H - z) / H ^ 2))

/-- Smooth abscissas with different ends, at different depths, form a braid of graphs. -/
theorem flat_isGraphBraid (hW : 0 < W) (hH : 0 < H) {e : Fin n → ℝ} (he : ∀ i, |e i| ≤ 1)
    (hinj : Function.Injective e) {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    (hm : ∀ i, ∀ z ∈ Icc (0 : ℝ) H, 0 < x i z ∧ x i z < W)
    (h0 : ∀ i k, x i 0 = x k 0 → i = k) (h1 : ∀ i k, x i H = x k H → i = k) :
    IsGraphBraid W H (flat H e x) where
  width_pos := hW
  height_pos := hH
  contDiff i := (hx i).prodMk (contDiff_const.mul
    ((contDiff_id.mul (contDiff_const.sub contDiff_id)).div_const _))
  mem i z hz := by
    have h : |e i * (z * (H - z) / H ^ 2)| < 1 := by
      have h2 : 0 ≤ z * (H - z) / H ^ 2 := by
        have := mul_nonneg hz.1 (sub_nonneg.2 hz.2)
        positivity
      have h3 : z * (H - z) / H ^ 2 < 1 := by
        rw [div_lt_one (by positivity)]
        nlinarith [hz.1, hz.2, sq_nonneg (z - H / 2)]
      rw [abs_mul, abs_of_nonneg h2]
      exact lt_of_le_of_lt (mul_le_of_le_one_left h2 (he i)) h3
    exact ⟨(hm i z hz).1, (hm i z hz).2, (abs_lt.1 h).1, (abs_lt.1 h).2⟩
  bot i := by simp [flat]
  top i := by simp [flat]
  inj i k z hz hik := by
    obtain ⟨e1, e2⟩ := Prod.mk.inj hik
    clear hik
    obtain rfl | hz0 := eq_or_ne z 0
    · exact h0 i k e1
    obtain rfl | hz1 := eq_or_ne z H
    · exact h1 i k e1
    have h2 : 0 < z := lt_of_le_of_ne hz.1 hz0.symm
    have h3 : 0 < H - z := sub_pos.2 (lt_of_le_of_ne hz.2 hz1)
    exact hinj (mul_right_cancel₀ (by positivity) e2)

/-- **Braids of graphs with the same orders**: two braids of graphs with the same orders of the
lower and of the upper end points and the same order of depths are isotopic with free ends. -/
theorem freeEndIsotopic_graphBraid_of_orders (h : IsGraphBraid W H P) (h' : IsGraphBraid W H P')
    (hbot : ∀ i k, (P i 0).1 < (P k 0).1 → (P' i 0).1 < (P' k 0).1)
    (htop : ∀ i k, (P i H).1 < (P k H).1 → (P' i H).1 < (P' k H).1) (e : Fin n → ℝ)
    (he : ∀ i, |e i| ≤ 1) (hinj : Function.Injective e)
    (hT : ∀ i k, i ≠ k → ∀ z ∈ Ioo (0 : ℝ) H, (P i z).1 = (P k z).1 →
      0 < (e i - e k) * ((P i z).2 - (P k z).2))
    (hT' : ∀ i k, i ≠ k → ∀ z ∈ Ioo (0 : ℝ) H, (P' i z).1 = (P' k z).1 →
      0 < (e i - e k) * ((P' i z).2 - (P' k z).2)) :
    (FramedTangleB.graphBraid h (isGraphFraming_zero H) fun _ => false).FreeEndIsotopic
      (FramedTangleB.graphBraid h' (isGraphFraming_zero H) fun _ => false) := by
  have hW := h.width_pos
  have hH := h.height_pos
  -- different strands have different ends
  have hne : ∀ {P : Fin n → ℝ → ℝ × ℝ}, IsGraphBraid W H P →
      (∀ i k, (P i 0).1 = (P k 0).1 → i = k) ∧ ∀ i k, (P i H).1 = (P k H).1 → i = k :=
    fun h => ⟨fun i k e =>
        h.inj i k 0 ⟨le_rfl, hH.le⟩ (Prod.ext e ((h.bot i).trans (h.bot k).symm)),
      fun i k e => h.inj i k H ⟨hH.le, le_rfl⟩ (Prod.ext e ((h.top i).trans (h.top k).symm))⟩
  -- every braid is isotopic to one in layers
  have key : ∀ {P : Fin n → ℝ → ℝ × ℝ} (h : IsGraphBraid W H P)
      (h₁ : IsGraphBraid W H (flat H e fun i z => (P i z).1))
      (_ : ∀ i k, i ≠ k → ∀ z ∈ Ioo (0 : ℝ) H, (P i z).1 = (P k z).1 →
        0 < (e i - e k) * ((P i z).2 - (P k z).2)),
      (FramedTangleB.graphBraid h (isGraphFraming_zero H) fun _ => false).FixedEndIsotopic
        (FramedTangleB.graphBraid h₁ (isGraphFraming_zero H) fun _ => false) := by
    intro P h h₁ hT
    refine FramedTangleB.fixedEndIsotopic_graphBraid_of_depths h h₁ (fun i => ?_) (fun i => ?_) e he
      hinj hT fun i k hik z hz _ => ?_
    · exact Prod.ext rfl ((h.bot i).trans (h₁.bot i).symm)
    · exact Prod.ext rfl ((h.top i).trans (h₁.top i).symm)
    · have h2 : 0 < z * (H - z) / H ^ 2 :=
        div_pos (mul_pos hz.1 (sub_pos.2 hz.2)) (by positivity)
      have h3 : e i - e k ≠ 0 := sub_ne_zero.2 fun h => hik (hinj h)
      have h4 : (e i - e k) * ((flat H e (fun i z => (P i z).1) i z).2 -
          (flat H e (fun i z => (P i z).1) k z).2) = (e i - e k) ^ 2 * (z * (H - z) / H ^ 2) := by
        simp only [flat]
        ring
      rw [h4]
      exact mul_pos (by positivity) h2
  have hflat : ∀ {P : Fin n → ℝ → ℝ × ℝ}, IsGraphBraid W H P →
      IsGraphBraid W H (flat H e fun i z => (P i z).1) := fun h =>
    flat_isGraphBraid hW hH he hinj (fun i => (h.contDiff i).fst)
      (fun i z hz => ⟨(h.mem i z hz).1, (h.mem i z hz).2.1⟩) (hne h).1 (hne h).2
  -- the abscissas are interpolated
  have hQ : ∀ u ∈ Icc (0 : ℝ) 1,
      IsGraphBraid W H (flat H e fun i z => (1 - u) * (P i z).1 + u * (P' i z).1) := by
    intro u hu
    have hlt : ∀ {x x' y y' : ℝ}, x < x' → y < y' →
        (1 - u) * x + u * y ≠ (1 - u) * x' + u * y' := by
      intro x x' y y' h1 h2
      refine ne_of_lt ?_
      obtain h0 | h0 := hu.1.eq_or_lt
      · subst h0
        linarith
      · have := mul_lt_mul_of_pos_left h2 h0
        have := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hu.2)
        linarith
    have hends : ∀ {z : ℝ}, (∀ i k, (P i z).1 = (P k z).1 → i = k) →
        (∀ i k, (P i z).1 < (P k z).1 → (P' i z).1 < (P' k z).1) → ∀ i k,
        (1 - u) * (P i z).1 + u * (P' i z).1 = (1 - u) * (P k z).1 + u * (P' k z).1 → i = k := by
      intro z h1 h2 i k h3
      rcases lt_trichotomy (P i z).1 (P k z).1 with h | h | h
      · exact absurd h3 (hlt h (h2 i k h))
      · exact h1 i k h
      · exact absurd h3.symm (hlt h (h2 k i h))
    refine flat_isGraphBraid hW hH he hinj (fun i => (contDiff_const.mul (h.contDiff i).fst).add
      (contDiff_const.mul (h'.contDiff i).fst)) (fun i z hz => ?_) (hends (hne h).1 hbot)
      (hends (hne h).2 htop)
    have h1 := h.mem i z hz
    have h2 := h'.mem i z hz
    obtain h0 | h0 := hu.1.eq_or_lt
    · subst h0
      simpa using ⟨h1.1, h1.2.1⟩
    · have h3 := sub_nonneg.2 hu.2
      have h4 := mul_nonneg h3 h1.1.le
      have h5 := mul_pos h0 h2.1
      have h6 := mul_le_mul_of_nonneg_left h1.2.1.le h3
      have h7 := mul_lt_mul_of_pos_left h2.2.1 h0
      constructor <;> nlinarith
  have h0 := hQ 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hQ 1 ⟨zero_le_one, le_rfl⟩
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      ((1 - q.1) * (P i q.2).1 + q.1 * (P' i q.2).1, e i * (q.2 * (H - q.2) / H ^ 2)) := fun i => by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (P i q.2).1 := (h.contDiff i).fst.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (P' i q.2).1 := (h'.contDiff i).fst.comp contDiff_snd
    exact (((contDiff_const.sub contDiff_fst).mul h1).add (contDiff_fst.mul h2)).prodMk
      (contDiff_const.mul ((contDiff_snd.mul (contDiff_const.sub contDiff_snd)).div_const _))
  have hmid := FramedTangleB.freeEndIsotopic_graphBraid
    (fun u => flat H e fun i z => (1 - u) * (P i z).1 + u * (P' i z).1) (fun _ _ _ => 0)
    (fun i => hsmooth i)
    (fun _ => contDiff_const) hQ (fun _ _ => isGraphFraming_zero H) (fun _ => false) h0
    (isGraphFraming_zero H) h1 (isGraphFraming_zero H)
  have e0 : (flat H e fun i z => (1 - (0 : ℝ)) * (P i z).1 + 0 * (P' i z).1) =
      flat H e fun i z => (P i z).1 := by simp
  have e1 : (flat H e fun i z => (1 - (1 : ℝ)) * (P i z).1 + 1 * (P' i z).1) =
      flat H e fun i z => (P' i z).1 := by simp
  simp only [e0, e1] at hmid
  exact (key h (hflat h) hT).isotopic.freeEndIsotopic.trans
    (hmid.trans (key h' (hflat h') hT').symm.isotopic.freeEndIsotopic)

end Orders

section Layers

variable {W H : ℝ} {s : List (ℝ × Bool)} {P P' : ℝ × Bool → ℝ → ℝ × ℝ}

/-- The graphs of the plane curves `P a` over the height form a braid, and the list `s` names its
strands from the front to the back: a strand is in front of all later ones that pass over the same
point. -/
structure IsLayered (W H : ℝ) (s : List (ℝ × Bool)) (P : ℝ × Bool → ℝ → ℝ × ℝ) : Prop where
  width_pos : 0 < W
  height_pos : 0 < H
  contDiff : ∀ a ∈ s, ContDiff ℝ ∞ (P a)
  mem : ∀ a ∈ s, ∀ z ∈ Icc (0 : ℝ) H,
    0 < (P a z).1 ∧ (P a z).1 < W ∧ -1 < (P a z).2 ∧ (P a z).2 < 1
  bot : ∀ a ∈ s, (P a 0).2 = 0
  top : ∀ a ∈ s, (P a H).2 = 0
  front : ∀ z ∈ Icc (0 : ℝ) H, s.Pairwise fun a b => (P a z).1 = (P b z).1 → (P a z).2 < (P b z).2

/-- Two functions that increase along a list order its members in the same way. -/
theorem lt_of_pairwise_lt {α : Type*} {l : List α} {f g : α → ℝ}
    (hf : l.Pairwise fun a b => f a < f b) (hg : l.Pairwise fun a b => g a < g b) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (h : f a < f b) : g a < g b := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ha
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hb
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact List.pairwise_iff_get.1 hg i j hij
  · exact absurd h (lt_irrefl _)
  · exact absurd h (List.pairwise_iff_get.1 hf j i hij).not_gt

namespace IsLayered

/-- In a braid in layers the depths are ordered by the levels. -/
theorem depth_pos (h : IsLayered W H s P) (i k : Fin s.length) (hik : i ≠ k) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) H) (hx : (P (s.get i) z).1 = (P (s.get k) z).1) :
    0 < (IsCable.depthLevel _ i - IsCable.depthLevel _ k) *
      ((P (s.get i) z).2 - (P (s.get k) z).2) := by
  rcases lt_or_gt_of_ne hik with h1 | h1
  · exact mul_pos_of_neg_of_neg (sub_neg.2 (IsCable.depthLevel_lt _ h1))
      (sub_neg.2 (List.pairwise_iff_get.1 (h.front z hz) i k h1 hx))
  · exact mul_pos (sub_pos.2 (IsCable.depthLevel_lt _ h1))
      (sub_pos.2 (List.pairwise_iff_get.1 (h.front z hz) k i h1 hx.symm))

/-- The strands of a braid in layers form a braid of graphs. -/
theorem isGraphBraid (h : IsLayered W H s P) : IsGraphBraid W H fun i => P (s.get i) where
  width_pos := h.width_pos
  height_pos := h.height_pos
  contDiff i := h.contDiff _ (List.get_mem s i)
  mem i := h.mem _ (List.get_mem s i)
  bot i := h.bot _ (List.get_mem s i)
  top i := h.top _ (List.get_mem s i)
  inj i k z hz e := by
    by_contra hik
    have h1 := h.depth_pos i k hik hz (congrArg Prod.fst e)
    rw [e, sub_self, mul_zero] at h1
    exact lt_irrefl _ h1

/-- The points of a braid in layers. -/
theorem mem_carrier_tangle (h : IsLayered W H s P) (d : Fin s.length → Bool) {p : ℝ × ℝ × ℝ} :
    p ∈ (h.isGraphBraid.tangle d).carrier ↔ p.2.2 ∈ Icc (0 : ℝ) H ∧
      ∃ a ∈ s, (p.1, p.2.1) = P a p.2.2 := by
  rw [h.isGraphBraid.mem_carrier_tangle]
  constructor
  · rintro ⟨i, z, hz, rfl⟩
    exact ⟨hz, _, List.get_mem s i, rfl⟩
  · rintro ⟨hz, a, ha, h1⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ha
    refine ⟨i, p.2.2, hz, ?_⟩
    rw [← h1]

/-- Two braids in layers, with the same order of layers and the same orders of the ends, are
isotopic with free ends. -/
theorem freeEndIsotopic (h : IsLayered W H s P) (h' : IsLayered W H s P') {l l' : List (ℝ × Bool)}
    (hl : ∀ a ∈ s, a ∈ l) (hl' : ∀ a ∈ s, a ∈ l')
    (hb : l.Pairwise fun a b => (P a 0).1 < (P b 0).1)
    (hb' : l.Pairwise fun a b => (P' a 0).1 < (P' b 0).1)
    (ht : l'.Pairwise fun a b => (P a H).1 < (P b H).1)
    (ht' : l'.Pairwise fun a b => (P' a H).1 < (P' b H).1) :
    (FramedTangleB.graphBraid h.isGraphBraid (isGraphFraming_zero H) fun _ => false).FreeEndIsotopic
      (FramedTangleB.graphBraid h'.isGraphBraid (isGraphFraming_zero H) fun _ => false) :=
  freeEndIsotopic_graphBraid_of_orders h.isGraphBraid h'.isGraphBraid
    (fun _ _ => lt_of_pairwise_lt hb hb' (hl _ (List.get_mem s _)) (hl _ (List.get_mem s _)))
    (fun _ _ => lt_of_pairwise_lt ht ht' (hl' _ (List.get_mem s _)) (hl' _ (List.get_mem s _)))
    (IsCable.depthLevel _) (IsCable.abs_depthLevel_le _) (IsCable.depthLevel_injective _)
    (fun i k hik _ hz => h.depth_pos i k hik (Ioo_subset_Icc_self hz))
    fun i k hik _ hz => h'.depth_pos i k hik (Ioo_subset_Icc_self hz)

/-- A framed tangle with the blackboard framing whose points are those of a braid in layers belongs
to the classes of all framed tangles with the same words whose points are those of a braid with the
same orders. -/
theorem isClassOf (h : IsLayered W H s P) (h' : IsLayered W H s P') {l l' : List (ℝ × Bool)}
    (hl : ∀ a ∈ s, a ∈ l) (hl' : ∀ a ∈ s, a ∈ l')
    (hb : l.Pairwise fun a b => (P a 0).1 < (P b 0).1)
    (hb' : l.Pairwise fun a b => (P' a 0).1 < (P' b 0).1)
    (ht : l'.Pairwise fun a b => (P a H).1 < (P b H).1)
    (ht' : l'.Pairwise fun a b => (P' a H).1 < (P' b H).1) {a k : ℕ} {X : FramedTangleB a k}
    (hX : X.IsBlackboard) (hw : X.width = W) (hh : X.height = H)
    (hcar : ∀ p : ℝ × ℝ × ℝ, p ∈ X.carrier ↔ p.2.2 ∈ Icc (0 : ℝ) H ∧
      ∃ a ∈ s, (p.1, p.2.1) = P a p.2.2) {v w : List Bool} {f : FramedHom v w}
    (hf : ∀ {Y : FramedTangleB a k}, Y.IsBlackboard → Y.width = W → Y.height = H →
      (∀ p : ℝ × ℝ × ℝ, p ∈ Y.carrier ↔ p.2.2 ∈ Icc (0 : ℝ) H ∧
        ∃ a ∈ s, (p.1, p.2.1) = P' a p.2.2) → Y.botWord = X.botWord → Y.topWord = X.topWord →
      f.IsClassOf Y) : f.IsClassOf X := by
  have hc : (h.isGraphBraid.tangle fun _ => false).carrier = X.carrier :=
    Set.ext fun p => (h.mem_carrier_tangle _).trans (hcar p).symm
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_carrier_eq (T := h.isGraphBraid.tangle fun _ => false) hw.symm
    hh.symm hc
  obtain ⟨s₁, r₁, hs₁⟩ := FramedTangleB.exists_isReparam_reverse_of_pairs_eq
    (T := FramedTangleB.graphBraid h.isGraphBraid (isGraphFraming_zero H) fun _ => false) hw.symm
    hh.symm (FramedTangleB.pairs_eq_of_isBlackboard_of_carrier_eq
      (FramedTangleB.graphBraid_isBlackboard _ _) hX hc)
  obtain ⟨s₂, r₂, hs₂⟩ := (h.freeEndIsotopic h' hl hl' hb hb' ht ht').exists_reverse s₁ r₁
  have hiso := hs₁.symm.fixedEndIsotopic.isotopic.freeEndIsotopic.trans hs₂
  refine (hf ((FramedTangleB.graphBraid_isBlackboard h'.isGraphBraid _).reverse s₂ r₂) rfl rfl
    (fun p => ?_) hiso.botWord_eq.symm hiso.topWord_eq.symm).of_freeEndIsotopic hiso.symm
  rw [show ((FramedTangleB.graphBraid h'.isGraphBraid (isGraphFraming_zero H) fun _ =>
    false).reverse s₂ r₂).carrier = (h'.isGraphBraid.tangle fun _ => false).carrier from
    carrier_reverse _ _ _]
  exact h'.mem_carrier_tangle _

open RibbonCat in
/-- **The class of a braid in which some strands pass in front of a block**: the strands of `K` run
from the left of the block `B` to its right, in front of it. -/
theorem isClassOf_braidSlabs (G : FramedHom.Stacking) {L K B R : List (ℝ × Bool)}
    (h : IsLayered W H (K ++ (L ++ (B ++ R))) P)
    (hbot : (L ++ (K ++ (B ++ R))).Pairwise fun a b => (P a 0).1 < (P b 0).1)
    (htop : (L ++ (B ++ (K ++ R))).Pairwise fun a b => (P a H).1 < (P b H).1) {a k : ℕ}
    {X : FramedTangleB a k} (hX : X.IsBlackboard) (hw : X.width = W) (hh : X.height = H)
    (hcar : ∀ p : ℝ × ℝ × ℝ, p ∈ X.carrier ↔ p.2.2 ∈ Icc (0 : ℝ) H ∧
      ∃ a ∈ K ++ (L ++ (B ++ R)), (p.1, p.2.1) = P a p.2.2)
    (hb : X.botWord = L.map Prod.snd ++ (K.map Prod.snd ++ (B.map Prod.snd ++ R.map Prod.snd)))
    (ht : X.topWord = L.map Prod.snd ++ (B.map Prod.snd ++ (K.map Prod.snd ++ R.map Prod.snd))) :
    (G.wordClass (braidSlabs (L.map Prod.snd) (K.map Prod.snd) (B.map Prod.snd) (R.map Prod.snd))
      (isPath_braidSlabs _ _ _ _)).IsClassOf X := by
  have hW := h.width_pos
  have hH := h.height_pos
  obtain ⟨β, hβ⟩ : ∃ β : ℝ × Bool → ℝ, ∀ a, β a = (P a 0).1 := ⟨_, fun _ => rfl⟩
  have hmem : ∀ a ∈ K ++ (L ++ (B ++ R)), 0 < β a ∧ β a < W := fun a ha => by
    have := h.mem a ha 0 ⟨le_rfl, hH.le⟩
    rw [hβ]
    exact ⟨this.1, this.2.1⟩
  simp only [List.mem_append] at hmem
  -- the order of the lower ends
  have hbot' := hbot
  simp only [← hβ, List.pairwise_append, List.mem_append] at hbot'
  obtain ⟨hLL, ⟨hKK, ⟨hBB, hRR, hBR⟩, hKBR⟩, hL⟩ := hbot'
  -- a curve that passes the block
  obtain ⟨r, hrc, hr0, hr1, hrx, hry, hrS⟩ := Curve.exists_pass (p := 0) (e := W / 3)
    (by positivity) hH (K.flatMap fun o => B.map fun b => (β b - β o) / 3) fun x hx => by
      obtain ⟨o, ho, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      have h1 := hKBR o ho b (Or.inl hb)
      have h2 := hmem b (by simp [hb])
      have h3 := hmem o (by simp [ho])
      constructor <;> linarith
  have hr0 := hr0 0 le_rfl
  have hr1 := hr1 H le_rfl
  -- the model
  obtain ⟨P', hK', hR', hLB'⟩ : ∃ P' : ℝ × Bool → ℝ → ℝ × ℝ,
      (∀ a ∈ K, P' a = fun z => (β a / 3 + (r z).1, (r z).2)) ∧
      (∀ a ∈ R, P' a = fun _ => ((β a + 2 * W) / 3, 0)) ∧
      ∀ a, a ∈ L ∨ a ∈ B → P' a = fun _ => (β a / 3, 0) := by
    classical
    refine ⟨fun a z => if a ∈ K then (β a / 3 + (r z).1, (r z).2) else
      if a ∈ R then ((β a + 2 * W) / 3, 0) else (β a / 3, 0), fun a ha => ?_, fun a ha => ?_,
      fun a ha => ?_⟩
    · simp [ha]
    · have h1 : a ∉ K := fun h1 => lt_irrefl _ (hKBR a h1 a (Or.inr ha))
      simp [h1, ha]
    · have h1 : a ∉ K := fun h1 => by
        obtain ha | ha := ha
        · exact lt_irrefl _ (hL a ha a (Or.inl h1))
        · exact lt_irrefl _ (hKBR a h1 a (Or.inl ha))
      have h2 : a ∉ R := fun h2 => by
        obtain ha | ha := ha
        · exact lt_irrefl _ (hL a ha a (Or.inr (Or.inr h2)))
        · exact lt_irrefl _ (hBR a ha a h2)
      simp [h1, h2]
  have hL' := fun a (ha : a ∈ L) => hLB' a (Or.inl ha)
  have hB' := fun a (ha : a ∈ B) => hLB' a (Or.inr ha)
  -- the orders of the strands of the model
  have hsK : ∀ z, K.Pairwise fun a b => (P' a z).1 < (P' b z).1 := fun z =>
    hKK.imp_of_mem fun {a b} ha hb h => by
      rw [hK' a ha, hK' b hb]
      simp only
      linarith
  have hsL : ∀ z, L.Pairwise fun a b => (P' a z).1 < (P' b z).1 := fun z =>
    hLL.imp_of_mem fun {a b} ha hb h => by
      rw [hL' a ha, hL' b hb]
      simp only
      linarith
  have hsB : ∀ z, B.Pairwise fun a b => (P' a z).1 < (P' b z).1 := fun z =>
    hBB.imp_of_mem fun {a b} ha hb h => by
      rw [hB' a ha, hB' b hb]
      simp only
      linarith
  have hsR : ∀ z, R.Pairwise fun a b => (P' a z).1 < (P' b z).1 := fun z =>
    hRR.imp_of_mem fun {a b} ha hb h => by
      rw [hR' a ha, hR' b hb]
      simp only
      linarith
  have hLK : ∀ z, ∀ a ∈ L, ∀ b ∈ K, (P' a z).1 < (P' b z).1 := fun z a ha b hb => by
    rw [hL' a ha, hK' b hb]
    have := hL a ha b (Or.inl hb)
    have := hrx z
    simp only
    linarith
  have hLB : ∀ z, ∀ a ∈ L, ∀ b ∈ B, (P' a z).1 < (P' b z).1 := fun z a ha b hb => by
    rw [hL' a ha, hB' b hb]
    have := hL a ha b (Or.inr (Or.inl hb))
    simp only
    linarith
  have hxR : ∀ z, ∀ a, a ∈ K ∨ a ∈ L ∨ a ∈ B → ∀ b ∈ R, (P' a z).1 < (P' b z).1 := by
    intro z a ha b hb
    have h1 := hmem a (by tauto)
    have h2 := hmem b (by tauto)
    have h3 := hrx z
    rw [hR' b hb]
    obtain ha | ha := ha
    · rw [hK' a ha]
      simp only
      linarith
    · rw [hLB' a ha]
      simp only
      linarith
  have hc : ∀ z, (L ++ (B ++ R)).Pairwise fun a b => (P' a z).1 < (P' b z).1 := fun z => by
    simp only [List.pairwise_append, List.mem_append]
    exact ⟨hsL z, ⟨hsB z, hsR z, fun a ha b hb => hxR z a (by tauto) b hb⟩, fun a ha b hb =>
      hb.elim (hLB z a ha b) (hxR z a (by tauto) b)⟩
  have hb0 : (L ++ (K ++ (B ++ R))).Pairwise fun a b => (P' a 0).1 < (P' b 0).1 := by
    simp only [List.pairwise_append, List.mem_append]
    refine ⟨hsL 0, ⟨hsK 0, ⟨hsB 0, hsR 0, fun a ha b hb => hxR 0 a (by tauto) b hb⟩,
      fun a ha b hb => hb.elim (fun hb => ?_) (hxR 0 a (by tauto) b)⟩, fun a ha b hb =>
      hb.elim (hLK 0 a ha b) fun hb => hb.elim (hLB 0 a ha b) (hxR 0 a (by tauto) b)⟩
    rw [hK' a ha, hB' b hb]
    have := hKBR a ha b (Or.inl hb)
    simp only [hr0]
    linarith
  have hbH : (L ++ (B ++ (K ++ R))).Pairwise fun a b => (P' a H).1 < (P' b H).1 := by
    simp only [List.pairwise_append, List.mem_append]
    refine ⟨hsL H, ⟨hsB H, ⟨hsK H, hsR H, fun a ha b hb => hxR H a (by tauto) b hb⟩,
      fun a ha b hb => hb.elim (fun hb => ?_) (hxR H a (by tauto) b)⟩, fun a ha b hb =>
      hb.elim (hLB H a ha b) fun hb => hb.elim (hLK H a ha b) (hxR H a (by tauto) b)⟩
    rw [hB' a ha, hK' b hb]
    have := hmem a (by tauto)
    have := hmem b (by tauto)
    simp only [hr1]
    linarith
  have hstat : ∀ a ∈ L ++ (B ++ R), ∃ x, P' a = fun _ => (x, 0) := fun a ha => by
    simp only [List.mem_append] at ha
    obtain ha | ha | ha := ha
    · exact ⟨_, hL' a ha⟩
    · exact ⟨_, hB' a ha⟩
    · exact ⟨_, hR' a ha⟩
  have hfront : ∀ z, ∀ a ∈ K, ∀ b ∈ L ++ (B ++ R), (P' a z).1 = (P' b z).1 → (P' a z).2 < 0 := by
    intro z a ha b hb e
    simp only [List.mem_append] at hb
    obtain hb | hb | hb := hb
    · exact absurd e (hLK z b hb a ha).ne'
    · rw [hK' a ha, hB' b hb] at e
      rw [hK' a ha]
      exact hrS z _ (List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩) (by
        simp only at e
        linarith)
    · exact absurd e (hxR z a (by tauto) b hb).ne
  have h' : IsLayered W H (K ++ (L ++ (B ++ R))) P' := by
    refine ⟨hW, hH, fun a ha => ?_, fun a ha z hz => ?_, fun a ha => ?_, fun a ha => ?_,
      fun z hz => ?_⟩
    · obtain ha | ha := List.mem_append.1 ha
      · rw [hK' a ha]
        exact (contDiff_const.add hrc.fst).prodMk hrc.snd
      · obtain ⟨x, hx⟩ := hstat a ha
        rw [hx]
        exact contDiff_const
    · have h2 := hrx z
      simp only [List.mem_append] at ha
      have h1 := hmem a ha
      obtain ha | ha | ha | ha := ha
      · rw [hK' a ha]
        exact ⟨by simp only; linarith, by simp only; linarith, hry z⟩
      · rw [hL' a ha]
        exact ⟨by simp only; linarith, by simp only; linarith, by norm_num, by norm_num⟩
      · rw [hB' a ha]
        exact ⟨by simp only; linarith, by simp only; linarith, by norm_num, by norm_num⟩
      · rw [hR' a ha]
        exact ⟨by simp only; linarith, by simp only; linarith, by norm_num, by norm_num⟩
    · obtain ha | ha := List.mem_append.1 ha
      · simp only [hK' a ha, hr0]
      · obtain ⟨x, hx⟩ := hstat a ha
        rw [hx]
    · obtain ha | ha := List.mem_append.1 ha
      · simp only [hK' a ha, hr1]
      · obtain ⟨x, hx⟩ := hstat a ha
        rw [hx]
    · refine List.pairwise_append.2 ⟨(hsK z).imp fun h e => absurd e h.ne,
        (hc z).imp fun h e => absurd e h.ne, fun a ha b hb e => ?_⟩
      obtain ⟨x, hx⟩ := hstat b hb
      have := hfront z a ha b hb e
      rw [hx]
      exact this
  refine h.isClassOf h' (l := L ++ (K ++ (B ++ R))) (l' := L ++ (B ++ (K ++ R)))
    (fun a ha => by simp only [List.mem_append] at ha ⊢; tauto)
    (fun a ha => by simp only [List.mem_append] at ha ⊢; tauto) hbot hb0 htop hbH hX hw hh hcar
    fun {Y} hY hYw hYh hYc hYb hYt => ?_
  -- the model is a cable that passes vertical lines
  obtain ⟨g, hg⟩ : ∃ g : ℝ × Bool → ℝ × Bool, ∀ a, g a = ((P' a 0).1, a.2) := ⟨_, fun _ => rfl⟩
  have hgs : ∀ l : List (ℝ × Bool), (l.map g).map Prod.snd = l.map Prod.snd := fun l => by
    rw [List.map_map]
    exact List.map_congr_left fun a _ => by rw [Function.comp_apply, hg]
  have hPK : ∀ a ∈ K, ∀ z, P' a z = ((r z).1 + (g a).1, (r z).2) := fun a ha z => by
    rw [hg, hK' a ha]
    simp only [hr0, add_zero, add_comm (r z).1]
  have hPc : ∀ a ∈ L ++ (B ++ R), ∀ z, P' a z = ((g a).1, 0) := fun a ha z => by
    obtain ⟨x, hx⟩ := hstat a ha
    rw [hg, hx]
  have hcg : L.map g ++ B.map g ++ R.map g = (L ++ (B ++ R)).map g := by simp
  have hpg : ∀ {l : List (ℝ × Bool)}, (l.Pairwise fun a b => (P' a 0).1 < (P' b 0).1) →
      (l.map g).Pairwise fun a b => a.1 < b.1 := fun h => List.pairwise_map.2 (h.imp fun h => by
    simpa only [hg] using h)
  have hq : IsCablePass Y.width Y.height (L.map g ++ B.map g ++ R.map g) (K.map g) r := by
    rw [hYw, hYh, hcg]
    refine ⟨hW, hH, hpg (hc 0), fun a ha => ?_, hpg (hsK 0), hrc, fun z hz o ho => ?_, by rw [hr0],
      by rw [hr1], fun z hz a ha o ho e => ?_⟩
    · obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
      have := h'.mem a (List.mem_append_right _ ha') 0 ⟨le_rfl, hH.le⟩
      rw [hPc a ha'] at this
      exact ⟨this.1, this.2.1⟩
    · obtain ⟨o, ho', rfl⟩ := List.mem_map.1 ho
      have := h'.mem o (List.mem_append_left _ ho') z hz
      rwa [hPK o ho'] at this
    · obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
      obtain ⟨o, ho', rfl⟩ := List.mem_map.1 ho
      have := hfront z o ho' a ha'
      rw [hPK o ho', hPc a ha'] at this
      exact this e
  suffices hres : ∀ vL vK vB vR, vL = (L.map g).map Prod.snd → vK = (K.map g).map Prod.snd →
      vB = (B.map g).map Prod.snd → vR = (R.map g).map Prod.snd →
      (G.wordClass (braidSlabs vL vK vB vR) (isPath_braidSlabs _ _ _ _)).IsClassOf Y from
    hres _ _ _ _ (hgs L).symm (hgs K).symm (hgs B).symm (hgs R).symm
  rintro _ _ _ _ rfl rfl rfl rfl
  have hmg : ∀ {l : List (ℝ × Bool)} {p : ℝ × Bool → Prop}, (∀ a ∈ l, p (g a)) →
      ∀ a ∈ l.map g, p a := fun h a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact h b hb
  refine G.isClassOf_braidSlabs hY hq (fun p => ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hYc, hYh, hcg]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨a, ha, e⟩
      obtain ha | ha := List.mem_append.1 ha
      · rw [hPK a ha] at e
        exact Or.inr ⟨g a, List.mem_map_of_mem ha, congrArg Prod.fst e, congrArg Prod.snd e⟩
      · rw [hPc a ha] at e
        exact Or.inl ⟨g a, List.mem_map_of_mem ha, congrArg Prod.fst e, congrArg Prod.snd e⟩
    · rintro (⟨_, ha', h1, h2⟩ | ⟨_, ha', h1, h2⟩)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
        exact ⟨a, List.mem_append_right _ ha, by rw [hPc a ha, h1, h2]⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
        exact ⟨a, List.mem_append_left _ ha, by rw [hPK a ha, h1, h2]⟩
  · rw [hYh, hr0, hr1]
    positivity
  · refine hmg fun a ha => hmg fun o ho => ?_
    have := hLK 0 a ha o ho
    rw [hPc a (by simp [ha]), hPK o ho] at this
    exact this
  · refine hmg fun b hb => hmg fun o ho => ?_
    rw [hYh]
    have h1 := (List.pairwise_append.1 (List.pairwise_append.1 hb0).2.1).2.2 o ho b (by simp [hb])
    have h2 := (List.pairwise_append.1 (List.pairwise_append.1 hbH).2.1).2.2 b hb o (by simp [ho])
    rw [hPc b (by simp [hb]), hPK o ho] at h1 h2
    exact ⟨h1, h2⟩
  · refine hmg fun b hb => hmg fun o ho => ?_
    rw [hYh]
    have := hxR H o (Or.inl ho) b hb
    rw [hPc b (by simp [hb]), hPK o ho] at this
    exact this
  · rw [hYb, hb, hgs, hgs, hgs, hgs]
  · rw [hYt, ht, hgs, hgs, hgs, hgs]

end IsLayered

end Layers

end FurtherNotions.KirbySteps
