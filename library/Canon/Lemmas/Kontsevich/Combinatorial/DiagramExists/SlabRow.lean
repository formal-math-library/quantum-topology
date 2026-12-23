/-
The row of elementary pieces of a slab and the passages through its window.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.SlabSegment

/-!
# Passages follow the pieces of their window

The slab of a window with one node is drawn as a row of elementary pieces. A passage of a closed
curve through the window joins two ends of this row that the row joins.

* `Kontsevich.CutWalk.slabRow`: the row of a slab.
* `Kontsevich.CutWalk.IsPassage.crossing_branch`: the places of the branches of a crossing on the
  two sides of its window: the branch with the larger slope is the left one below and the right
  one above.
* `Kontsevich.CutWalk.IsPassage.simpleThrough_slabRow`: a passage follows the row.
-/

open Set Filter Topology Autonomous.WordCat TangleB
open Diagram (Elementary simpleThrough simpleEnds)

namespace Kontsevich.CutWalk

/-- The elementary piece of a node. -/
def piece : Gen RibbonCat.sig → Elementary
  | .box g => if g.1 then .crossPos else .crossNeg
  | .cup _ => .min
  | .cap _ => .max

/-- The row of elementary pieces of a slab. -/
def slabRow (s : Slab RibbonCat.sig) : List Elementary :=
  List.replicate s.left.length .id ++ [piece s.gen] ++ List.replicate s.right.length .id

/-- A row of `n` identities has `n` ends on either side. -/
theorem simpleEnds_replicate_id (n : ℕ) (b : Bool) :
    simpleEnds (List.replicate n Elementary.id) b = n := by
  cases b <;> simp [simpleEnds, Elementary.ends]

/-- The lower ends of the piece of a generator are its source. -/
theorem ends_piece_false (g : Gen RibbonCat.sig) : (piece g).ends false = g.dom.length := by
  rcases g with ⟨p, s, t⟩ | s | s
  · cases p <;> simp [piece, Elementary.ends, Gen.dom]
  · rfl
  · rfl

/-- The upper ends of the piece of a generator are its target. -/
theorem ends_piece_true (g : Gen RibbonCat.sig) : (piece g).ends true = g.cod.length := by
  rcases g with ⟨p, s, t⟩ | s | s
  · cases p <;> simp [piece, Elementary.ends, Gen.cod]
  · rfl
  · rfl

/-- The strands on the left of the node of a slab are vertical. -/
theorem simpleThrough_slabRow_left (s : Slab RibbonCat.sig) (side : Bool) {a : ℕ}
    (ha : a < s.left.length) : simpleThrough (slabRow s) (side, a) = (!side, a) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt ha
  have h := Diagram.simpleThrough_append_cons (List.replicate a Elementary.id)
    (List.replicate n Elementary.id ++ [piece s.gen] ++
      List.replicate s.right.length Elementary.id) Elementary.id side 0
    (by cases side <;> simp [Elementary.ends])
  have e : slabRow s = List.replicate a Elementary.id ++ Elementary.id ::
      (List.replicate n Elementary.id ++ [piece s.gen] ++
        List.replicate s.right.length Elementary.id) := by
    rw [slabRow, hn, show a + n + 1 = a + (n + 1) by omega, ← List.replicate_append_replicate,
      List.replicate_succ]
    simp
  rw [e]
  simpa [simpleEnds_replicate_id, Elementary.through] using h

/-- The strands of the node of a slab follow its piece. -/
theorem simpleThrough_slabRow_mid (s : Slab RibbonCat.sig) (side : Bool) {loc : ℕ}
    (hloc : loc < (piece s.gen).ends side) :
    simpleThrough (slabRow s) (side, s.left.length + loc) =
      (((piece s.gen).through (side, loc)).1,
        s.left.length + ((piece s.gen).through (side, loc)).2) := by
  have h := Diagram.simpleThrough_append_cons (List.replicate s.left.length Elementary.id)
    (List.replicate s.right.length Elementary.id) (piece s.gen) side loc hloc
  simp only [simpleEnds_replicate_id] at h
  simpa [slabRow] using h

/-- The strands on the right of the node of a slab are vertical. -/
theorem simpleThrough_slabRow_right (s : Slab RibbonCat.sig) (side : Bool) {r : ℕ}
    (hr : r < s.right.length) :
    simpleThrough (slabRow s) (side, s.left.length + (piece s.gen).ends side + r) =
      (!side, s.left.length + (piece s.gen).ends (!side) + r) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hr
  have hpre : ∀ b, simpleEnds (List.replicate s.left.length Elementary.id ++ [piece s.gen] ++
      List.replicate r Elementary.id) b = s.left.length + (piece s.gen).ends b + r := by
    intro b
    cases b <;> simp [simpleEnds, Elementary.ends] <;> omega
  have h := Diagram.simpleThrough_append_cons
    (List.replicate s.left.length Elementary.id ++ [piece s.gen] ++
      List.replicate r Elementary.id) (List.replicate n Elementary.id) Elementary.id side 0
    (by cases side <;> simp [Elementary.ends])
  have e : slabRow s = (List.replicate s.left.length Elementary.id ++ [piece s.gen] ++
      List.replicate r Elementary.id) ++ Elementary.id :: List.replicate n Elementary.id := by
    rw [slabRow, hn, show r + n + 1 = r + (n + 1) by omega, ← List.replicate_append_replicate,
      List.replicate_succ]
    simp
  rw [e]
  rw [hpre, Nat.add_zero] at h
  simp only [Elementary.through, hpre, Nat.add_zero] at h
  exact h

/-- Two functions with derivatives of one sign at a common zero have one sign near it. -/
theorem eventually_mul_pos {g f : ℝ → ℝ} {a b σ : ℝ} (hg : HasDerivAt g a σ)
    (hf : HasDerivAt f b σ) (hg0 : g σ = 0) (hf0 : f σ = 0) (hab : 0 < a * b) :
    ∀ᶠ τ in 𝓝 σ, τ ≠ σ → 0 < g τ * f τ := by
  have h := ((hasDerivAt_iff_tendsto_slope.1 hg).mul
    (hasDerivAt_iff_tendsto_slope.1 hf)).eventually (eventually_gt_nhds hab)
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with τ hτ hne
  have h' := hτ hne
  simp only [slope_def_field, hg0, hf0, sub_zero, div_mul_div_comm] at h'
  exact (div_pos_iff_of_pos_right (mul_self_pos.2 (sub_ne_zero.2 hne))).1 h'

variable {k : ℕ} {T : TangleB 0 k} {κ κ' : Fin k} {lo hi ζ x u v t t' σ σ' : ℝ}
  {g : Gen RibbonCat.sig} {L : List Bool}

/-- The slope `dx / dz` of a closed curve. -/
noncomputable def circleSlope (T : TangleB 0 k) (κ : Fin k) (σ : ℝ) : ℝ :=
  (deriv (T.circle κ) σ).1 / (deriv (T.circle κ) σ).2.2

/-- The number of points on the left of a point in two windows side by side. -/
theorem circlePlace_eq_add {τ : ℝ} {l l' : List Bool} {w : ℝ}
    (h : T.IsLevelWord 0 u (circleHeight T κ τ) l)
    (h' : T.IsStrandWord u w (circleHeight T κ τ) l') (hu : 0 ≤ u)
    (hx : u < (T.circle κ τ).1) (hw : (T.circle κ τ).1 ≤ w) :
    circlePlace T κ τ =
      l.length + (T.levelJets u (T.circle κ τ).1 (circleHeight T κ τ)).ncard := by
  have hc : ∀ j ∈ T.jets, j.1.2.2 = circleHeight T κ τ → j.1.1 ≠ u := fun j hj hjz =>
    (h.1 j hj hjz).2
  rw [circlePlace, ncard_levelJets_split hu hx.le hc, h.2.ncard_levelJets]
  rw [levelJets_eq_union hu hx.le hc]
  exact h.2.finite_levelJets.union
    (h'.finite_levelJets.subset fun j hj => ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.trans_le hw⟩)

/-- Near a point on the right of a node the place changes by the points of the node. -/
theorem eventually_circlePlace_right {R : List Bool} {τ₀ : ℝ}
    (hz : circleHeight T κ τ₀ = ζ) (hlayv : T.IsLayerAt 0 v ζ ⟨L, g, []⟩)
    (hR : T.IsLevelWord v T.width ζ R) (hv : 0 ≤ v) (hx : v < (T.circle κ τ₀).1) :
    ∃ r < R.length, ∀ᶠ τ in 𝓝 τ₀,
      (circleHeight T κ τ < ζ → circlePlace T κ τ = L.length + g.dom.length + r) ∧
      (ζ < circleHeight T κ τ → circlePlace T κ τ = L.length + g.cod.length + r) := by
  subst hz
  obtain ⟨L₁, R₁, he, -, hev⟩ := hR.eventually_place hx (T.circle_mem_openBox κ τ₀).2.1
  refine ⟨L₁.length, by rw [he]; simp, ?_⟩
  have hc := (T.contDiff_circleHeight κ).continuous.tendsto τ₀
  filter_upwards [hev, hc.eventually (hlayv.eventually_nhds (T.height_circle_mem_Ioo κ τ₀)),
    hc.eventually hR.eventually_nhds,
    T.eventually_comp_fst_mem_Ioo (Sum.inr κ) (t := τ₀) hx (T.circle_mem_openBox κ τ₀).2.1]
    with τ h₁ h₂ h₃ h₄
  have hbox : circleHeight T κ τ ∈ Icc 0 T.height :=
    ⟨(T.height_circle_mem_Ioo κ τ).1.le, (T.height_circle_mem_Ioo κ τ).2.le⟩
  have h₁' : (T.levelJets v (T.circle κ τ).1 (circleHeight T κ τ)).ncard = L₁.length := h₁
  constructor <;> intro hlt
  · rw [circlePlace_eq_add (h₂.1 hlt) (h₃ hbox).2 hv h₄.1 h₄.2.le, h₁']
    simp [Slab.src]
  · rw [circlePlace_eq_add (h₂.2 hlt) (h₃ hbox).2 hv h₄.1 h₄.2.le, h₁']
    simp [Slab.tgt]

/-- Near a point over a node the place is that of the node or the next one, and only the sides
with strands of the node occur. -/
theorem eventually_circlePlace_node {τ₀ : ℝ}
    (hz : circleHeight T κ τ₀ = ζ) (hLu : T.IsLevelWord 0 u ζ L)
    (hmid : T.IsLayerAt u v ζ ⟨[], g, []⟩) (hu : 0 ≤ u) (hx : u < (T.circle κ τ₀).1)
    (hx' : (T.circle κ τ₀).1 < v) :
    ∀ᶠ τ in 𝓝 τ₀,
      (circleHeight T κ τ < ζ →
        (∃ i < g.dom.length, circlePlace T κ τ = L.length + i) ∧
          T.IsLevelWord 0 u (circleHeight T κ τ) L ∧
          T.IsLevelWord u v (circleHeight T κ τ) g.dom) ∧
      (ζ < circleHeight T κ τ →
        (∃ i < g.cod.length, circlePlace T κ τ = L.length + i) ∧
          T.IsLevelWord 0 u (circleHeight T κ τ) L ∧
          T.IsLevelWord u v (circleHeight T κ τ) g.cod) := by
  subst hz
  have hc := (T.contDiff_circleHeight κ).continuous.tendsto τ₀
  filter_upwards [hc.eventually hLu.eventually_nhds,
    hc.eventually (hmid.eventually_nhds (T.height_circle_mem_Ioo κ τ₀)),
    T.eventually_comp_fst_mem_Ioo (Sum.inr κ) (t := τ₀) hx hx'] with τ h₁ h₂ h₃
  have hbox : circleHeight T κ τ ∈ Icc 0 T.height :=
    ⟨(T.height_circle_mem_Ioo κ τ).1.le, (T.height_circle_mem_Ioo κ τ).2.le⟩
  have hj : (T.circle κ τ, deriv (T.circle κ) τ) ∈ T.levelJets u v (circleHeight T κ τ) :=
    ⟨Or.inr ⟨κ, τ, rfl⟩, rfl, h₃⟩
  have key : ∀ {w : List Bool}, T.IsLevelWord u v (circleHeight T κ τ) w →
      ∃ i < w.length, circlePlace T κ τ = L.length + i := by
    intro w hw
    refine ⟨_, ?_, circlePlace_eq_add (h₁ hbox) hw.2 hu h₃.1 h₃.2.le⟩
    rw [← hw.2.ncard_levelJets]
    refine ncard_lt_ncard ?_ hw.2.finite_levelJets
    have hsub : T.levelJets u (T.circle κ τ).1 (circleHeight T κ τ) ⊆
        T.levelJets u v (circleHeight T κ τ) :=
      fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans h₃.2⟩
    exact (ssubset_iff_of_subset hsub).2 ⟨_, hj, fun h => lt_irrefl _ h.2.2.2⟩
  constructor <;> intro hlt
  · have hw := h₂.1 hlt
    simp only [Slab.src, List.nil_append, List.append_nil] at hw
    exact ⟨key hw, h₁ hbox, hw⟩
  · have hw := h₂.2 hlt
    simp only [Slab.tgt, List.nil_append, List.append_nil] at hw
    exact ⟨key hw, h₁ hbox, hw⟩

/-- **The two branches of a crossing.** Near a crossing the branch with the larger slope is on
the left of the other one below the crossing and on its right above it. -/
theorem eventually_circlePlace_cross {b : Bool × Bool × Bool}
    (hLu : T.IsLevelWord 0 u ζ L) (hmid : T.IsLayerAt u v ζ ⟨[], .box b, []⟩) (hu : 0 ≤ u)
    (hxu : u < x) (hxv : x < v) (hp : proj (T.circle κ σ) = (x, ζ))
    (hp' : proj (T.circle κ' σ') = (x, ζ)) (hw : (deriv (T.circle κ) σ).2.2 ≠ 0)
    (hw' : (deriv (T.circle κ') σ').2.2 ≠ 0) (hm : circleSlope T κ σ ≠ circleSlope T κ' σ') :
    ∀ᶠ τ in 𝓝 σ,
      (circleHeight T κ τ < ζ →
        circlePlace T κ τ =
          if circleSlope T κ' σ' < circleSlope T κ σ then L.length else L.length + 1) ∧
      (ζ < circleHeight T κ τ →
        circlePlace T κ τ =
          if circleSlope T κ' σ' < circleSlope T κ σ then L.length + 1 else L.length) := by
  set m := circleSlope T κ σ with hmdef
  set m' := circleSlope T κ' σ' with hmdef'
  have hsign : ∀ (c : Fin k) (r d : ℝ), proj (T.circle c r) = (x, ζ) →
      (deriv (T.circle c) r).2.2 ≠ 0 → 0 < d * (circleSlope T c r - (m + m') / 2) →
      ∀ᶠ τ in 𝓝 r, τ ≠ r → 0 < d * ((T.circle c τ).1 - x -
        (m + m') / 2 * (circleHeight T c τ - ζ)) * (circleHeight T c τ - ζ) := by
    intro c r d hq hne hpos
    have hx : (T.circle c r).1 = x := congrArg Prod.fst hq
    have hh : circleHeight T c r = ζ := congrArg Prod.snd hq
    have h1 : HasDerivAt (fun τ => (T.circle c τ).1) (deriv (T.circle c) r).1 r :=
      T.hasDerivAt_comp_fst (Sum.inr c) r
    have h2 := (hasDerivAt_circleHeight T c r).sub_const ζ
    refine eventually_mul_pos (((h1.sub_const x).sub (h2.const_mul _)).const_mul d) h2
      (by simp [hx, hh]) (by simp [hh]) ?_
    have e : (deriv (T.circle c) r).1 = circleSlope T c r * (deriv (T.circle c) r).2.2 :=
      (div_mul_cancel₀ _ hne).symm
    rw [e]
    have := mul_pos hpos (mul_self_pos.2 hne)
    calc (0 : ℝ) < _ := this
      _ = _ := by ring
  have hd : m - m' ≠ 0 := sub_ne_zero.2 hm
  have hs := hsign κ σ (m - m') hp hw (by
    rw [← hmdef]
    nlinarith [mul_self_pos.2 hd])
  have hs' := hsign κ' σ' (m' - m) hp' hw' (by
    rw [← hmdef']
    nlinarith [mul_self_pos.2 hd])
  have hx' : (T.circle κ' σ').1 = x := congrArg Prod.fst hp'
  have hh' : circleHeight T κ' σ' = ζ := congrArg Prod.snd hp'
  have hh : circleHeight T κ σ = ζ := congrArg Prod.snd hp
  have hxσ : (T.circle κ σ).1 = x := congrArg Prod.fst hp
  have hstrict : HasStrictDerivAt (circleHeight T κ') (deriv (T.circle κ') σ').2.2 σ' :=
    ((T.circle_contDiff κ').snd.snd.contDiffAt).hasStrictDerivAt'
      (hasDerivAt_circleHeight T κ' σ') (by simp)
  have hbranch : ∀ᶠ y in 𝓝 ζ, ∃ τ', circleHeight T κ' τ' = y ∧
      (τ' ≠ σ' → 0 < (m' - m) * ((T.circle κ' τ').1 - x -
        (m + m') / 2 * (circleHeight T κ' τ' - ζ)) * (circleHeight T κ' τ' - ζ)) ∧
      u < (T.circle κ' τ').1 ∧ (T.circle κ' τ').1 < v := by
    have h := hs'.and (T.eventually_comp_fst_mem_Ioo (Sum.inr κ') (t := σ') (u := u) (v := v)
      (hxu.trans_eq hx'.symm) (hx'.trans_lt hxv))
    rw [← hh', ← hstrict.map_nhds_eq hw']
    exact Filter.mem_map.2 (h.mono fun τ' hτ' =>
      ⟨τ', rfl, by rw [hh']; exact hτ'.1, hτ'.2⟩)
  have hnode := eventually_circlePlace_node (κ := κ) hh hLu hmid hu (hxu.trans_eq hxσ.symm)
    (hxσ.trans_lt hxv)
  filter_upwards [hnode, hs,
      ((T.contDiff_circleHeight κ).continuous.tendsto' σ ζ hh).eventually hbranch,
    T.eventually_comp_fst_mem_Ioo (Sum.inr κ) (t := σ) (u := u) (v := v) (hxu.trans_eq hxσ.symm)
      (hxσ.trans_lt hxv)] with τ h₁ h₂ ⟨τ', hτ', h₂', hu', hv'⟩ h₃
  have hτne : circleHeight T κ τ ≠ ζ → τ ≠ σ ∧ τ' ≠ σ' := fun hne =>
    ⟨fun e => hne (e ▸ hh), fun e => hne (by rw [← hτ', e, hh'])⟩
  set y := circleHeight T κ τ
  have key : ∀ {w : List Bool}, T.IsLevelWord 0 u y L → T.IsLevelWord u v y w → w.length = 2 →
      y ≠ ζ → ((0 < (m - m') * (y - ζ) → circlePlace T κ τ = L.length + 1) ∧
        ((m - m') * (y - ζ) < 0 → circlePlace T κ τ = L.length)) := by
    intro w hL hW hlen hne
    obtain ⟨hσne, hσne'⟩ := hτne hne
    have hA := h₂ hσne
    have hB := h₂' hσne'
    rw [hτ'] at hB
    set A := (T.circle κ τ, deriv (T.circle κ) τ)
    set B := (T.circle κ' τ', deriv (T.circle κ') τ')
    have hdiff : 0 < (m - m') * (y - ζ) * ((T.circle κ τ).1 - (T.circle κ' τ').1) := by
      have := add_pos hA hB
      calc (0 : ℝ) < _ := this
        _ = _ := by ring
    have hAm : A ∈ T.levelJets u v y := ⟨Or.inr ⟨κ, τ, rfl⟩, rfl, h₃⟩
    have hBm : B ∈ T.levelJets u v y := ⟨Or.inr ⟨κ', τ', rfl⟩, hτ', hu', hv'⟩
    have hAB : A ≠ B := fun e => by
      have : (T.circle κ τ).1 = (T.circle κ' τ').1 :=
        congrArg (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => j.1.1) e
      rw [this, sub_self, mul_zero] at hdiff
      exact lt_irrefl _ hdiff
    have hS : ({A, B} : Set _) = T.levelJets u v y :=
      eq_of_subset_of_ncard_le (insert_subset hAm (singleton_subset_iff.2 hBm))
        (by rw [hW.2.ncard_levelJets, hlen, ncard_pair hAB]) hW.2.finite_levelJets
    rw [circlePlace_eq_add hL hW.2 hu h₃.1 h₃.2.le]
    constructor <;> intro hsg
    · have hlt : (T.circle κ' τ').1 < (T.circle κ τ).1 := by
        by_contra hge
        exact absurd hdiff (not_lt.2
          (mul_nonpos_of_nonneg_of_nonpos hsg.le (sub_nonpos.2 (not_lt.1 hge))))
      have he : T.levelJets u (T.circle κ τ).1 y = {B} := by
        refine eq_singleton_iff_unique_mem.2 ⟨⟨hBm.1, hτ', hu', hlt⟩, fun q hq => ?_⟩
        have hqm : q ∈ ({A, B} : Set _) := by
          rw [hS]; exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans h₃.2⟩
        rcases hqm with rfl | rfl
        · exact absurd hq.2.2.2 (lt_irrefl _)
        · rfl
      rw [he, ncard_singleton]
    · have hgt : (T.circle κ τ).1 < (T.circle κ' τ').1 := by
        by_contra hge
        exact absurd hdiff (not_lt.2
          (mul_nonpos_of_nonpos_of_nonneg hsg.le (sub_nonneg.2 (not_lt.1 hge))))
      have he : T.levelJets u (T.circle κ τ).1 y = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
        have hqm : q ∈ ({A, B} : Set _) := by
          rw [hS]; exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans h₃.2⟩
        rcases hqm with rfl | rfl
        · exact lt_irrefl _ hq.2.2.2
        · exact lt_asymm hgt hq.2.2.2
      rw [he, ncard_empty, add_zero]
  constructor <;> intro hlt
  · obtain ⟨-, hL, hW⟩ := h₁.1 hlt
    obtain ⟨k₁, k₂⟩ := key hL hW (by simp [Gen.dom]) hlt.ne
    split_ifs with hc
    · exact k₂ (mul_neg_of_pos_of_neg (sub_pos.2 hc) (sub_neg.2 hlt))
    · exact k₁ (mul_pos_of_neg_of_neg
        (lt_of_le_of_ne (sub_nonpos.2 (not_lt.1 hc)) hd) (sub_neg.2 hlt))
  · obtain ⟨-, hL, hW⟩ := h₁.2 hlt
    obtain ⟨k₁, k₂⟩ := key hL hW (by simp [Gen.cod]) hlt.ne'
    split_ifs with hc
    · exact k₁ (mul_pos (sub_pos.2 hc) (sub_pos.2 hlt))
    · exact k₂ (mul_neg_of_neg_of_pos
        (lt_of_le_of_ne (sub_nonpos.2 (not_lt.1 hc)) hd) (sub_pos.2 hlt))

namespace IsPassage

variable {s : Slab RibbonCat.sig} (hp : IsPassage T lo hi κ t t') (hlo : lo < ζ) (hhi : ζ < hi)
  (hlay : T.IsLayerAt 0 T.width ζ s)
  (hreg : ∀ z ∈ Icc lo hi, z ≠ ζ → ∃ l, T.IsLevelWord 0 T.width z l)
include hp hlo hhi hlay hreg

/-- A passage that crosses the level of the node at a regular point joins the two sides. -/
theorem height_ne {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo t t') (hz : circleHeight T κ τ₀ = ζ)
    (hv : (deriv (T.circle κ) τ₀).2.2 ≠ 0) : circleHeight T κ t ≠ circleHeight T κ t' := by
  intro e
  obtain ⟨r, hr, hr0⟩ := exists_critical T κ hp.lt e
  obtain ⟨τ₁, -, -, huniq⟩ := hp.exists_hit hlo hhi hlay hreg
  have h₀ : τ₀ = τ₁ := by
    by_contra hne
    exact huniq τ₀ hτ₀ hne hz
  refine huniq r hr (fun e' => ?_)
    (hp.eq_of_critical hlo hhi hreg (Ioo_subset_Icc_self hr) hr0)
  rw [h₀, ← e'] at hv
  exact hv hr0

omit hlay in
/-- The two ends of a passage are different points of the sides. -/
theorem place_ne (hh : circleHeight T κ t = circleHeight T κ t') :
    circlePlace T κ t ≠ circlePlace T κ t' := by
  intro he
  have hlh := (hlo.trans hhi).le
  have hne : circleHeight T κ t ≠ ζ := by
    rcases hp.left with e | e <;> rw [e]
    · exact hlo.ne
    · exact hhi.ne'
  obtain ⟨l, hl⟩ := hreg _ (hp.mem_Icc hlh (left_mem_Icc.2 hp.lt.le)) hne
  have hj := jet_mem_levelJets T κ t
  have hj' := jet_mem_levelJets T κ t'
  unfold circlePlace at he
  rw [← hh] at hj' he
  have heq : T.circle κ t = T.circle κ t' := congrArg Prod.fst (hl.2.eq_of_place_eq hj hj' he)
  obtain ⟨-, n, hn⟩ := T.circle_eq_imp heq
  have hn0 : (n : ℝ) < 0 := by rw [← hn]; linarith [hp.lt]
  have hn1 : (-1 : ℝ) ≤ n := by rw [← hn]; linarith [hp.le_add_one]
  have hn' : n = -1 := by
    have a : n < 0 := by exact_mod_cast hn0
    have b : -1 ≤ n := by exact_mod_cast hn1
    omega
  have ht' : t' = t + 1 := by rw [hn'] at hn; push_cast at hn; linarith
  subst ht'
  have hnear : ∀ᶠ τ in 𝓝 t, τ ≠ t → lo < circleHeight T κ τ ∧ circleHeight T κ τ < hi := by
    filter_upwards [Ioo_mem_nhds (show t - 1 < t by linarith) hp.lt] with τ hτ hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · have := hp.inside (τ + 1) ⟨by linarith [hτ.1], by linarith⟩
      rwa [T.circleHeight_periodic κ τ] at this
    · exact hp.inside τ ⟨h, hτ.2⟩
  refine vert_ne_zero_of_isLevelWord hl ?_
  rcases hp.left with e | e
  · refine IsLocalMin.hasDerivAt_eq_zero (hnear.mono fun τ hτ => ?_) (hasDerivAt_circleHeight T κ t)
    rcases eq_or_ne τ t with rfl | hne'
    · exact le_rfl
    · exact e.le.trans (hτ hne').1.le
  · refine IsLocalMax.hasDerivAt_eq_zero (hnear.mono fun τ hτ => ?_) (hasDerivAt_circleHeight T κ t)
    rcases eq_or_ne τ t with rfl | hne'
    · exact le_rfl
    · exact (hτ hne').2.le.trans e.ge

/-- **The ends of the branches of a crossing.** A passage through a crossing, on the branch with
the larger slope, ends at the left place of the crossing below and at the right place above; on
the other branch it is the other way round. -/
theorem crossing_branch {b : Bool × Bool × Bool} (hg : s.gen = .box b) {τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ Ioo t t') (hz : circleHeight T κ τ₀ = ζ) {κ' : Fin k} {σ' : ℝ}
    (hproj : proj (T.circle κ' σ') = proj (T.circle κ τ₀)) (hne : T.circle κ' σ' ≠ T.circle κ τ₀) :
    let d := if circleSlope T κ' σ' < circleSlope T κ τ₀ then 0 else 1
    ((circleHeight T κ t = lo → circlePlace T κ t = s.left.length + d) ∧
      (circleHeight T κ t = hi → circlePlace T κ t = s.left.length + (1 - d))) ∧
    (circleHeight T κ t' = lo → circlePlace T κ t' = s.left.length + d) ∧
      (circleHeight T κ t' = hi → circlePlace T κ t' = s.left.length + (1 - d)) := by
  intro d
  obtain ⟨x, u, v, hu₀, hux, hxv, -, hn, hL, hR, hLu, -, hmid, -, -, -⟩ := hlay.exists_windows
  rw [hg] at hn hmid
  have hj := jet_mem_levelJets T κ τ₀
  have hj' := jet_mem_levelJets T κ' σ'
  have hx' : (T.circle κ' σ').1 = (T.circle κ τ₀).1 :=
    (congrArg Prod.fst hproj : (proj (T.circle κ' σ')).1 = (proj (T.circle κ τ₀)).1)
  have hz' : circleHeight T κ' σ' = ζ := (congrArg Prod.snd hproj).trans hz
  rw [hz] at hj
  rw [hz'] at hj'
  have hne' : (T.circle κ' σ', deriv (T.circle κ') σ') ≠ (T.circle κ τ₀, deriv (T.circle κ) τ₀) :=
    fun e => hne (congrArg Prod.fst e)
  have hxx : (T.circle κ τ₀).1 = x := by
    rcases lt_trichotomy (T.circle κ τ₀).1 x with hlt | heq | hgt
    · obtain ⟨js, hm, hpw, -⟩ := hL
      exact absurd hx' (fst_ne_of_pairwise_fst_lt hpw
        ((hm _).2 ⟨hj'.1, hj'.2.1, hj'.2.2.1, hx'.trans_lt hlt⟩)
        ((hm _).2 ⟨hj.1, hj.2.1, hj.2.2.1, hlt⟩) hne')
    · exact heq
    · obtain ⟨js, hm, hpw, -⟩ := hR
      exact absurd hx' (fst_ne_of_pairwise_fst_lt hpw
        ((hm _).2 ⟨hj'.1, hj'.2.1, hgt.trans_eq hx'.symm, hj'.2.2.2⟩)
        ((hm _).2 ⟨hj.1, hj.2.1, hgt, hj.2.2.2⟩) hne')
  have hq : proj (T.circle κ τ₀) = (x, ζ) := Prod.ext hxx hz
  have hq' : proj (T.circle κ' σ') = (x, ζ) := hproj.trans hq
  obtain ⟨J, hJ, J', hJ', -, -, -, hall, hw, hw', hslope, -⟩ := hn
  have cases' : ((T.circle κ τ₀, deriv (T.circle κ) τ₀) = J ∧
      (T.circle κ' σ', deriv (T.circle κ') σ') = J') ∨
      ((T.circle κ τ₀, deriv (T.circle κ) τ₀) = J' ∧
      (T.circle κ' σ', deriv (T.circle κ') σ') = J) := by
    rcases hall _ hj.1 hq with e | e <;> rcases hall _ hj'.1 hq' with e' | e'
    · exact absurd (e'.trans e.symm) hne
    · exact Or.inl ⟨T.jets_ext hj.1 hJ e, T.jets_ext hj'.1 hJ' e'⟩
    · exact Or.inr ⟨T.jets_ext hj.1 hJ' e, T.jets_ext hj'.1 hJ e'⟩
    · exact absurd (e'.trans e.symm) hne
  have hdata : (deriv (T.circle κ) τ₀).2.2 ≠ 0 ∧ (deriv (T.circle κ') σ').2.2 ≠ 0 ∧
      circleSlope T κ τ₀ ≠ circleSlope T κ' σ' := by
    rcases cases' with ⟨e, e'⟩ | ⟨e, e'⟩ <;> subst e <;> subst e'
    · exact ⟨hw, hw', hslope.ne'⟩
    · exact ⟨hw', hw, hslope.ne⟩
  refine hp.ends_of_eventually hlo hhi hlay hreg hτ₀ hz
    (Pb := fun n => n = s.left.length + d) (Pa := fun n => n = s.left.length + (1 - d))
    ((eventually_circlePlace_cross hLu hmid hu₀.le hux hxv hq hq' hdata.1 hdata.2.1
      hdata.2.2).mono fun τ hτ => ⟨fun h => ?_, fun h => ?_⟩)
  · rw [hτ.1 h]
    simp only [d]
    split_ifs <;> rfl
  · rw [hτ.2 h]
    simp only [d]
    split_ifs <;> rfl

/-- **A passage follows the row of the slab of its window.** -/
theorem simpleThrough_slabRow :
    simpleThrough (slabRow s) (decide (circleHeight T κ t = hi), circlePlace T κ t) =
      (decide (circleHeight T κ t' = hi), circlePlace T κ t') := by
  obtain ⟨τ₀, hτ₀, hz, -⟩ := hp.exists_hit hlo hhi hlay hreg
  obtain ⟨x, u, v, hu₀, hux, hxv, hvW, hn, hL, hR, hLu, hRv, hmid, hlayv, hltu, hgtv⟩ :=
    hlay.exists_windows
  have hlh : lo ≠ hi := (hlo.trans hhi).ne
  -- the ends of a passage through a regular point of the level of the node
  have opposite : ∀ {P : Bool → ℕ}, (deriv (T.circle κ) τ₀).2.2 ≠ 0 →
      ((circleHeight T κ t = lo → circlePlace T κ t = P false) ∧
        (circleHeight T κ t = hi → circlePlace T κ t = P true)) ∧
      ((circleHeight T κ t' = lo → circlePlace T κ t' = P false) ∧
        (circleHeight T κ t' = hi → circlePlace T κ t' = P true)) →
      (∀ side, simpleThrough (slabRow s) (side, P side) = (!side, P (!side))) →
      simpleThrough (slabRow s) (decide (circleHeight T κ t = hi), circlePlace T κ t) =
        (decide (circleHeight T κ t' = hi), circlePlace T κ t') := by
    intro P hw hends hthrough
    have hne := hp.height_ne hlo hhi hlay hreg hτ₀ hz hw
    rcases hp.left with e | e <;> rcases hp.right with e' | e'
    · exact absurd (e.trans e'.symm) hne
    · simp [e, e', hlh, hends.1.1 e, hends.2.2 e', hthrough false]
    · simp [e, e', hlh, hends.1.2 e, hends.2.1 e', hthrough true]
    · exact absurd (e.trans e'.symm) hne
  have hj := jet_mem_levelJets T κ τ₀
  rw [hz] at hj
  rcases lt_trichotomy (T.circle κ τ₀).1 x with hlt | heq | hgt
  · -- on the left of the node
    have hxu : (T.circle κ τ₀).1 < u := hltu _ hj.1 hj.2.1 hj.2.2.1 hlt
    obtain ⟨L₁, R₁, he, -, hev⟩ := IsLevelWord.eventually_place
      (hz.symm ▸ hLu : T.IsLevelWord 0 u (circleHeight T κ τ₀) s.left)
      hj.2.2.1 hxu
    have hw : (deriv (T.circle κ) τ₀).2.2 ≠ 0 := by
      obtain ⟨js, hm, -, hr, -⟩ := hLu.2
      exact hr _ ((hm _).2 ⟨hj.1, hj.2.1, hj.2.2.1, hxu⟩)
    refine opposite (P := fun _ => L₁.length) hw
      (hp.ends_of_eventually hlo hhi hlay hreg hτ₀ hz
        (Pb := fun n => n = L₁.length) (Pa := fun n => n = L₁.length)
        (hev.mono fun τ hτ => ⟨fun _ => hτ, fun _ => hτ⟩))
      fun side => simpleThrough_slabRow_left s side (by rw [he]; simp)
  · -- at the node
    have hq : proj (T.circle κ τ₀) = (x, ζ) := Prod.ext heq hz
    cases hg : s.gen with
    | box b =>
      rw [hg] at hn
      obtain ⟨J, hJ, J', hJ', hJq, hJq', hy, hall, hw, hw', hslope, -⟩ := hn
      obtain ⟨κ', σ', hne, hproj⟩ : ∃ κ' σ', T.circle κ' σ' ≠ T.circle κ τ₀ ∧
          proj (T.circle κ' σ') = proj (T.circle κ τ₀) := by
        obtain ⟨c₁, r₁, rfl⟩ := exists_circle_of_mem_jets hJ
        obtain ⟨c₂, r₂, rfl⟩ := exists_circle_of_mem_jets hJ'
        rcases hall _ hj.1 hq with e | e
        · refine ⟨c₂, r₂, fun e' => hy ?_, hJq'.trans hq.symm⟩
          rw [← e, ← e']
        · refine ⟨c₁, r₁, fun e' => hy ?_, hJq.trans hq.symm⟩
          rw [← e, ← e']
      have hwτ : (deriv (T.circle κ) τ₀).2.2 ≠ 0 := by
        rcases hall _ hj.1 hq with e | e
        · have := T.jets_ext hj.1 hJ e
          rw [← this] at hw
          exact hw
        · have := T.jets_ext hj.1 hJ' e
          rw [← this] at hw'
          exact hw'
      have hb := hp.crossing_branch hlo hhi hlay hreg hg hτ₀ hz hproj hne
      set d := if circleSlope T κ' σ' < circleSlope T κ τ₀ then 0 else 1 with hd
      have hd1 : d = 0 ∨ d = 1 := by rw [hd]; split_ifs <;> simp
      refine opposite (P := fun side => s.left.length + if side then 1 - d else d) hwτ
        (by simpa using hb) fun side => ?_
      obtain ⟨p, b₁, b₂⟩ := b
      rw [simpleThrough_slabRow_mid s side (by
        rw [hg]; cases side <;> cases p <;> rcases hd1 with e | e <;>
          simp [e, piece, Elementary.ends]), hg]
      cases side <;> cases p <;> rcases hd1 with e | e <;>
        simp [e, piece, Elementary.through]
    | cup b =>
      rw [hg] at hmid
      have hev := eventually_circlePlace_node (κ := κ) hz hLu hmid hu₀.le (hux.trans_eq heq.symm)
        (heq.trans_lt hxv)
      obtain ⟨⟨hl₁, hh₁⟩, hl₂, hh₂⟩ := hp.ends_of_eventually hlo hhi hlay hreg hτ₀ hz
        (Pb := fun _ => False) (Pa := fun n => ∃ i < 2, n = s.left.length + i)
        (hev.mono fun τ hτ => ⟨fun h => by simpa [Gen.dom] using (hτ.1 h).1,
          fun h => by simpa [Gen.cod] using (hτ.2 h).1⟩)
      have e := hp.left.resolve_left hl₁
      have e' := hp.right.resolve_left hl₂
      obtain ⟨i, hi₂, hi'⟩ := hh₁ e
      obtain ⟨i', hi₂', hi''⟩ := hh₂ e'
      have hne := hp.place_ne hlo hhi hreg (e.trans e'.symm)
      rw [hi', hi''] at hne
      simp only [e, e', decide_true]
      rw [hi', hi'', simpleThrough_slabRow_mid s true
          (by rw [hg]; simp [piece, Elementary.ends]; omega),
        hg]
      simp only [piece, Elementary.through, Prod.mk.injEq, true_and]
      omega
    | cap b =>
      rw [hg] at hmid
      have hev := eventually_circlePlace_node (κ := κ) hz hLu hmid hu₀.le (hux.trans_eq heq.symm)
        (heq.trans_lt hxv)
      obtain ⟨⟨hl₁, hh₁⟩, hl₂, hh₂⟩ := hp.ends_of_eventually hlo hhi hlay hreg hτ₀ hz
        (Pb := fun n => ∃ i < 2, n = s.left.length + i) (Pa := fun _ => False)
        (hev.mono fun τ hτ => ⟨fun h => by simpa [Gen.dom] using (hτ.1 h).1,
          fun h => by simpa [Gen.cod] using (hτ.2 h).1⟩)
      have e := hp.left.resolve_right hh₁
      have e' := hp.right.resolve_right hh₂
      obtain ⟨i, hi₂, hi'⟩ := hl₁ e
      obtain ⟨i', hi₂', hi''⟩ := hl₂ e'
      have hne := hp.place_ne hlo hhi hreg (e.trans e'.symm)
      rw [hi', hi''] at hne
      simp only [e, e', decide_eq_false hlh]
      rw [hi', hi'', simpleThrough_slabRow_mid s false
          (by rw [hg]; simp [piece, Elementary.ends]; omega),
        hg]
      simp only [piece, Elementary.through, Prod.mk.injEq, true_and]
      omega
  · -- on the right of the node
    have hxv' : v < (T.circle κ τ₀).1 := hgtv _ hj.1 hj.2.1 hgt hj.2.2.2
    obtain ⟨r, hr, hev⟩ := eventually_circlePlace_right hz hlayv hRv
      (hu₀.trans (hux.trans hxv)).le hxv'
    have hw : (deriv (T.circle κ) τ₀).2.2 ≠ 0 := by
      obtain ⟨js, hm, -, hrg, -⟩ := hRv.2
      exact hrg _ ((hm _).2 ⟨hj.1, hj.2.1, hxv', hj.2.2.2⟩)
    refine opposite (P := fun side => s.left.length + (piece s.gen).ends side + r) hw
      (hp.ends_of_eventually hlo hhi hlay hreg hτ₀ hz
        (Pb := fun n => n = s.left.length + (piece s.gen).ends false + r)
        (Pa := fun n => n = s.left.length + (piece s.gen).ends true + r)
        (hev.mono fun τ hτ => by rwa [ends_piece_false, ends_piece_true]))
      fun side => simpleThrough_slabRow_right s side hr

end IsPassage

end Kontsevich.CutWalk
