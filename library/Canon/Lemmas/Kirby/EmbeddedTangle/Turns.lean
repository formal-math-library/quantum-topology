/-
A maximum with a minimum above it, beside a vertical strand.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.BentStrands
import Canon.Lemmas.FurtherNotions.KirbyErase.CapCups

/-!
# A maximum with a minimum above it

In a slide of Kirby tangles two vertical strands are replaced by a maximum with a minimum above it,
beside a third strand.  This picture is the Kirby tangle of a diagram.

## Main definitions

* `Kirby.CubeTangle.DrawsPlane`: undotted tangles that draw a set in the plane of the diagram.

## Main results

* `Kirby.CubeTangle.exists_turns`: the maximum and the minimum.
-/

open CategoryTheory MonoidalCategory Set TangleB
open FurtherNotions.KirbyErase FurtherNotions.KirbyHandles FurtherNotions.KirbyHandles.Undotted
open FurtherNotions.KirbySteps

noncomputable section

namespace Kirby.CubeTangle

open KirbyDiagram

section Plane

variable {A B V : Undotted} {T : A ⟶ B} {T' : B ⟶ V} {w h h' : ℝ} {C C' : Set (ℝ × ℝ)}

/-- The undotted tangle `T` draws a framed tangle in a box of the width `w` and the height `h` that
consists of the points of `C` in the plane of the diagram. -/
def DrawsPlane (T : A ⟶ B) (w h : ℝ) (C : Set (ℝ × ℝ)) : Prop :=
  ∃ (a c : ℕ) (S : FramedTangleB a c), Draws T S ∧ S.width = w ∧ S.height = h ∧
    S.toTangleB.HasVerticalEnds ∧ S.framing = upright C

/-- A framed tangle in the plane of the diagram has the blackboard framing. -/
theorem isBlackboard_of_framing_eq {a c : ℕ} {S : FramedTangleB a c} (h : S.framing = upright C) :
    S.IsBlackboard :=
  FramedTangleB.isBlackboard_iff_forall_mem_framing.2 fun q hq => by
    obtain ⟨p, -, rfl⟩ := h.subset hq
    rfl

/-- Drawings in the plane on top of each other. -/
theorem DrawsPlane.comp (h₀ : DrawsPlane T w h C) (h₁ : DrawsPlane T' w h' C')
    (hC : ∀ x, (x, 0) ∈ C' ↔ (x, h) ∈ C) :
    DrawsPlane (T ≫ T') w (h' + h) (C ∪ {p | (p.1, p.2 - h) ∈ C'}) := by
  obtain ⟨_, _, S, hS, rfl, rfl, hv, hf⟩ := h₀
  obtain ⟨_, _, S', hS', hw, rfl, hv', hf'⟩ := h₁
  obtain ⟨a, c, U, hU, hUw, hUh, hUv, -, hUf⟩ := hS.exists_comp hS' hw
    (fun x => by rw [mem_carrier_iff_of_framing_eq hf', mem_carrier_iff_of_framing_eq hf, hC]) hv
    (isBlackboard_of_framing_eq hf).hasBlackboardEnds hv'
    (isBlackboard_of_framing_eq hf').hasBlackboardEnds
  refine ⟨a, c, U, hU, hUw, hUh, hUv, ?_⟩
  rw [hUf, hf, hf', upright_union]
  congr 1
  ext q
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨(p.1, p.2 + S.height), by simpa using hp, by simp⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨_, hp, rfl⟩, by simp⟩

/-- Drawings in the plane turned upside down. -/
theorem DrawsPlane.turned (h₀ : DrawsPlane T w h C) :
    DrawsPlane (turned T) w h {p | (w - p.1, h - p.2) ∈ C} := by
  obtain ⟨a, c, S, hS, rfl, rfl, hv, hf⟩ := h₀
  refine ⟨_, _, S.flip true true, hS.turned, rfl, rfl, hasVerticalEnds_flip hv _ _, ?_⟩
  rw [framing_flip, hf]
  ext q
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨(S.width - p.1, S.height - p.2), by simpa using hp,
      by simp [flipPoint, flipCoord, flipVec, negParam]⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨_, hp, rfl⟩, by simp [flipPoint, flipCoord, flipVec, negParam]⟩

/-- Vertical lines in the plane. -/
theorem drawsPlane_lines (A : Undotted) (hw : 0 < w) (hh : 0 < h) {P : Finset ℝ}
    (hP : ∀ x ∈ P, 0 < x ∧ x < w) (hA : P.card = A.rank) :
    DrawsPlane (𝟙 A) w h (P ×ˢ Icc 0 h) := by
  obtain ⟨a, c, S, hS, hSw, hSh, hv, -, hf⟩ := exists_draws_lines A hw hh hP hA
  refine ⟨a, c, S, hS, hSw, hSh, hv, hf.trans ?_⟩
  ext ⟨⟨x, y, z⟩, ν⟩
  constructor
  · rintro ⟨hx, rfl, hz, rfl⟩
    exact ⟨(x, z), ⟨hx, hz⟩, rfl⟩
  · rintro ⟨p, hp, e⟩
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ : (x = p.1 ∧ y = 0 ∧ z = p.2) ∧ ν = (0, -1, 0) := by simpa using e
    exact ⟨hp.1, rfl, hp.2, rfl⟩

/-- A maximum at the top of the plane, over `c - r` and `c + r`, and the vertical lines over `P`. -/
def bendPoints (P : Finset ℝ) (c r h : ℝ) : Set (ℝ × ℝ) :=
  {u | u.1 ∈ P ∧ u.2 ∈ Icc 0 h ∨ (u.1 = c - r ∨ u.1 = c + r) ∧ u.2 ∈ Icc 0 (h - 2) ∨
    ∃ t ∈ Icc (0 : ℝ) 1, ((u.1 - c) / r, u.2 - h) = bendMap id 0 (-1, t) - (0, 2)}

/-- The ends of a maximum. -/
theorem exists_bendMap_eq_iff {x : ℝ} :
    (∃ t ∈ Icc (0 : ℝ) 1, (x, 0) = bendMap id 0 (-1, t)) ↔ x = -1 ∨ x = 1 := by
  constructor
  · rintro ⟨t, ht, e⟩
    have h1 : Curve.smoothHump t ≤ 0 :=
      (smoothHump_le_bendMap_snd id (p := (-1, t)) (by norm_num)).trans_eq
        (congrArg Prod.snd e).symm
    obtain rfl | h0 := ht.1.eq_or_lt
    · rw [bendMap_of_le _ _ (by norm_num)] at e
      exact Or.inl (congrArg Prod.fst e)
    obtain rfl | h0' := ht.2.eq_or_lt
    · rw [bendMap_of_ge _ _ (by norm_num)] at e
      exact Or.inr ((congrArg Prod.fst e).trans (by norm_num))
    exact absurd h1 (Curve.smoothHump_pos h0 h0').not_ge
  · rintro (rfl | rfl)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [bendMap_of_le _ _ (by norm_num)]; rfl⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [bendMap_of_ge _ _ (by norm_num)]; norm_num⟩

/-- A maximum between vertical lines. -/
theorem drawsPlane_bend {p q : ℕ} {P Q : Finset ℝ} {c r : ℝ} (hp : P.card = p) (hq : Q.card = q)
    (hr : 0 < r) (hh : 2 < h) (hP : ∀ x ∈ P, 0 < x ∧ x < c - r) (hQ : ∀ x ∈ Q, c + r < x ∧ x < 1)
    (hc : 0 < c - r) (hc' : c + r < 1) :
    DrawsPlane (bundle p ◁ maxima 1 ▷ bundle q) 1 h (bendPoints (P ∪ Q) c r h) := by
  have hf : IsIncrDiffeo fun u => c + r * u := by
    refine ⟨by fun_prop, fun t => ?_, fun y => ⟨(y - c) / r, by field_simp; ring⟩⟩
    have hd : HasDerivAt (fun z : ℝ => c + r * z) r t := by
      simpa using ((hasDerivAt_id t).const_mul r).const_add c
    rwa [hd.deriv]
  have hm : ∀ {S : Finset ℝ} {n : ℕ} (e : S.card = n) i, S.orderEmbOfFin e i ∈ S :=
    fun {S n} e i => S.orderEmbOfFin_mem e i
  obtain ⟨a, b, S, hS, hSw, hSh, hv, -, hSf⟩ := exists_draws_bent (w := 1) (H := 2) (C := 0) hf
    (P.orderEmbOfFin hp).strictMono (x := fun _ : Fin 1 => (-1 : ℝ))
    (fun i j h => absurd (Subsingleton.elim i j) h.ne) (Q.orderEmbOfFin hq).strictMono
    (fun _ => by norm_num) (fun i => ⟨(hP _ (hm hp i)).1, by linarith [(hP _ (hm hp i)).2]⟩)
    (fun _ => ⟨by linarith, by linarith⟩)
    (fun i => ⟨by linarith [(hQ _ (hm hq i)).1], (hQ _ (hm hq i)).2⟩)
    (fun i _ => by linarith [(hP _ (hm hp i)).2])
    (fun i j => by linarith [(hP _ (hm hp i)).2, (hQ _ (hm hq j)).1])
    (fun _ i => by linarith [(hQ _ (hm hq i)).1]) one_pos one_lt_two (fun _ => by norm_num)
  have hb : ∀ u : ℝ × ℝ, (∃ _ : Fin 1, ∃ t ∈ Icc (0 : ℝ) 1, u = bendMap (fun u => c + r * u) 0
      (-1, t)) ↔ ∃ t ∈ Icc (0 : ℝ) 1, ((u.1 - c) / r, u.2) = bendMap id 0 (-1, t) := by
    intro u
    constructor
    · rintro ⟨-, t, ht, rfl⟩
      refine ⟨t, ht, Prod.ext ?_ rfl⟩
      change (c + r * (bendMap id 0 (-1, t)).1 - c) / r = _
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne']
    · rintro ⟨t, ht, e⟩
      refine ⟨0, t, ht, Prod.ext ?_ (Prod.mk.inj e).2⟩
      change u.1 = c + r * (bendMap id 0 (-1, t)).1
      rw [← congrArg Prod.fst e, mul_div_cancel₀ _ hr.ne', add_sub_cancel]
  have h₁ : DrawsPlane _ 1 2 _ := ⟨a, b, S, hS, hSw, hSh, hv, hSf⟩
  have h₀ := drawsPlane_lines (bundle p ⊗ (bundle 1 ⊗ bundle 1) ⊗ bundle q) one_pos (sub_pos.2 hh)
    (P := P ∪ ({c - r, c + r} ∪ Q)) ?_ ?_
  · have h₂ := h₀.comp h₁ fun x => ?_
    · rw [Category.id_comp, add_sub_cancel] at h₂
      convert h₂ using 1
      ext u
      simp only [bendPoints, mem_union, mem_prod, mem_ofPred_eq, hb, Finset.range_orderEmbOfFin,
        Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff, Finset.mem_coe, Finset.mem_union]
      have e₁ : u.2 ∈ Icc 0 h ↔ u.2 ∈ Icc 0 (h - 2) ∨ u.2 - (h - 2) ∈ Icc 0 2 := by
        rw [sub_mem_Icc_iff_left, zero_add, add_sub_cancel, ← mem_union,
          Icc_union_Icc_eq_Icc (sub_nonneg.2 hh.le) (sub_le_self _ zero_le_two)]
      have e₂ : (∃ t ∈ Icc (0 : ℝ) 1, ((u.1 - c) / r, u.2 - h) = bendMap id 0 (-1, t) - (0, 2)) ↔
          ∃ t ∈ Icc (0 : ℝ) 1, ((u.1 - c) / r, u.2 - (h - 2)) = bendMap id 0 (-1, t) := by
        simp only [eq_sub_iff_add_eq, Prod.mk_add_mk, add_zero, sub_sub_eq_add_sub,
          sub_add_eq_add_sub]
      rw [e₁, e₂]
      grind
    · simp only [mem_union, mem_prod, mem_ofPred_eq, hb, Finset.range_orderEmbOfFin,
        Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff, Finset.mem_coe, exists_bendMap_eq_iff, left_mem_Icc, right_mem_Icc,
        zero_le_two, sub_nonneg, hh.le, and_true]
      rw [div_eq_iff hr.ne', div_eq_iff hr.ne', sub_eq_iff_eq_add', sub_eq_iff_eq_add', one_mul,
        neg_one_mul, ← sub_eq_add_neg, or_assoc, or_comm (a := x ∈ Q)]
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    obtain hx | (rfl | rfl) | hx := hx
    · exact ⟨(hP x hx).1, by linarith [(hP x hx).2]⟩
    · exact ⟨hc, by linarith⟩
    · exact ⟨by linarith, hc'⟩
    · exact ⟨by linarith [(hQ x hx).1], (hQ x hx).2⟩
  · rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_pair, hp, hq]
    · rfl
    · linarith
    · simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
      rintro _ (rfl | rfl) hx <;> linarith [(hQ _ hx).1]
    · simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
      rintro x hx ((rfl | rfl) | hx')
      exacts [by linarith [(hP _ hx).2], by linarith [(hP _ hx).2],
        by linarith [(hP _ hx).2, (hQ _ hx').1]]

end Plane

variable {X : Finset ℝ} {c d r h : ℝ}

/-- The diagram of a maximum with a minimum above it, beside a vertical strand. -/
theorem undot_tensor_cap_cup : undot ((KirbyDiagram.id 1).tensor (cap.comp cup)) =
    bundle 1 ◁ maxima 1 ▷ bundle 0 ≫
      turned (bundle 0 ◁ maxima 1 ▷ bundle 1 : _ ⟶ bundle 0 ⊗ (𝟙_ Undotted ⊗ bundle 1)) := by
  rw [turned_maxima_between, maxima_one, minima_one]
  change 𝟙 (bundle 1) ⊗ₘ (capOne ≫ cupOne) =
    bundle 1 ◁ capOne ▷ 𝟙_ _ ≫ 𝟙 _ ≫ bundle 1 ◁ cupOne ▷ 𝟙_ _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, ← MonoidalCategory.whiskerLeft_comp,
    ← comp_whiskerRight, id_tensorHom, MonoidalCategory.whiskerRight_id]
  change _ = bundle 1 ◁ (𝟙 _ ≫ (capOne ≫ cupOne) ≫ 𝟙 _)
  rw [Category.id_comp, Category.comp_id]

/-- The heights of a maximum with a minimum above it. -/
theorem abs_snd_le_of_mem_turns {p : ℝ × ℝ} (hp : p ∈ turns) : |p.2| ≤ 2 := by
  obtain ⟨t, ht, h⟩ := hp
  have h₀ : 0 ≤ (bendMap id 0 (-1, t)).2 := (Curve.smoothHump_nonneg ht.1 ht.2).trans
    (smoothHump_le_bendMap_snd id (p := (-1, t)) (by norm_num))
  have h₁ := bendMap_snd_le id (C := 0) (p := (-1, t)) (by norm_num)
  obtain rfl | rfl := h <;> rw [abs_le] <;> constructor <;> simp <;> linarith

/-- The upper ends of a maximum between vertical lines. -/
theorem mem_bendPoints_top {P : Finset ℝ} (hh : 0 < h) {x : ℝ} :
    (x, h) ∈ bendPoints P c r h ↔ x ∈ P := by
  refine ⟨?_, fun hx => Or.inl ⟨hx, hh.le, le_rfl⟩⟩
  rintro (hx | ⟨-, hx⟩ | ⟨t, -, e⟩)
  · exact hx.1
  · exact absurd hx.2 (by simp)
  · have h₁ := bendMap_snd_le id (C := 0) (p := (-1, t)) (by norm_num)
    have h₂ := congrArg Prod.snd e
    simp at h₁ h₂
    linarith

/-- The points of the drawing of a maximum with a minimum above it. -/
theorem mem_bendPoints_iff (hh : 0 < h) (hd : 0 < d - 2 * h) (hd' : d + 2 * h < 1) {x₀ x z : ℝ} :
    (x, z / h) ∈ bendPoints ({x₀} ∪ ∅) c r (d / h) ∨
      (1 - x, (1 - d) / h - (z / h - d / h)) ∈
        bendPoints (∅ ∪ {1 - x₀}) (1 - c) r ((1 - d) / h) ↔
      z ∈ Icc 0 1 ∧ (x = x₀ ∨ 2 * h ≤ |z - d| ∧ (x = c - r ∨ x = c + r) ∨
        ((x - c) / r, (z - d) / h) ∈ turns) := by
  have e₁ : d / h - 2 = (d - 2 * h) / h := by field_simp
  have e₂ : (1 - d) / h - (z - d) / h = (1 - z) / h := by ring
  have e₃ : (1 - d) / h - 2 = (1 - d - 2 * h) / h := by field_simp
  have e₄ : (1 - z) / h - (1 - d) / h = -((z - d) / h) := by ring
  have e₅ : (1 - x - (1 - c)) / r = -((x - c) / r) := by ring
  have e₆ : ∀ q : ℝ × ℝ, (-((x - c) / r), -((z - d) / h)) = q - (0, 2) ↔
      ((x - c) / r, (z - d) / h) = (0, 2) - q := fun q => by
    rw [← Prod.neg_mk, neg_eq_iff_eq_neg, neg_sub]
  have e₇ : ∀ a, 0 ≤ a / h ↔ 0 ≤ a := fun a => by rw [le_div_iff₀ hh, zero_mul]
  simp only [bendPoints, mem_ofPred_eq, Finset.union_empty, Finset.empty_union,
    Finset.mem_singleton, ← sub_div z d h, e₁, e₂, e₃, e₄, e₅, e₆, e₇, mem_Icc,
    div_le_div_iff_of_pos_right hh]
  have ht : ((x - c) / r, (z - d) / h) ∈ turns ↔
      (∃ t, (0 ≤ t ∧ t ≤ 1) ∧ ((x - c) / r, (z - d) / h) = bendMap id 0 (-1, t) - (0, 2)) ∨
        ∃ t, (0 ≤ t ∧ t ≤ 1) ∧ ((x - c) / r, (z - d) / h) = (0, 2) - bendMap id 0 (-1, t) := by
    simp only [turns, mem_ofPred_eq, mem_Icc, and_or_left, exists_or]
  have hz : ((x - c) / r, (z - d) / h) ∈ turns → 0 ≤ z ∧ z ≤ 1 := fun h' => by
    have h₁ := abs_snd_le_of_mem_turns h'
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh, abs_le] at h₁
    constructor <;> linarith
  rw [ht] at hz ⊢
  constructor
  · rintro ((⟨hx, h₀, h₁⟩ | ⟨hx, h₀, h₁⟩ | hp) | ⟨hx, h₀, h₁⟩ | ⟨hx, h₀, h₁⟩ | hp)
    · exact ⟨⟨h₀, by linarith⟩, Or.inl hx⟩
    · exact ⟨⟨h₀, by linarith⟩, Or.inr (Or.inl ⟨le_abs.2 (Or.inr (by linarith)), hx⟩)⟩
    · exact ⟨hz (Or.inl hp), Or.inr (Or.inr (Or.inl hp))⟩
    · exact ⟨⟨by linarith, by linarith⟩, Or.inl (by linarith)⟩
    · refine ⟨⟨by linarith, by linarith⟩, Or.inr (Or.inl ⟨le_abs.2 (Or.inl (by linarith)), ?_⟩)⟩
      exact hx.symm.imp (fun hx => by linarith) fun hx => by linarith
    · exact ⟨hz (Or.inr hp), Or.inr (Or.inr (Or.inr hp))⟩
  · rintro ⟨⟨h₀, h₁⟩, hx | ⟨hx, hx'⟩ | hp | hp⟩
    · obtain hzd | hzd := le_total z d
      · exact Or.inl (Or.inl ⟨hx, h₀, hzd⟩)
      · exact Or.inr (Or.inl ⟨by rw [hx], by linarith, by linarith⟩)
    · obtain hx | hx := le_abs.1 hx
      · refine Or.inr (Or.inr (Or.inl ⟨?_, by linarith, by linarith⟩))
        exact hx'.symm.imp (fun hx => by linarith) fun hx => by linarith
      · exact Or.inl (Or.inr (Or.inl ⟨hx', h₀, by linarith⟩))
    · exact Or.inl (Or.inr (Or.inr hp))
    · exact Or.inr (Or.inr (Or.inr hp))

/-- **A maximum with a minimum above it**, of the standard shape, beside a vertical strand. -/
theorem exists_turns {x₀ : ℝ} (hr : 0 < r) (h₀ : 0 < x₀) (hc : x₀ < c - r) (hc' : c + r < 1)
    (hh : 0 < h) (hd : 0 < d - 2 * h) (hd' : d + 2 * h < 1)
    (hX : ∀ x, x ∈ X ↔ x = x₀ ∨ x = c - r ∨ x = c + r) :
    ∃ K : CubeTangle X X, K.IsPlain (undot ((KirbyDiagram.id 1).tensor (cap.comp cup))) ∧
      K.undotted = {p | p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1 ∧ (p.1 = x₀ ∨
        2 * h ≤ |p.2.2 - d| ∧ (p.1 = c - r ∨ p.1 = c + r) ∨
          ((p.1 - c) / r, (p.2.2 - d) / h) ∈ turns)} := by
  have hδ : 2 < d / h ∧ 2 < (1 - d) / h := by
    rw [lt_div_iff₀ hh, lt_div_iff₀ hh]
    constructor <;> linarith
  have h₀ : DrawsPlane (bundle 1 ◁ maxima 1 ▷ bundle 0) 1 (d / h)
      (bendPoints ({x₀} ∪ ∅) c r (d / h)) :=
    drawsPlane_bend rfl rfl hr hδ.1 (by simpa using ⟨h₀, hc⟩) (by simp)
      (by linarith) hc'
  have h₁ : DrawsPlane (bundle 0 ◁ maxima 1 ▷ bundle 1) 1 ((1 - d) / h)
      (bendPoints (∅ ∪ {1 - x₀}) (1 - c) r ((1 - d) / h)) :=
    drawsPlane_bend rfl rfl hr hδ.2 (by simp) (by simpa using ⟨by linarith, by linarith⟩)
      (by linarith) (by linarith)
  have h₂ := h₀.comp h₁.turned fun x => ?_
  · rw [← undot_tensor_cap_cup] at h₂
    obtain ⟨_, _, S, hS, hSw, hSh, hv, hf⟩ := h₂
    obtain ⟨X', Y', K, hK, hu⟩ := exists_isPlain_of_draws hS (isBlackboard_of_framing_eq hf) hv
    have hu' : K.undotted = {p | p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1 ∧ (p.1 = x₀ ∨
        2 * h ≤ |p.2.2 - d| ∧ (p.1 = c - r ∨ p.1 = c + r) ∨
          ((p.1 - c) / r, (p.2.2 - d) / h) ∈ turns)} := by
      ext ⟨x, y, z⟩
      rw [mem_ofPred_eq, ← mem_bendPoints_iff hh hd hd', hu, hSw, hSh, ← add_div, sub_add_cancel]
      constructor
      · rintro ⟨q, hq, e⟩
        obtain ⟨rfl, rfl, rfl⟩ : q.1 = x ∧ q.2.1 = y ∧ q.2.2 * h = z := by simpa using e
        obtain ⟨ν, hν⟩ := (FurtherNotions.RelativeHandlebody.mem_carrier_iff_exists_framing S).1 hq
        obtain ⟨p, hp, e⟩ := hf.subset hν
        obtain rfl := congrArg Prod.fst e
        rw [mul_div_cancel_right₀ _ hh.ne']
        exact ⟨rfl, hp⟩
      · rintro ⟨rfl, hp⟩
        exact ⟨(x, 0, z / h), (mem_carrier_iff_of_framing_eq hf).2 hp, by simp [hh.ne']⟩
    have he : ∀ x, ∀ z ∈ Icc (0 : ℝ) 1, 2 * h < |z - d| → ((x, 0, z) ∈ K.undotted ↔ x ∈ X) := by
      intro x z hz hzd
      rw [hu', hX]
      simp only [mem_ofPred_eq, hz, hzd.le, true_and]
      refine or_congr_right (or_iff_left fun h' => ?_)
      have h₁ := abs_snd_le_of_mem_turns h'
      rw [abs_div, abs_of_pos hh, div_le_iff₀ hh] at h₁
      exact hzd.not_ge h₁
    obtain rfl : X' = X := by
      ext x
      rw [K.mem_source_iff, he x 0 (by simp) (lt_abs.2 (Or.inr (by linarith)))]
    obtain rfl : Y' = X' := by
      ext x
      rw [K.mem_target_iff, he x 1 (by simp) (lt_abs.2 (Or.inl (by linarith)))]
    exact ⟨K, hK, hu'⟩
  · rw [mem_bendPoints_top (by linarith), mem_ofPred_eq, sub_zero, mem_bendPoints_top (by linarith)]
    simp

end Kirby.CubeTangle

end
