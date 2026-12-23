/-
Ladders with only scalar endomorphisms of degree zero and none of negative degree.
-/
import Canon.Lemmas.FoamCategories.Sl2.Decorations
import Canon.Lemmas.FoamCategories.Sl2.RungAdjunction

/-!
# Rigid ladders

A ladder is rigid when its endomorphisms of degree zero are scalars and it has none of negative
degree. Decorations have these properties, so a trivial ladder is rigid once its endomorphisms
are decorations. Two summands of the same split ladder are isomorphic if one is rigid.

## Main results

* `FoamCat.Sl2.rigid_nil_of_bottom`: trivial ladders are rigid.
* `FoamCat.Sl2.Rigid.ladderIso_of_splitsTwo`: rigid summands of split ladders are determined.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {x : Option (Labels m)} {u v w X Y T : List (Rung m)}

variable [FoamRelations m] in
/-- Only scalar endomorphisms in degree zero, none in negative degrees. -/
def Rigid (x : Option (Labels m)) (u : List (Rung m)) : Prop :=
  EndScalar x u ∧ ∀ d : ℤ, d < 0 → Vanishes x u u d

/-- The combinations of endomorphisms of positive degree. -/
def positiveCells (x : Option (Labels m)) (u : List (Rung m)) : Submodule ℤ (Cell m) :=
  Submodule.span ℤ {c | ∃ d : ℤ, 0 < d ∧ c ∈ cellsDeg x u u d}

/-- Endomorphisms of positive degree are combinations of diagrams. -/
theorem positiveCells_le : positiveCells x u ≤ foamCells x u u :=
  Submodule.span_le.2 fun _ ⟨_, _, hc⟩ => hc.1

/-- Composites of endomorphisms of positive degree have positive degree. -/
theorem mul_mem_positiveCells {c e : Cell m} (hc : c ∈ positiveCells x u)
    (he : e ∈ positiveCells x u) : c * e ∈ positiveCells x u := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb =>
    rw [add_mul]
    exact add_mem ha hb
  | smul r a _ ha =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r ha
  | mem a ha =>
    obtain ⟨d, hd, ha⟩ := ha
    induction he using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb =>
      rw [mul_add]
      exact add_mem ha hb
    | smul r a _ ha =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r ha
    | mem b hb =>
      obtain ⟨d', hd', hb⟩ := hb
      exact Submodule.subset_span ⟨d + d', by omega, mul_mem_cellsDeg ha hb⟩

variable [FoamRelations m]

/-- A decoration is a scalar and a part of positive degree. -/
theorem Bottom.exists_scalar {δ : Cell m} (h : Bottom x δ) :
    ∃ n : ℤ, ∃ e ∈ positiveCells x [], δ - (n • 1 + e) ∈ foamIdeal x [] [] := by
  have key : ∀ u v c, Generated (BottomAtom x) x u v c → c ∈ foamCells x u v ∧
      (c ∈ foamIdeal x u v ∨ u = v ∧ ∃ n : ℤ, ∃ e ∈ positiveCells x u,
        c - (n • 1 + e) ∈ foamIdeal x u v) := by
    intro u v c hc
    induction hc with
    | ideal h => exact ⟨ideal_le_cells _ _ _ h, Or.inl h⟩
    | one u => exact ⟨one_mem_cells _ _, Or.inr ⟨rfl, 1, 0, zero_mem _, by simp⟩⟩
    | add _ _ ih ih' =>
      obtain ⟨hc, h | ⟨huv, n, e, he, hne⟩⟩ := ih <;>
        obtain ⟨hd, h' | ⟨huv', n', e', he', hne'⟩⟩ := ih'
      · exact ⟨add_mem hc hd, Or.inl (add_mem h h')⟩
      · refine ⟨add_mem hc hd, Or.inr ⟨huv', n', e', he', ?_⟩⟩
        rw [add_sub_assoc]
        exact add_mem h hne'
      · refine ⟨add_mem hc hd, Or.inr ⟨huv, n, e, he, ?_⟩⟩
        rw [add_sub_right_comm]
        exact add_mem hne h'
      · refine ⟨add_mem hc hd, Or.inr ⟨huv, n + n', e + e', add_mem he he', ?_⟩⟩
        rw [add_smul, add_add_add_comm, add_sub_add_comm]
        exact add_mem hne hne'
    | smul r _ ih =>
      refine ⟨Submodule.smul_mem _ r ih.1, ih.2.imp (Submodule.smul_mem _ r) ?_⟩
      rintro ⟨huv, n, e, he, hne⟩
      refine ⟨huv, r * n, r • e, Submodule.smul_mem _ r he, ?_⟩
      rw [← smul_smul, ← smul_add, ← smul_sub]
      exact Submodule.smul_mem _ r hne
    | mul _ _ ih ih' =>
      obtain ⟨hc, h | ⟨rfl, n, e, he, hne⟩⟩ := ih <;>
        obtain ⟨hd, h' | ⟨rfl, n', e', he', hne'⟩⟩ := ih'
      · exact ⟨mul_mem_cells hc hd, Or.inl (mul_mem_ideal_of_mem_cells h hd)⟩
      · exact ⟨mul_mem_cells hc hd, Or.inl (mul_mem_ideal_of_mem_cells h hd)⟩
      · exact ⟨mul_mem_cells hc hd, Or.inl (mul_mem_ideal_of_mem_cells' hc h')⟩
      · refine ⟨mul_mem_cells hc hd, Or.inr ⟨rfl, n * n', n • e' + n' • e + e * e',
          add_mem (add_mem (Submodule.smul_mem _ _ he') (Submodule.smul_mem _ _ he))
            (mul_mem_positiveCells he he'), ?_⟩⟩
        have key : ∀ a b A B : Cell m, a * b - A * B = (a - A) * b + A * (b - B) :=
          fun a b A B => by noncomm_ring
        have eq : (n * n') • (1 : Cell m) + (n • e' + n' • e + e * e') =
            (n • 1 + e) * (n' • 1 + e') := by
          rw [← smul_smul]
          simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
          rw [smul_add, smul_comm n' n]
          abel
        rw [eq, key]
        exact add_mem (mul_mem_ideal_of_mem_cells hne hd) (mul_mem_ideal_of_mem_cells'
          (add_mem (Submodule.smul_mem _ n (one_mem_cells _ _)) (positiveCells_le he)) hne')
    | atom h =>
      obtain ⟨p, hp⟩ := h
      have hmem : foamCell x [] p [] ∈ foamCells x [] [] :=
        foamCell_mem_of_eq (by cases hp <;> rfl) (by cases hp <;> rfl)
      refine ⟨hmem, Or.inr ⟨rfl, 0, foamCell x [] p [], Submodule.subset_span ?_, by simp⟩⟩
      cases hp with
      | dot j => exact ⟨2, two_pos, hmem, dot_mem⟩
      | param => exact ⟨4, by norm_num, hmem, param_mem⟩
  obtain ⟨-, h | ⟨-, n, e, he, hne⟩⟩ := key _ _ _ h
  · exact ⟨0, 0, zero_mem _, by simpa using h⟩
  · exact ⟨n, e, he, hne⟩

/-- **A trivial ladder is rigid** once its endomorphisms are decorations. -/
theorem rigid_nil_of_bottom (h : ∀ c ∈ foamCells x [] [], Bottom x c) : Rigid x [] := by
  have key : ∀ d ≤ (0 : ℤ), ∀ c ∈ cellsDeg x [] [] d,
      ∃ n : ℤ, (d < 0 → n = 0) ∧ c - n • 1 ∈ foamIdeal x [] [] := by
    intro d hd c hc
    obtain ⟨n, e, he, hne⟩ := (h c hc.1).exists_scalar
    have h' := proj_sub_mem hc.2 hne
    have he0 : proj ℤ Gen.degree d e = 0 := by
      refine (Submodule.span_le (p := LinearMap.ker (proj ℤ Gen.degree d))).2 ?_ he
      rintro b ⟨d', hd', hb⟩
      show proj ℤ Gen.degree d b = 0
      rw [proj_of_mem hb.2, if_neg (by omega)]
    rw [map_add, map_zsmul, he0, add_zero, proj_of_mem one_mem_homogeneousPart] at h'
    rcases eq_or_ne d 0 with rfl | hd0
    · exact ⟨n, fun hlt => absurd hlt (lt_irrefl _), by simpa using h'⟩
    · exact ⟨0, fun _ => rfl, by simpa [if_neg hd0] using h'⟩
  refine ⟨fun c hc => ?_, fun d hd c hc => ?_⟩
  · obtain ⟨n, -, hn⟩ := key 0 le_rfl c hc
    exact ⟨n, hn⟩
  · obtain ⟨n, h0, hn⟩ := key d hd.le c hc
    simpa [h0 hd] using hn

/-- **A rigid summand of a split ladder is isomorphic to every other one.** -/
theorem Rigid.ladderIso_of_splitsTwo (hY : Rigid x Y) (hX : SplitsTwo x T X)
    (hT : SplitsTwo x T Y) : LadderIso x X Y := by
  have hT' := hT
  have hvan : Vanishes x Y T (-3) :=
    hT'.vanishes_to (hY.2 _ (by norm_num)) (hY.2 _ (by norm_num))
  obtain ⟨P, hP, Q, hQ, P', hP', Q', hQ', f1, f2, -, -, f5⟩ := hX
  obtain ⟨p, hp, q, hq, p', hp', q', hq', e1, e2, -, -, e5⟩ := hT
  -- foams of degree `-2` from `Y` to `X` vanish
  have hYX : ∀ c ∈ cellsDeg x Y X (-2), c ∈ foamIdeal x Y X := by
    intro c hc
    have e : c = c * Q * P - c * (Q * P - 1) := by noncomm_ring
    rw [e]
    exact sub_mem (mul_mem_ideal_of_mem_cells
      (hvan (cellsDeg_of_eq (mul_mem_cellsDeg hc hQ) (by norm_num))) hP.1)
      (mul_mem_ideal_of_mem_cells' hc.1 f1)
  have hz : q * P' ∈ foamIdeal x Y X :=
    hYX _ (cellsDeg_of_eq (mul_mem_cellsDeg hq hP') (by norm_num))
  set f := Q' * p'
  set g := q' * P'
  have hf : f ∈ cellsDeg x X Y 0 := cellsDeg_of_eq (mul_mem_cellsDeg hQ' hp') (by norm_num)
  have hg : g ∈ cellsDeg x Y X 0 := cellsDeg_of_eq (mul_mem_cellsDeg hq' hP') (by norm_num)
  have hf' : Q * p ∈ cellsDeg x X Y 0 := cellsDeg_of_eq (mul_mem_cellsDeg hQ hp) (by norm_num)
  have hg' : q * P ∈ cellsDeg x Y X 0 := cellsDeg_of_eq (mul_mem_cellsDeg hq hP) (by norm_num)
  have hfg : f * g - 1 ∈ foamIdeal x X X := by
    have e : f * g - 1 = Q' * (p * q + p' * q' - 1) * P' - Q' * p * (q * P') + (Q' * P' - 1) := by
      simp only [f, g]
      noncomm_ring
    rw [e]
    exact add_mem (sub_mem
      (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hQ'.1 e5) hP'.1)
      (mul_mem_ideal_of_mem_cells' (mul_mem_cells hQ'.1 hp.1) hz)) f2
  have hgf' : q * P * (Q * p) - 1 ∈ foamIdeal x Y Y := by
    have e : q * P * (Q * p) - 1 =
        q * (P * Q + P' * Q' - 1) * p - q * P' * (Q' * p) + (q * p - 1) := by noncomm_ring
    rw [e]
    exact add_mem (sub_mem
      (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hq.1 f5) hp.1)
      (mul_mem_ideal_of_mem_cells hz (mul_mem_cells hQ'.1 hp.1))) e1
  obtain ⟨k, hk⟩ := hY.1 (g * (Q * p)) (cellsDeg_of_eq (mul_mem_cellsDeg hg hf') (by norm_num))
  obtain ⟨l, hl⟩ := hY.1 (q * P * f) (cellsDeg_of_eq (mul_mem_cellsDeg hg' hf) (by norm_num))
  obtain ⟨n, hn⟩ := hY.1 (g * f) (cellsDeg_of_eq (mul_mem_cellsDeg hg hf) (by norm_num))
  have hlk : (l * k) • (1 : Cell m) - 1 ∈ foamIdeal x Y Y := by
    have e : (l * k) • (1 : Cell m) - 1 = q * P * (f * g - 1) * (Q * p) + (q * P * (Q * p) - 1) -
        q * P * f * (g * (Q * p) - k • 1) - k • (q * P * f - l • 1) := by
      simp only [mul_sub, sub_mul, mul_one, mul_smul_comm, smul_sub, smul_smul, mul_comm k l,
        mul_assoc]
      abel
    rw [e]
    exact sub_mem (sub_mem (add_mem (mul_mem_ideal_of_mem_cells
      (mul_mem_ideal_of_mem_cells' hg'.1 hfg) hf'.1) hgf')
      (mul_mem_ideal_of_mem_cells' (mul_mem_cells hg'.1 hf.1) hk)) (Submodule.smul_mem _ _ hl)
  have hln : l • (1 : Cell m) - (l * n) • 1 ∈ foamIdeal x Y Y := by
    have e : l • (1 : Cell m) - (l * n) • 1 = q * P * f * (g * f - n • 1) -
        q * P * (f * g - 1) * f - (q * P * f - l • 1) + n • (q * P * f - l • 1) := by
      simp only [mul_sub, sub_mul, mul_one, mul_smul_comm, smul_sub, smul_smul, mul_comm n l,
        mul_assoc]
      abel
    rw [e]
    exact add_mem (sub_mem (sub_mem (mul_mem_ideal_of_mem_cells' (mul_mem_cells hg'.1 hf.1) hn)
      (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hg'.1 hfg) hf.1)) hl)
      (Submodule.smul_mem _ _ hl)
  refine ⟨f, hf, g, hg, hfg, ?_⟩
  have e : g * f - 1 = (g * f - n • 1) - k • (l • (1 : Cell m) - (l * n) • 1) +
      ((l * k) • 1 - 1) - n • ((l * k) • (1 : Cell m) - 1) := by
    simp only [smul_sub, smul_smul, show k * l = l * k from mul_comm k l,
      show k * (l * n) = n * (l * k) by ring]
    abel
  rw [e]
  exact sub_mem (add_mem (sub_mem hn (Submodule.smul_mem _ _ hln)) hlk)
    (Submodule.smul_mem _ _ hlk)

end FoamCat.Sl2
