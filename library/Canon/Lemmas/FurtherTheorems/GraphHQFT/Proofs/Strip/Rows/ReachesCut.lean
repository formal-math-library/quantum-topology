/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.CutRow
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Isotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.ReachesSwap

/-!
# Rows with one more triangle

A triangle of a row is cut in halves, on both sides of its strip.  The state sum stays the same.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.Reaches.cut`: one more triangle.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum RibbonGraphB
open FieldTheoryResults.DeltaSurface (sideMiddlePoint sideMiddlePoint_apply)
open FurtherTheorems.GraphHQFT (Region IsRows cutRow cutSide half keep keep_of_notMem)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- The corners of a triangle between two lines across a strip, from the line with the ends `b`
behind and `f` in front to that with the end `s` instead of one of them. -/
def rowCorner (b s f : ℝ) (front : Bool) : Fin 3 → ℝ × ℝ :=
  ![(b, outward false), (s, outward front), (f, outward true)]

section Triangle

variable {b s f : ℝ} {front : Bool}

theorem sum_rowCorner (q : stdSimplex ℝ (Fin 3)) : ∑ i, q i • rowCorner b s f front i =
    (q 0 * b + q 1 * s + q 2 * f, bif front then 1 - 2 * q 0 else 2 * q 2 - 1) := by
  have h := q.2.2
  rw [Fin.sum_univ_three] at h
  cases front <;> ext <;> simp [rowCorner, Fin.sum_univ_three, outward] <;> linarith!

theorem sum_rowCorner_mem (hs : s ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hf : f ∈ Icc (0 : ℝ) 1) (q : stdSimplex ℝ (Fin 3)) :
    ∑ i, q i • rowCorner b s f front i ∈ stripBox := by
  refine ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).sum_mem (fun i _ => q.2.1 i) q.2.2
    fun i _ => ?_
  fin_cases i
  exacts [⟨hb, outward_mem false⟩, ⟨hs, outward_mem front⟩, ⟨hf, outward_mem true⟩]

/-- The points of the side in front of the strip or behind it. -/
theorem sum_rowCorner_of_eq_zero {q : stdSimplex ℝ (Fin 3)} (h : q (cutSide front) = 0) :
    ∑ i, q i • rowCorner b s f front i =
      ((∑ i, q i • rowCorner b s f front i).1, outward front) := by
  refine Prod.ext rfl ?_
  rw [sum_rowCorner]
  cases front
  · show 2 * q 2 - 1 = _
    rw [show q 2 = 0 from h]
    norm_num [outward]
  · show 1 - 2 * q 0 = _
    rw [show q 0 = 0 from h]
    norm_num [outward]

/-- The coordinates in the triangle. -/
theorem sum_rowCorner_inj (h : s < bif front then f else b) {q q' : stdSimplex ℝ (Fin 3)}
    (e : ∑ i, q i • rowCorner b s f front i = ∑ i, q' i • rowCorner b s f front i) : q = q' := by
  have h₁ := q.2.2
  have h₂ := q'.2.2
  rw [Fin.sum_univ_three] at h₁ h₂
  rw [sum_rowCorner, sum_rowCorner, Prod.ext_iff] at e
  obtain ⟨e₁, e₂⟩ := e
  have key : q 0 = q' 0 ∧ q 1 = q' 1 := by
    cases front <;> dsimp only [cond_true, cond_false] at h e₁ e₂
    · have h₃ : q 2 = q' 2 := by linarith
      have h₄ : (q 1 - q' 1) * (b - s) = 0 := by
        linear_combination -e₁ + b * (h₁ - h₂) + (f - b) * h₃
      have h₅ := (mul_eq_zero.1 h₄).resolve_right (sub_pos.2 h).ne'
      exact ⟨by linarith!, by linarith!⟩
    · have h₃ : q 0 = q' 0 := by linarith
      have h₄ : (q 1 - q' 1) * (f - s) = 0 := by
        linear_combination -e₁ + f * (h₁ - h₂) + (b - f) * h₃
      exact ⟨h₃, sub_eq_zero.1 ((mul_eq_zero.1 h₄).resolve_right (sub_pos.2 h).ne')⟩
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  exacts [key.1, key.2, by linarith! [key.1, key.2]]

/-- The first half of a triangle. -/
theorem sum_half_first (q : stdSimplex ℝ (Fin 3)) :
    ∑ i, half front front q i • rowCorner b s f front i =
      ∑ i, q i • rowCorner b ((s + bif front then f else b) / 2) f front i := by
  rw [sum_rowCorner, sum_rowCorner]
  cases front
  · show (((q 0 + q 1 / 2) * b + q 1 / 2 * s + q 2 * f, 2 * q 2 - 1) : ℝ × ℝ) = _
    ext <;> simp
    ring
  · show ((q 0 * b + q 1 / 2 * s + (q 1 / 2 + q 2) * f, 1 - 2 * q 0) : ℝ × ℝ) = _
    ext <;> simp
    ring

/-- The second half of a triangle. -/
theorem sum_half_second (q : stdSimplex ℝ (Fin 3)) :
    ∑ i, half front (!front) q i • rowCorner b s f front i =
      ∑ i, q i • rowCorner (bif front then b else (s + b) / 2) s (bif front then (s + f) / 2 else f)
        front i := by
  rw [sum_rowCorner, sum_rowCorner]
  cases front
  · show ((q 0 / 2 * b + (q 0 / 2 + q 1) * s + q 2 * f, 2 * q 2 - 1) : ℝ × ℝ) = _
    ext <;> simp
    ring
  · show ((q 0 * b + (q 1 + q 2 / 2) * s + q 2 / 2 * f, 1 - 2 * q 0) : ℝ × ℝ) = _
    ext <;> simp
    ring

end Triangle

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {G : Type w'} [Group G] {γ : Grading G C}
  {R : Reps k γ} {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {g : C(↥Γ.supportᶜ, X)} [Nonempty R.Label] {K : (Γ.Leg → List (Step R.Label)) → k}
  {z : (∀ q, Path (g q) x) → k} {m : Γ.Leg → List Bool}
  [DecidableEq Γ.Leg] {l : Γ.Leg} {Y Y' : List Bool}

/-- **One more triangle.** -/
theorem Reaches.cut (hγ : γ.IsGFusion k) (hd : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hK : IsRowWeight R K) {front : Bool}
    (h : Reaches φ g K z (update m l (Y ++ front :: Y'))) :
    Reaches φ g K z (update m l (Y ++ front :: front :: Y')) := by
  obtain ⟨J, tri, row, hm, hp, hr, hs, H⟩ := h
  have e := hm l
  rw [update_self] at e
  obtain ⟨L, L₁, e₁, rfl, e₂⟩ := List.map_eq_append_iff.1 e
  obtain ⟨⟨front, c⟩, L', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e₂
  dsimp only at hm e e₁ e₂ ⊢
  have hp' := hp l
  rw [e₁, isPlaced_append] at hp'
  obtain ⟨⟨b, f⟩, hL, s, (hs' : s ∈ Ico 0 (bif front then f else b)), hc, hL'⟩ := hp'
  obtain ⟨⟨(h₁ : 0 ≤ b), (h₂ : 0 ≤ f)⟩, (h₃ : b ≤ 1), (h₄ : f ≤ 1)⟩ :=
    hL.mem ⟨by constructor <;> norm_num, le_rfl⟩
  have hc' : ∀ o q, tri (c o) q = sheet (l.tip, !o) (∑ i, q i • rowCorner b s f front i) := hc
  let tri' : {i // i ∉ range c} ⊕ Bool × Bool → C(stdSimplex ℝ (Fin 3), W.W) :=
    Sum.elim (fun i => tri i) fun z => (tri (c z.1)).comp (half front z.2)
  have hbox (q : stdSimplex ℝ (Fin 3)) : ∑ i, q i • rowCorner b s f front i ∈ stripBox :=
    sum_rowCorner_mem ⟨hs'.1, hs'.2.le.trans (by cases front <;> assumption)⟩
      ⟨h₁, h₃⟩ ⟨h₂, h₄⟩ q
  have hpair (η : ∀ q, Path (g q) x) : (Γ.region g η tri).IsPair c front := by
    refine ⟨fun h => ?_, fun q hq => ?_, fun {o o' q q'} h => ?_⟩
    · have := hr.nodup l
      rw [e₁, List.flatMap_append] at this
      simpa [h] using (List.nodup_append.1 this).2.1
    · refine (hc' true q).trans (.trans ?_ (hc' false q).symm)
      rw [sum_rowCorner_of_eq_zero hq]
      exact sheet_outward_eq _ _ _ (hbox q).1 _
    · obtain ⟨e, h⟩ := sheet_cases (hbox q) (hbox q') ((hc' o q).symm.trans (h.trans (hc' o' q')))
      refine sum_rowCorner_inj hs'.2 (Prod.ext ?_ e)
      rcases h with ⟨-, h, -⟩ | ⟨_, h, h', -⟩
      exacts [h, h.trans h'.symm]
  have hmid : tri (c true) (sideMiddlePoint (cutSide front)) ∉ Γ.support := by
    rw [hc', sum_rowCorner_of_eq_zero (by simp [sideMiddlePoint_apply])]
    exact sheet_outward_notMem _ (hbox _).1 _
  refine ⟨_, tri', cutRow c front row l L L', fun l' => ?_, fun l' => ?_,
    FurtherTheorems.GraphHQFT.isRows_cutRow hr e₁, fun a => ?_,
    fun η => ⟨Region.isRegular_cut (H η).1 (hpair η) hmid,
      Region.isOutgoing_cutRow (H η).1 hr e₁ (hpair η) hmid (H η).2.1,
      (Region.sum_cutRow (H η).1 hγ hd hK hr e₁ ((H η).2.1 l (front, c) (by simp [e₁]) true)
        (hpair η) hmid fun t ht o => ?_).trans (H η).2.2⟩⟩
  · rcases eq_or_ne l' l with rfl | hl
    · simp [cutRow, comp_def]
    · rw [cutRow, update_of_ne hl, update_of_ne hl, List.map_map]
      exact (hm l').trans (update_of_ne hl ..)
  · have hk {h : Fin Γ.arcs × Bool} {p p' : ℝ × ℝ} {r : List (Bool × (Bool → J))}
        (hp : IsPlaced tri h p' r p) (hr : ∀ t ∈ r, ∀ o, t.2 o ∉ range c) :
        IsPlaced tri' h p' (r.map fun t => (t.1, fun o => keep c (t.2 o))) p :=
      hp.map fun t ht o => by rw [keep_of_notMem (hr t ht o)]; rfl
    rcases eq_or_ne l' l with rfl | hl
    · rw [cutRow, update_self, isPlaced_append]
      have h₅ := hs'.2
      have h₆ : s < (s + bif front then f else b) / 2 := by linarith
      refine ⟨(b, f), hk hL fun t ht => hr.notMem_range e₁ (.inl ht),
        (s + bif front then f else b) / 2, ⟨by linarith [hs'.1], by linarith⟩,
        fun o q => (hc' o _).trans (congrArg _ (sum_half_first q)), s, ?_,
        fun o q => (hc' o _).trans ((congrArg _ (sum_half_second q)).trans ?_), ?_⟩
      · cases front <;> exact ⟨hs'.1, h₆⟩
      · cases front <;> rfl
      · have := hk hL' fun t ht => hr.notMem_range e₁ (.inr ht)
        cases front <;> exact this
    · rw [cutRow, update_of_ne hl]
      exact hk (hp l') fun t ht => hr.notMem_range_of_ne e₁ hl ht
  · rcases a with ⟨i, hi⟩ | ⟨o, upper⟩
    · obtain ⟨l', t, ht, o, rfl⟩ := hs i
      refine ⟨l', (t.1, fun o => keep c (t.2 o)), ?_, o, keep_of_notMem hi⟩
      rcases eq_or_ne l' l with rfl | hl
      · rw [e₁, List.mem_append, List.mem_cons] at ht
        rw [cutRow, update_self, List.mem_append, List.mem_cons, List.mem_cons]
        rcases ht with ht | rfl | ht
        · exact .inl (List.mem_map_of_mem ht)
        · exact absurd (mem_range_self o) hi
        · exact .inr (.inr (.inr (List.mem_map_of_mem ht)))
      · rw [cutRow, update_of_ne hl]
        exact List.mem_map_of_mem ht
    · refine ⟨l, (front, fun o => .inr (o, upper)), ?_, o, rfl⟩
      rw [cutRow, update_self]
      cases front <;> cases upper <;> simp
  · have := hp l
    rw [e₁] at this
    exact this.side_eq ht o

end FurtherTheory.GraphHQFT.RibbonGraph

end
