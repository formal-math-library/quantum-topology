/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.FlatSheet
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Reaches
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.SwapRow

/-!
# Rows with another diagonal

Two neighbours in a row that move the front and then the back of the line across a strip are
replaced by neighbours that move the back first.  The state sum stays the same.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.Reaches.swap`: another diagonal.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum RibbonGraphB
open FieldTheoryResults.DeltaSurface (sideMiddlePoint sideMiddlePoint_apply)
open FurtherTheorems.GraphHQFT (Region Slant tetraSide IsRows)

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.IsRows

variable {J H : Type*} {row : H → List (Bool × (Bool → J))} {h : H}
  {l l' : List (Bool × (Bool → J))} {i j : Bool → J}

/-- Rows with another diagonal have the same triangles. -/
theorem exists_mem_swap_iff [DecidableEq H] (e : row h = l ++ (true, i) :: (false, j) :: l')
    {h' : H} {c : Bool → J} : (∃ t ∈ update row h (l ++ (false, i) :: (true, j) :: l') h', t.2 = c) ↔
      ∃ t ∈ row h', t.2 = c := by
  rcases eq_or_ne h' h with rfl | hh
  · simp only [update_self, e, List.mem_append, List.mem_cons, or_and_right, exists_or,
      exists_eq_left]
  · rw [update_of_ne hh]

/-- Rows with another diagonal have no triangle twice. -/
theorem swap [DecidableEq H] (hr : IsRows row) (e : row h = l ++ (true, i) :: (false, j) :: l') :
    IsRows (update row h (l ++ (false, i) :: (true, j) :: l')) where
  nodup h' := by
    rcases eq_or_ne h' h with rfl | hh
    · have := hr.nodup h'
      rw [e] at this
      rw [update_self]
      simpa using this
    · rw [update_of_ne hh]
      exact hr.nodup h'
  ne hh t ht t' ht' o o' := by
    obtain ⟨s, hs, es⟩ := (exists_mem_swap_iff e).1 ⟨t, ht, rfl⟩
    obtain ⟨s', hs', es'⟩ := (exists_mem_swap_iff e).1 ⟨t', ht', rfl⟩
    rw [← es, ← es']
    exact hr.ne hh s hs s' hs' o o'

/-- A row has no triangle twice. -/
theorem nodup_append (hr : IsRows row) (e : row h = l ++ (true, i) :: (false, j) :: l') :
    [i true, i false, j true, j false].Nodup ∧ ∀ t, t ∈ l ∨ t ∈ l' → ∀ o, t.2 o ∉
      [i true, i false, j true, j false] := by
  have := hr.nodup h
  rw [e, List.flatMap_append, List.flatMap_cons, List.flatMap_cons,
    ← List.append_assoc [_, _]] at this
  obtain ⟨-, h₁, h₂⟩ := List.nodup_append.1 this
  obtain ⟨h₃, -, h₄⟩ := List.nodup_append.1 h₁
  refine ⟨h₃, fun t ht o ho => ?_⟩
  have hm : t.2 o ∈ [t.2 true, t.2 false] := by cases o <;> simp
  rcases ht with ht | ht
  · exact h₂ _ (List.mem_flatMap.2 ⟨t, ht, hm⟩) _ (List.mem_append_left _ ho) rfl
  · exact h₄ _ ho _ (List.mem_flatMap.2 ⟨t, ht, hm⟩) rfl

/-- A map with other values at the exchanged triangles. -/
theorem update_swap [DecidableEq J] {A : Type*} (f : J → A) (u v : Bool → A)
    (hd : [i true, i false, j true, j false].Nodup) :
    let f' := update (update (update (update f (i true) (u true)) (j true) (v true)) (i false)
      (u false)) (j false) (v false)
    (∀ o, f' (i o) = u o) ∧ (∀ o, f' (j o) = v o) ∧
      ∀ a ∉ [i true, i false, j true, j false], f' a = f a := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hd
  obtain ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅⟩, h₆, -⟩ := hd
  refine ⟨fun o => ?_, fun o => ?_, fun a ha => ?_⟩
  · cases o <;> simp [*]
  · cases o <;> simp [*, Ne.symm h₄]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    simp [ha]

end FurtherTheorems.GraphHQFT.IsRows

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {G : Type w'} [Group G] {γ : Grading G C}
  {R : Reps k γ} {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {g : C(↥Γ.supportᶜ, X)} [Nonempty R.Label] {K : (Γ.Leg → List (Step R.Label)) → k}
  {z : (∀ q, Path (g q) x) → k} {m : Γ.Leg → List Bool}
  [DecidableEq Γ.Leg] {l : Γ.Leg} {Y Y' : List Bool}

omit [DecidableEq Γ.Leg] in
/-- The sheets on both sides of a strip meet behind it and in front. -/
theorem sheet_outward_eq (h : Fin Γ.arcs × Bool) (o o' : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (z : Bool) : sheet (h, o) (s, outward z) = sheet (h, o') (s, outward z) := by
  rw [sheet_outward, sheet_outward]
  exact block_zero_eq h o o' (p := (s, outward z)) ⟨hs, outward_mem z⟩

/-- **Another diagonal.** -/
theorem Reaches.swap (hγ : γ.IsGFusion k) (hd : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hK : IsRowWeight R K) (h : Reaches φ g K z (update m l (Y ++ true :: false :: Y'))) :
    Reaches φ g K z (update m l (Y ++ false :: true :: Y')) := by
  classical
  obtain ⟨J, tri, row, hm, hp, hr, hs, H⟩ := h
  have e := hm l
  rw [update_self] at e
  obtain ⟨L, L₁, e₁, rfl, e₂⟩ := List.map_eq_append_iff.1 e
  obtain ⟨⟨_, i⟩, L₂, rfl, rfl, e₃⟩ := List.map_eq_cons_iff.1 e₂
  obtain ⟨⟨_, j⟩, L', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e₃
  obtain ⟨hd₁, hd₂⟩ := hr.nodup_append e₁
  have hp' := hp l
  rw [e₁, isPlaced_append] at hp'
  obtain ⟨⟨b, f⟩, hL, f', (hf : f' ∈ Ico 0 f), hi, b', (hb : b' ∈ Ico 0 b), hj, hL'⟩ := hp'
  obtain ⟨-, (h₃ : b ≤ 1), (h₄ : f ≤ 1)⟩ := hL.mem ⟨by constructor <;> norm_num, le_rfl⟩
  let flat (o : Bool) := flatQuad (l.tip, !o) hb h₃ hf h₄
  have hF (o : Bool) (η : ∀ q, Path (g q) x) :=
    isFlatOn_flatQuad (η := η) (l.tip, !o) hb h₃ hf h₄ (hi o) (hj o)
  let tri' : J → C(stdSimplex ℝ (Fin 3), W.W) :=
    update (update (update (update tri (i true) ((flat true).comp (tetraSide 2)))
      (j true) ((flat true).comp (tetraSide 0))) (i false) ((flat false).comp (tetraSide 2)))
      (j false) ((flat false).comp (tetraSide 0))
  obtain ⟨hi', hj', ho⟩ := IsRows.update_swap tri (fun o => (flat o).comp (tetraSide 2))
    (fun o => (flat o).comp (tetraSide 0)) hd₁
  have hc {h : Fin Γ.arcs × Bool} {p p' : ℝ × ℝ} {r : List (Bool × (Bool → J))}
      (hp : IsPlaced tri h p' r p) (hr : ∀ t ∈ r, ∀ o, t.2 o ∉ [i true, i false, j true, j false]) :
      IsPlaced tri' h p' r p := by
    have := hp.map (f := id) fun t ht o => ho _ (hr t ht o)
    simpa using this
  refine ⟨J, tri', update row l (L ++ (false, i) :: (true, j) :: L'), fun l' => ?_, fun l' => ?_,
    hr.swap e₁, fun a => ?_, fun η => ⟨?_, fun l' t ht o => ?_, ?_⟩⟩
  · rcases eq_or_ne l' l with rfl | hl
    · simp
    · rw [update_of_ne hl, hm, update_of_ne hl, update_of_ne hl]
  · rcases eq_or_ne l' l with rfl | hl
    · rw [update_self, isPlaced_append]
      refine ⟨(b, f), hc hL fun t ht => hd₂ t (.inl ht), b', hb, fun o q => ?_, f', hf,
        fun o q => ?_, hc hL' fun t ht => hd₂ t (.inr ht)⟩
      · exact (DFunLike.congr_fun (hi' o) q).trans ((flatQuad_tetraSide _ hb h₃ hf h₄ 2 q).trans
          (congrArg _ (Finset.sum_congr rfl fun a _ => by fin_cases a <;> rfl)))
      · exact (DFunLike.congr_fun (hj' o) q).trans ((flatQuad_tetraSide _ hb h₃ hf h₄ 0 q).trans
          (congrArg _ (Finset.sum_congr rfl fun a _ => by fin_cases a <;> rfl)))
    · rw [update_of_ne hl]
      refine hc (hp l') fun t ht o h => ?_
      have h₁ := hr.ne hl t ht (true, i) (by simp [e₁]) o
      have h₂ := hr.ne hl t ht (false, j) (by simp [e₁]) o
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h
      exacts [h₁ _ h, h₁ _ h, h₂ _ h, h₂ _ h]
  · obtain ⟨l', t, ht, o, rfl⟩ := hs a
    obtain ⟨t', ht', e⟩ := (IsRows.exists_mem_swap_iff e₁).2 ⟨t, ht, rfl⟩
    exact ⟨l', t', ht', o, congrFun e o⟩
  · exact Region.isRegular_swapRow (H η).1 hr e₁ fun o => hF o η
  · obtain ⟨t', ht', e⟩ := (IsRows.exists_mem_swap_iff e₁).1 ⟨t, ht, rfl⟩
    rw [← e]
    exact Region.isOutgoing_swapRow (H η).1 hr e₁ (fun o => hF o η) (H η).2.1 l' t' ht' o
  · refine (Region.sum_swapRow (H η).1 hγ hd hK hr e₁ (fun o => hF o η) (H η).2.1 ?_ ?_
      fun t ht o => ?_).trans (H η).2.2
    · refine (hi true _).trans (Eq.trans ?_ (hi false _).symm)
      have e : ∑ a, sideMiddlePoint 0 a • ![(b, outward false), (f', outward true),
          (f, outward true)] a = (2⁻¹ * (f' + f), outward true) := by
        ext <;> simp [sideMiddlePoint_apply, Fin.sum_univ_three, outward] <;> ring
      exact (congrArg _ e).trans ((sheet_outward_eq _ _ _
        ⟨by linarith [hf.1, hf.2], by linarith [hf.2]⟩ true).trans (congrArg _ e.symm))
    · refine (hj true _).trans (Eq.trans ?_ (hj false _).symm)
      have e : ∑ a, sideMiddlePoint 2 a • ![(b, outward false), (b', outward false),
          (f', outward true)] a = (2⁻¹ * (b + b'), outward false) := by
        ext <;> simp [sideMiddlePoint_apply, Fin.sum_univ_three, outward] <;> ring
      exact (congrArg _ e).trans ((sheet_outward_eq _ _ _
        ⟨by linarith [hb.1, hb.2], by linarith [hb.2]⟩ false).trans (congrArg _ e.symm))
    · have := hp l
      rw [e₁] at this
      exact this.side_eq ht o

end FurtherTheory.GraphHQFT.RibbonGraph

end
