/-
The tetrahedra of a bridge are distinct.
-/
import Canon.Lemmas.FurtherTheory.ThreeDIndex.Layered
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.Lemmas.ThreeDIndex.LiftTorsor

/-!
# The tetrahedra of a bridge are distinct

A side of a lift is glued to one side of one lift only.  So when the first triangulation of a
layering belongs to tetrahedra outside the layering, as it does in a bridge, where these are solid
and the layered ones flat, no tetrahedron is laid twice.

## Main results

* `FurtherTheory.isGluedSide_symm`, `FurtherTheory.eq_of_isGluedSide`: gluing pairs the sides.
* `FurtherTheory.nodup_of_isBridge`: a bridge has no tetrahedron twice.
-/

noncomputable section

open Set
open scoped Manifold
open Hyperbolic TuraevViro TuraevViro.GluedTetrahedra

namespace FurtherTheory

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {v : T.Lift S → Fin 4 → OnePoint ℂ}

/-- Gluing of lifts is mutual. -/
theorem isGluedSide_symm {s t : T.Lift S × Fin 4} (h : IsGluedSide v s t) :
    IsGluedSide v t s := by
  obtain ⟨L, b⟩ := s
  obtain ⟨L', b'⟩ := t
  obtain ⟨⟨ht, hmap⟩, hb, hv⟩ := h
  have e : T.neighbourSide L.tet b = (L'.tet, b') := Prod.ext ht.symm hb
  have e' : T.neighbourSide L'.tet b' = (L.tet, b) := by
    have := T.neighbourSide_neighbourSide L.tet b
    rwa [e] at this
  have hp : T.gluingPerm L'.tet b' = (T.gluingPerm L.tet b).symm := by
    have := T.gluingPerm_neighbourSide L.tet b
    rwa [e] at this
  refine ⟨⟨(congrArg Prod.fst e').symm, fun x y hx hy => ?_⟩, congrArg Prod.snd e', hv.symm⟩
  rw [hp, Equiv.symm_symm] at hy
  refine (hmap y x ?_ ?_).symm
  · rw [hy, Function.comp_apply, T.gluingPerm_apply_self, e]
    exact hx
  · rw [hy]
    funext i
    simp

/-- A side is glued to one side only. -/
theorem eq_of_isGluedSide {s t t' : T.Lift S × Fin 4} (h : IsGluedSide v s t)
    (h' : IsGluedSide v s t') : t = t' := by
  obtain ⟨L, b⟩ := s
  obtain ⟨K, c⟩ := t
  obtain ⟨K', c'⟩ := t'
  obtain ⟨⟨ht, hm⟩, hc, -⟩ := h
  obtain ⟨⟨ht', hm'⟩, hc', -⟩ := h'
  obtain rfl : c = c' := hc.symm.trans hc'
  let f : Fin 4 → ℝ := fun i => if i = b then 0 else 1 / 3
  have hf : f ∈ puncturedTetrahedron := by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · simp only [f]; split_ifs <;> norm_num
    · fin_cases b <;> simp [f, Fin.sum_univ_four] <;> norm_num
    · simp only [f]; split_ifs <;> norm_num
  have hg : f ∘ (T.gluingPerm L.tet b).symm ∈ puncturedTetrahedron :=
    ⟨⟨fun i => hf.1.1 _, (Equiv.sum_comp (T.gluingPerm L.tet b).symm f).trans hf.1.2⟩,
      fun i => hf.2 _⟩
  obtain ⟨γ, ⟨hγ, hγx⟩, -⟩ := K.existsUnique_deck K' (ht'.trans ht.symm)
  have h1 : γ = 1 := by
    refine S.free γ hγ (K.map ⟨_, hg⟩) ?_
    rw [← hγx, hm ⟨f, hf⟩ ⟨_, hg⟩ (if_pos rfl) rfl, hm' ⟨f, hf⟩ ⟨_, hg⟩ (if_pos rfl) rfl]
  have hK : K' = K := by
    obtain ⟨t, m, hm₀⟩ := K
    obtain ⟨t', m', hm₀'⟩ := K'
    obtain rfl : t' = t := ht'.trans ht.symm
    congr 1
    ext1 x
    simpa [h1] using hγx x
  rw [hK]

/-- No side is glued to itself. -/
theorem not_isGluedSide_self (s : T.Lift S × Fin 4) : ¬IsGluedSide v s s := fun h =>
  T.neighbourSide_ne s.1.tet s.2 (Prod.ext h.1.1.symm h.2.1)

/-- In a layering that starts from sides of tetrahedra `I` outside it and continues tetrahedra `W`
laid before, all tetrahedra are new and distinct. -/
theorem nodup_of_isLayered {F : Set (OnePoint ℂ)} {X Y : Set (T.Lift S × Fin 4)}
    {l : List (T.Lift S)} (h : IsLayered v F X l Y) (I : Set (T.Lift S)) :
    ∀ W : Set (T.Lift S), (∀ L ∈ l, L ∉ I) → (∀ s ∈ X, s.1 ∈ W ∪ I) →
      (∀ K ∈ W, ∀ c, (K, c) ∈ X ∨ ∀ x, IsGluedSide v x (K, c) → x ∉ X ∧ x.1 ∈ W ∪ I) →
      l.Nodup ∧ ∀ L ∈ l, L ∉ W := by
  induction h with
  | nil => simp
  | @cons X Y L l s s' a a' hX hs hs' hne hg hg' _ ih =>
    intro W hI hown hinv
    have hW : L ∉ W := fun hL => by
      rcases hinv L hL a with h | h
      · exact not_isGluedSide_self _ ((hX.2.1 hs h hg.2.2) ▸ hg)
      · exact (h s hg).1 hs
    have hL : L ∉ W ∪ I := fun h => h.elim hW (hI L List.mem_cons_self)
    have hx : ∀ x : T.Lift S × Fin 4, x.1 ∈ W ∪ I → x.1 ≠ L := fun x hx e => hL (e ▸ hx)
    have key : ∀ x : T.Lift S × Fin 4, x.1 ∈ W ∪ I → x.1 ∈ insert L W ∪ I := fun x h =>
      h.imp_left (mem_insert_of_mem L)
    obtain ⟨hl, hnew⟩ := ih (insert L W) (fun K hK => hI K (List.mem_cons_of_mem _ hK))
      (fun x h => h.elim (fun h => key x (hown x h.1)) fun h => .inl (.inl h.1)) fun K hK c => by
      rcases hK with rfl | hK
      · by_cases hc : c = a
        · subst hc
          refine Or.inr fun x h => ?_
          obtain rfl := eq_of_isGluedSide (isGluedSide_symm h) (isGluedSide_symm hg)
          exact ⟨fun h => h.elim (fun h => h.2 (.inl rfl)) fun h => hx x (hown x hs) h.1,
            key x (hown x hs)⟩
        by_cases hc' : c = a'
        · subst hc'
          refine Or.inr fun x h => ?_
          obtain rfl := eq_of_isGluedSide (isGluedSide_symm h) (isGluedSide_symm hg')
          exact ⟨fun h => h.elim (fun h => h.2 (.inr rfl)) fun h => hx x (hown x hs') h.1,
            key x (hown x hs')⟩
        exact Or.inl (Or.inr ⟨rfl, hc, hc'⟩)
      · rcases hinv K hK c with h | h
        · by_cases hc : (K, c) = s ∨ (K, c) = s'
          · refine Or.inr fun x h => ?_
            obtain ⟨d, hd, rfl⟩ : ∃ d, (d = a ∨ d = a') ∧ x = (L, d) := by
              rcases hc with e | e
              · exact ⟨a, .inl rfl, eq_of_isGluedSide (isGluedSide_symm (e ▸ h)) hg⟩
              · exact ⟨a', .inr rfl, eq_of_isGluedSide (isGluedSide_symm (e ▸ h)) hg'⟩
            exact ⟨fun h => h.elim (fun h => hL (hown _ h.1))
              fun h => hd.elim h.2.1 h.2.2, .inl (.inl rfl)⟩
          · exact Or.inl (Or.inl ⟨h, hc⟩)
        · exact Or.inr fun x hxg => ⟨fun h' => h'.elim (fun h' => (h x hxg).1 h'.1)
            fun h' => hx x (h x hxg).2 h'.1, key x (h x hxg).2⟩
    refine ⟨List.nodup_cons.2 ⟨fun h => hnew L h (mem_insert L W), hl⟩, fun K hK => ?_⟩
    rcases List.mem_cons.1 hK with rfl | hK
    exacts [hW, fun h => hnew K hK (mem_insert_of_mem L h)]

/-- **The tetrahedra of a bridge are distinct.** -/
theorem nodup_of_isBridge {P P' : Set (OnePoint ℂ)} {l : List (T.Lift S)}
    (h : IsBridge v P P' l) : l.Nodup := by
  refine (nodup_of_isLayered h {L | IsPositiveTetrahedron (v L)} ∅
    (fun L hL => not_isPositive_of_mem h hL) (fun s hs => Or.inr hs.1.2) ?_).1
  simp

end FurtherTheory

end
