/-
Directions of the strands of stacked diagrams.
-/
import Canon.Lemmas.FurtherTheory.CylinderValues.SamePicture
import Canon.Lemmas.Tangle.Ribbon.WordReverse

/-!
# Directions of the strands of a diagram

Diagrams of tangles are words of slabs, whose strands have directions.  When two diagrams are
stacked whose numbers of strands fit, the strands can be given other directions that fit too.  The
slabs are directed from below: when a maximum joins two ends with equal directions, they belong to
two arcs of the tangle below, and one of these arcs is reversed.

## Main results

* `TangleB.exists_topWord_reverse`: two neighbouring ends at the top with equal directions get
  opposite directions when one arc is reversed.
* `FurtherNotions.UndirectedTangle.exists_directions`: stacked diagrams can be directed.
-/

open Autonomous.WordCat (Slab Gen IsPath)
open FurtherTheory.CylinderValues (slabPicture length_tgt_eq)
open TangleB.RibbonCat (sig)

namespace TangleB

variable {a c : ℕ}

/-- **Reversing one arc**: if two neighbouring ends at the top have equal directions, then they
belong to different arcs, and reversing the first arc gives them opposite directions. -/
theorem exists_topWord_reverse (T : TangleB a c) {L R : List Bool} {s : Bool}
    (h : T.topWord = L ++ s :: s :: R) : ∃ (σ : Fin a → Bool) (L' R' : List Bool),
      (T.reverse σ fun _ => false).topWord = L' ++ (!s) :: s :: R' ∧ L'.length = L.length ∧
        R'.length = R.length := by
  obtain ⟨M, hM, hmem, hw⟩ := T.exists_list_faceWord_eq_map_snd true
  obtain ⟨ML, M', rfl, rfl, h₁⟩ := List.map_eq_append_iff.1 (hw.symm.trans h)
  obtain ⟨⟨x, _⟩, M', rfl, rfl, h₂⟩ := List.map_eq_cons_iff.1 h₁
  obtain ⟨⟨y, s⟩, MR, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h₂
  change ∃ (σ : Fin a → Bool) (L' R' : List Bool),
    (T.reverse σ fun _ => false).topWord = L' ++ (!s) :: s :: R' ∧ _
  obtain ⟨p, hp⟩ := (hmem x s).1 (by simp)
  obtain ⟨q, hq⟩ := (hmem y s).1 (by simp)
  have hpq : q ≠ p := by
    rintro rfl
    have hxy : x < y :=
      (List.pairwise_cons.1 (List.pairwise_append.1 hM).2.1).1 _ List.mem_cons_self
    exact hxy.ne (congrArg Prod.fst (hp.symm.trans hq))
  let σ : Fin a → Bool := fun i => decide (i = p)
  obtain ⟨N, hN, hmem', hw'⟩ := (T.reverse σ fun _ => false).exists_list_faceWord_eq_map_snd true
  have hfst : N.map Prod.fst = ML.map Prod.fst ++ x :: y :: MR.map Prod.fst := by
    refine (list_eq_of_pairwise_lt (List.pairwise_map.2 hN) (List.pairwise_map.2 hM)
      fun z => ?_).trans List.map_append
    have e : ∀ {S : TangleB a c} {K : List (ℝ × Bool)} (_ : ∀ x b, (x, b) ∈ K ↔
        ∃ i, S.arc i (if b = true then 0 else 1) = (x, 0, if true = true then S.height else 0)),
        z ∈ K.map Prod.fst ↔ ∃ i, S.arc i 0 = (z, 0, S.height) ∨ S.arc i 1 = (z, 0, S.height) :=
      fun {S K} hK => by
        have e' : z ∈ K.map Prod.fst ↔ (z, true) ∈ K ∨ (z, false) ∈ K := by simp [or_comm]
        rw [e', hK, hK, exists_or]
        simp
    rw [e hmem', e hmem]
    exact T.exists_arc_reverse_iff σ _ (z, 0, T.height)
  have huniq : ∀ {z b b'}, (z, b) ∈ N → (z, b') ∈ N → b = b' := fun {z b b'} h h' =>
    congrArg Prod.snd (List.inj_on_of_nodup_map
      (List.nodup_iff_pairwise_ne.2 ((List.pairwise_map.2 hN).imp ne_of_lt)) h h' rfl)
  obtain ⟨NL, N', rfl, hL, h₁⟩ := List.map_eq_append_iff.1 hfst
  obtain ⟨⟨x', b⟩, N', rfl, hx, h₂⟩ := List.map_eq_cons_iff.1 h₁
  obtain ⟨⟨y', b'⟩, NR, rfl, hy, hR⟩ := List.map_eq_cons_iff.1 h₂
  obtain rfl : x' = x := hx
  obtain rfl : y' = y := hy
  obtain rfl : b = !s := huniq (z := x') (by simp) ((hmem' _ _).2 ⟨p, by
    rw [reverse_arc]
    refine Eq.trans ?_ hp
    cases s <;> simp [σ, revParam]⟩)
  obtain rfl : b' = s := huniq (z := y') (by simp) ((hmem' _ _).2 ⟨q, by
    rw [reverse_arc]
    refine Eq.trans ?_ hq
    simp [σ, revParam, hpq]⟩)
  refine ⟨σ, NL.map Prod.snd, NR.map Prod.snd, hw'.trans (by simp), ?_, ?_⟩
  · simpa using congrArg List.length hL
  · simpa using congrArg List.length hR

end TangleB

namespace FurtherNotions.UndirectedTangle

variable {u v v' w w' : List Bool} {W W' : List (Slab sig)}

/-- Slabs with the same pieces on the same strands have the same pictures. -/
theorem map_slabPicture_eq (h : IsPath v W w) (h' : IsPath v' W' w') (hv : v.length = v'.length)
    (e : Skein.Biangle.ofSlabs true W = Skein.Biangle.ofSlabs true W') :
    W.map slabPicture = W'.map slabPicture := by
  induction W generalizing W' v v' with
  | nil =>
    cases W' with
    | nil => rfl
    | cons x' W' => simp at e
  | cons x W ih =>
    cases W' with
    | nil => simp at e
    | cons x' W' =>
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, h'⟩ := h'
      rw [Skein.Biangle.ofSlabs_cons, Skein.Biangle.ofSlabs_cons, List.cons.injEq] at e
      have hx : slabPicture x = slabPicture x' := by
        obtain ⟨l, g, r⟩ := x
        obtain ⟨l', g', r'⟩ := x'
        obtain ⟨e₁, e₂⟩ : l.length = l'.length ∧
            Skein.Biangle.ofGen true g = Skein.Biangle.ofGen true g' := by
          simpa [Skein.Biangle.ofSlab] using e.1
        rw [slabPicture, slabPicture]
        rcases g with ⟨_ | _, s, t⟩ | s | s <;> rcases g' with ⟨_ | _, s', t'⟩ | s' | s' <;>
          simp_all [Skein.Biangle.ofGen, Slab.src, Gen.dom]
      rw [List.map_cons, List.map_cons, hx, ih h h' (length_tgt_eq hx) e.2]

/-- Words of slabs with the same pictures lead to as many strands. -/
theorem length_eq_of_map_eq (h : IsPath v W w) (h' : IsPath v' W' w') (hv : v.length = v'.length)
    (e : W.map slabPicture = W'.map slabPicture) : w.length = w'.length := by
  induction W generalizing W' v v' with
  | nil =>
    obtain rfl := List.map_eq_nil_iff.1 e.symm
    obtain rfl : v = w := h
    obtain rfl : v' = w' := h'
    exact hv
  | cons x W ih =>
    obtain ⟨x', W', rfl, hx, e⟩ := List.map_eq_cons_iff.1 e.symm
    exact ih h.2 h'.2 (length_tgt_eq hx.symm) e.symm

/-- Two neighbouring ends at the top can be given opposite directions. -/
theorem exists_opposite {L R : List Bool} {s t : Bool} (h : IsPath v W (L ++ s :: t :: R)) :
    ∃ (v' L' R' : List Bool) (s' : Bool) (W' : List (Slab sig)),
      IsPath v' W' (L' ++ (!s') :: s' :: R') ∧ W'.map slabPicture = W.map slabPicture ∧
        v'.length = v.length ∧ L'.length = L.length ∧ R'.length = R.length := by
  by_cases hst : s = t
  · subst hst
    obtain ⟨a, c, T, -, -, hT, hW⟩ := TangleB.exists_isMorseWord_of_isPath W h
    obtain ⟨σ, L', R', e, hL, hR⟩ := T.toTangleB.exists_topWord_reverse hT.2
    obtain ⟨W', hW', e'⟩ := hW.exists_reverse σ fun _ => false
    have hl := (hW.length_botWord_reverse σ fun _ => false).trans (congrArg List.length hT.1)
    have hp := hW'.isPath
    rw [e] at hp
    exact ⟨_, L', R', s, W', hp, map_slabPicture_eq hp h hl (e' true), hl, hL, hR⟩
  · obtain rfl : s = !t := by cases s <;> cases t <;> simp_all
    exact ⟨v, L, R, t, W, h, rfl, rfl, rfl, rfl⟩

/-- A slab can be put on top of a diagram when its number of strands fits. -/
theorem exists_src_eq (h : IsPath u W v) {x : Slab sig} (hx : v.length = x.src.length) :
    ∃ (u' : List Bool) (W' : List (Slab sig)) (x' : Slab sig), IsPath u' W' x'.src ∧
      W'.map slabPicture = W.map slabPicture ∧ slabPicture x' = slabPicture x ∧
        u'.length = u.length := by
  obtain ⟨l, g, r⟩ := x
  obtain ⟨L, M, R, rfl, hL, hM, hR⟩ : ∃ L M R : List Bool, v = L ++ (M ++ R) ∧
      L.length = l.length ∧ M.length = g.dom.length ∧ R.length = r.length := by
    have hx : v.length = l.length + (g.dom.length + r.length) := by simpa [Slab.src] using hx
    exact ⟨v.take l.length, (v.drop l.length).take g.dom.length,
      (v.drop l.length).drop g.dom.length, by simp, by simp; omega, by simp; omega, by simp; omega⟩
  rcases g with ⟨p, s, t⟩ | s | s
  · obtain ⟨s', t', rfl⟩ := List.length_eq_two.1 hM
    exact ⟨u, W, ⟨L, .box (p, s', t'), R⟩, h, rfl, by simp [slabPicture, hL, hR], rfl⟩
  · obtain rfl := List.length_eq_zero_iff.1 hM
    exact ⟨u, W, ⟨L, .cup s, R⟩, h, rfl, by simp [slabPicture, hL, hR], rfl⟩
  · obtain ⟨s', t', rfl⟩ := List.length_eq_two.1 hM
    obtain ⟨u', L', R', s', W', hW', e, hu, hL', hR'⟩ := exists_opposite (R := R) h
    exact ⟨u', W', ⟨L', .cap s', R'⟩, hW', e, by simp [slabPicture, hL, hR, hL', hR'], hu⟩

/-- **Stacked diagrams can be directed** when their numbers of strands fit. -/
theorem exists_directions (h : IsPath u W v) (h' : IsPath v' W' w') (hv : v.length = v'.length) :
    ∃ (u₁ w₁ : List Bool) (V : List (Slab sig)), IsPath u₁ V w₁ ∧
      V.map slabPicture = (W ++ W').map slabPicture ∧ u₁.length = u.length ∧
        w₁.length = w'.length := by
  induction W' generalizing u v v' W with
  | nil =>
    obtain rfl : v' = w' := h'
    exact ⟨u, v, W, h, by simp, rfl, hv⟩
  | cons x W' ih =>
    obtain ⟨rfl, h'⟩ := h'
    obtain ⟨u', W₁, x', h₁, e, hx, hu⟩ := exists_src_eq h hv
    obtain ⟨u₁, w₁, V, hV, e', hu', hw⟩ := ih (W := W₁ ++ [x']) (h₁.append ⟨rfl, rfl⟩) h'
      (length_tgt_eq hx)
    exact ⟨u₁, w₁, V, hV, by simp [e', e, hx], hu'.trans hu, hw⟩

end FurtherNotions.UndirectedTangle
