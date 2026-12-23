/-
Kirby tangles whose undotted arcs join the ends of each pair.
-/
import Canon.Lemmas.FurtherTheory.Kirby.FixedAdmissible
import Canon.Lemmas.FurtherNotions.KirbyHandles.NormalForm

/-!
# Normal forms fixed by the identity diagrams

The identity diagrams fix the class of a Kirby tangle exactly when its undotted arcs join the ends
of each pair.  Here this is read off one labelling: it is enough that some labels extend to the
undotted components and differ on any two pairs of ends, since every arc has two ends.

## Main results

* `FurtherNotions.KirbyFullness.isAdmissible_of_arcLabels`: one labelling shows that a diagram is
  admissible.
* `FurtherNotions.KirbyFullness.closure_toHom_eq_of_hasLabels`: the same for a normal form, with labels
  on the arcs above the feet of its handles.
-/

open CategoryTheory MonoidalCategory Kirby KirbyTangleCat HandlebodyCat
open FurtherTheory.KirbyArcs

namespace FurtherNotions.KirbyFullness

variable {α β : Type*}

/-- Every undotted arc has two ends. -/
theorem even_count [BEq α] [LawfulBEq α] (c : α) {a b : ℕ} {F : KirbyDiagram a b} {x y : List α}
    (h : arcLabels F x y) : Even ((x ++ y).count c) := by
  induction F generalizing x y with
  | id a =>
    obtain ⟨rfl, -⟩ := h
    rw [List.count_append]
    exact Even.add_self _
  | comp f g hf hg =>
    obtain ⟨z, h, h'⟩ := h
    have h₁ := (hf h).add (hg h')
    simp only [List.count_append] at h₁ ⊢
    rw [Nat.even_iff] at h₁ ⊢
    omega
  | tensor f g hf hg =>
    obtain ⟨x₁, x₂, y₁, y₂, rfl, rfl, h, h'⟩ := h
    have h₁ := (hf h).add (hg h')
    simp only [List.count_append] at h₁ ⊢
    rw [Nat.even_iff] at h₁ ⊢
    omega
  | crossing a b =>
    obtain ⟨u, v, -, -, rfl, rfl⟩ := h
    simp only [List.count_append, Nat.even_iff]
    omega
  | crossingInv a b =>
    obtain ⟨u, v, -, -, rfl, rfl⟩ := h
    simp only [List.count_append, Nat.even_iff]
    omega
  | cup =>
    obtain ⟨rfl, d, rfl⟩ := h
    simp only [List.nil_append, List.count_cons, List.count_nil, Nat.even_iff]
    omega
  | cap =>
    obtain ⟨rfl, d, rfl⟩ := h
    simp only [List.append_nil, List.count_cons, List.count_nil, Nat.even_iff]
    omega
  | ring n =>
    obtain ⟨rfl, -⟩ := h
    rw [List.count_append]
    exact Even.add_self _

/-- Two labellings of the undotted components are one labelling by pairs. -/
theorem arcLabels_zip {a b : ℕ} {F : KirbyDiagram a b} {x y : List α} {x' y' : List β}
    (h : arcLabels F x y) (h' : arcLabels F x' y') : arcLabels F (x.zip x') (y.zip y') := by
  induction F generalizing x y x' y' with
  | id a =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, h'⟩ := h'
    exact ⟨rfl, by simp [h, h']⟩
  | comp f g hf hg =>
    obtain ⟨z, h₁, h₂⟩ := h
    obtain ⟨z', h₁', h₂'⟩ := h'
    exact ⟨z.zip z', hf h₁ h₁', hg h₂ h₂'⟩
  | tensor f g hf hg =>
    obtain ⟨x₁, x₂, y₁, y₂, rfl, rfl, h₁, h₂⟩ := h
    obtain ⟨x₁', x₂', y₁', y₂', rfl, rfl, h₁', h₂'⟩ := h'
    have e := (arcLabels_length h₁).1.trans (arcLabels_length h₁').1.symm
    have e' := (arcLabels_length h₁).2.trans (arcLabels_length h₁').2.symm
    exact ⟨_, _, _, _, List.zip_append e, List.zip_append e', hf h₁ h₁', hg h₂ h₂'⟩
  | crossing a b =>
    obtain ⟨u, v, hu, hv, rfl, rfl⟩ := h
    obtain ⟨u', v', hu', hv', rfl, rfl⟩ := h'
    exact ⟨u.zip u', v.zip v', by simp [hu, hu'], by simp [hv, hv'],
      List.zip_append (hu.trans hu'.symm), List.zip_append (hv.trans hv'.symm)⟩
  | crossingInv a b =>
    obtain ⟨u, v, hu, hv, rfl, rfl⟩ := h
    obtain ⟨u', v', hu', hv', rfl, rfl⟩ := h'
    exact ⟨u.zip u', v.zip v', by simp [hu, hu'], by simp [hv, hv'],
      List.zip_append (hv.trans hv'.symm), List.zip_append (hu.trans hu'.symm)⟩
  | cup =>
    obtain ⟨rfl, c, rfl⟩ := h
    obtain ⟨rfl, d, rfl⟩ := h'
    exact ⟨rfl, (c, d), rfl⟩
  | cap =>
    obtain ⟨rfl, c, rfl⟩ := h
    obtain ⟨rfl, d, rfl⟩ := h'
    exact ⟨rfl, (c, d), rfl⟩
  | ring n =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, h'⟩ := h'
    exact ⟨rfl, by simp [h, h']⟩

/-- Every label twice. -/
def pairs (l : List α) : List α :=
  l.flatMap fun a => [a, a]

/-- Doubling the entries respects concatenation. -/
theorem pairs_append (l l' : List α) : pairs (l ++ l') = pairs l ++ pairs l' :=
  List.flatMap_append

/-- Doubling the entries doubles the length. -/
theorem length_pairs (l : List α) : (pairs l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (pairs l).length + 1 + 1 = _
    rw [ih, List.length_cons]
    omega

/-- The doubled list has the same entries. -/
theorem mem_pairs {a : α} {l : List α} : a ∈ pairs l ↔ a ∈ l := by
  simp [pairs]

/-- A list of labels that agree in pairs is a doubled list. -/
theorem paired_iff {n : ℕ} {x : List α} : Paired n x ↔ ∃ l, l.length = n ∧ x = pairs l := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun h => ⟨[], rfl, h⟩, ?_⟩
    rintro ⟨l, h, rfl⟩
    rw [List.eq_nil_of_length_eq_zero h]
    rfl
  | succ n ih =>
    constructor
    · rintro ⟨x, c, rfl, h⟩
      obtain ⟨l, rfl, rfl⟩ := ih.1 h
      exact ⟨l ++ [c], List.length_append, (pairs_append l [c]).symm⟩
    · rintro ⟨l, h, rfl⟩
      rcases List.eq_nil_or_concat' l with rfl | ⟨l, c, rfl⟩
      · exact (Nat.succ_ne_zero n h.symm).elim
      · exact ⟨pairs l, c, pairs_append l [c], ih.2 ⟨l, by simpa using h, rfl⟩⟩

/-- Labels on pairs with different names are equal on each pair if each arc has two ends. -/
theorem exists_eq_pairs [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {l : List α} (hl : l.Nodup)
    {x : List β} (hx : x.length = (pairs l).length)
    (h : ∀ p, Even (((pairs l).zip x).count p)) : ∃ l', x = pairs l' := by
  induction l generalizing x with
  | nil => exact ⟨[], List.eq_nil_of_length_eq_zero hx⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨b, x, rfl⟩ := List.exists_cons_of_length_eq_add_one hx
    obtain ⟨c, x, rfl⟩ := List.exists_cons_of_length_eq_add_one (Nat.succ.inj hx)
    have e : (pairs (a :: l)).zip (b :: c :: x) = (a, b) :: (a, c) :: (pairs l).zip x := rfl
    have h₀ : ((pairs l).zip x).count (a, b) = 0 :=
      List.count_eq_zero_of_not_mem fun k => ha (mem_pairs.1 (List.of_mem_zip k).1)
    have hbc : b = c := by
      have k := h (a, b)
      rw [e, List.count_cons, List.count_cons, h₀, Nat.even_iff] at k
      by_contra hbc
      simp [Ne.symm hbc] at k
    subst hbc
    obtain ⟨l', rfl⟩ := ih hl (Nat.succ.inj (Nat.succ.inj hx)) fun p => by
      have k := h p
      rw [e, List.count_cons, List.count_cons, Nat.even_iff] at k
      rw [Nat.even_iff]
      omega
    exact ⟨b :: l', rfl⟩

/-- **Labels that differ on any two pairs** and extend to the undotted components show that the arcs
join the ends of each pair. -/
theorem isAdmissible_of_arcLabels {s t : ℕ} {F : KirbyDiagram (2 * s) (2 * t)} {l r : List ℕ}
    (h : (l ++ r).Nodup) (hF : arcLabels F (pairs l) (pairs r)) : IsAdmissible F := by
  have hl : l.length = s := by
    have k := (arcLabels_length hF).1
    rw [length_pairs] at k
    omega
  have hr : r.length = t := by
    have k := (arcLabels_length hF).2
    rw [length_pairs] at k
    omega
  refine isAdmissible_iff_paired.2 fun x y => ⟨fun hxy => ?_, ?_⟩
  · obtain ⟨hx, hy⟩ := arcLabels_length hxy
    obtain ⟨z, hz⟩ := exists_eq_pairs h (x := x ++ y)
      (by rw [pairs_append, List.length_append, List.length_append, length_pairs, length_pairs,
        hl, hr, hx, hy])
      (fun p => by
        rw [pairs_append, List.zip_append (by rw [length_pairs, hl, hx])]
        exact even_count p (arcLabels_zip hF hxy))
    have hz' : z.length = s + t := by
      have k := congrArg List.length hz
      rw [List.length_append, length_pairs, hx, hy] at k
      omega
    rw [← List.take_append_drop s z, pairs_append] at hz
    have e := List.length_take_of_le (show s ≤ z.length by omega)
    obtain ⟨rfl, rfl⟩ := List.append_inj hz (by rw [length_pairs, e, hx])
    exact ⟨paired_iff.2 ⟨_, e, rfl⟩, paired_iff.2 ⟨_, by rw [List.length_drop]; omega, rfl⟩⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨x, hx, rfl⟩ := paired_iff.1 h₁
    obtain ⟨y, hy, rfl⟩ := paired_iff.1 h₂
    obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℕ, (l ++ r).map σ = x ++ y := by
      refine ⟨fun c => (x ++ y)[(l ++ r).idxOf c]?.getD 0, List.ext_getElem ?_ fun i hi hi' => ?_⟩
      · rw [List.length_map, List.length_append, List.length_append, hl, hr, hx, hy]
      · rw [List.getElem_map, h.idxOf_getElem, List.getElem?_eq_getElem hi', Option.getD_some]
    rw [List.map_append] at hσ
    obtain ⟨rfl, rfl⟩ := List.append_inj hσ (by rw [List.length_map, hl, hx])
    have e (l : List ℕ) : pairs (l.map σ) = (pairs l).map σ := by
      simp [pairs, List.map_flatMap, List.flatMap_map]
    rw [e, e]
    exact arcLabels_map σ hF

/-- **A tangle whose arcs join the ends of each pair** is fixed by the identity diagrams. -/
theorem closure_eq_of_hasLabels {s t : ℕ} {T : KirbyTangleCat.mk (2 * s) ⟶ ⟨2 * t⟩} {l r : List ℕ}
    (h : (l ++ r).Nodup) (hT : HasLabels T (pairs l) (pairs r)) :
    idClass s ≫ T ≫ idClass t = T := by
  obtain ⟨F, rfl, hF⟩ := hT
  obtain ⟨e, e'⟩ := fixed_of_isAdmissible (isAdmissible_of_arcLabels h hF)
  rw [e', e]

/-- The labels on the feet of a row of standing handles, which are given from the right to the left
by the labels on their left feet. -/
def footLabels (l : List (List α)) : List α :=
  l.reverse.flatMap fun u => u ++ u.reverse

/-- The labels on the feet when a handle is added to the right of the row. -/
theorem footLabels_cons (u : List α) (l : List (List α)) :
    footLabels (u :: l) = footLabels l ++ (u ++ u.reverse) := by
  simp [footLabels]

open KirbyHandles Undotted NormalForm in
/-- A row of standing handles beside some strands has labels: those of the strands, which run
through, and on the feet of each handle a list and its reverse. -/
theorem hasLabels_rowHom {a : ℕ} {x : List ℕ} (hx : x.length = a) (l : List (List ℕ)) :
    HasLabels (rowHom (bundle a) (l.map List.length)) x (x ++ footLabels l) := by
  induction l with
  | nil =>
    rw [show footLabels ([] : List (List ℕ)) = [] from rfl, List.append_nil]
    exact hasLabels_id hx
  | cons u l ih =>
    have hs : HasLabels (standing (KirbyTangleCat.mk u.length)) [] (u ++ u.reverse) :=
      HasLabels.comp ⟨_, rfl, (arcLabels_nestedCup _ _ _).2 ⟨rfl, u, rfl, rfl⟩⟩
        ⟨(KirbyDiagram.id _).tensor (.ring _), rfl, _, _, _, _, rfl, rfl, ⟨rfl, rfl⟩, rfl,
          List.length_reverse⟩
    refine ih.comp (HasLabels.comp (y := (x ++ footLabels l) ++ []) ?_ ?_)
    · rw [List.append_nil, KirbyTangleCat.rightUnitor_eq, eqToIso.inv]
      exact hasLabels_eqToHom _ ih.length.2
    · obtain ⟨F, e, hF⟩ := hs
      refine ⟨(KirbyDiagram.id _).tensor F, ?_, _, _, _, _, rfl, ?_, ⟨rfl, ih.length.2⟩, hF⟩
      · rw [← e]
        rfl
      · rw [footLabels_cons, List.append_assoc]

open KirbyHandles Undotted in
/-- **A normal form is fixed by the identity diagrams** when some labels extend to the arcs above
the feet which differ on any two pairs of ends and agree on the two ends of each strand through a
standing handle. -/
theorem closure_toHom_eq_of_hasLabels {s t : ℕ} {x : NormalForm (2 * s) (2 * t)} {l r : List ℕ}
    {u : List (List ℕ)} (h : (l ++ r).Nodup) (hl : l.length = s) (hu : x.states = u.map List.length)
    (hx : HasLabels (toKirby.map x.hom) (pairs l ++ footLabels u) (pairs r)) :
    idClass s ≫ x.toHom ≫ idClass t = x.toHom := by
  refine closure_eq_of_hasLabels h (HasLabels.comp ?_ hx)
  have k := hasLabels_rowHom (a := 2 * s) (x := pairs l) (by rw [length_pairs, hl]) u
  rwa [← hu] at k

end FurtherNotions.KirbyFullness
