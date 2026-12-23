/-
Chord diagrams on strands read along lists of ends.
-/
import Canon.Lemmas.Jacobi.Resolution.Ends
import Canon.Lemmas.StrandChord.Glue
import Canon.Lemmas.StrandChord.Lifts
import Canon.Lemmas.StrandChord.RawFourTerm
import Canon.StrandChord.Algebra
import Mathlib.Data.List.Pairwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Chord diagrams on strands read along lists of ends

A list of ends, a strand for every end and an involution that joins the ends in pairs give a chord
diagram on strands: the ends of a strand follow each other in the order of the list.  Its class
depends only on these orders, it is natural in the ends, it satisfies the four-term relation, and
a block of ends that is closed under the chords moves past a neighbour on its strand.

## Main results

* `Jacobi.StrandResolution.word_eq`, `Jacobi.StrandResolution.word_map`
* `Jacobi.StrandResolution.word_fourTerm`
* `Jacobi.StrandResolution.word_slide`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Jacobi.StrandResolution

open StrandChord

variable {α β X : Type*} [DecidableEq X]

/-- An involution pairs the elements of a finite set when it maps the set to itself without a
fixed point. -/
def Pairs (σ : α → α) (s : Finset α) : Prop :=
  ∀ x ∈ s, σ x ∈ s ∧ σ (σ x) = x ∧ σ x ≠ x

/-- The chords that join the places of the elements of a set paired by `σ`. -/
def placed (σ : α → α) (s : Finset α) (f : α → X × ℕ) : Finset (Sym2 (X × ℕ)) :=
  s.image fun x => s(f x, f (σ x))

variable {σ : α → α} {s : Finset α} {f g : α → X × ℕ}

/-- The end points of the chords are the places of the elements. -/
theorem points_placed (hσ : Pairs σ s) : Raw.points (placed σ s f) = s.image f := by
  ext z
  simp only [Raw.mem_points, placed, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact ⟨x, hx, rfl⟩
    · exact ⟨σ x, (hσ x hx).1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, Sym2.mem_mk_left _ _⟩

/-- Different places give a valid set of chords. -/
theorem isValid_placed (hσ : Pairs σ s) (hf : Set.InjOn f s) :
    Raw.IsValid (placed σ s f) := by
  have chord : ∀ c ∈ placed σ s f, ∀ x ∈ s, f x ∈ c → c = s(f x, f (σ x)) := by
    intro c hc x hx hxc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    rcases Sym2.mem_iff.mp hxc with e | e
    · rw [hf hx hy e]
    · rw [hf hx (hσ y hy).1 e, (hσ y hy).2.1, Sym2.eq_swap]
  constructor
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact fun h => (hσ x hx).2.2 (hf hx (hσ x hx).1 (Sym2.mk_isDiag_iff.mp h)).symm
  · intro c hc c' hc' hne
    refine Finset.disjoint_left.mpr fun z hz hz' => hne ?_
    have hmem : z ∈ Raw.points (placed σ s f) :=
      Raw.mem_points.mpr ⟨c, hc, Sym2.mem_toFinset.mp hz⟩
    rw [points_placed hσ, Finset.mem_image] at hmem
    obtain ⟨x, hx, rfl⟩ := hmem
    rw [chord c hc x hx (Sym2.mem_toFinset.mp hz), chord c' hc' x hx (Sym2.mem_toFinset.mp hz')]

/-- The diagram depends only on the strands of the places and on their orders on each strand. -/
theorem ofRaw_placed_congr (hσ : Pairs σ s) (hf : Set.InjOn f s)
    (h1 : ∀ x ∈ s, (g x).1 = (f x).1)
    (h2 : ∀ x ∈ s, ∀ y ∈ s, (f x).1 = (f y).1 → (f x).2 < (f y).2 → (g x).2 < (g y).2) :
    Diagram.ofRaw (placed σ s g) = Diagram.ofRaw (placed σ s f) := by
  classical
  let φ : X × ℕ → X × ℕ := fun z => if h : ∃ x ∈ s, f x = z then g h.choose else z
  have hφ : ∀ x ∈ s, φ (f x) = g x := fun x hx => by
    have h : ∃ y ∈ s, f y = f x := ⟨x, hx, rfl⟩
    simp only [φ, dif_pos h]
    rw [hf h.choose_spec.1 hx h.choose_spec.2]
  have e : placed σ s g = (placed σ s f).image (Sym2.map φ) := by
    simp only [placed, Finset.image_image]
    exact Finset.image_congr fun x hx => by
      simp [hφ x hx, hφ _ (hσ x hx).1]
  rw [e]
  refine Diagram.ofRaw_image (isValid_placed hσ hf) (fun z hz => ?_) fun z hz w hw h hlt => ?_
  · rw [points_placed hσ, Finset.mem_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [hφ x hx, h1 x hx]
  · rw [points_placed hσ, Finset.mem_image] at hz hw
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨y, hy, rfl⟩ := hw
    rw [hφ x hx, hφ y hy]
    exact h2 x hx y hy h hlt

variable [DecidableEq α] [DecidableEq β]
variable (k : Type*) [CommRing k]

/-- The class of the chord diagram read along a list of ends: the end `x` lies on the strand
`col x`, the ends of a strand in the order of the list, and the chords join `x` to `σ x`. -/
def word (σ : α → α) (col : α → X) (ls : List α) : ChordAlgebra k X :=
  ChordAlgebra.of k X (Diagram.ofRaw (placed σ ls.toFinset fun x => (col x, ls.idxOf x)))

variable {k} {col : α → X} {ls : List α}

/-- The positions in a list without repetition increase along it. -/
theorem pairwise_idxOf (hnd : ls.Nodup) :
    ls.Pairwise fun a b => ls.idxOf a < ls.idxOf b := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rwa [hnd.idxOf_getElem, hnd.idxOf_getElem]

omit [DecidableEq X] in
/-- Heights that increase along the list on each strand are one-to-one on it. -/
theorem injOn_of_pairwise {g : α → ℕ}
    (hg : ls.Pairwise fun a b => col a = col b → g a < g b) :
    Set.InjOn (fun x => (col x, g x)) (ls.toFinset : Set α) := by
  intro x hx y hy e
  simp only [Finset.mem_coe, List.mem_toFinset] at hx hy
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.mp e
  by_contra hne
  have h : (col x = col y → g x < g y) ∨ (col y = col x → g y < g x) := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (List.pairwise_iff_getElem.mp hg i j hi hj h)
    · subst h
      exact absurd rfl hne
    · exact Or.inr (List.pairwise_iff_getElem.mp hg j i hj hi h)
  rcases h with h | h
  · exact (h e₁).ne e₂
  · exact (h e₁.symm).ne e₂.symm

/-- Any heights that increase along the list on each strand give the class. -/
theorem word_eq (hnd : ls.Nodup) (hσ : Pairs σ ls.toFinset) {g : α → ℕ}
    (hg : ls.Pairwise fun a b => col a = col b → g a < g b) :
    word k σ col ls =
      ChordAlgebra.of k X (Diagram.ofRaw (placed σ ls.toFinset fun x => (col x, g x))) := by
  refine congrArg (ChordAlgebra.of k X) (ofRaw_placed_congr hσ
    (f := fun x => (col x, ls.idxOf x)) (g := fun x => (col x, g x))
    (injOn_of_pairwise (col := col) (g := fun x => ls.idxOf x)
      ((pairwise_idxOf hnd).imp fun {a b} h (_ : col a = col b) => h)) (fun _ _ => rfl) ?_).symm
  intro x hx y hy e hlt
  simp only [List.mem_toFinset] at hx hy
  have h := List.pairwise_iff_getElem.mp hg (ls.idxOf x) (ls.idxOf y)
    (List.idxOf_lt_length_iff.mpr hx) (List.idxOf_lt_length_iff.mpr hy) hlt
  rw [List.getElem_idxOf, List.getElem_idxOf] at h
  exact h e

omit [DecidableEq β] in
/-- The class depends only on the strands of the ends in the list. -/
theorem word_congr {col' : α → X} (hσ : Pairs σ ls.toFinset) (h : ∀ x ∈ ls, col' x = col x) :
    word k σ col' ls = word k σ col ls := by
  refine congrArg (fun T => ChordAlgebra.of k X (Diagram.ofRaw T)) (Finset.image_congr fun x hx => ?_)
  have hx' : x ∈ ls.toFinset := hx
  simp only [h x (List.mem_toFinset.mp hx'), h _ (List.mem_toFinset.mp (hσ x hx').1)]

/-- A map of ends that is one-to-one on the list and respects strands and chords keeps the
class. -/
theorem word_map {φ : α → β} {τ : β → β} {col' : β → X} (hnd : ls.Nodup)
    (hσ : Pairs σ ls.toFinset) (hφ : ∀ x ∈ ls, ∀ y ∈ ls, φ x = φ y → x = y)
    (hpair : ∀ x ∈ ls, τ (φ x) = φ (σ x)) (hcol : ∀ x ∈ ls, col' (φ x) = col x) :
    word k τ col' (ls.map φ) = word k σ col ls := by
  have hnd' : (ls.map φ).Nodup := hnd.map_on hφ
  have hg : ls.Pairwise fun a b => col a = col b →
      (ls.map φ).idxOf (φ a) < (ls.map φ).idxOf (φ b) :=
    ((pairwise_idxOf hnd').of_map φ fun a b h => h).imp fun {a b} h (_ : col a = col b) => h
  rw [word_eq hnd hσ hg, word]
  refine congrArg (fun T => ChordAlgebra.of k X (Diagram.ofRaw T)) ?_
  rw [placed, placed]
  ext c
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    have hσx : σ x ∈ ls := List.mem_toFinset.mp (hσ x (List.mem_toFinset.mpr hx)).1
    rw [hpair x hx, hcol x hx, hcol _ hσx]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨φ x, ⟨x, hx, rfl⟩, ?_⟩
    have hσx : σ x ∈ ls := List.mem_toFinset.mp (hσ x (List.mem_toFinset.mpr hx)).1
    rw [hpair x hx, hcol x hx, hcol _ hσx]

omit [DecidableEq β] [DecidableEq X] in
/-- Next to the end `z` there is room for a new end `m`: on either side of it. -/
theorem pairwise_insert {A B : List α} {z m : α} {cz : X} {g : α → ℕ} {h : ℕ}
    (hA : z ∉ A) (hmA : m ∉ A) (hmB : m ∉ B) (hmz : m ≠ z)
    (hg : (A ++ z :: B).Pairwise fun a b => g a + 2 ≤ g b)
    (hcz : col z = cz) (below : Bool) (hh : if below then h + 1 = g z else h = g z + 1) :
    (A ++ (if below then [m, z] else [z, m]) ++ B).Pairwise fun a b =>
      Function.update col m cz a = Function.update col m cz b →
        Function.update g m h a < Function.update g m h b := by
  rw [List.pairwise_append, List.pairwise_cons] at hg
  obtain ⟨gA, ⟨gz, gB⟩, gAB⟩ := hg
  have oA : ∀ a ∈ A, Function.update g m h a = g a := fun a ha =>
    Function.update_of_ne (fun e => hmA (by rwa [e] at ha)) _ _
  have oB : ∀ a ∈ B, Function.update g m h a = g a := fun a ha =>
    Function.update_of_ne (fun e => hmB (by rwa [e] at ha)) _ _
  have oz : Function.update g m h z = g z := Function.update_of_ne hmz.symm _ _
  have om : Function.update g m h m = h := Function.update_self _ _ _
  have mem : ∀ c ∈ (if below then [m, z] else [z, m]),
      Function.update g m h c = g z ∨ Function.update g m h c = h := by
    intro c hc
    cases below <;> simp only [if_true, Bool.false_eq_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hc <;> rcases hc with rfl | rfl <;>
      first | exact Or.inl oz | exact Or.inr om
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact gA.imp_of_mem fun ha hb hab _ => by rw [oA _ ha, oA _ hb]; omega
  · cases below <;> simp only [if_true, Bool.false_eq_true, if_false] at hh ⊢ <;>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true] <;>
      intro _ <;> rw [oz, om] <;> omega
  · intro a ha c hc _
    have := gAB a ha z List.mem_cons_self
    rw [oA a ha]
    rcases mem c hc with e | e <;> rw [e] <;> cases below <;> simp at hh <;> omega
  · exact gB.imp_of_mem fun ha hb hab _ => by rw [oB _ ha, oB _ hb]; omega
  · intro a ha b hb _
    have hz := gz b hb
    rw [oB b hb]
    rcases List.mem_append.mp ha with ha | ha
    · have := gAB a ha b (List.mem_cons_of_mem _ hb)
      rw [oA a ha]
      omega
    · rcases mem a ha with e | e <;> rw [e] <;> cases below <;> simp at hh <;> omega

omit [DecidableEq β] in
/-- **The four-term relation among words.**  The chord with one end `m` not yet in the list moves
along the chord through `p`. -/
theorem word_fourTerm {m p : α} (hnd : ls.Nodup) (hm : m ∉ ls)
    (hσ : Pairs σ (insert m ls.toFinset)) (hp : p ∈ ls) (hpm : σ p ≠ m) :
    word k σ (Function.update col m (col p)) (replaceEnd p [m, p] ls) +
        word k σ (Function.update col m (col (σ p))) (replaceEnd (σ p) [m, σ p] ls) =
      word k σ (Function.update col m (col p)) (replaceEnd p [p, m] ls) +
        word k σ (Function.update col m (col (σ p))) (replaceEnd (σ p) [σ p, m] ls) := by
  set m' := σ m with hm'def
  have hins : ∀ x ∈ ls, x ∈ insert m ls.toFinset := fun x hx =>
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx)
  obtain ⟨hm'1, hm'2, hm'3⟩ := hσ m (Finset.mem_insert_self _ _)
  have hm' : m' ∈ ls :=
    List.mem_toFinset.mp ((Finset.mem_insert.mp hm'1).resolve_left hm'3)
  obtain ⟨hp1, hp2, hp3⟩ := hσ p (hins p hp)
  have hq : σ p ∈ ls := List.mem_toFinset.mp ((Finset.mem_insert.mp hp1).resolve_left hpm)
  have hpne : p ≠ m' := fun e => hpm (by rw [e, hm'2])
  have hqne : σ p ≠ m' := fun e => by
    have := congrArg σ e
    rw [hp2, hm'2] at this
    exact hm (this ▸ hp)
  -- the coordinates: heights `2` modulo `4`, the fixed end of the moving chord at a multiple of `4`
  let g : α → ℕ := fun x => if x = m' then 4 * ls.idxOf x else 4 * ls.idxOf x + 2
  let f : α → X × ℕ := fun x => (col x, g x)
  have hg : ls.Pairwise fun a b => g a + 2 ≤ g b := (pairwise_idxOf hnd).imp fun h => by
    simp only [g]
    split_ifs <;> omega
  have hfinj : Set.InjOn f (ls.toFinset : Set α) :=
    injOn_of_pairwise (hg.imp fun h _ => by omega)
  set s := ls.toFinset.erase m' with hs
  have hsσ : Pairs σ s := by
    intro x hx
    obtain ⟨hxne, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨h1, h2, h3⟩ := hσ x (hins x (List.mem_toFinset.mp hx))
    refine ⟨Finset.mem_erase.mpr ⟨fun e => ?_, (Finset.mem_insert.mp h1).resolve_left fun e => ?_⟩,
      h2, h3⟩
    · have := congrArg σ e
      rw [h2, hm'2] at this
      exact hm (List.mem_toFinset.mp (this ▸ hx))
    · exact hxne (by rw [← h2, e])
  have hsinj : Set.InjOn f (s : Set α) :=
    hfinj.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
  have hquad : Diagram.IsFourTermQuad (Diagram.rawFourTerm (placed σ s f) (f p) (f (σ p)) (f m')) := by
    refine ⟨_, _, _, _, isValid_placed hsσ hsinj, ?_, ?_, ?_, rfl⟩
    · intro z hz
      rw [points_placed hsσ, Finset.mem_image] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      simp only [f, g, if_neg (Finset.mem_erase.mp hx).1]
      omega
    · exact Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hpne, List.mem_toFinset.mpr hp⟩, rfl⟩
    · simp only [f, g, if_pos]
      omega
  have key : ∀ z : α, z ∈ ls → z ≠ m' → ∀ below : Bool,
      word k σ (Function.update col m (col z)) (replaceEnd z (if below then [m, z] else [z, m]) ls) =
        ChordAlgebra.of k X (Diagram.ofRaw (insert
          s(f m', ((f z).1, if below then (f z).2 - 1 else (f z).2 + 1)) (placed σ s f))) := by
    intro z hz hzne below
    have hzm : m ≠ z := fun e => hm (e ▸ hz)
    obtain ⟨A, B, hls, hA, hB⟩ := exists_split_of_mem hnd hz
    have hmA : m ∉ A := fun e => hm (hls ▸ List.mem_append_left _ e)
    have hmB : m ∉ B := fun e => hm (hls ▸ List.mem_append_right _ (List.mem_cons_of_mem _ e))
    set l := (if below then [m, z] else [z, m] : List α)
    have hrep : replaceEnd z l ls = A ++ l ++ B := by rw [hls, replaceEnd_eq_append l hA hB]
    have hperm : (replaceEnd z l ls).Perm (m :: ls) := by
      rw [hrep, hls]
      cases below <;> simp only [l, if_true, Bool.false_eq_true, if_false, List.append_assoc,
        List.cons_append, List.nil_append]
      · simpa [List.append_assoc] using List.perm_middle (a := m) (l₁ := A ++ [z]) (l₂ := B)
      · exact List.perm_middle
    have htf : (replaceEnd z l ls).toFinset = insert m ls.toFinset := by
      rw [List.toFinset_eq_of_perm _ _ hperm, List.toFinset_cons]
    set h := if below then g z - 1 else g z + 1 with hh
    have hz2 : 2 ≤ g z := by simp only [g, if_neg hzne]; omega
    have hgA : (A ++ z :: B).Pairwise fun a b => g a + 2 ≤ g b := hls ▸ hg
    have hP := pairwise_insert (col := col) (cz := col z) (h := h) hA hmA hmB hzm hgA rfl below
      (by cases below <;> simp [hh]; omega)
    rw [word_eq (hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hm, hnd⟩)) (htf.symm ▸ hσ)
      (hrep.symm ▸ hP), htf]
    refine congrArg (fun T => ChordAlgebra.of k X (Diagram.ofRaw T)) ?_
    have off : ∀ x ∈ ls, (Function.update col m (col z) x, Function.update g m h x) = f x := by
      intro x hx
      have hxm : x ≠ m := fun e => hm (e ▸ hx)
      rw [Function.update_of_ne hxm, Function.update_of_ne hxm]
    have at' : (Function.update col m (col z) m, Function.update g m h m) =
        ((f z).1, if below then (f z).2 - 1 else (f z).2 + 1) := by
      rw [Function.update_self, Function.update_self]
    ext c
    simp only [placed, Finset.mem_image, Finset.mem_insert, List.mem_toFinset]
    constructor
    · rintro ⟨x, rfl | hx, rfl⟩
      · exact Or.inl (by rw [at', ← hm'def, off m' hm', Sym2.eq_swap])
      · by_cases e : x = m'
        · exact Or.inl (by rw [e, off m' hm', hm'2, at'])
        · have hσx : σ x ∈ ls :=
            List.mem_toFinset.mp (Finset.mem_of_mem_erase
              (hsσ x (Finset.mem_erase.mpr ⟨e, List.mem_toFinset.mpr hx⟩)).1)
          exact Or.inr ⟨x, Finset.mem_erase.mpr ⟨e, List.mem_toFinset.mpr hx⟩,
            by rw [off x hx, off _ hσx]⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨m, Or.inl rfl, by rw [at', ← hm'def, off m' hm', Sym2.eq_swap]⟩
      · have hx' : x ∈ ls := List.mem_toFinset.mp (Finset.mem_of_mem_erase hx)
        have hσx : σ x ∈ ls :=
          List.mem_toFinset.mp (Finset.mem_of_mem_erase (hsσ x hx).1)
        exact ⟨x, Or.inr hx', by rw [off x hx', off _ hσx]⟩
  have r := ChordAlgebra.of_isFourTermQuad k hquad
  have k1 := key p hp hpne true
  have k2 := key p hp hpne false
  have k3 := key (σ p) hq hqne true
  have k4 := key (σ p) hq hqne false
  simp only [if_true, Bool.false_eq_true, if_false] at k1 k2 k3 k4
  rw [k1, k2, k3, k4]
  exact r

omit [DecidableEq β] in
/-- **A block of ends closed under the chords moves past a neighbour on its strand.** -/
theorem word_slide {A W B : List α} {q : α} (hnd : (A ++ W ++ q :: B).Nodup)
    (hσ : Pairs σ (A ++ W ++ q :: B).toFinset) (hW : ∀ x ∈ W, σ x ∈ W)
    (hcol : ∀ x ∈ W, col x = col q) :
    word k σ col (A ++ W ++ q :: B) = word k σ col (A ++ q :: (W ++ B)) := by
  classical
  set L₀ := A ++ W ++ B with hL₀
  have hperm : (A ++ W ++ q :: B).Perm (q :: L₀) := by
    rw [hL₀]; exact List.perm_middle
  have hnd' := hperm.nodup_iff.mp hnd
  obtain ⟨hq, hnd₀⟩ := List.nodup_cons.mp hnd'
  have hσ' : Pairs σ (insert q L₀.toFinset) := by
    rw [← List.toFinset_cons, ← List.toFinset_eq_of_perm _ _ hperm]
    exact hσ
  let Δ : α → ChordAlgebra k X := fun w =>
    word k σ col (replaceEnd w [w, q] L₀) - word k σ col (replaceEnd w [q, w] L₀)
  have tele : ∀ (W' A' : List α), A' ++ W' ++ B = L₀ →
      word k σ col (A' ++ W' ++ q :: B) - word k σ col (A' ++ q :: (W' ++ B)) =
        (W'.map Δ).sum := by
    intro W'
    induction W' with
    | nil => intro A' _; simp
    | cons w W' ih =>
      intro A' h
      have h' := ih (A' ++ [w]) (by simpa using h)
      have hndw : (A' ++ w :: (W' ++ B)).Nodup := by
        have := h ▸ hnd₀
        simpa using this
      have hwA : w ∉ A' := fun e =>
        List.disjoint_of_nodup_append hndw e List.mem_cons_self
      have hwB : w ∉ W' ++ B := (List.nodup_cons.mp hndw.of_append_right).1
      have hΔ : Δ w = word k σ col (A' ++ [w, q] ++ (W' ++ B)) -
          word k σ col (A' ++ [q, w] ++ (W' ++ B)) := by
        have e : L₀ = A' ++ w :: (W' ++ B) := by rw [← h]; simp
        simp only [Δ, e, replaceEnd_eq_append _ hwA hwB]
      rw [List.map_cons, List.sum_cons, ← h', hΔ]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      abel
  have hWnd : W.Nodup := hnd.of_append_left.of_append_right
  have h := tele W A rfl
  rw [← List.sum_toFinset _ hWnd] at h
  refine sub_eq_zero.mp (h.trans (Finset.sum_involution (fun w _ => σ w) ?_ ?_ ?_ ?_))
  · intro w hw
    have hwW := List.mem_toFinset.mp hw
    have hwL : w ∈ L₀ := by simp [hL₀, hwW]
    have hne : σ w ≠ q := fun e => hq (by simp [hL₀, e ▸ hW w hwW])
    have r := word_fourTerm (k := k) (σ := σ) (col := col) hnd₀ hq hσ' hwL hne
    have e : ∀ z ∈ W, Function.update col q (col z) = col := fun z hz => by
      rw [hcol z hz, Function.update_eq_self]
    rw [e w hwW, e _ (hW w hwW)] at r
    rw [← sub_eq_zero] at r
    refine Eq.trans ?_ (neg_eq_zero.mpr r)
    change (word k σ col _ - word k σ col _) + (word k σ col _ - word k σ col _) = _
    abel
  · intro w hw _
    exact (hσ' w (Finset.mem_insert_of_mem
      (List.mem_toFinset.mpr (by simp [hL₀, List.mem_toFinset.mp hw])))).2.2
  · intro w hw
    exact List.mem_toFinset.mpr (hW w (List.mem_toFinset.mp hw))
  · intro w hw
    exact (hσ' w (Finset.mem_insert_of_mem
      (List.mem_toFinset.mpr (by simp [hL₀, List.mem_toFinset.mp hw])))).2.1

end Jacobi.StrandResolution

end
