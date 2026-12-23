/-
Decomposed parenthesised diagrams with components run backwards, and their integrals.
-/
import Canon.Kontsevich.Combinatorial.Integral
import Canon.Lemmas.Diagram.OrbitChain
import Canon.Lemmas.FurtherTheory.ReverseCircles
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.Steps
import Canon.Lemmas.Kontsevich.Combinatorial.OfShapes
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.Walk
import Canon.Lemmas.StrandChord.ClosuresCap
import Canon.Lemmas.StrandChord.GluePull

/-!
# Components run backwards

Every component of a decomposed parenthesised diagram can be run backwards: the levels keep their
pictures, the component passes its points in the opposite order, and its strands have the opposite
directions.  This turns its circle round in the combinatorial integral, with the sign `-1` for every
end of a chord on it.

## Main results

* `FurtherTheory.ReverseDiagram.exists_reversed`: the diagram with some components run backwards.
* `FurtherTheory.ReverseDiagram.combinatorialIntegral_reversed`: its integral.
-/

namespace FurtherTheory.ReverseDiagram

open Kontsevich
open Diagram (Elementary simpleEnds simpleThrough)
open Diagram.Sliced (next exit cross IsEnd orientedRow orbit)

/-- Directions stay consistent when they are flipped along whole strands of a row. -/
theorem orientedRow_xor {s : List Elementary} {t b : List Bool} (h : orientedRow s t b = true)
    {F : Bool × ℕ → Bool} (hF : ∀ x : Bool × ℕ, x.2 < simpleEnds s x.1 →
      F (simpleThrough s x) = F x) :
    orientedRow s (t.mapIdx fun i y => y ^^ F (true, i)) (b.mapIdx fun i y => y ^^ F (false, i)) =
      true := by
  have hs : ∀ {e : Elementary} {s : List Elementary} {F : Bool × ℕ → Bool},
      (∀ x : Bool × ℕ, x.2 < simpleEnds (e :: s) x.1 → F (simpleThrough (e :: s) x) = F x) →
      ∀ x : Bool × ℕ, x.2 < simpleEnds s x.1 →
        F ((simpleThrough s x).1, (simpleThrough s x).2 + e.ends (simpleThrough s x).1) =
          F (x.1, x.2 + e.ends x.1) := by
    intro e s F hF x hx
    have h := hF (x.1, x.2 + e.ends x.1) (by
      simp only [simpleEnds, List.map_cons, List.sum_cons] at hx ⊢
      omega)
    simpa [simpleThrough] using h
  have h0 : ∀ {e : Elementary} {s : List Elementary} {F : Bool × ℕ → Bool},
      (∀ x : Bool × ℕ, x.2 < simpleEnds (e :: s) x.1 → F (simpleThrough (e :: s) x) = F x) →
      ∀ x : Bool × ℕ, x.2 < e.ends x.1 → F (e.through x) = F x := by
    intro e s F hF x hx
    have h := hF x (by
      simp only [simpleEnds, List.map_cons, List.sum_cons]
      omega)
    rwa [simpleThrough, if_pos hx] at h
  fun_induction orientedRow s t b generalizing F with
  | case1 => rfl
  | case2 s x t y b ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have e := h0 hF (true, 0) Nat.one_pos
    simp only [List.mapIdx_cons, orientedRow, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by rw [h.1, ← e]; rfl,
      ih h.2 (F := fun x => F (x.1, x.2 + Elementary.id.ends x.1)) (hs hF)⟩
  | case3 s x₀ x₁ t y₀ y₁ b ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have e := h0 hF (true, 0) Nat.two_pos
    have e' := h0 hF (true, 1) Nat.one_lt_two
    simp only [List.mapIdx_cons, orientedRow, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨by rw [h.1.1, ← e]; rfl, by rw [h.1.2, ← e']; rfl⟩,
      ih h.2 (F := fun x => F (x.1, x.2 + Elementary.crossPos.ends x.1)) (hs hF)⟩
  | case4 s x₀ x₁ t y₀ y₁ b ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have e := h0 hF (true, 0) Nat.two_pos
    have e' := h0 hF (true, 1) Nat.one_lt_two
    simp only [List.mapIdx_cons, orientedRow, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨by rw [h.1.1, ← e]; rfl, by rw [h.1.2, ← e']; rfl⟩,
      ih h.2 (F := fun x => F (x.1, x.2 + Elementary.crossNeg.ends x.1)) (hs hF)⟩
  | case5 s t y₀ y₁ b ih =>
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    have e := h0 hF (false, 0) Nat.two_pos
    have h2 := ih h.2 (F := fun x => F (x.1, x.2 + Elementary.max.ends x.1)) (hs hF)
    simp only [List.mapIdx_cons, orientedRow, Bool.and_eq_true, bne_iff_ne]
    refine ⟨fun h' => h.1 ?_, h2⟩
    rw [← e] at h'
    exact Bool.xor_left_inj.1 h'
  | case6 s x₀ x₁ t b ih =>
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    have e := h0 hF (true, 0) Nat.two_pos
    have h2 := ih h.2 (F := fun x => F (x.1, x.2 + Elementary.min.ends x.1)) (hs hF)
    simp only [List.mapIdx_cons, orientedRow, Bool.and_eq_true, bne_iff_ne]
    refine ⟨fun h' => h.1 ?_, h2⟩
    rw [← e] at h'
    exact Bool.xor_left_inj.1 h'
  | case7 => exact absurd h Bool.false_ne_true

/-- A list of points can be read from its first downward point. -/
theorem exists_startsFirst (dirs : List (List Bool)) (w : List (ℕ × ℕ)) :
    ∃ n, Level.StartsFirst dirs (w.rotate n) := by
  by_cases h : (w.toFinset.filter fun y => (dirs.getD y.1 []).getD y.2 false = false).Nonempty
  · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _ (fun y : ℕ × ℕ => toLex y) h
    obtain ⟨hxw, hxd⟩ := Finset.mem_filter.1 hx
    obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem (List.mem_toFinset.1 hxw)
    refine ⟨i, fun y hy hyd => ?_⟩
    have hhead : (w.rotate i).headD y = x := by
      rw [List.headD_eq_head?_getD, List.head?_rotate hi, List.getElem?_eq_getElem hi, hxi]
      rfl
    rw [hhead]
    refine ⟨hxd, ?_⟩
    have := hmin y (Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_rotate.1 hy), hyd⟩)
    exact Prod.Lex.le_iff.1 this
  · exact ⟨0, fun y hy hyd => absurd ⟨y, Finset.mem_filter.2
      ⟨List.mem_toFinset.2 (List.mem_rotate.1 hy), hyd⟩⟩ h⟩

/-- A list of ends without repetition in which every end is followed by the end that the strand
enters next is the walk from its first end. -/
theorem orbit_eq_of_map_next {w : List (List Diagram.Elementary)} (hw : Diagram.IsSliced w 0 0)
    {l : List (ℕ × Bool × ℕ)} (hne : l ≠ []) (hnd : l.Nodup) (hend : IsEnd w (l.head hne))
    (h : l.map (next w) = l.rotate 1) : orbit w (l.head hne) = l := by
  obtain ⟨g, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.rotate_cons_succ, List.rotate_zero] at h
  refine Diagram.Sliced.orbit_eq_of_isClosedChain (g := g) hw hend
    (List.isChain_iff_getElem.2 fun i hi => ?_) hnd
  have hi' : i < (g :: l).length := by simpa using hi
  have e := List.getElem_of_eq h (i := i) (by simpa using hi')
  rw [List.getElem_map] at e
  rw [List.getElem_append_left hi', e]
  rfl

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- Along a component every entrance is followed by the next one. -/
theorem map_next_walk (c : Fin k) :
    ((D.walk c).map (Level.entrance D.dirs)).map (next D.rows) =
      ((D.walk c).map (Level.entrance D.dirs)).rotate 1 := by
  obtain ⟨x, l, hw, h⟩ := D.exists_isChain_walk c
  rw [hw, ← List.map_rotate, List.rotate_cons_succ, List.rotate_zero]
  refine List.ext_getElem (by simp) fun i hi hi' => ?_
  have := (List.isChain_iff_getElem.1 h i (by simpa using hi')).2.2
  simp only [List.getElem_map]
  rw [List.getElem_append_left (by simpa using hi')] at this
  exact this

/-- An entrance is an end of a piece. -/
theorem isEnd_entrance {x : ℕ × ℕ} (hx : x ∈ Level.cutPoints D.dirs D.levels.length) :
    IsEnd D.rows (Level.entrance D.dirs x) :=
  D.isEnd_iff.2 ((D.cutPoint_entrance hx).symm ▸ hx)

/-- Followed backwards, a component passes its points in the opposite order. -/
theorem map_next_walk_reverse (c : Fin k) :
    ((D.walk c).reverse.map fun x => cross (Level.entrance D.dirs x)).map (next D.rows) =
      ((D.walk c).reverse.map fun x => cross (Level.entrance D.dirs x)).rotate 1 := by
  have hrev : ∀ {α : Type} (N : List α), N.reverse = (N.rotate 1).reverse.rotate 1 := by
    intro α N
    cases N <;> simp
  have h : (((D.walk c).map fun x => cross (Level.entrance D.dirs x)).map (next D.rows)).rotate 1 =
      (D.walk c).map fun x => cross (Level.entrance D.dirs x) := by
    have h1 := congrArg (List.map fun g => next D.rows (cross g)) (map_next_walk D c)
    rw [List.map_rotate] at h1
    simp only [List.map_map, Function.comp_def] at h1 ⊢
    rw [← h1]
    refine List.map_congr_left fun x hx => ?_
    have he := isEnd_entrance D (D.mem_cutPoints_of_mem_walk hx)
    show cross (exit D.rows (cross (cross (exit D.rows _)))) = _
    rw [he.exit.cross_cross D.isSliced, he.exit_exit]
  rw [List.map_reverse, List.map_reverse, hrev (((D.walk c).map _).map (next D.rows)), h]

/-- **Every diagram can be run backwards along any of its components.** -/
theorem exists_reversed (A : Fin k → Bool) :
    ∃ D' : ParenthesizedDiagram k, D'.levels = D.levels ∧
      (∀ c, (if A c then (D.walk c).reverse else D.walk c) ~r D'.walk c) ∧
      ∀ c, ∀ x ∈ D.walk c, D'.isUp x = (D.isUp x ^^ A c) := by
  classical
  -- the flips of the directions at the points of the cuts
  let F : ℕ × ℕ → Bool := fun x => decide (∃ c, A c = true ∧ x ∈ D.walk c)
  have hF : ∀ {c x}, x ∈ D.walk c → F x = A c := by
    intro c x hx
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    refine ⟨fun ⟨c', hc', hx'⟩ => ?_, fun h => ⟨c, h, hx⟩⟩
    have hs : x ∈ Level.cutPoints D.dirs D.levels.length := D.mem_cutPoints_of_mem_walk hx
    rwa [← (D.componentOf_eq_iff ⟨x, hs⟩ c).2 hx, (D.componentOf_eq_iff ⟨x, hs⟩ c').2 hx']
  let dirs : List (List Bool) := D.dirs.mapIdx fun j l => l.mapIdx fun i y => y ^^ F (j, i)
  have hdirs : ∀ j, dirs.getD j [] = (D.dirs.getD j []).mapIdx fun i y => y ^^ F (j, i) := by
    intro j
    simp only [dirs, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
    cases D.dirs[j]? <;> simp
  have hlen : dirs.length = D.dirs.length := List.length_mapIdx
  have hup : ∀ {c x}, x ∈ D.walk c → (dirs.getD x.1 []).getD x.2 false = (D.isUp x ^^ A c) := by
    intro c x hx
    have hs := (D.mem_cutPoints_iff.1 (D.mem_cutPoints_of_mem_walk hx))
    have hlt : x.2 < (D.dirs.getD x.1 []).length := D.length_dirs hs.1 ▸ hs.2
    rw [hdirs, ← hF hx, ParenthesizedDiagram.isUp, List.getD_eq_getElem _ _ (by simpa using hlt),
      List.getD_eq_getElem _ _ hlt, List.getElem_mapIdx]
  have hrow : ∀ r (hr : r < D.levels.length), orientedRow D.levels[r].row (dirs.getD r [])
      (dirs.getD (r + 1) []) = true := by
    intro r hr
    rw [hdirs, hdirs]
    refine orientedRow_xor (D.oriented hr)
      (F := fun x => F (Level.cutPoint (r, x))) fun x hx => ?_
    have hl := SkeinStructure.LoopExpansion.layer_rows hr
    have hg : IsEnd D.rows (r, x) := by
      show x.2 < Diagram.simpleEnds (Diagram.Sliced.layer D.rows r) x.1
      rwa [hl]
    have hc := (D.componentOf_eq_iff ⟨_, D.isEnd_iff.1 hg⟩ _).1 rfl
    have he := SkeinStructure.LoopExpansion.mem_walk_cutPoint_exit D hg hc
    rw [exit, hl] at he
    exact (hF he).trans (hF hc).symm
  let w : Fin k → List (ℕ × ℕ) := fun c => if A c then (D.walk c).reverse else D.walk c
  choose n hn using fun c => exists_startsFirst dirs (w c)
  have hmem : ∀ {c x}, x ∈ (w c).rotate (n c) ↔ x ∈ D.walk c := fun {c x} => by
    rw [List.mem_rotate]
    simp only [w]
    split_ifs
    · exact List.mem_reverse
    · rfl
  have hlen' : D.levels.length + 1 = D.dirs.length := by
    simp [ParenthesizedDiagram.levels, Level.shapes, ParenthesizedDiagram.dirs, Level.dirsOf]
  have hcut : Level.cutPoints dirs D.levels.length = Level.cutPoints D.dirs D.levels.length :=
    List.flatMap_congr fun j _ => by rw [hdirs, List.length_mapIdx]
  have hne : ∀ c, (w c).rotate (n c) ≠ [] := fun c h => by
    have := List.head_mem (D.walk_ne_nil c)
    rw [← hmem, h] at this
    exact absurd this List.not_mem_nil
  have horb : ∀ c, ∃ g : ℕ × Bool × ℕ, Diagram.Sliced.along dirs g = true ∧
      (orbit (D.levels.map Level.Shape.row) g).map Level.cutPoint = (w c).rotate (n c) := by
    intro c
    have hent : ∀ {x}, x ∈ D.walk c → Diagram.Sliced.along dirs (Level.entrance dirs x) = true ∧
        Level.cutPoint (Level.entrance dirs x) = x ∧ Level.entrance dirs x =
          if A c then cross (Level.entrance D.dirs x) else Level.entrance D.dirs x := by
      intro x hx
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le'
        (D.one_le_of_mem_cutPoints (D.mem_cutPoints_of_mem_walk hx))
      have hu := hup hx
      obtain ⟨j, i⟩ := x
      obtain rfl : j = m + 1 := hm
      rw [ParenthesizedDiagram.isUp] at hu
      simp only [Level.entrance, hu]
      generalize A c = r at hu ⊢
      cases r <;> cases h : (D.dirs.getD (m + 1) []).getD i false <;>
        simp [h, hu, Diagram.Sliced.along, Level.cutPoint, cross, -List.getD_eq_getElem?_getD]
    set E := ((w c).rotate (n c)).map (Level.entrance dirs) with hE
    have hEp : E.map Level.cutPoint = (w c).rotate (n c) := by
      rw [hE, List.map_map]
      exact (List.map_congr_left fun x hx => (hent (hmem.1 hx)).2.1).trans (List.map_id _)
    have hEne : E ≠ [] := fun h => hne c (by rw [← hEp, h]; rfl)
    have hhead : ∃ x ∈ D.walk c, E.head hEne = Level.entrance dirs x := by
      obtain ⟨x, hx, h⟩ := List.mem_map.1 (List.head_mem hEne)
      exact ⟨x, hmem.1 hx, h.symm⟩
    obtain ⟨x, hx, hxE⟩ := hhead
    refine ⟨E.head hEne, hxE ▸ (hent hx).1, ?_⟩
    rw [← hEp]
    refine congrArg _ (orbit_eq_of_map_next D.isSliced hEne ?_ ?_ ?_)
    · refine List.Nodup.of_map Level.cutPoint ?_
      rw [hEp, List.nodup_rotate]
      simp only [w]
      split_ifs
      · exact List.nodup_reverse.2 (D.nodup_walk c)
      · exact D.nodup_walk c
    · rw [hxE]
      exact D.isEnd_iff.2 ((hent hx).2.1.symm ▸ D.mem_cutPoints_of_mem_walk hx)
    · have hW : ((w c).map (Level.entrance dirs)).map (next D.rows) =
          ((w c).map (Level.entrance dirs)).rotate 1 := by
        have e : (w c).map (Level.entrance dirs) = (w c).map fun x =>
            if A c then cross (Level.entrance D.dirs x) else Level.entrance D.dirs x :=
          List.map_congr_left fun x hx => (hent (hmem.1 (List.mem_rotate.2 hx))).2.2
        rw [e]
        simp only [w]
        split_ifs
        · exact map_next_walk_reverse D c
        · exact map_next_walk D c
      show E.map (next D.rows) = _
      rw [hE, List.map_rotate, List.map_rotate, hW, List.rotate_rotate, List.rotate_rotate,
        Nat.add_comm]
  have hcov : (List.ofFn fun c => (w c).rotate (n c)).flatten.Perm
      (Level.cutPoints dirs D.levels.length) := by
    rw [hcut]
    refine List.Perm.trans (List.Perm.flatten_congr (List.forall₂_iff_get.2
      ⟨by simp, fun i h₁ h₂ => ?_⟩)) D.covers
    simp only [List.get_eq_getElem, List.getElem_ofFn, w]
    refine (List.rotate_perm _ _).trans ?_
    split_ifs
    · exact List.reverse_perm _
    · exact List.Perm.refl _
  have hori : Diagram.Sliced.IsOrientation (D.levels.map Level.Shape.row) dirs :=
    Diagram.Sliced.isOrientation_of_forall (by rw [hlen, ← hlen', List.length_map])
      fun r hr => by
        rw [List.getElem_map]
        exact hrow r (by simpa using hr)
  have hlast : dirs.getD D.levels.length [] = [] := by
    rw [hdirs, show D.dirs.getD D.levels.length [] = [] by
      simp [ParenthesizedDiagram.levels, Level.shapes, ParenthesizedDiagram.dirs, Level.dirsOf]]
    rfl
  obtain ⟨D', h1, h2, h3⟩ := ParenthesizedDiagram.exists_of_shapes D.levels dirs
    (fun c => (w c).rotate (n c)) D.brackets hori hlast horb hcov hne hn
  refine ⟨D', h1, fun c => ⟨n c, by rw [h3]⟩, fun c x hx => ?_⟩
  rw [ParenthesizedDiagram.isUp, h2, hup hx]

/-! ### The integral -/

open StrandChord ChordDiagram ReverseCircles
open StrandChord.CompletedChordAlgebra (pull glue)

/-- **The integral of a diagram with components run backwards** is that of the diagram with the
circles of these components run backwards, each end of a chord on them with the sign `-1`. -/
theorem combinatorialIntegral_reversed {R : Type*} [CommRing R] [Algebra ℚ R]
    {D D' : ParenthesizedDiagram k} {A : Fin k → Bool} (hl : D'.levels = D.levels)
    (hw : ∀ c, (if A c then (D.walk c).reverse else D.walk c) ~r D'.walk c)
    (hu : ∀ c, ∀ x ∈ D.walk c, D'.isUp x = (D.isUp x ^^ A c)) {S : Space R k →ₗ[R] Space R k}
    (hS : ∀ w, IsCode w →
      S (Space.ofWords R w) = (-1 : R) ^ feetOn A w • Space.ofWords R (reverseWords A w))
    (Φ : CompletedChordAlgebra R (Fin 3)) (d : ℕ) :
    (D'.combinatorialIntegral Φ d : Space R k) = S (D.combinatorialIntegral Φ d) := by
  classical
  have hmem : ∀ c x, x ∈ D'.walk c ↔ x ∈ D.walk c := fun c x => by
    rw [← (hw c).mem_iff]
    split_ifs
    · exact List.mem_reverse
    · rfl
  have hpts : ∀ x, x ∈ Level.cutPoints D'.dirs D'.levels.length ↔
      x ∈ Level.cutPoints D.dirs D.levels.length := fun x => by
    rw [← D'.covers.mem_iff, ← D.covers.mem_iff]
    simp only [List.mem_flatten, List.mem_ofFn', Set.mem_range, exists_exists_eq_and,
      hmem]
  let e : D.Strand → D'.Strand := fun s => ⟨s.1, (hpts _).2 s.2⟩
  let e' : D'.Strand → D.Strand := fun s => ⟨s.1, (hpts _).1 s.2⟩
  have he : Function.Injective e := fun s t h =>
    Subtype.ext (congrArg (fun x : D'.Strand => x.1) h)
  have hf : ∀ t s, some (e' t) = some s ↔ e s = t := fun t s => by
    simp only [Option.some.injEq, e', e, Subtype.ext_iff, eq_comm]
  -- the elements of the levels
  have hlev : ∀ j : Fin D'.levels.length, D'.levelValue Φ j =
      pull R (fun t => some (e' t)) (D.levelValue Φ (j.cast (congrArg List.length hl))) := by
    intro j
    unfold ParenthesizedDiagram.levelValue
    rw [CompletedChordAlgebra.pull_pull]
    let G : (l : Level.Shape) → D'.Strand → Option (Fin l.width) := fun l s =>
      if h : s.1.1 = (j : ℕ) ∧ s.1.2 < l.width then some ⟨s.1.2, h.2⟩ else none
    have hG : ∀ l l' : Level.Shape, l = l' →
        pull R (G l) (Level.Shape.value Φ l) = pull R (G l') (Level.Shape.value Φ l') := by
      rintro l _ rfl
      rfl
    exact hG _ _ (List.getElem_of_eq hl _)
  have hprod : (List.ofFn (D'.levelValue Φ)).prod =
      pull R (fun t => some (e' t)) (List.ofFn (D.levelValue Φ)).prod := by
    rw [map_list_prod, List.map_ofFn]
    congr 1
    rw [List.ofFn_congr (congrArg List.length hl.symm) (Function.comp _ _)]
    exact congrArg List.ofFn (funext hlev)
  show ChordAlgebra.closures R _ _ (GradedCompletion.component _ d (glue R _ _ _)) =
    S (ChordAlgebra.closures R _ _ (GradedCompletion.component _ d (glue R _ _ _)))
  rw [hprod, CompletedChordAlgebra.glue_pull_of_injective hf fun _ _ h => (Prod.mk.inj h).1,
    CompletedChordAlgebra.component_glue, CompletedChordAlgebra.component_glue]
  have hcomp : ∀ s : D.Strand, D'.componentOf (e s) = D.componentOf s := fun s =>
    (D'.componentOf_eq_iff _ _).2 ((hmem _ _).2 ((D.componentOf_eq_iff s _).1 rfl))
  have hidx : ∀ (_ : BEq D.Strand) (_ : LawfulBEq D.Strand) (_ : BEq D'.Strand)
      (_ : LawfulBEq D'.Strand) (s : D.Strand) (l : List D'.Strand),
      (l.map e').idxOf s = l.idxOf (e s) := fun _ _ _ _ s l => by
      rw [List.idxOf, List.idxOf, List.findIdx_map]
      refine congrArg (fun p => List.findIdx p _) (funext fun t => ?_)
      rw [Function.comp_apply, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← Option.some_inj, hf,
        eq_comm]
  rw [ChordAlgebra.closures_glue R (comp := D.componentOf)
    (o := fun c => (D'.strandsAlong c).map e')
    (fun s => List.mem_map.2 ⟨e s, (D'.mem_strandsAlong_iff _ _).2 (hcomp s), rfl⟩)
    (fun s => (D'.mem_strandsAlong_iff s _).2 rfl) (fun _ _ h => he (Prod.mk.inj h).1) _ hcomp
    (fun s t _ hlt => Or.inl (by
      rwa [hidx instBEqOfDecidableEq inferInstance instBEqOfDecidableEq inferInstance,
        hidx instBEqOfDecidableEq inferInstance instBEqOfDecidableEq inferInstance] at hlt))]
  refine closures_turn_reverse R D.mem_strandsAlong_iff D.nodup_strandsAlong A
    (fun c => ?_) (fun s => hu _ _ ((D.componentOf_eq_iff s _).1 rfl)) hS _
  obtain ⟨n, hn⟩ := hw c
  refine ⟨n, List.map_injective_iff.2 Subtype.val_injective ?_⟩
  have hval : ∀ (E : ParenthesizedDiagram k), (E.strandsAlong c).map Subtype.val = E.walk c :=
    fun E => by
      rw [ParenthesizedDiagram.strandsAlong, List.map_pmap, List.pmap_eq_map, List.map_id']
  rw [List.map_rotate, List.map_map, show Subtype.val ∘ e' = Subtype.val from rfl, hval D', ← hn]
  split_ifs
  · rw [List.map_reverse, hval]
  · rw [hval]

end FurtherTheory.ReverseDiagram
