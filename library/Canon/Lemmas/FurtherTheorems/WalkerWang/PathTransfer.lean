/-
The transfer matrix of a string along an open path.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.VisitUnitary
import Canon.Lemmas.LatticeConjectures.Modular.VisitSupport
import Canon.Lemmas.FurtherTheorems.WalkerWang.LaidString
import Canon.FurtherNotions.BoundaryStrings.StringPath
import Mathlib.Data.Set.List

/-!
# The transfer matrix of a string along an open path

The steps along a path are local: they act on the state of one vertex and the junction at the moving
end. Where the junction fits the state they have orthonormal columns, so the string never vanishes
while it is laid along a path that runs along no edge twice.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.isLaid_path`: the steps along a part of a path have
  orthonormal columns where the string has been laid up to its beginning, and lay it up to its end.
* `FurtherNotions.BoundaryStrings.StringPath.fits_of_prod_ne_zero`: the junction at the start fits where
  an entry of their product does not vanish.
-/

set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.PlaquetteCurves

namespace FurtherTheorems.WalkerWang

universe u

/-- A matrix that acts at one member of a family has an orthonormal column where the matrix on this
member has one. -/
theorem conjTranspose_mul_liftAt {ι S J : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    [DecidableEq S] [Fintype J] [DecidableEq J] {w : ι} {K : Matrix (S × J) (S × J) ℂ}
    {Z : (ι → S) × J}
    (hK : ∀ y, (K.conjTranspose * K) (Z.1 w, Z.2) y = if (Z.1 w, Z.2) = y then 1 else 0)
    (Z' : (ι → S) × J) :
    ((liftAt w K).conjTranspose * liftAt w K) Z Z' = if Z = Z' then 1 else 0 := by
  have hstar : (liftAt w K).conjTranspose = liftAt w K.conjTranspose := by
    ext Z' Z
    simp only [Matrix.conjTranspose_apply, liftAt, Matrix.of_apply, apply_ite star, star_zero]
    exact if_congr ⟨fun h u hu => (h u hu).symm, fun h u hu => (h u hu).symm⟩ rfl rfl
  rw [hstar, ← liftAt_mul, liftAt, Matrix.of_apply, hK, ← ite_and]
  refine if_congr ⟨fun h => ?_, fun h => h ▸ ⟨fun _ _ => rfl, rfl⟩⟩ rfl rfl
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h.2
  exact Prod.ext (funext fun u => if hu : u = w then hu ▸ h₁ else h.1 u hu) h₂

/-- A product has an orthonormal column where the first factor on the right has one and the second
has them wherever this one leads. -/
theorem conjTranspose_mul_mul_apply {X : Type*} [Fintype X] [DecidableEq X] {N K : Matrix X X ℂ}
    {Z : X} (hK : ∀ Z', (K.conjTranspose * K) Z Z' = if Z = Z' then 1 else 0)
    (hN : ∀ U, K U Z ≠ 0 → ∀ U', (N.conjTranspose * N) U U' = if U = U' then 1 else 0) (Z' : X) :
    ((N * K).conjTranspose * (N * K)) Z Z' = if Z = Z' then 1 else 0 := by
  rw [← hK, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ N, Matrix.mul_apply,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases hU : K U Z = 0
  · simp [Matrix.conjTranspose_apply, hU]
  · refine congrArg (_ * ·) ?_
    rw [Matrix.mul_apply]
    simp [hN U hU]

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {Q : Type*} {K : PlaquetteCurves Γ Q}
  {b : {dir : E → D // Γ.IsBranching dir}}

/-- The steps from a point to a next one on another edge are slides and swings, which take the end
from the one to the other, and there is a slide if they lead to the middle of an edge. -/
theorem exists_isWalk_chordSteps {x x' : Γ.SidePoint K.mid K.corner} (hd : x'.1 = (K.next x).1)
    (hm : x'.2.1 = (K.next x).2.1)
    (hne : x.2.1 = false → x'.2.1 = false → Γ.edge x.1 ≠ Γ.edge x'.1) :
    ∃ l : List (D ⊕ (D × Bool × Bool)), K.chordSteps b x (K.chord x) = l.map Sum.inl ∧
      IsWalk Γ (x.1, K.sideOfEnd b x) ((K.chord x).1, K.sideOfEnd b (K.chord x)) l ∧
      (x'.2.1 = false → ∃ d, Sum.inl d ∈ l) := by
  set y := K.chord x with hy
  have hym : x'.2.1 = y.2.1 := hm.trans (joinPoint_side y)
  have hturn : ¬ (legsPassed x y = 0 ∧ x.2.1 = false ∧ y.2.1 = false) := fun ⟨h0, h1, h2⟩ => by
    have h := K.trivalent.rot_pow_legsPassed (K.chord_vert x)
    rw [← hy, h0, pow_zero, Equiv.Perm.one_apply] at h
    refine hne h1 (hym.trans h2) ?_
    rw [hd, PlaquetteCurves.next, joinPoint_dart_of_mid h2, Γ.edge_flip_apply, h]
  have hsteps : K.chordSteps b x y = _ := if_neg hturn
  obtain ⟨l, hl⟩ : K.chordSteps b x y ∈ Set.range (List.map Sum.inl) := by
    rw [Set.range_list_map, hsteps]
    simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_flatMap, List.mem_cons]
    rintro σ (h | ⟨j, -, rfl | h⟩)
    · split_ifs at h
      · exact ⟨_, (List.mem_singleton.1 h).symm⟩
      · simp at h
    · exact ⟨_, rfl⟩
    · split_ifs at h
      · exact ⟨_, (List.mem_singleton.1 h).symm⟩
      · simp at h
      · exact ⟨_, (List.mem_singleton.1 h).symm⟩
  have hwalk : ∀ (l : List (D ⊕ (D × Bool × Bool))) (P R : D × Bool),
      IsEndWalk Γ P R (l.map Sum.inl) → IsWalk Γ P R l := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons σ l ih =>
      obtain d | ⟨d, top, back⟩ := σ <;> exact fun P R h => ⟨h.1, ih _ _ h.2⟩
  refine ⟨l, hl.symm, hwalk _ _ _ (hl ▸ chordSteps_isEndWalk K.trivalent x y (K.chord_vert x)),
    fun h => ?_⟩
  rw [hym] at h
  have hlegs : legsPassed x y ≠ 0 := fun h0 => by
    cases hx : x.2.1
    · exact hturn ⟨h0, hx, h⟩
    · unfold legsPassed at h0
      split_ifs at h0 with h1 h2
      exact h2 (Prod.Lex.toLex_lt_toLex.2
        (Or.inl (h.trans_lt (Bool.false_lt_true.trans_eq hx.symm))))
  have hmem : Sum.inl (Sum.inl x.1) ∈ K.chordSteps b x y := by
    rw [hsteps]
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨0, List.mem_range.2 (by omega),
      List.mem_cons_self⟩)
  rw [← hl] at hmem
  obtain ⟨a, ha, h⟩ := List.mem_map.1 hmem
  exact ⟨x.1, Sum.inl.inj h ▸ ha⟩

end FurtherTheorems.WalkerWang

open FurtherTheorems.WalkerWang

namespace FurtherNotions.BoundaryStrings.StringPath

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {Q : Type*} {K : PlaquetteCurves Γ Q} (C : StringPath K)
  (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir}) (s : M)

/-- The steps along a chord act on the state of its vertex and the junction. -/
theorem prod_chordSteps {x : Γ.SidePoint K.mid K.corner} (hx : Γ.vert x.1 ∈ C.vertices)
    {l : List (D ⊕ (D × Bool × Bool))} (hl : K.chordSteps b x (K.chord x) = l.map Sum.inl) :
    ((K.chordSteps b x (K.chord x)).map (C.stepMatrix T B b s)).reverse.prod =
      liftAt (⟨_, hx⟩ : C.vertices) (l.map (T.localStep B Γ b s)).reverse.prod := by
  rw [liftAt_list_prod, List.map_reverse, List.map_map, hl, List.map_map]
  refine congrArg List.prod (congrArg List.reverse (List.map_congr_left fun σ hσ => ?_))
  have hv := (vert_of_mem_chordSteps (hl ▸ List.mem_map_of_mem hσ)).1
  generalize Γ.vert x.1 = w at hx hv
  ext Y' Y
  obtain d | ⟨d, top, back⟩ := σ
  · obtain rfl : Γ.vert d = w := hv d rfl
    simp only [Function.comp_apply, stepMatrix, liftAt, FusionTheory.localStep, Matrix.of_apply,
      dif_pos hx]
  · simp only [Function.comp_apply, stepMatrix, liftAt, FusionTheory.localStep, Matrix.of_apply]
    by_cases h : Y'.1 = Y.1
    · simp [h]
    · rw [if_neg h]
      split_ifs with h1 h2
      · exact absurd (funext fun u => if hu : u = ⟨w, hx⟩ then hu ▸ h2 else h1 u hu) h
      all_goals rfl

variable {C T B b s} in
/-- The steps along a chord have orthonormal columns where the string has been laid, and lay it
further. -/
theorem isLaid_chord {x x' : Γ.SidePoint K.mid K.corner} (hd : x'.1 = (K.next x).1)
    (hm : x'.2.1 = (K.next x).2.1)
    (hne : x.2.1 = false → x'.2.1 = false → Γ.edge x.1 ≠ Γ.edge x'.1)
    (hx : Γ.vert x.1 ∈ C.vertices) {lab : E → M} {S : Set E}
    {Z : (C.vertices → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)}
    (hZ : IsLaid b s lab C.vertices S (x.1, K.sideOfEnd b x) Z) :
    let N := ((K.chordSteps b x (K.chord x)).map (C.stepMatrix T B b s)).reverse.prod
    (∀ Z', (N.conjTranspose * N) Z Z' = if Z = Z' then 1 else 0) ∧
      ∀ U, N U Z ≠ 0 →
        IsLaid b s lab C.vertices S ((K.chord x).1, K.sideOfEnd b (K.chord x)) U := by
  obtain ⟨l, hl, hw, -⟩ := exists_isWalk_chordSteps (b := b) hd hm hne
  intro N
  have hN : N = _ := C.prod_chordSteps T B b s hx hl
  rw [hN]
  exact ⟨conjTranspose_mul_liftAt fun y => conjTranspose_mul_prod_apply K.trivalent hw
    (hZ.fits ⟨_, hx⟩ rfl) y, fun U => hZ.of_liftAt_ne_zero rfl (K.chord_vert x) fun X' X h =>
      have h := fits_of_prod_ne_zero K.trivalent hw h
      ⟨h.1.1, h.2.2⟩⟩

omit [Fintype M] [DecidableEq M] [DecidableEq V] in
/-- Across the middle of an edge the end is on the other side. -/
theorem sideOfEnd_next {x x' : Γ.SidePoint K.mid K.corner} (hd : x'.1 = (K.next x).1)
    (hm : x'.2.1 = (K.next x).2.1) (hx' : x'.2.1 = false) :
    x'.1 = Γ.flip (K.chord x).1 ∧ K.sideOfEnd b x' = !K.sideOfEnd b (K.chord x) := by
  have hy : (K.chord x).2.1 = false := (joinPoint_side _).symm.trans (hm.symm.trans hx')
  have hd' : x'.1 = Γ.flip (K.chord x).1 := hd.trans (joinPoint_dart_of_mid hy)
  refine ⟨hd', ?_⟩
  rw [sideOfEnd, sideOfEnd, hx', hy, hd', Γ.edge_flip_apply, Bool.false_or, Bool.false_or]
  by_cases h : b.1 (Γ.edge (K.chord x).1) = (K.chord x).1
  · rw [decide_eq_true h, decide_eq_false (fun h' => Γ.flip_ne _ (h'.symm.trans h))]
    rfl
  · rw [decide_eq_false h, decide_eq_true (b.2.dir_edge_eq_flip h)]
    rfl

omit [Fintype M] [DecidableEq M] [DecidableEq V] in
/-- Across a corner the end stays where it is. -/
theorem sideOfEnd_next_of_corner {x x' : Γ.SidePoint K.mid K.corner} (hd : x'.1 = (K.next x).1)
    (hm : x'.2.1 = (K.next x).2.1) (hx' : x'.2.1 = true) :
    x'.1 = (K.chord x).1 ∧ K.sideOfEnd b x' = K.sideOfEnd b (K.chord x) := by
  have hy : (K.chord x).2.1 = true := (joinPoint_side _).symm.trans (hm.symm.trans hx')
  exact ⟨hd.trans (joinPoint_dart_of_corner hy), by simp [sideOfEnd, hx', hy]⟩

variable {C T B b s} in
/-- The string is laid up to the next point. -/
theorem isLaid_next {x x' : Γ.SidePoint K.mid K.corner} (hd : x'.1 = (K.next x).1)
    (hm : x'.2.1 = (K.next x).2.1) (hx : Γ.vert x.1 ∈ C.vertices) (hx' : Γ.vert x'.1 ∈ C.vertices)
    {lab : E → M} {S : Set E} (hS : x'.2.1 = false → Γ.edge x'.1 ∉ S)
    {Z : (C.vertices → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)}
    (hZ : IsLaid b s lab C.vertices S ((K.chord x).1, K.sideOfEnd b (K.chord x)) Z) :
    IsLaid b s lab C.vertices (S ∪ {e | x'.2.1 = false ∧ Γ.edge x'.1 = e})
      (x'.1, K.sideOfEnd b x') Z := by
  cases h : x'.2.1
  · obtain ⟨h₁, h₂⟩ := sideOfEnd_next b hd hm h
    have he : Γ.edge x'.1 = Γ.edge (K.chord x).1 := by rw [h₁, Γ.edge_flip_apply]
    have h := hZ.cross (w := ⟨_, hx⟩) (w' := ⟨_, hx'⟩) (K.chord_vert x) (congrArg Γ.vert h₁.symm)
      (he ▸ hS h)
    rw [h₁, h₂]
    refine IsLaid.mono (Set.insert_subset ?_ Set.subset_union_left) h
    exact Or.inr ⟨rfl, Γ.edge_flip_apply _⟩
  · obtain ⟨h₁, h₂⟩ := sideOfEnd_next_of_corner b hd hm h
    rw [h₁, h₂]
    exact hZ.mono Set.subset_union_left

omit [Fintype M] [DecidableEq M] [DecidableEq V] in
/-- The next point of a path is on the same middle or corner as that of its curve. -/
theorem next_eq {x y : Γ.SidePoint K.mid K.corner} (h : y = K.next x ∨
      ∃ d top i j, K.next x = ⟨d, false, top, i⟩ ∧ y = ⟨d, false, top, j⟩) :
    y.1 = (K.next x).1 ∧ y.2.1 = (K.next x).2.1 := by
  rcases h with rfl | ⟨d, top, i, j, h, rfl⟩
  · exact ⟨rfl, rfl⟩
  · rw [h]
    exact ⟨rfl, rfl⟩

variable {C T B b s} in
/-- The steps along a part of a path from `x` to `z` have orthonormal columns where the string has
been laid up to `x`, and lay it up to `z`. -/
theorem isLaid_path {lab : E → M} {A : Set E} {z : Γ.SidePoint K.mid K.corner}
    (hz : z.2.1 = false) : ∀ (l : List (Γ.SidePoint K.mid K.corner)) (x) (S : Set E) (Z),
    (x :: (l ++ [z])).IsChain (fun x y => y.1 = (K.next x).1 ∧ y.2.1 = (K.next x).2.1) →
    (x :: (l ++ [z])).Pairwise
      (fun x y => x.2.1 = false → y.2.1 = false → Γ.edge x.1 ≠ Γ.edge y.1) →
    (∀ y ∈ x :: l, Γ.vert y.1 ∈ C.vertices) → (∀ y ∈ l, y.2.1 = false → Γ.edge y.1 ∈ A) →
    S ⊆ A → (∀ y ∈ l, y.2.1 = false → Γ.edge y.1 ∉ S) →
    IsLaid b s lab C.vertices S (x.1, K.sideOfEnd b x) Z →
    let N := (((x :: l).flatMap fun x => K.chordSteps b x (K.chord x)).map
      (C.stepMatrix T B b s)).reverse.prod
    (∀ Z', (N.conjTranspose * N) Z Z' = if Z = Z' then 1 else 0) ∧
      ∀ U, N U Z ≠ 0 → IsLaid b s lab C.vertices A (Γ.flip z.1, !K.sideOfEnd b z) U := by
  intro l
  induction l with
  | nil =>
    intro x S Z hc hp hv _ hS _ hZ
    obtain ⟨hd, hm⟩ := (List.isChain_cons_cons.1 hc).1
    have h := isLaid_chord (B := B) hd hm ((List.pairwise_cons.1 hp).1 z (by simp))
      (hv x (by simp)) hZ
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨h.1, fun U hU => ?_⟩
    obtain ⟨h₁, h₂⟩ := sideOfEnd_next b hd hm hz
    rw [h₁, h₂, Γ.flip_flip, Bool.not_not]
    exact (h.2 U hU).mono hS
  | cons x' l ih =>
    intro x S Z hc hp hv hA hS hl hZ
    obtain ⟨⟨hd, hm⟩, hc⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨hx, hp⟩ := List.pairwise_cons.1 hp
    have h := isLaid_chord (B := B) hd hm (hx x' (by simp)) (hv x (by simp)) hZ
    have ih := fun U hU => ih x' (S ∪ {e | x'.2.1 = false ∧ Γ.edge x'.1 = e}) U hc hp
      (fun y hy => hv y (List.mem_cons_of_mem _ hy)) (fun y hy => hA y (List.mem_cons_of_mem _ hy))
      (Set.union_subset hS fun e he => he.2 ▸ hA x' List.mem_cons_self he.1)
      (fun y hy hy0 he => he.elim (hl y (List.mem_cons_of_mem _ hy) hy0) fun he =>
        (List.pairwise_cons.1 hp).1 y (by simp [hy]) he.1 hy0 he.2)
      (isLaid_next hd hm (hv x (by simp)) (hv x' (by simp)) (hl x' (by simp)) (h.2 U hU))
    rw [List.flatMap_cons, List.map_append, List.reverse_append, List.prod_append]
    refine ⟨conjTranspose_mul_mul_apply h.1 fun U hU => (ih U hU).1, fun U' hU' => ?_⟩
    obtain ⟨U, -, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero hU'
    exact (ih U (right_ne_zero_of_mul hU)).2 U' (left_ne_zero_of_mul hU)

variable {C T B b s} in
/-- The junction at the start of a non-zero entry of the steps along a part of a path fits there. -/
theorem fits_of_prod_ne_zero {z : Γ.SidePoint K.mid K.corner} (hz : z.2.1 = false)
    {U : (C.vertices → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)} :
    ∀ (l : List (Γ.SidePoint K.mid K.corner)) (x) (Z),
    (x :: (l ++ [z])).IsChain (fun x y => y.1 = (K.next x).1 ∧ y.2.1 = (K.next x).2.1) →
    (x :: (l ++ [z])).Pairwise
      (fun x y => x.2.1 = false → y.2.1 = false → Γ.edge x.1 ≠ Γ.edge y.1) →
    ∀ hv : ∀ y ∈ x :: l, Γ.vert y.1 ∈ C.vertices,
    (((x :: l).flatMap fun x => K.chordSteps b x (K.chord x)).map
      (C.stepMatrix T B b s)).reverse.prod U Z ≠ 0 →
    T.Fits Γ b s (x.1, K.sideOfEnd b x) (Z.1 ⟨_, hv x List.mem_cons_self⟩, Z.2) := by
  have key : ∀ {x x' : Γ.SidePoint K.mid K.corner}, x'.1 = (K.next x).1 →
      x'.2.1 = (K.next x).2.1 → (x.2.1 = false → x'.2.1 = false → Γ.edge x.1 ≠ Γ.edge x'.1) →
      ∀ (hx : Γ.vert x.1 ∈ C.vertices) {Y Z},
        ((K.chordSteps b x (K.chord x)).map (C.stepMatrix T B b s)).reverse.prod Y Z ≠ 0 →
        (T.Fits Γ b s (x.1, K.sideOfEnd b x) (Z.1 ⟨_, hx⟩, Z.2) ↔
          T.Fits Γ b s ((K.chord x).1, K.sideOfEnd b (K.chord x)) (Y.1 ⟨_, hx⟩, Y.2)) ∧
        (x'.2.1 = false → T.Fits Γ b s (x.1, K.sideOfEnd b x) (Z.1 ⟨_, hx⟩, Z.2)) := by
    intro x x' hd hm hne hx Y Z h
    obtain ⟨l, hl, -, hslide⟩ := exists_isWalk_chordSteps (b := b) hd hm hne
    have hw := chordSteps_isEndWalk (b := b) K.trivalent x _ (K.chord_vert x)
    rw [C.prod_chordSteps T B b s hx hl] at h
    have h := (ite_ne_right_iff.1 h).2
    have hmap : l.map (T.localStep B Γ b s) =
        (K.chordSteps b x (K.chord x)).map (PlaquetteCurves.localStep (Γ := Γ) T B b s) := by
      rw [hl, List.map_map]
      refine List.map_congr_left fun σ _ => ?_
      obtain d | ⟨d, top, back⟩ := σ <;> rfl
    rw [hmap] at h
    obtain ⟨h₁, h₂, -⟩ := fits_of_localStep_prod_ne_zero K.trivalent hw h
    refine ⟨h₁, fun h => h₂ ?_⟩
    obtain ⟨d, hd⟩ := hslide h
    exact ⟨d, hl ▸ List.mem_map_of_mem hd⟩
  intro l
  induction l with
  | nil =>
    intro x Z hc hp hv h
    obtain ⟨hd, hm⟩ := (List.isChain_cons_cons.1 hc).1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    exact (key hd hm ((List.pairwise_cons.1 hp).1 z (by simp)) _ h).2 hz
  | cons x' l ih =>
    intro x Z hc hp hv h
    obtain ⟨⟨hd, hm⟩, hc⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨hx, hp⟩ := List.pairwise_cons.1 hp
    rw [List.flatMap_cons, List.map_append, List.reverse_append, List.prod_append] at h
    obtain ⟨Y, -, hY⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h₁, h₂⟩ := key hd hm (hx x' (by simp)) (hv x (by simp)) (right_ne_zero_of_mul hY)
    cases h' : x'.2.1
    · exact h₂ h'
    have h := ih x' Y hc hp (fun y hy => hv y (List.mem_cons_of_mem _ hy)) (left_ne_zero_of_mul hY)
    obtain ⟨h₃, h₄⟩ := sideOfEnd_next_of_corner b hd hm h'
    have hw : (⟨_, hv x' (by simp)⟩ : C.vertices) = ⟨_, hv x (by simp)⟩ :=
      Subtype.ext ((congrArg Γ.vert h₃).trans (K.chord_vert x))
    rw [hw, h₃, h₄] at h
    exact h₁.2 h

end FurtherNotions.BoundaryStrings.StringPath
