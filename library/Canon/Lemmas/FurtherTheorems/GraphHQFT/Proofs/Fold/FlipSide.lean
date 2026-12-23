/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Outgoing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Reading
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Diagonals

/-!
# The other diagonal of two triangles of a region

Two triangles of a region make a quadrilateral, which has the other diagonal as well.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.swap`: the region with the other diagonal.

## Main results

* `FurtherTheorems.GraphHQFT.Region.isRegular_swap`: it is regular.
* `FurtherTheorems.GraphHQFT.Region.sum_swap`: its state sum.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem FieldTheoryResults.DeltaSurface

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

theorem injective_update {α β : Type*} [DecidableEq α] {f : α → β} (hf : Injective f) {i : α}
    {a : β} (h : ∀ l, l ≠ i → f l ≠ a) : Injective (update f i a) := fun l l' e => by
  by_cases hl : l = i <;> by_cases hl' : l' = i
  · rw [hl, hl']
  · rw [hl, update_self, update_of_ne hl'] at e
    exact absurd e.symm (h l' hl')
  · rw [hl', update_self, update_of_ne hl] at e
    exact absurd e (h l hl)
  · rw [update_of_ne hl, update_of_ne hl'] at e
    exact hf e

theorem eq_update_update {α β : Type*} [DecidableEq α] {f g : α → β} {i j : α} {a b : β}
    (h : ∀ l, l ≠ i → l ≠ j → g l = f l) (hi : g i = a) (hj : g j = b) :
    g = update (update f i a) j b := funext fun l => by
  by_cases hl : l = j
  · rw [hl, hj, update_self]
  rw [update_of_ne hl]
  by_cases hl' : l = i
  · rw [hl', hi, update_self]
  · rw [update_of_ne hl', h l hl' hl]

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} (P : Region X x)

open scoped Classical in
/-- **The region with the other diagonal** of a quadrilateral with the corners `0`, `1`, `2`, `3`.
The triangles `023` and `012` are replaced by `013` and `123`. -/
def swap (i j : P.Index) (flat : C(stdSimplex ℝ (Fin 4), P.around.W)) : Region X x :=
  P.withTriangles (update (update P.face i (flat.comp (tetraSide 2))) j (flat.comp (tetraSide 0)))

/-- **A flat tetrahedron on two triangles** `i` and `j`, which are its sides `023` and `012`. -/
structure IsFlatOn (w : Slant) (flat : C(stdSimplex ℝ (Fin 4), P.around.W)) (i j : P.Index) :
    Prop where
  pos_iff : ∀ l, 0 < w.coord l ↔ l = 0 ∨ l = 2
  flat_eq_iff : ∀ {y y'}, flat y = flat y' ↔ ∃ s, ∀ i, y' i = y i + s * w.coord i
  face_fst : P.face i = flat.comp (tetraSide 1)
  face_snd : P.face j = flat.comp (tetraSide 3)

variable {P} {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G} {w : Slant}
  {flat : C(stdSimplex ℝ (Fin 4), P.around.W)} {i j : P.Index}

theorem IsFlatOn.neg_iff (h : P.IsFlatOn w flat i j) (l : Fin 4) :
    w.coord l < 0 ↔ l = 1 ∨ l = 3 := by
  rw [← not_iff_not, not_lt, (w.coord_ne l).symm.le_iff_lt, h.pos_iff]
  revert l
  decide

theorem IsFlatOn.ne (h : P.IsFlatOn w flat i j) : i ≠ j := fun e =>
  absurd (comp_tetraSide_injective h.flat_eq_iff
    (h.face_fst.symm.trans ((congrArg P.face e).trans h.face_snd))) (by decide)

open scoped Classical in
theorem swap_fst (h : i ≠ j) : (P.swap i j flat).face i = flat.comp (tetraSide 2) :=
  (update_of_ne h _ _).trans (update_self _ _ P.face)

open scoped Classical in
theorem swap_snd : (P.swap i j flat).face j = flat.comp (tetraSide 0) :=
  update_self _ _ (update P.face i (flat.comp (tetraSide 2)))

open scoped Classical in
theorem swap_of_ne {l : P.Index} (hi : l ≠ i) (hj : l ≠ j) :
    (P.swap i j flat).face l = P.face l :=
  (update_of_ne hj _ _).trans (update_of_ne hi _ _)

theorem IsFlatOn.exists_ne (h : P.IsFlatOn w flat i j) (l : Fin 4) :
    ∃ l' ≠ l, 0 < w.coord l' := by
  by_cases hl : l = 0
  · exact ⟨2, hl ▸ by decide, (h.pos_iff 2).2 (.inr rfl)⟩
  · exact ⟨0, Ne.symm hl, (h.pos_iff 0).2 (.inl rfl)⟩

/-- The triangles `i` and `j` as sides of the tetrahedron. -/
def flatIndex (w : Slant) (i j : P.Index) (l : {l // w.coord l < 0}) : P.Index :=
  if l.1 = 1 then i else j

theorem IsFlatOn.range_flatIndex (h : P.IsFlatOn w flat i j) :
    range (flatIndex w i j) = {i, j} := by
  ext l
  constructor
  · rintro ⟨m, rfl⟩
    unfold flatIndex
    split_ifs
    exacts [.inl rfl, .inr rfl]
  · rintro (rfl | rfl)
    exacts [⟨⟨1, (h.neg_iff 1).2 (.inl rfl)⟩, if_pos rfl⟩,
      ⟨⟨3, (h.neg_iff 3).2 (.inr rfl)⟩, if_neg (show (3 : Fin 4) ≠ 1 by decide)⟩]

theorem IsFlatOn.face_flatIndex (h : P.IsFlatOn w flat i j) (l : {l // w.coord l < 0}) :
    P.face (flatIndex w i j l) = flat.comp (tetraSide l) := by
  rcases (h.neg_iff l).1 l.2 with hl | hl <;> simp [flatIndex, hl, h.face_fst, h.face_snd]

/-- The exchange of the triangles. -/
def IsFlatOn.fold (h : P.IsFlatOn w flat i j) (hP : P.IsRegular) :
    P.Fold (P.swap i j flat).face where
  slant := w
  exists_ne := h.exists_ne
  flat := flat
  flat_eq_iff := h.flat_eq_iff
  index := flatIndex w i j
  face_index := h.face_flatIndex
  length_eq := hP.length_eq_zero h.exists_ne h.flat_eq_iff h.face_flatIndex
  exists_old l hl := by
    rw [h.range_flatIndex] at hl
    exact ⟨l, swap_of_ne (fun e => hl (.inl e)) fun e => hl (.inr e)⟩
  exists_new l hl := by
    rcases (h.pos_iff l).1 hl with rfl | rfl
    exacts [⟨j, swap_snd⟩, ⟨i, swap_fst h.ne⟩]
  face_cases l := by
    rw [h.range_flatIndex]
    by_cases hj : l = j
    · exact .inr ⟨0, (h.pos_iff 0).2 (.inl rfl), hj ▸ swap_snd⟩
    by_cases hi : l = i
    · exact .inr ⟨2, (h.pos_iff 2).2 (.inr rfl), hi.symm ▸ swap_fst h.ne⟩
    · exact .inl ⟨l, fun e => e.elim hi hj, swap_of_ne hi hj⟩

theorem IsFlatOn.flat_vertex_notMem (h : P.IsFlatOn w flat i j) (hP : P.IsRegular) (r : Fin 4) :
    flat (stdSimplex.vertex r) ∉ P.graph := by
  obtain ⟨l, hl⟩ : ∃ l : {l // w.coord l < 0}, r ≠ l := by
    by_cases hr : r = 1
    · exact ⟨⟨3, (h.neg_iff 3).2 (.inr rfl)⟩, hr ▸ (by decide : (1 : Fin 4) ≠ 3)⟩
    · exact ⟨⟨1, (h.neg_iff 1).2 (.inl rfl)⟩, hr⟩
  obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hl
  rw [← tetraSide_vertex]
  exact DFunLike.congr_fun (h.face_flatIndex l) (stdSimplex.vertex m) ▸ hP.vertex_notMem _ m

theorem IsFlatOn.injective_swap (h : P.IsFlatOn w flat i j) (hP : P.IsRegular) :
    Injective (P.swap i j flat).face := by
  classical
  have hi := comp_tetraSide_injective h.flat_eq_iff
  have key : ∀ l, l ≠ i → ∀ m, m = 0 ∨ m = 2 → P.face l ≠ flat.comp (tetraSide m) :=
    fun l hl m hm e => by
      by_cases hj : l = j
      · have := hi (h.face_snd.symm.trans (hj ▸ e))
        rcases hm with rfl | rfl <;> exact absurd this (by decide)
      · exact (h.fold hP).notMem_range_of_new ((h.pos_iff m).2 hm) e fun hl' =>
          (h.range_flatIndex.subset hl').elim hl hj
  refine injective_update (injective_update hP.isProper.injective_face fun l hl =>
    key l hl 2 (.inr rfl)) fun l hl e => ?_
  by_cases hl' : l = i
  · exact absurd (hi ((update_self _ _ P.face).symm.trans (hl' ▸ e))) (by decide)
  · exact key l hl' 0 (.inl rfl) ((update_of_ne hl' _ _).symm.trans e)

/-- The region with the other diagonal is regular. -/
theorem isRegular_swap (hP : P.IsRegular) (h : P.IsFlatOn w flat i j) :
    (P.swap i j flat).IsRegular := by
  refine (h.fold hP).isRegular hP (h.injective_swap hP) fun l m => ?_
  rcases (h.fold hP).face_cases l with ⟨l', -, e⟩ | ⟨r, -, e⟩ <;> rw [e]
  · exact hP.vertex_notMem l' m
  · exact (congrArg flat (tetraSide_vertex r m)).symm ▸ h.flat_vertex_notMem hP _

/-- The triangles keep their signs. -/
theorem isOutgoing_swap (hP : P.IsRegular) (h : P.IsFlatOn w flat i j) {b : Bool}
    (hb : P.IsOutgoing φ i b) :
    (P.swap i j flat).IsOutgoing φ i b ∧ (P.swap i j flat).IsOutgoing φ j b := by
  let l : {l // w.coord l < 0} := ⟨1, (h.neg_iff 1).2 (.inl rfl)⟩
  have hi : P.IsOutgoing φ (flatIndex w i j l) b := by rwa [flatIndex, if_pos rfl]
  have h₂ := (h.fold hP).isOutgoing_new hP (isRegular_swap hP h) (i := l) hi
    ((h.pos_iff 2).2 (.inr rfl)) (swap_fst h.ne)
  have h₀ := (h.fold hP).isOutgoing_new hP (isRegular_swap hP h) (i := l) hi
    ((h.pos_iff 0).2 (.inl rfl)) swap_snd
  cases b
  exacts [⟨h₂, h₀⟩, ⟨h₂, h₀⟩]

/-- The other triangles keep their signs as well. -/
theorem isOutgoing_swap_of_ne (hP : P.IsRegular) (h : P.IsFlatOn w flat i j) {l : P.Index}
    (hi : l ≠ i) (hj : l ≠ j) {b : Bool} (hb : P.IsOutgoing φ l b) :
    (P.swap i j flat).IsOutgoing φ l b :=
  (h.fold hP).isOutgoing_old hP hb (swap_of_ne hi hj)

theorem IsFlatOn.isFlip (h : P.IsFlatOn w flat i j) (hP : P.IsRegular) :
    (h.fold hP).IsFlip 1 3 0 2 :=
  ⟨by decide, by decide, h.neg_iff, h.pos_iff⟩

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [Nonempty R.Label]

open scoped Classical in
/-- **The state sum with the other diagonal.** -/
theorem sum_swap (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hd : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (h : P.IsFlatOn w flat i j) {b : Bool}
    (hb : P.IsOutgoing φ i b) {g g' : G} (hg : P.IsSideDegree φ i 0 g)
    (hg' : P.IsSideDegree φ j 0 g')
    (Ψ : (P.Index → Fin 3 → R.Label) → (P.Index → ℕ) → k) :
    (P.swap i j flat).sum φ R
        (fun χ s => Ψ ((P.swap i j flat).sides χ) ((P.swap i j flat).middles s)) =
      P.sum φ R fun χ s =>
        let L := P.sides χ i
        let L' := P.sides χ j
        ∑ z ∈ R.labelsOfDegree (g * g'), R.weight z *
          ∑ n ∈ Finset.range (R.rank z (L 1) (L' 2)), ∑ n' ∈ Finset.range (R.rank (L 0) z (L' 0)),
            (if b then R.gn else R.gp) (L' 2) (L 2) (L' 0) (L 0) z (L 1) n' (P.middles s i) n
                (P.middles s j) *
              Ψ (update (update (P.sides χ) i ![z, L 1, L' 2]) j ![L 0, z, L' 0])
                (update (update (P.middles s) i n) j n') := by
  obtain ⟨S, -⟩ := hP.exists_system φ
  obtain ⟨a, ha, hai⟩ := S.exists_faceMapping_eq hP.isProper i
  have hP' := isRegular_swap hP h
  have h₁ : w.coord 1 < 0 := (h.neg_iff 1).2 (.inl rfl)
  have h₃ : w.coord 3 < 0 := (h.neg_iff 3).2 (.inr rfl)
  have h₀ : 0 < w.coord 0 := (h.pos_iff 0).2 (.inl rfl)
  have hl : flatIndex w i j ⟨1, h₁⟩ = i := if_pos rfl
  have hl' : flatIndex w i j ⟨3, h₃⟩ = j := if_neg (show (3 : Fin 4) ≠ 1 by decide)
  have hz : (P.swap i j flat).IsSideDegree φ j 1 (g * g') := hP'.isProper.isSideDegree_mul
    ((h.fold hP).isSideDegree_of_eq hP hP' h₀ swap_snd (i' := ⟨1, h₁⟩) (l' := 0)
      (show P.IsSideDegree φ (flatIndex w i j ⟨1, h₁⟩) 0 g from hl.symm ▸ hg) (by
        rw [tetraSide_sideMiddlePoint, tetraSide_sideMiddlePoint]
        rfl))
    ((h.fold hP).isSideDegree_of_eq hP hP' h₀ swap_snd (i' := ⟨3, h₃⟩) (l' := 0)
      (show P.IsSideDegree φ (flatIndex w i j ⟨3, h₃⟩) 0 g' from hl'.symm ▸ hg') (by
        rw [tetraSide_sideMiddlePoint, tetraSide_sideMiddlePoint]
        rfl))
  refine ((h.isFlip hP).sum_eq hP hP' hγ hd S ha (i := ⟨1, h₁⟩) (fun q => (hai q).trans
    (congrArg (P.face · q) hl.symm)) (pos := !b) (by
      rw [hb S a ha hai]
      cases b <;> rfl) (l := j) (m := 1) swap_snd (by decide) hz
    ((P.swap i j flat).isWeight_read Ψ)).trans (congrArg _ (funext₂ fun χ s => ?_))
  set L := P.sides χ i
  set L' := P.sides χ j
  have hLm : ∀ m, χ (flat (tetraSide 1 (sideMiddlePoint m))) = L m := fun m =>
    congrArg χ (DFunLike.congr_fun h.face_fst _).symm
  have hLm' : ∀ m, χ (flat (tetraSide 3 (sideMiddlePoint m))) = L' m := fun m =>
    congrArg χ (DFunLike.congr_fun h.face_snd _).symm
  simp only [tetraSide_sideMiddlePoint] at hLm hLm'
  refine Finset.sum_congr rfl fun z _ => congrArg (R.weight z * ·) (Finset.sum_comm.trans ?_)
  set μ := update (χ ∘ flat) (edgeMiddle 1 3) z
  have hμ : ∀ {u v}, u < v → (u = 1 → v ≠ 3) → μ (edgeMiddle u v) = χ (flat (edgeMiddle u v)) :=
    fun huv h' => update_of_ne (fun e => by
      obtain ⟨h₁, h₂⟩ := edgeMiddle_injective huv (by decide) e
      exact h' h₁ h₂) _ _
  have h13 : μ (edgeMiddle 1 3) = z := update_self ..
  have h01 : μ (edgeMiddle 0 1) = L' 2 := (hμ (by decide) (by decide)).trans (hLm' 2)
  have h02 : μ (edgeMiddle 0 2) = L 2 := (hμ (by decide) (by decide)).trans (hLm 2)
  have h03 : μ (edgeMiddle 0 3) = L 1 := (hμ (by decide) (by decide)).trans (hLm 1)
  have h12 : μ (edgeMiddle 1 2) = L' 0 := (hμ (by decide) (by decide)).trans (hLm' 0)
  have h23 : μ (edgeMiddle 2 3) = L 0 := (hμ (by decide) (by decide)).trans (hLm 0)
  have hr : sideRank R μ 2 = R.rank z (L 1) (L' 2) := by
    simp only [sideRank, tetraSide_sideMiddlePoint]
    exact congr (congrArg₂ R.rank h13 h03) h01
  have hr' : sideRank R μ 0 = R.rank (L 0) z (L' 0) := by
    simp only [sideRank, tetraSide_sideMiddlePoint]
    exact congr (congrArg₂ R.rank h23 h13) h12
  -- the points on the new triangles and those that no other triangle has
  have hh : ∀ {m} q, m = 0 ∨ m = 2 → w.height (tetraSide m q) = 0 := fun q hm =>
    Slant.height_eq_zero_iff.2 ⟨_, (h.pos_iff _).2 hm, tetraSide_apply_self _ _⟩
  have hh' : w.height (edgeMiddle 1 3) = 0 := Slant.height_eq_zero_iff.2 ⟨0, h₀,
    (edgeMiddle_apply_eq_zero_iff (by decide)).2 (by decide)⟩
  have ho : ∀ {l}, l ≠ i → l ≠ j → l ∉ range (h.fold hP).index := fun hi hj hl =>
    (h.range_flatIndex.subset hl).elim hi hj
  have hf : faceMiddle 0 ≠ faceMiddle 2 := faceMiddle_injective.ne (by decide)
  have hfl : ∀ {m}, m = 0 ∨ m = 2 → w.length (faceMiddle m) ≠ 0 := fun {m} hm =>
    Slant.length_ne_zero fun l hl e => by
      obtain rfl := (faceMiddle_eq_zero_iff _ _).1 e
      exact hl.not_gt ((h.pos_iff _).2 hm)
  have hel : w.length (edgeMiddle 1 3) ≠ 0 := Slant.length_ne_zero fun l hl e =>
    ((h.neg_iff l).1 hl).elim ((edgeMiddle_apply_eq_zero_iff (by decide)).1 e).1
      ((edgeMiddle_apply_eq_zero_iff (by decide)).1 e).2
  refine Finset.sum_congr (congrArg Finset.range hr) fun n _ =>
    Finset.sum_congr (congrArg Finset.range hr') fun n' _ => ?_
  set r := update (update (s ∘ flat) (faceMiddle 0) n') (faceMiddle 2) n
  have hr₀ : r (faceMiddle 0) = n' := (update_of_ne hf _ _).trans (update_self ..)
  have hr₂ : r (faceMiddle 2) = n := update_self ..
  have hr : ∀ {m}, m ≠ 0 → m ≠ 2 → r (faceMiddle m) = s (flat (faceMiddle m)) := fun h₀ h₂ =>
    (update_of_ne (faceMiddle_injective.ne h₂) _ _).trans
      (update_of_ne (faceMiddle_injective.ne h₀) _ _)
  have hr₁ : r (faceMiddle 1) = P.middles s i := (hr (by decide) (by decide)).trans
    (congrArg s (DFunLike.congr_fun h.face_fst _).symm)
  have hr₃ : r (faceMiddle 3) = P.middles s j := (hr (by decide) (by decide)).trans
    (congrArg s (DFunLike.congr_fun h.face_snd _).symm)
  have hs : ∀ {l m'}, m' = 0 ∨ m' = 2 → (P.swap i j flat).face l = flat.comp (tetraSide m') →
      ∀ m, update χ (flat (edgeMiddle 1 3)) z ((P.swap i j flat).face l (sideMiddlePoint m)) =
        μ (edgeMiddle (m'.succAbove (m.succAbove 0)) (m'.succAbove (m.succAbove 1))) :=
    fun {l m'} hm' e m => by
      rw [e, ← tetraSide_sideMiddlePoint]
      exact (h.fold hP).update_flat χ z hh' (hh _ hm')
  have hf' : flat (faceMiddle 0) ≠ flat (faceMiddle 2) := fun e =>
    hf ((h.fold hP).eq_of_flat_eq e ((hh _ (.inl rfl)).trans (hh _ (.inr rfl)).symm))
  refine congrArg₂ (· * ·) (Eq.trans (b := (if !b then R.gp else R.gn) (μ (edgeMiddle 0 1))
    (μ (edgeMiddle 0 2)) (μ (edgeMiddle 1 2)) (μ (edgeMiddle 2 3)) (μ (edgeMiddle 1 3))
    (μ (edgeMiddle 0 3)) (r (faceMiddle 0)) (r (faceMiddle 1)) (r (faceMiddle 2))
    (r (faceMiddle 3))) rfl ?_) (congrArg₂ Ψ
      (eq_update_update (fun l hi hj => funext fun m => ?_) (funext fun m => ?_)
        (funext fun m => ?_)) (eq_update_update (fun l hi hj => ?_) ?_ ?_))
  · rw [h01, h02, h12, h23, h13, h03, hr₀, hr₁, hr₂, hr₃]
    cases b <;> rfl
  · show update χ (flat (edgeMiddle 1 3)) z ((P.swap i j flat).face l (sideMiddlePoint m)) = _
    rw [swap_of_ne (P := P) hi hj]
    exact update_of_ne ((h.fold hP).face_ne_flat (ho hi hj) hel _) _ _
  · refine (hs (.inr rfl) (swap_fst h.ne) m).trans ?_
    fin_cases m
    exacts [h13, h03, h01]
  · refine (hs (.inl rfl) swap_snd m).trans ?_
    fin_cases m
    exacts [h23, h13, h12]
  · show update (update s (flat (faceMiddle 0)) n') (flat (faceMiddle 2)) n
      ((P.swap i j flat).face l stdSimplex.barycenter) = _
    rw [swap_of_ne (P := P) hi hj]
    exact (update_of_ne ((h.fold hP).face_ne_flat (ho hi hj) (hfl (.inr rfl)) _) _ _).trans
      (update_of_ne ((h.fold hP).face_ne_flat (ho hi hj) (hfl (.inl rfl)) _) _ _)
  · show update (update s (flat (faceMiddle 0)) n') (flat (faceMiddle 2)) n
      ((P.swap i j flat).face i stdSimplex.barycenter) = _
    rw [swap_fst h.ne]
    exact update_self ..
  · show update (update s (flat (faceMiddle 0)) n') (flat (faceMiddle 2)) n
      ((P.swap i j flat).face j stdSimplex.barycenter) = _
    rw [swap_snd]
    exact (update_of_ne hf' _ _).trans (update_self ..)

end Region

end FurtherTheorems.GraphHQFT

end
