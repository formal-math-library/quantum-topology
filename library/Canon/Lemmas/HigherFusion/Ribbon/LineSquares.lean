import Canon.HigherFusion.Ribbon.Directions
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.HoCatLine
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The double delooping of the lines

The level `(a, b, •)` of the double delooping holds a line in each of the `a * b` squares of the
grid and one for each segment of the second index and each triple `p < q < r` of vertices of the
first; an operator adds up the lines it merges.  The triples are the simplices of a pointed
simplicial set without edges but the degenerate one, so that the first direction is not Segal
and its points over `⦋3⦌` are not all read from their edges; nothing changes at `(1, 1, •)`.  Its
levels `(1, 1, •)` have as
homotopy category the category of lines, with objects the two degrees and the two signs as
automorphisms; the tensor product of lines is compared with the sums in both directions.

## Main definitions

* `HigherFusion.LineSquares.lineSquares`: the double delooping of the lines.
* `HigherFusion.LineSquares.truncationMonoidal`, `HigherFusion.LineSquares.truncationBraided`:
  the monoidal category of lines on its levels `(1, 1, •)`, with a symmetry.
-/

noncomputable section

namespace HigherFusion.LineSquares

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

/-! ### The squares of a grid under operators -/

/-- The number of vertices that an operator sends below `c`. -/
def below {x y : SimplexCategory} (f : x ⟶ y) (c : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin (x.len + 1) => (f.toOrderHom j : ℕ) < c).card

/-- An operator sends a vertex below `c` exactly when the vertex is below that number. -/
theorem lt_iff_lt_below {x y : SimplexCategory} (f : x ⟶ y) (c : ℕ) (j : Fin (x.len + 1)) :
    (f.toOrderHom j : ℕ) < c ↔ (j : ℕ) < below f c := by
  constructor
  · intro h
    have hs : Finset.Iic j ⊆ Finset.univ.filter fun i => (f.toOrderHom i : ℕ) < c := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_le_of_lt (f.toOrderHom.monotone (Finset.mem_Iic.1 hi)) h
    have := Finset.card_le_card hs
    simp only [Fin.card_Iic] at this
    unfold below
    omega
  · intro h
    by_contra hn
    have hs : (Finset.univ.filter fun i => (f.toOrderHom i : ℕ) < c) ⊆ Finset.Iio j :=
      fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_Iio]
        by_contra hij
        exact hn (lt_of_le_of_lt (f.toOrderHom.monotone (not_lt.1 hij)) hi)
    have := Finset.card_le_card hs
    simp only [Fin.card_Iio] at this
    unfold below at h
    omega

/-- Counting below along a composite is counting twice. -/
theorem below_comp {x y z : SimplexCategory} (f : x ⟶ y) (g : y ⟶ z) (c : ℕ) :
    below (f ≫ g) c = below f (below g c) := by
  unfold below
  refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
  exact lt_iff_lt_below g c (f.toOrderHom j)

/-- Below nothing there is no vertex. -/
theorem below_zero {x y : SimplexCategory} (f : x ⟶ y) : below f 0 = 0 := by
  simp [below]

/-- Above everything all vertices count. -/
theorem below_top {x y : SimplexCategory} (f : x ⟶ y) (c : ℕ) (h : y.len < c) :
    below f c = x.len + 1 := by
  unfold below
  rw [Finset.filter_true_of_mem fun j _ => lt_of_le_of_lt (Fin.is_le _) h]
  simp

/-- An identity counts the vertices below. -/
theorem below_id (x : SimplexCategory) (c : ℕ) (h : c ≤ x.len + 1) : below (𝟙 x) c = c := by
  simp [below, Fin.card_filter_val_lt, h]

/-- The segment of `y` numbered by a count, if it is one. -/
def segmentAt (n c : ℕ) : Option (Fin n) :=
  if h : 0 < c ∧ c ≤ n then some ⟨c - 1, by omega⟩ else none

/-- An operator sends each segment of its target to the segment of its source that it lies in,
or to nothing. -/
def segment {x y : SimplexCategory} (f : x ⟶ y) (i : Fin y.len) : Option (Fin x.len) :=
  segmentAt x.len (below f ((i : ℕ) + 1))

/-- Segments compose. -/
theorem segment_comp {x y z : SimplexCategory} (f : x ⟶ y) (g : y ⟶ z) (i : Fin z.len) :
    segment (f ≫ g) i = (segment g i).bind (segment f) := by
  unfold segment
  rw [below_comp]
  generalize below g ((i : ℕ) + 1) = c
  by_cases h : 0 < c ∧ c ≤ y.len
  · simp [segmentAt, h, Nat.sub_add_cancel h.1]
  · rw [show segmentAt y.len c = none from dif_neg h, Option.bind_none]
    refine dif_neg fun h' => h ⟨?_, ?_⟩
    · by_contra hc
      rw [Nat.eq_zero_of_le_zero (not_lt.1 hc), below_zero] at h'
      exact lt_irrefl 0 h'.1
    · by_contra hc
      rw [below_top f c (not_le.1 hc)] at h'
      omega

/-- Counting below is monotone. -/
theorem below_mono {x y : SimplexCategory} (f : x ⟶ y) {c c' : ℕ} (h : c ≤ c') :
    below f c ≤ below f c' :=
  Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega

/-- An identity keeps segments. -/
theorem segment_id (x : SimplexCategory) (i : Fin x.len) : segment (𝟙 x) i = some i := by
  unfold segment
  rw [below_id x _ (by omega)]
  exact (dif_pos ⟨by omega, by omega⟩).trans (congrArg some (Fin.ext (by simp)))

/-- The segments and the triples of vertices of a simplex, by their counts. -/
def cellList (n : ℕ) : List (List ℕ) :=
  ((List.range n).map fun i => [i + 1]) ++ (List.range (n + 1)).flatMap fun p =>
    (List.range' (p + 1) (n - p)).flatMap fun q =>
      (List.range' (q + 1) (n - q)).map fun r => [p, q, r]

/-- The members of the list of segments and triples. -/
theorem mem_cellList {n : ℕ} {l : List ℕ} :
    l ∈ cellList n ↔ (∃ c, l = [c] ∧ 0 < c ∧ c ≤ n) ∨
      ∃ p q r, l = [p, q, r] ∧ p < q ∧ q < r ∧ r ≤ n := by
  simp only [cellList, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_range'_1]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨p, hp, q, hq, r, hr, rfl⟩)
    · exact Or.inl ⟨i + 1, rfl, by omega, by omega⟩
    · exact Or.inr ⟨p, q, r, rfl, by omega, by omega, by omega⟩
  · rintro (⟨c, rfl, h₀, h₁⟩ | ⟨p, q, r, rfl, h₀, h₁, h₂⟩)
    · exact Or.inl ⟨c - 1, by omega, by rw [Nat.sub_add_cancel h₀]⟩
    · exact Or.inr ⟨p, by omega, q, by omega, r, by omega, rfl⟩

/-- The list has no repetition. -/
theorem nodup_cellList (n : ℕ) : (cellList n).Nodup := by
  refine List.nodup_append.2 ⟨?_, List.nodup_flatMap.2 ⟨fun p _ => List.nodup_flatMap.2 ⟨fun q _ =>
    (List.nodup_range' _).map fun a b h => by simpa using h, ?_⟩, ?_⟩, ?_⟩
  · exact List.nodup_range.map fun a b h => by simpa using h
  · refine (List.nodup_range' _).imp ?_
    intro a b hab l h₁ h₂
    simp only [List.mem_map] at h₁ h₂
    obtain ⟨r, -, rfl⟩ := h₁
    obtain ⟨r', -, h⟩ := h₂
    simp only [List.cons.injEq] at h
    exact hab h.2.1.symm
  · refine List.nodup_range.imp ?_
    intro a b hab l h₁ h₂
    simp only [List.mem_flatMap, List.mem_map] at h₁ h₂
    obtain ⟨q, -, r, -, rfl⟩ := h₁
    obtain ⟨q', -, r', -, h⟩ := h₂
    simp only [List.cons.injEq] at h
    exact hab h.1.symm
  · intro a ha b hb hab
    subst hab
    simp only [List.mem_map, List.mem_flatMap] at ha hb
    obtain ⟨i, -, rfl⟩ := ha
    obtain ⟨p, -, q, -, r, -, h⟩ := hb
    simp at h

/-- The number of segments and triples. -/
abbrev cellCount (n : ℕ) : ℕ :=
  (cellList n).length

/-- The segment or triple with given counts, if there is one. -/
def cellAt (n : ℕ) (l : List ℕ) : Option (Fin (cellCount n)) :=
  if h : l ∈ cellList n then some ⟨(cellList n).idxOf l, List.idxOf_lt_length_iff.2 h⟩ else none

/-- An operator sends a segment or triple of its target to one of its source, or to nothing. -/
def cell {x y : SimplexCategory} (f : x ⟶ y) (i : Fin (cellCount y.len)) :
    Option (Fin (cellCount x.len)) :=
  cellAt x.len ((cellList y.len)[(i : ℕ)].map (below f))

/-- Segments and triples compose. -/
theorem cell_comp {x y z : SimplexCategory} (f : x ⟶ y) (g : y ⟶ z) (i : Fin (cellCount z.len)) :
    cell (f ≫ g) i = (cell g i).bind (cell f) := by
  unfold cell
  have hm : (cellList z.len)[(i : ℕ)] ∈ cellList z.len := List.getElem_mem _
  have e : (cellList z.len)[(i : ℕ)].map (below (f ≫ g)) =
      ((cellList z.len)[(i : ℕ)].map (below g)).map (below f) := by
    rw [List.map_map]
    exact List.map_congr_left fun c _ => below_comp f g c
  rw [e]
  generalize hl : (cellList z.len)[(i : ℕ)].map (below g) = l
  by_cases h : l ∈ cellList y.len
  · rw [show cellAt y.len l = some ⟨_, List.idxOf_lt_length_iff.2 h⟩ from dif_pos h]
    simp only [Option.bind_some, List.getElem_idxOf]
  · rw [show cellAt y.len l = none from dif_neg h, Option.bind_none]
    refine dif_neg fun h' => h ?_
    have hf : ∀ c, y.len < c → x.len < below f c := fun c hc => by
      rw [below_top f c hc]
      omega
    rcases mem_cellList.1 hm with ⟨c, hc, -⟩ | ⟨p, q, r, hc, -⟩ <;> rw [hc] at hl <;> subst hl <;>
      simp only [List.map_cons, List.map_nil] at h h' <;>
      rcases mem_cellList.1 h' with ⟨a, ha, h₀, h₁⟩ | ⟨a, a', a'', ha, h₀, h₁, h₂⟩ <;>
      simp only [List.cons.injEq, and_true, reduceCtorEq, and_false] at ha
    · refine absurd (mem_cellList.2 (Or.inl ⟨_, rfl, ?_, ?_⟩)) h
      · by_contra hn
        rw [Nat.eq_zero_of_le_zero (not_lt.1 hn), below_zero] at ha
        omega
      · by_contra hn
        have := hf _ (not_le.1 hn)
        omega
    · refine mem_cellList.2 (Or.inr ⟨_, _, _, rfl, ?_, ?_, ?_⟩)
      · by_contra hn
        have := below_mono f (not_lt.1 hn)
        omega
      · by_contra hn
        have := below_mono f (not_lt.1 hn)
        omega
      · by_contra hn
        have := hf _ (not_le.1 hn)
        omega

/-- An identity keeps segments and triples. -/
theorem cell_id (x : SimplexCategory) (i : Fin (cellCount x.len)) : cell (𝟙 x) i = some i := by
  unfold cell
  have hm : (cellList x.len)[(i : ℕ)] ∈ cellList x.len := List.getElem_mem _
  have e : (cellList x.len)[(i : ℕ)].map (below (𝟙 x)) = (cellList x.len)[(i : ℕ)] := by
    refine (List.map_congr_left (g := id) fun c hc => ?_).trans (List.map_id _)
    refine below_id x c ?_
    rcases mem_cellList.1 hm with ⟨a, ha, -, h₁⟩ | ⟨a, a', a'', ha, h₀, h₁, h₂⟩ <;> rw [ha] at hc
      <;>
      simp at hc <;> omega
  rw [e]
  exact (dif_pos hm).trans
    (congrArg some (Fin.ext (List.Nodup.idxOf_getElem (nodup_cellList _) _ _)))

/-- The number of squares of a multi-index. -/
abbrev squares (k : Fin 3 → SimplexCategory) : ℕ :=
  cellCount (k 0).len * (k 1).len

/-- An operator sends a square of its target to one of its source, or to nothing. -/
def square {k k' : Fin 3 → SimplexCategory} (θ : k ⟶ k') (i : Fin (squares k')) :
    Fin (squares k + 1) :=
  (cell (θ 0) (finProdFinEquiv.symm i).1).elim 0 fun p =>
    (segment (θ 1) (finProdFinEquiv.symm i).2).elim 0 fun q => (finProdFinEquiv (p, q)).succ

/-- The squares of the grids of multi-indices, as finite pointed sets. -/
def squaresFunctor : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ SegalGamma where
  obj k := (squares k.unop : ℕ)
  map θ := SegalGamma.ofFun (square θ.unop)
  map_id k := SegalGamma.hom_ext fun j => by
    refine Fin.cases rfl (fun i => ?_) j
    change square (𝟙 k.unop) i = i.succ
    simp only [square, Pi.id_apply, segment_id, cell_id, Option.elim_some]
    exact congrArg Fin.succ (finProdFinEquiv.apply_symm_apply i)
  map_comp {k k' k''} θ θ' := SegalGamma.hom_ext fun j => by
    refine Fin.cases rfl (fun i => ?_) j
    change square (θ'.unop ≫ θ.unop) i =
      (SegalGamma.ofFun (square θ'.unop)).hom.toFun (square θ.unop i)
    simp only [square, Pi.comp_apply, segment_comp, cell_comp]
    generalize (finProdFinEquiv.symm i).1 = a
    generalize (finProdFinEquiv.symm i).2 = b
    cases cell (θ.unop 0) a with
    | none => rfl
    | some p =>
      cases segment (θ.unop 1) b with
      | none =>
        simp only [Option.bind_none, Option.bind_some, Option.elim_none, Option.elim_some]
        cases cell (θ'.unop 0) p <;> rfl
      | some q =>
        simp only [Option.bind_some, Option.elim_some, SegalGamma.ofFun]
        change _ = square θ'.unop (finProdFinEquiv (p, q))
        simp only [square, Equiv.symm_apply_apply]

/-- The double delooping of the lines. -/
def lineSquares : NUpleSimplicialSpace.{0} (2 + 1) :=
  Functor.uncurry.obj lineGamma |> fun F =>
    (squaresFunctor.prod' (Functor.pi' fun _ : Fin 1 =>
      Pi.eval (fun _ : Fin 3 => SimplexCategory) 2).op) ⋙ F

/-! ### The levels as levels of the lines -/

/-- The squares that two operators keep are carried to themselves by the operators that only move
the last index. -/
theorem squaresFunctor_map_eq_id {k k' : (Fin 3 → SimplexCategory)ᵒᵖ} (θ : k ⟶ k')
    (h₀ : k'.unop 0 = k.unop 0) (h₁ : k'.unop 1 = k.unop 1) (e₀ : θ.unop 0 = eqToHom h₀)
    (e₁ : θ.unop 1 = eqToHom h₁) :
    squaresFunctor.map θ = eqToHom (C := SegalGamma)
      (show squares k.unop = squares k'.unop by simp only [squares, h₀, h₁]) := by
  obtain ⟨k⟩ := k
  obtain ⟨k'⟩ := k'
  dsimp at h₀ h₁ e₀ e₁
  refine SegalGamma.hom_ext fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · exact ((squaresFunctor.map θ).hom.map_point).trans (Pointed.Hom.map_point _).symm
  · change square θ.unop i = _
    simp only [square, e₀, e₁]
    have : ∀ {x y : SimplexCategory} (h : x = y) (t : Fin y.len),
        segment (eqToHom h) t = some (Fin.cast (by rw [h]) t) := by
      rintro x _ rfl t
      exact segment_id x t
    have that : ∀ {x y : SimplexCategory} (h : x = y) (t : Fin (cellCount y.len)),
        cell (eqToHom h) t = some (Fin.cast (by rw [h]) t) := by
      rintro x _ rfl t
      exact cell_id x t
    rw [that h₀, this h₁]
    have hc : ∀ {m m' : ℕ} (h : m = m') (t : Fin (m + 1)),
        (eqToHom (C := SegalGamma) h).hom.toFun t = Fin.cast (by rw [h]) t := by
      rintro m _ rfl t
      rfl
    refine Eq.trans ?_ (hc _ i.succ).symm
    refine Fin.ext ?_
    simp [finProdFinEquiv, h₁]
    exact Nat.mod_add_div _ _

/-- The level `(a, b, •)` of the double delooping is that of the lines at the number of its
cells. -/
def levelIso (a b : SimplexCategory) :
    (firstDirection lineSquares b).obj (op a) ≅ lineGamma.obj (cellCount a.len * b.len : ℕ) :=
  NatIso.ofComponents (fun k => Iso.refl _) fun {k k'} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    let θ := (consFunctor 2).op.map ((prodOpEquiv SimplexCategory).inverse.map
      (Prod.mkHom (𝟙 (op a)) (((Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
        (consFunctor 1).op)).obj (op b)).map f)))
    have hθ : squaresFunctor.map θ = 𝟙 _ := by
      refine (squaresFunctor_map_eq_id θ rfl rfl ?_ ?_).trans (eqToHom_refl _ _)
      · rfl
      · rfl
    change (lineGamma.map (squaresFunctor.map θ)).app _ ≫ (lineGamma.obj _).map f = _
    refine (congrArg (fun g => (lineGamma.map g).app _ ≫ _) hθ).trans ?_
    refine (congrArg (fun g => NatTrans.app g _ ≫ _) (lineGamma.map_id _)).trans ?_
    exact Category.id_comp _

/-- The morphism of multi-indices made of operators of the first two indices. -/
def indexHom {a a' b b' : SimplexCategory} (f : a' ⟶ a) (g : b' ⟶ b) :
    (![a', b', ⦋0⦌] : Fin 3 → SimplexCategory) ⟶ ![a, b, ⦋0⦌] :=
  Fin.cons f (Fin.cons g fun _ => 𝟙 _)

/-- The squares under operators of the first two indices. -/
def squareHom {a a' b b' : SimplexCategory} (f : a' ⟶ a) (g : b' ⟶ b) :
    @Quiver.Hom SegalGamma _ (cellCount a.len * b.len : ℕ) (cellCount a'.len * b'.len : ℕ) :=
  SegalGamma.ofFun (square (indexHom f g))

/-- The operators of the first direction are those of the squares. -/
theorem levelIso_first {a a' : SimplexCategory} (f : a' ⟶ a) (b : SimplexCategory) :
    (firstDirection lineSquares b).map f.op ≫ (levelIso a' b).hom =
      (levelIso a b).hom ≫ lineGamma.map (squareHom f (𝟙 b)) := by
  ext k : 2
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  let θ := (consFunctor 2).op.map ((prodOpEquiv SimplexCategory).inverse.map
    (Prod.mkHom f.op (𝟙 (((Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
      (consFunctor 1).op)).obj (op b)).obj k))))
  have hθ : squaresFunctor.map θ = squareHom f (𝟙 b) := rfl
  change (lineGamma.map (squaresFunctor.map θ)).app _ ≫ (lineGamma.obj _).map _ = _
  refine (congrArg (fun g => (lineGamma.map g).app _ ≫ _) hθ).trans ?_
  refine (congrArg ((lineGamma.map _).app _ ≫ ·) ((lineGamma.obj _).map_id _)).trans ?_
  exact Category.comp_id _

/-- The operators of the second direction are those of the squares. -/
theorem levelIso_second {b b' : SimplexCategory} (g : b' ⟶ b) (a : SimplexCategory) :
    (secondDirection lineSquares a).map g.op ≫ (levelIso a b').hom =
      (levelIso a b).hom ≫ lineGamma.map (squareHom (𝟙 a) g) := by
  ext k : 2
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  let θ := (consFunctor 2).op.map ((prodOpEquiv SimplexCategory).inverse.map
    (Prod.mkHom (𝟙 (op a)) ((consFunctor 1).op.map ((prodOpEquiv SimplexCategory).inverse.map
      (Prod.mkHom g.op (𝟙 k))))))
  have hθ : squaresFunctor.map θ = squareHom (𝟙 a) g := rfl
  change (lineGamma.map (squaresFunctor.map θ)).app _ ≫ (lineGamma.obj _).map _ = _
  refine (congrArg (fun g => (lineGamma.map g).app _ ≫ _) hθ).trans ?_
  refine (congrArg ((lineGamma.map _).app _ ≫ ·) ((lineGamma.obj _).map_id _)).trans ?_
  exact Category.comp_id _

/-- The homotopy category of the level `(1, 1, •)` of the double delooping of the lines. -/
abbrev Lines : Type :=
  hoCat ((firstDirection lineSquares ⦋1⦌).obj (op ⦋1⦌))

/-- The truncation as the category of lines. -/
abbrev truncationToLines : Lines ⥤ hoCat (lineGamma.obj (1 : ℕ)) :=
  hoCat.map (levelIso ⦋1⦌ ⦋1⦌).hom

/-- The functor of homotopy categories of an isomorphism is an equivalence. -/
def hoCatEquivOfIso {X X' : NUpleSimplicialSpace.{0} (0 + 1)} (e : X ≅ X') : hoCat X ≌ hoCat X' :=
  CategoryTheory.Equivalence.mk (hoCat.map e.hom) (hoCat.map e.inv)
    (eqToIso (by rw [← hoCat.map_comp, e.hom_inv_id, hoCat.map_id]))
    (eqToIso (by rw [← hoCat.map_comp, e.inv_hom_id, hoCat.map_id]))

instance : truncationToLines.IsEquivalence :=
  inferInstanceAs (hoCatEquivOfIso (levelIso ⦋1⦌ ⦋1⦌)).functor.IsEquivalence

/-- The functor to the lines is fully faithful. -/
def fullyFaithful : truncationToLines.FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful _

/-! ### The monoidal category of lines on the truncation -/

section

attribute [local instance] lineMonoidal

/-- The object of the truncation of a line. -/
def ofLines (p : hoCat (lineGamma.obj (1 : ℕ))) : Lines :=
  (hoCat.map (levelIso ⦋1⦌ ⦋1⦌).inv).obj p

/-- A line is the line of its object. -/
theorem to_ofLines (p : hoCat (lineGamma.obj (1 : ℕ))) : truncationToLines.obj (ofLines p) = p :=
  congrArg (fun φ : lineGamma.obj (1 : ℕ) ⟶ lineGamma.obj (1 : ℕ) =>
    hoCat.mk (X := lineGamma.obj (1 : ℕ)) (NUpleSimplicialSpace.objMap φ p.as))
    (levelIso ⦋1⦌ ⦋1⦌).inv_hom_id

/-- The tensor product of two objects of the truncation against that of their lines. -/
def muIso (p q : Lines) :
    truncationToLines.obj p ⊗ truncationToLines.obj q ≅
      truncationToLines.obj (ofLines (truncationToLines.obj p ⊗ truncationToLines.obj q)) :=
  eqToIso (to_ofLines _).symm

/-- The unit line against the unit of the truncation. -/
def epsilonIso : 𝟙_ (hoCat (lineGamma.obj (1 : ℕ))) ≅
    truncationToLines.obj (ofLines (𝟙_ (hoCat (lineGamma.obj (1 : ℕ))))) :=
  eqToIso (to_ofLines _).symm

/-- The tensor product, unit and constraints of the lines, on the truncation. -/
@[instance_reducible]
def truncationMonoidalStruct : MonoidalCategoryStruct (Lines) where
  tensorObj p q := ofLines (truncationToLines.obj p ⊗ truncationToLines.obj q)
  whiskerLeft p q q' f := fullyFaithful.preimage
    ((muIso p q).inv ≫ (truncationToLines.obj p ◁ truncationToLines.map f) ≫ (muIso p q').hom)
  whiskerRight {p p'} f q := fullyFaithful.preimage
    ((muIso p q).inv ≫ (truncationToLines.map f ▷ truncationToLines.obj q) ≫ (muIso p' q).hom)
  tensorHom {p p' q q'} f g := fullyFaithful.preimage ((muIso p q).inv ≫
    (truncationToLines.map f ⊗ₘ truncationToLines.map g) ≫ (muIso p' q').hom)
  tensorUnit := ofLines (𝟙_ (hoCat (lineGamma.obj (1 : ℕ))))
  associator p q r := fullyFaithful.preimageIso
    (((muIso _ _).symm ≪≫ ((muIso p q).symm ⊗ᵢ .refl _)) ≪≫
      α_ (truncationToLines.obj p) (truncationToLines.obj q) (truncationToLines.obj r) ≪≫
      ((.refl _ ⊗ᵢ muIso q r) ≪≫ muIso _ _))
  leftUnitor p := fullyFaithful.preimageIso
    (((muIso _ _).symm ≪≫ (epsilonIso.symm ⊗ᵢ .refl _)) ≪≫ λ_ (truncationToLines.obj p))
  rightUnitor p := fullyFaithful.preimageIso
    (((muIso _ _).symm ≪≫ (.refl _ ⊗ᵢ epsilonIso.symm)) ≪≫ ρ_ (truncationToLines.obj p))

attribute [local instance] truncationMonoidalStruct

/-- The functor to the lines keeps the operations. -/
def truncationInducing : Monoidal.InducingFunctorData truncationToLines where
  μIso := muIso
  εIso := epsilonIso
  whiskerLeft_eq _ _ _ _ := fullyFaithful.map_preimage _
  whiskerRight_eq _ _ := fullyFaithful.map_preimage _
  tensorHom_eq _ _ := fullyFaithful.map_preimage _
  associator_eq p q r := by
    refine (fullyFaithful.map_preimage _).trans ?_
    simp only [Iso.trans_hom, Category.assoc]
    rfl
  leftUnitor_eq _ := fullyFaithful.map_preimage _
  rightUnitor_eq _ := fullyFaithful.map_preimage _

/-- The monoidal category of lines, on the truncation. -/
@[instance_reducible]
def truncationMonoidal : MonoidalCategory (Lines) :=
  Monoidal.induced truncationToLines truncationInducing

attribute [local instance] truncationMonoidal

/-- The sign of a morphism of the truncation. -/
def sgn {p q : Lines} (f : p ⟶ q) : ZMod 2 :=
  lineSgn 0 (truncationToLines.map f)

/-- Morphisms with the same sign are equal. -/
theorem hom_ext_sgn {p q : Lines} {f g : p ⟶ q} (h : sgn f = sgn g) :
    f = g :=
  fullyFaithful.map_injective (lineHom_ext h)

/-- The sign of a composite is the sum. -/
theorem sgn_comp {p q r : Lines} (f : p ⟶ q) (g : q ⟶ r) :
    sgn (f ≫ g) = sgn f + sgn g :=
  (congrArg (lineSgn 0) (truncationToLines.map_comp f g)).trans (lineSgn_comp 0 _ _)

/-- A transport has sign `0`. -/
theorem sgn_eqToHom {p q : Lines} (h : p = q) : sgn (eqToHom h) = 0 := by
  subst h
  exact (congrArg (lineSgn 0) (truncationToLines.map_id p)).trans (lineSgn_id 0 _)

/-- An identity has sign `0`. -/
theorem sgn_id (p : Lines) : sgn (𝟙 p) = 0 :=
  sgn_eqToHom rfl

/-- The comparisons with the lines have sign `0`. -/
theorem lineSgn_muIso (p q : Lines) :
    lineSgn 0 (muIso p q).hom = 0 ∧ lineSgn 0 (muIso p q).inv = 0 :=
  ⟨lineSgn_eqToIso_hom 0 _, lineSgn_eqToIso_inv 0 _⟩

/-- The sign of a tensor product is the sum. -/
theorem sgn_tensorHom {p p' q q' : Lines} (f : p ⟶ p') (g : q ⟶ q') :
    sgn (f ⊗ₘ g) = sgn f + sgn g := by
  refine (congrArg (lineSgn 0) (fullyFaithful.map_preimage _)).trans ?_
  rw [lineSgn_comp, lineSgn_comp, (lineSgn_muIso _ _).1, (lineSgn_muIso _ _).2, lineSgn_tensorHom,
    zero_add, add_zero]
  rfl

/-- Whiskering on the left keeps the sign. -/
theorem sgn_whiskerLeft (p : Lines) {q q' : Lines}
    (g : q ⟶ q') : sgn (p ◁ g) = sgn g := by
  refine (congrArg (lineSgn 0) (fullyFaithful.map_preimage _)).trans ?_
  rw [lineSgn_comp, lineSgn_comp, (lineSgn_muIso _ _).1, (lineSgn_muIso _ _).2,
    lineSgn_whiskerLeft, zero_add, add_zero]
  rfl

/-- Whiskering on the right keeps the sign. -/
theorem sgn_whiskerRight {p p' : Lines} (f : p ⟶ p')
    (q : Lines) : sgn (f ▷ q) = sgn f := by
  refine (congrArg (lineSgn 0) (fullyFaithful.map_preimage _)).trans ?_
  rw [lineSgn_comp, lineSgn_comp, (lineSgn_muIso _ _).1, (lineSgn_muIso _ _).2,
    lineSgn_whiskerRight, zero_add, add_zero]
  rfl

/-- The associators and the left and right unit constraints have sign `0`. -/
theorem sgn_constraints (p q r : Lines) :
    sgn (α_ p q r).hom = 0 ∧ sgn (α_ p q r).inv = 0 ∧ sgn (λ_ p).hom = 0 ∧
      sgn (ρ_ p).hom = 0 := by
  have hε : lineSgn 0 epsilonIso.inv = 0 := lineSgn_eqToIso_inv 0 _
  refine ⟨(congrArg (lineSgn 0) (fullyFaithful.map_preimage _)).trans ?_,
    (congrArg (lineSgn 0) (fullyFaithful.map_preimage _)).trans ?_,
    (congrArg (lineSgn 0) (fullyFaithful.map_preimage _)).trans ?_,
    (congrArg (lineSgn 0) (fullyFaithful.map_preimage _)).trans ?_⟩ <;>
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, tensorIso_hom,
    tensorIso_inv, Iso.refl_hom, Iso.refl_inv, lineSgn_comp, lineSgn_tensorHom, lineSgn_id,
    (lineSgn_muIso _ _).1, (lineSgn_muIso _ _).2, lineSgn_associator_hom, lineSgn_associator_inv,
    lineSgn_leftUnitor_hom, lineSgn_rightUnitor_hom, hε, add_zero]

/-! ### The comparisons -/

/-- Objects with the same lines are equal. -/
theorem eq_of_toLines {p q : Lines}
    (h : truncationToLines.obj p = truncationToLines.obj q) : p = q := by
  have e : ∀ r : Lines, ofLines (truncationToLines.obj r) = r := fun r =>
    congrArg (fun φ : (firstDirection lineSquares ⦋1⦌).obj (op ⦋1⦌) ⟶
        (firstDirection lineSquares ⦋1⦌).obj (op ⦋1⦌) =>
      hoCat.mk (NUpleSimplicialSpace.objMap φ r.as)) (levelIso ⦋1⦌ ⦋1⦌).hom_inv_id
  rw [← e p, h, e q]

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (0 + 1)}

/-- The lines of the image under a map that is a map of tuples. -/
theorem toLines_map {e : X ⟶ lineGamma.obj n}
    {d : X ⟶ (firstDirection lineSquares ⦋1⦌).obj (op ⦋1⦌)}
    {g : @Quiver.Hom SegalGamma _ n (1 : ℕ)}
    (h : d ≫ (levelIso ⦋1⦌ ⦋1⦌).hom = e ≫ lineGamma.map g) (t : hoCat X) :
    truncationToLines.obj ((hoCat.map d).obj t) =
      (hoCat.map (lineGamma.map g)).obj ((hoCat.map e).obj t) :=
  congrArg (fun φ : X ⟶ lineGamma.obj (1 : ℕ) =>
    hoCat.mk (X := lineGamma.obj (1 : ℕ)) (NUpleSimplicialSpace.objMap φ t.as)) h

/-- The sign of the image of a morphism under a map that is a map of tuples. -/
theorem sgn_map {e : X ⟶ lineGamma.obj n}
    {d : X ⟶ (firstDirection lineSquares ⦋1⦌).obj (op ⦋1⦌)}
    {g : @Quiver.Hom SegalGamma _ n (1 : ℕ)}
    (h : d ≫ (levelIso ⦋1⦌ ⦋1⦌).hom = e ≫ lineGamma.map g) {t t' : hoCat X} (φ : t ⟶ t') :
    sgn ((hoCat.map d).map φ) =
      gammaPush g.hom.toFun (fun i => lineSgn i ((hoCat.map e).map φ)) 0 := by
  have hF : hoCat.map d ⋙ truncationToLines = hoCat.map e ⋙ hoCat.map (lineGamma.map g) :=
    (hoCat.map_comp d (levelIso ⦋1⦌ ⦋1⦌).hom).symm.trans
      ((congrArg hoCat.map h).trans (hoCat.map_comp e (lineGamma.map g)))
  refine (congrArg (lineSgn 0) (Functor.congr_hom hF φ)).trans ?_
  rw [lineSgn_comp, lineSgn_comp, lineSgn_eqToHom, lineSgn_eqToHom, zero_add, add_zero]
  exact lineSgn_map g 0 _

/-- A comparison by transports between functors to the truncation with the same objects and
signs. -/
def natIsoOfSgn {C : Type} [Category.{0} C] {F G : C ⥤ Lines}
    (hobj : ∀ t, F.obj t = G.obj t)
    (hsgn : ∀ (t t' : C) (φ : t ⟶ t'), sgn (F.map φ) = sgn (G.map φ)) : F ≅ G :=
  NatIso.ofComponents (fun t => eqToIso (hobj t)) fun φ => hom_ext_sgn (by
    rw [sgn_comp, sgn_comp, eqToIso.hom, eqToIso.hom, sgn_eqToHom, sgn_eqToHom, zero_add,
      add_zero, hsgn _ _ φ])

/-- The components of a comparison by transports have sign `0`. -/
theorem sgn_natIsoOfSgn_app {C : Type} [Category.{0} C] {F G : C ⥤ Lines}
    (hobj : ∀ t, F.obj t = G.obj t)
    (hsgn : ∀ (t t' : C) (φ : t ⟶ t'), sgn (F.map φ) = sgn (G.map φ)) (t : C) :
    sgn ((natIsoOfSgn hobj hsgn).hom.app t) = 0 :=
  sgn_eqToHom (hobj t)

/-- The comparison of the tensor product with the sum, for three maps that are the two entries
and the sum of a pair of lines. -/
def pairIso {e : X ⟶ lineGamma.obj (2 : ℕ)}
    {d₂ d₀ d₁ : X ⟶ (firstDirection lineSquares ⦋1⦌).obj (op ⦋1⦌)}
    (g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) (hg : g.hom.toFun = Fin.cases 0 ![1, 1])
    (h₂ : d₂ ≫ (levelIso ⦋1⦌ ⦋1⦌).hom = e ≫ lineGamma.map (SegalGamma.segalMorphism 2 0))
    (h₀ : d₀ ≫ (levelIso ⦋1⦌ ⦋1⦌).hom = e ≫ lineGamma.map (SegalGamma.segalMorphism 2 1))
    (h₁ : d₁ ≫ (levelIso ⦋1⦌ ⦋1⦌).hom = e ≫ lineGamma.map g) :
    (hoCat.map d₂).prod' (hoCat.map d₀) ⋙ tensor (Lines) ≅
      hoCat.map d₁ :=
  natIsoOfSgn
    (fun t => eq_of_toLines ((to_ofLines _).trans (by
      rw [toLines_map h₁]
      refine Eq.trans ?_ (lineTensor_obj_eq g hg _)
      exact congr (congrArg (fun a b => a ⊗ b) (toLines_map h₂ t)) (toLines_map h₀ t))))
    (fun t t' φ => by
      change sgn ((hoCat.map d₂).map φ ⊗ₘ (hoCat.map d₀).map φ) = _
      obtain ⟨k₁, k₂, k₃⟩ := gammaPush_pair (ZMod 2) (fun i => lineSgn i ((hoCat.map e).map φ))
      rw [sgn_tensorHom, sgn_map h₂, sgn_map h₀, sgn_map h₁, hg, k₁, k₂, k₃])

/-- The comparison of the unit with the empty sum. -/
def emptyIso {e : X ⟶ lineGamma.obj (0 : ℕ)}
    {d : X ⟶ (firstDirection lineSquares ⦋1⦌).obj (op ⦋1⦌)}
    (g : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ))
    (h : d ≫ (levelIso ⦋1⦌ ⦋1⦌).hom = e ≫ lineGamma.map g) :
    (Functor.const (hoCat X)).obj (𝟙_ (Lines)) ≅ hoCat.map d :=
  natIsoOfSgn
    (fun t => eq_of_toLines ((to_ofLines _).trans (by
      rw [toLines_map h]
      exact lineUnit_obj_eq g _)))
    (fun t t' φ => by
      change sgn (𝟙 _) = _
      rw [sgn_id, sgn_map h]
      simp [gammaPush])

/-- The two segments among the cells of `⦋2⦌` and one segment, forgetting the triple. -/
def segmentsOfTwo : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ) :=
  SegalGamma.ofFun ![1, 2, 0]

/-- The tensor product is the sum along the first direction. -/
def sumIso : (hoCat.map ((firstDirection lineSquares ⦋1⦌).δ (n := 1) 2)).prod'
    (hoCat.map ((firstDirection lineSquares ⦋1⦌).δ (n := 1) 0)) ⋙ tensor Lines ≅
      hoCat.map ((firstDirection lineSquares ⦋1⦌).δ (n := 1) 1) :=
  pairIso (SegalGamma.ofFun ![1, 1]) (funext (by decide))
    (e := (levelIso ⦋2⦌ ⦋1⦌).hom ≫ lineGamma.map segmentsOfTwo)
    (((levelIso_first (SimplexCategory.δ (n := 1) 2) ⦋1⦌).trans
      (congrArg (fun g => _ ≫ lineGamma.map g) (SegalGamma.hom_ext (by decide)))).trans
      ((congrArg (_ ≫ ·) (lineGamma.map_comp segmentsOfTwo _)).trans (Category.assoc _ _ _).symm))
    (((levelIso_first (SimplexCategory.δ (n := 1) 0) ⦋1⦌).trans
      (congrArg (fun g => _ ≫ lineGamma.map g) (SegalGamma.hom_ext (by decide)))).trans
      ((congrArg (_ ≫ ·) (lineGamma.map_comp segmentsOfTwo _)).trans (Category.assoc _ _ _).symm))
    (((levelIso_first (SimplexCategory.δ (n := 1) 1) ⦋1⦌).trans
      (congrArg (fun g => _ ≫ lineGamma.map g) (SegalGamma.hom_ext (by decide)))).trans
      ((congrArg (_ ≫ ·) (lineGamma.map_comp segmentsOfTwo _)).trans (Category.assoc _ _ _).symm))

/-- The tensor product is also the sum along the second direction. -/
def stackSumIso : (hoCat.map ((secondDirection lineSquares ⦋1⦌).δ (n := 1) 2)).prod'
    (hoCat.map ((secondDirection lineSquares ⦋1⦌).δ (n := 1) 0)) ⋙ tensor Lines ≅
      hoCat.map ((secondDirection lineSquares ⦋1⦌).δ (n := 1) 1) :=
  pairIso (squareHom (𝟙 ⦋1⦌) (SimplexCategory.δ (n := 1) 1)) (funext (by decide))
    ((levelIso_second (SimplexCategory.δ (n := 1) 2) ⦋1⦌).trans
      (congrArg (fun g => _ ≫ lineGamma.map g) (SegalGamma.hom_ext (by decide))))
    ((levelIso_second (SimplexCategory.δ (n := 1) 0) ⦋1⦌).trans
      (congrArg (fun g => _ ≫ lineGamma.map g) (SegalGamma.hom_ext (by decide))))
    (levelIso_second _ _)

/-- The unit is the empty sum along the first direction. -/
def emptySumIso : (Functor.const (hoCat ((firstDirection lineSquares ⦋1⦌).obj (op ⦋0⦌)))).obj
    (𝟙_ Lines) ≅ hoCat.map ((firstDirection lineSquares ⦋1⦌).σ (0 : Fin 1)) :=
  emptyIso _ (levelIso_first (SimplexCategory.σ (0 : Fin 1)) ⦋1⦌)

/-- The unit is the empty sum along the second direction. -/
def stackEmptySumIso : (Functor.const (hoCat ((secondDirection lineSquares ⦋1⦌).obj (op ⦋0⦌)))).obj
    (𝟙_ Lines) ≅ hoCat.map ((secondDirection lineSquares ⦋1⦌).σ (0 : Fin 1)) :=
  emptyIso _ (levelIso_second (SimplexCategory.σ (0 : Fin 1)) ⦋1⦌)

/-- The braiding of a symmetry of lines, on the truncation. -/
@[instance_reducible]
def truncationBraided (s : @SymmetricCategory (hoCat (lineGamma.obj (1 : ℕ))) _ lineMonoidal) :
    BraidedCategory (Lines) :=
  letI := s
  letI : truncationToLines.Monoidal :=
    Monoidal.fromInducedMonoidal truncationToLines truncationInducing
  BraidedCategory.ofFaithful truncationToLines
    (fun p q => fullyFaithful.preimageIso ((muIso p q).symm ≪≫
      β_ (truncationToLines.obj p) (truncationToLines.obj q) ≪≫ muIso q p))
    (fun p q => by
      change (muIso p q).hom ≫ truncationToLines.map (fullyFaithful.preimage _) = _
      rw [fullyFaithful.map_preimage, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
        Iso.hom_inv_id_assoc]
      rfl)

/-- The symmetry of sign `0` on the truncation. -/
theorem sgn_lineBraiding (p q : Lines) :
    sgn ((truncationBraided lineSymmetric).braiding p q).hom = 0 := by
  refine (congrArg (lineSgn 0) (fullyFaithful.map_preimage _)).trans ?_
  simp only [Iso.trans_hom, Iso.symm_hom, lineSgn_comp, (lineSgn_muIso _ _).1,
    (lineSgn_muIso _ _).2, zero_add, add_zero]
  exact lineSgn_lineBraiding_hom _ _

/-- The symmetry of the Koszul rule on the truncation. -/
theorem sgn_lineSuperBraiding (p q : Lines) :
    sgn ((truncationBraided lineSuperSymmetric).braiding p q).hom =
      lineDeg (truncationToLines.obj p) * lineDeg (truncationToLines.obj q) := by
  refine (congrArg (lineSgn 0) (fullyFaithful.map_preimage _)).trans ?_
  simp only [Iso.trans_hom, Iso.symm_hom, lineSgn_comp, (lineSgn_muIso _ _).1,
    (lineSgn_muIso _ _).2, zero_add, add_zero]
  exact lineSgn_lineSuperBraiding_hom _ _

/-- A composite of morphisms of sign `0` has sign `0`. -/
theorem sgn_comp_eq_zero {p q r : Lines} {f : p ⟶ q} {g : q ⟶ r}
    (hf : sgn f = 0) (hg : sgn g = 0) : sgn (f ≫ g) = 0 := by
  rw [sgn_comp, hf, hg, add_zero]

/-- A tensor product of morphisms of sign `0` has sign `0`. -/
theorem sgn_tensorHom_eq_zero {p p' q q' : Lines} {f : p ⟶ p'}
    {g : q ⟶ q'} (hf : sgn f = 0) (hg : sgn g = 0) : sgn (f ⊗ₘ g) = 0 := by
  rw [sgn_tensorHom, hf, hg, add_zero]

/-- The components of the four comparisons of lines have sign `0`. -/
theorem sgn_iso_app :
    (∀ t, sgn (sumIso.hom.app t) = 0) ∧ (∀ t, sgn (stackSumIso.hom.app t) = 0) ∧
      (∀ t, sgn (emptySumIso.hom.app t) = 0) ∧ ∀ t, sgn (stackEmptySumIso.hom.app t) = 0 := by
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · unfold sumIso pairIso
    exact sgn_natIsoOfSgn_app _ _ t
  · unfold stackSumIso pairIso
    exact sgn_natIsoOfSgn_app _ _ t
  · unfold emptySumIso emptyIso
    exact sgn_natIsoOfSgn_app _ _ t
  · unfold stackEmptySumIso emptyIso
    exact sgn_natIsoOfSgn_app _ _ t

/-- Transports around a comparison keep its sign. -/
theorem sgn_sandwich {p p' q q' m m' : Lines} (hp : p = p') (hq : q = q')
    (u : p' ⊗ q' ≅ m) (hm : m = m') :
    sgn ((MonoidalCategory.tensorIso (eqToIso hp) (eqToIso hq)) ≪≫ u ≪≫ eqToIso hm).hom =
      sgn u.hom := by
  subst hp hq hm
  simp

end

section

attribute [local instance] lineMonoidal truncationMonoidal

/-! ### A structure that is not induced -/

/-- The object of a level with given degrees in the squares. -/
def ofTuple (a b : SimplexCategory) (T : Fin (cellCount a.len * b.len) → ZMod 2) :
    hoCat ((firstDirection lineSquares b).obj (op a)) :=
  (hoCat.map (levelIso a b).inv).obj (lineObj fun i => (T i, 0))

/-- Pushing forward keeps labellings `0`. -/
theorem gammaPush_degrees {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (T : Fin m → ZMod 2) :
    gammaPush f (fun i => ((T i, 0) : ZMod 2 × signCocycles 0)) =
      fun j => (gammaPush f T j, 0) := by
  funext j
  refine Prod.ext ?_ ((signCocycles.eq_zero _).trans (signCocycles.eq_zero _).symm)
  exact (map_sum (AddMonoidHom.fst (ZMod 2) (signCocycles 0)) _ _).trans
    (Finset.sum_congr rfl fun i _ => apply_ite Prod.fst _ _ _)

/-- The images of a level's objects under operators of the first direction. -/
theorem map_first_ofTuple {a a' : SimplexCategory} (f : a' ⟶ a) (b : SimplexCategory)
    (T : Fin (cellCount a.len * b.len) → ZMod 2) :
    (hoCat.map ((firstDirection lineSquares b).map f.op)).obj (ofTuple a b T) =
      ofTuple a' b (gammaPush (squareHom f (𝟙 b)).hom.toFun T) := by
  have e : (levelIso a b).inv ≫ (firstDirection lineSquares b).map f.op =
      lineGamma.map (squareHom f (𝟙 b)) ≫ (levelIso a' b).inv :=
    (Iso.inv_comp_eq _).2
      (((Iso.eq_comp_inv _).2 (levelIso_first f b)).trans (Category.assoc _ _ _))
  refine (congrArg (fun φ => hoCat.mk (NUpleSimplicialSpace.objMap φ
    (lineObj fun i => (T i, 0)).as)) e).trans ?_
  exact congrArg (hoCat.map (levelIso a' b).inv).obj
    ((lineGamma_map_obj _ _).trans (congrArg lineObj (gammaPush_degrees _ T)))

/-- The images of a level's objects under operators of the second direction. -/
theorem map_second_ofTuple {b b' : SimplexCategory} (g : b' ⟶ b) (a : SimplexCategory)
    (T : Fin (cellCount a.len * b.len) → ZMod 2) :
    (hoCat.map ((secondDirection lineSquares a).map g.op)).obj (ofTuple a b T) =
      ofTuple a b' (gammaPush (squareHom (𝟙 a) g).hom.toFun T) := by
  have e : (levelIso a b).inv ≫ (secondDirection lineSquares a).map g.op =
      lineGamma.map (squareHom (𝟙 a) g) ≫ (levelIso a b').inv :=
    (Iso.inv_comp_eq _).2
      (((Iso.eq_comp_inv _).2 (levelIso_second g a)).trans (Category.assoc _ _ _))
  refine (congrArg (fun φ => hoCat.mk (NUpleSimplicialSpace.objMap φ
    (lineObj fun i => (T i, 0)).as)) e).trans ?_
  exact congrArg (hoCat.map (levelIso a b').inv).obj
    ((lineGamma_map_obj _ _).trans (congrArg lineObj (gammaPush_degrees _ T)))

/-- The exchange of the middle factors of the symmetry of the Koszul rule has the product of
their degrees as sign. -/
theorem sgn_tensorμ (p q r s : Lines) :
    sgn (@tensorμ _ _ truncationMonoidal (truncationBraided lineSuperSymmetric) p q r s) =
      lineDeg (truncationToLines.obj q) * lineDeg (truncationToLines.obj r) := by
  let _ := truncationBraided lineSuperSymmetric
  simp only [tensorμ, sgn_comp, sgn_whiskerLeft, sgn_whiskerRight, sgn_lineSuperBraiding,
    (sgn_constraints _ _ _).1, (sgn_constraints _ _ _).2.1, zero_add, add_zero]

/-- The degrees in the faces of a square of four squares. -/
theorem gammaPush_faces : ∀ T : Fin 6 → ZMod 2,
    gammaPush (squareHom (𝟙 ⦋2⦌) (SimplexCategory.δ (n := 1) 2)).hom.toFun T = ![T 0, T 2, T 4] ∧
    gammaPush (squareHom (𝟙 ⦋2⦌) (SimplexCategory.δ (n := 1) 0)).hom.toFun T = ![T 1, T 3, T 5] ∧
    gammaPush (squareHom (SimplexCategory.δ (n := 1) 1) (𝟙 ⦋2⦌)).hom.toFun T =
      ![T 0 + T 2, T 1 + T 3] ∧
    gammaPush (squareHom (SimplexCategory.δ (n := 1) 0) (𝟙 ⦋1⦌)).hom.toFun
      (gammaPush (squareHom (𝟙 ⦋2⦌) (SimplexCategory.δ (n := 1) 2)).hom.toFun T) ⟨0, by decide⟩ = T
        2 ∧
    gammaPush (squareHom (SimplexCategory.δ (n := 1) 2) (𝟙 ⦋1⦌)).hom.toFun
      (gammaPush (squareHom (𝟙 ⦋2⦌) (SimplexCategory.δ (n := 1) 0)).hom.toFun T) ⟨0, by decide⟩ = T
        1 ∧
    gammaPush (squareHom (SimplexCategory.δ (n := 1) 2) (𝟙 ⦋2⦌)).hom.toFun T = ![T 0, T 1] ∧
    gammaPush (squareHom (SimplexCategory.δ (n := 1) 0) (𝟙 ⦋2⦌)).hom.toFun T = ![T 2, T 3] ∧
    gammaPush (squareHom (𝟙 ⦋2⦌) (SimplexCategory.δ (n := 1) 1)).hom.toFun T =
      ![T 0 + T 1, T 2 + T 3, T 4 + T 5] := by
  intro T
  have h : ∀ {m k : ℕ} (g : @Quiver.Hom SegalGamma _ m k) (f : Fin m → Fin (k + 1))
      (U : Fin m → ZMod 2) (P : Fin k → ZMod 2), (∀ i, g.hom.toFun i.succ = f i) →
      gammaPush (Fin.cases 0 f) U = P → gammaPush g.hom.toFun U = P := fun g f U P hg hP => by
    refine (congrArg (gammaPush · U) ?_).trans hP
    exact funext (Fin.cases g.hom.map_point hg)
  have hrow₂ := h (m := 6) (k := 3) (squareHom (𝟙 ⦋2⦌) (SimplexCategory.δ (n := 1) 2))
    ![1, 0, 2, 0, 3, 0] T ![T 0, T 2, T 4] (by decide) (by revert T; decide)
  have hrow₀ := h (m := 6) (k := 3) (squareHom (𝟙 ⦋2⦌) (SimplexCategory.δ (n := 1) 0))
    ![0, 1, 0, 2, 0, 3] T ![T 1, T 3, T 5] (by decide) (by revert T; decide)
  refine ⟨hrow₂, hrow₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h (m := 6) (k := 2) _ ![1, 2, 1, 2, 0, 0] T _ (by decide) (by revert T; decide)
  · refine (congrArg (fun U => gammaPush _ U _) hrow₂).trans ?_
    exact congrFun (h (m := 3) (k := 1) (squareHom (SimplexCategory.δ (n := 1) 0) (𝟙 ⦋1⦌))
      ![0, 1, 0] ![T 0, T 2, T 4] ![T 2] (by decide) (by revert T; decide)) 0
  · refine (congrArg (fun U => gammaPush _ U _) hrow₀).trans ?_
    exact congrFun (h (m := 3) (k := 1) (squareHom (SimplexCategory.δ (n := 1) 2) (𝟙 ⦋1⦌))
      ![1, 0, 0] ![T 1, T 3, T 5] ![T 1] (by decide) (by revert T; decide)) 0
  · exact h (m := 6) (k := 2) _ ![1, 2, 0, 0, 0, 0] T _ (by decide) (by revert T; decide)
  · exact h (m := 6) (k := 2) _ ![0, 0, 1, 2, 0, 0] T _ (by decide) (by revert T; decide)
  · exact h (m := 6) (k := 3) _ ![1, 1, 2, 2, 3, 3] T _ (by decide) (by revert T; decide)


/-! ### Comparisons with signs -/

/-- The automorphism with sign `s` of an object of the truncation. -/
def signIso (p : Lines) (s : ZMod 2) : p ≅ p :=
  fullyFaithful.preimageIso
    { hom := lineLoop (truncationToLines.obj p) s
      inv := lineLoop (truncationToLines.obj p) s
      hom_inv_id := lineHom_ext (by
        rw [lineSgn_comp, lineSgn_lineLoop, lineSgn_id, CharTwo.add_self_eq_zero])
      inv_hom_id := lineHom_ext (by
        rw [lineSgn_comp, lineSgn_lineLoop, lineSgn_id, CharTwo.add_self_eq_zero]) }

/-- The sign of this automorphism is `s`. -/
theorem sgn_signIso (p : Lines) (s : ZMod 2) : sgn (signIso p s).hom = s :=
  (congrArg (lineSgn 0) (fullyFaithful.map_preimage _)).trans (lineSgn_lineLoop _ _)

/-- An isomorphism of functors to the truncation with its signs changed by a function of the objects
that is constant along morphisms. -/
def signTwist {C : Type} [Category.{0} C] {F G : C ⥤ Lines} (e : F ≅ G) (s : C → ZMod 2)
    (hs : ∀ ⦃t t' : C⦄, (t ⟶ t') → s t = s t') : F ≅ G :=
  NatIso.ofComponents (fun t => e.app t ≪≫ signIso _ (s t)) fun {t t'} f => hom_ext_sgn (by
    have h := congrArg sgn (e.hom.naturality f)
    rw [sgn_comp, sgn_comp] at h
    simp only [Iso.trans_hom, Iso.app_hom, sgn_comp, sgn_signIso, hs f]
    rw [← add_assoc, h, add_assoc, add_assoc, add_comm (sgn _) (s t')])

/-- The signs of an isomorphism with changed signs. -/
theorem sgn_signTwist_app {C : Type} [Category.{0} C] {F G : C ⥤ Lines} (e : F ≅ G) (s : C → ZMod 2)
    (hs : ∀ ⦃t t' : C⦄, (t ⟶ t') → s t = s t') (t : C) :
    sgn ((signTwist e s hs).hom.app t) = sgn (e.hom.app t) + s t := by
  change sgn (e.hom.app t ≫ (signIso _ _).hom) = _
  rw [sgn_comp, sgn_signIso]

/-- The line at the triple of vertices of a point over `⦋2⦌`, as a map. -/
def tripleMap : @Quiver.Hom SegalGamma _ (3 : ℕ) (1 : ℕ) :=
  SegalGamma.ofFun ![0, 0, 1]

/-- The degree at the triple of vertices of a point over `⦋2⦌`. -/
def tripleDeg (t : hoCat ((firstDirection lineSquares ⦋1⦌).obj (op ⦋2⦌))) : ZMod 2 :=
  lineDeg ((hoCat.map (lineGamma.map tripleMap)).obj ((hoCat.map (levelIso ⦋2⦌ ⦋1⦌).hom).obj t))

/-- That degree is constant along morphisms. -/
theorem tripleDeg_eq_of_hom {t t' : hoCat ((firstDirection lineSquares ⦋1⦌).obj (op ⦋2⦌))}
    (f : t ⟶ t') : tripleDeg t = tripleDeg t' :=
  congrArg lineDeg (eq_of_lineHom
    ((hoCat.map (lineGamma.map tripleMap)).map ((hoCat.map (levelIso ⦋2⦌ ⦋1⦌).hom).map f)))

/-- The sum along the first direction with the sign changed by the degree at the triple. -/
def twistedSumIso : (hoCat.map ((firstDirection lineSquares ⦋1⦌).δ (n := 1) 2)).prod'
    (hoCat.map ((firstDirection lineSquares ⦋1⦌).δ (n := 1) 0)) ⋙ tensor Lines ≅
      hoCat.map ((firstDirection lineSquares ⦋1⦌).δ (n := 1) 1) :=
  signTwist sumIso tripleDeg fun _ _ f => tripleDeg_eq_of_hom f

/-- A component of the twisted sum has the degree at the triple as sign. -/
theorem sgn_twistedSumIso_app (t : hoCat ((firstDirection lineSquares ⦋1⦌).obj (op ⦋2⦌))) :
    sgn (twistedSumIso.hom.app t) = tripleDeg t := by
  unfold twistedSumIso
  rw [sgn_signTwist_app, sgn_iso_app.1, zero_add]

/-- The degree at the triple of a point given by its degrees. -/
theorem tripleDeg_ofTuple (T : Fin (cellCount ⦋2⦌.len * ⦋1⦌.len) → ZMod 2) :
    tripleDeg (ofTuple ⦋2⦌ ⦋1⦌ T) = gammaPush tripleMap.hom.toFun T 0 := by
  have e : (hoCat.map (levelIso ⦋2⦌ ⦋1⦌).hom).obj (ofTuple ⦋2⦌ ⦋1⦌ T) =
      lineObj fun i => (T i, 0) :=
    congrArg (fun φ => hoCat.mk (NUpleSimplicialSpace.objMap φ (lineObj fun i => (T i, 0)).as))
      (levelIso ⦋2⦌ ⦋1⦌).inv_hom_id
  refine (congrArg (fun u => lineDeg ((hoCat.map (lineGamma.map tripleMap)).obj u)) e).trans ?_
  exact congrArg lineDeg ((lineGamma_map_obj tripleMap (lineObj fun i => (T i, 0))).trans
    (congrArg lineObj (gammaPush_degrees tripleMap.hom.toFun T)))

/-- The degree of the second of two lines over the second direction. -/
def upperDeg (t : hoCat ((secondDirection lineSquares ⦋1⦌).obj (op ⦋2⦌))) : ZMod 2 :=
  lineDeg (truncationToLines.obj
    ((hoCat.map ((secondDirection lineSquares ⦋1⦌).δ (n := 1) 0)).obj t))

/-- That degree is constant along morphisms. -/
theorem upperDeg_eq_of_hom {t t' : hoCat ((secondDirection lineSquares ⦋1⦌).obj (op ⦋2⦌))}
    (f : t ⟶ t') : upperDeg t = upperDeg t' :=
  congrArg lineDeg (eq_of_lineHom (truncationToLines.map
    ((hoCat.map ((secondDirection lineSquares ⦋1⦌).δ (n := 1) 0)).map f)))

/-- The sum along the second direction with the sign changed by the degree of the second line. -/
def twistedStackSumIso : (hoCat.map ((secondDirection lineSquares ⦋1⦌).δ (n := 1) 2)).prod'
    (hoCat.map ((secondDirection lineSquares ⦋1⦌).δ (n := 1) 0)) ⋙ tensor Lines ≅
      hoCat.map ((secondDirection lineSquares ⦋1⦌).δ (n := 1) 1) :=
  signTwist stackSumIso upperDeg fun _ _ f => upperDeg_eq_of_hom f

/-- A component of that sum has the degree of the second line as sign. -/
theorem sgn_twistedStackSumIso_app : ∀ t, sgn (twistedStackSumIso.hom.app t) = upperDeg t := by
  intro t
  unfold twistedStackSumIso
  rw [sgn_signTwist_app, sgn_iso_app.2.1, zero_add]

end

end HigherFusion.LineSquares

end
