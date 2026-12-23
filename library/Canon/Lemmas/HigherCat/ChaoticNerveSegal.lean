import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.ChaoticNerve
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.OrderedBar

/-!
# The tuples of simplices of a strict Segal simplicial set form a 2-fold Segal space

For a strict Segal simplicial set `N`, such as the nerve of a category, the 2-uple simplicial
space `chaoticNerve.obj N` of tuples of simplices of `N` with common vertices is a 2-fold Segal
space. In the first direction tuples of simplices glue entry by entry, in the second direction
tuples are concatenated, and a tuple of vertices with common vertices is constant.

## Main results

* `HigherCat.chaoticNerve.firstSlice_isStrictSegal`,
  `HigherCat.chaoticNerve.secondSlice_isStrictSegal`: the Segal condition in each direction.
* `HigherCat.chaoticNerve.isNFoldSegal`: the 2-fold Segal condition.
-/

universe u

open CategoryTheory Simplicial Opposite SimplexCategory

namespace HigherCat

namespace chaoticNerve

variable (N : SSet.{u})

/-- A vertex of the front `m`-face of an `(m + n)`-simplex is a vertex of the simplex. -/
theorem map_const_front {m n : ℕ} (w : N _⦋m + n⦌) (j : Fin (m + 1)) (v : Fin (m + n + 1))
    (hv : v.1 = j.1) :
    N.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op
        (N.map (subinterval (n := m + n) 0 m (by omega)).op w) =
      N.map (SimplexCategory.const ⦋0⦌ ⦋m + n⦌ v).op w := by
  rw [← Functor.map_comp_apply, ← op_comp, const_subinterval_eq]
  exact congrArg (fun u => N.map (SimplexCategory.const ⦋0⦌ ⦋m + n⦌ u).op w)
    (Fin.ext (by simp [hv]))

/-- A vertex of the back `n`-face of an `(m + n)`-simplex is a vertex of the simplex. -/
theorem map_const_back {m n : ℕ} (w : N _⦋m + n⦌) (j : Fin (n + 1)) (v : Fin (m + n + 1))
    (hv : v.1 = m + j.1) :
    N.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op
        (N.map (subinterval (n := m + n) m n le_rfl).op w) =
      N.map (SimplexCategory.const ⦋0⦌ ⦋m + n⦌ v).op w := by
  rw [← Functor.map_comp_apply, ← op_comp, const_subinterval_eq]
  exact congrArg (fun u => N.map (SimplexCategory.const ⦋0⦌ ⦋m + n⦌ u).op w)
    (Fin.ext hv.symm)

/-- Two `(m + n)`-simplices whose front `m`-faces have the same vertices and whose back
`n`-faces have the same vertices have the same vertices. -/
theorem map_const_eq_of_faces {m n : ℕ} (w w' : N _⦋m + n⦌)
    (h₁ : ∀ j : Fin (m + 1), N.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op
        (N.map (subinterval (n := m + n) 0 m (by omega)).op w) =
      N.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op
        (N.map (subinterval (n := m + n) 0 m (by omega)).op w'))
    (h₂ : ∀ j : Fin (n + 1), N.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op
        (N.map (subinterval (n := m + n) m n le_rfl).op w) =
      N.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op
        (N.map (subinterval (n := m + n) m n le_rfl).op w'))
    (v : Fin (m + n + 1)) :
    N.map (SimplexCategory.const ⦋0⦌ ⦋m + n⦌ v).op w =
      N.map (SimplexCategory.const ⦋0⦌ ⦋m + n⦌ v).op w' := by
  by_cases hv : v.1 ≤ m
  · rw [← map_const_front N w ⟨v.1, by omega⟩ v rfl,
      ← map_const_front N w' ⟨v.1, by omega⟩ v rfl]
    exact h₁ _
  · have hv' : v.1 = m + (v.1 - m) := by omega
    rw [← map_const_back N w ⟨v.1 - m, by omega⟩ v hv',
      ← map_const_back N w' ⟨v.1 - m, by omega⟩ v hv']
    exact h₂ _

/-- The simplicial set of the tuples of simplices with common vertices in the first direction:
the tuples have a fixed length and the dimension of the simplices varies. -/
abbrev firstSlice (x : Fin 2 → SimplexCategory) : SSet.{u} :=
  (sliceFunctor 0 x).op ⋙ chaoticCells N

/-- In the first direction a map of simplices acts on a tuple entry by entry. -/
theorem firstSlice_map_val (x : Fin 2 → SimplexCategory) {a a' : ℕ} (φ : ⦋a'⦌ ⟶ ⦋a⦌)
    (s : (firstSlice N x) _⦋a⦌) (t : Fin ((x 1).len + 1)) :
    ((firstSlice N x).map φ.op s).1 t = N.map φ.op (s.1 t) := rfl

/-- In the first direction the tuples of simplices of a strict Segal simplicial set form a
strict Segal simplicial set: tuples glue entry by entry. -/
theorem firstSlice_isStrictSegal [N.IsStrictSegal] (x : Fin 2 → SimplexCategory) :
    (firstSlice N x).IsStrictSegal := by
  rw [isStrictSegal_iff_forall_isPullback]
  intro m n
  rw [isPullback_glue_iff]
  intro y z hyz
  have hN : ∀ t : Fin ((x 1).len + 1), ∃! w : N _⦋m + n⦌,
      N.map (subinterval (n := m + n) 0 m (by omega)).op w = y.1 t ∧
        N.map (subinterval (n := m + n) m n le_rfl).op w = z.1 t := fun t =>
    existsUnique_glue_of_strictSegal (SSet.StrictSegal.ofIsStrictSegal N) m n (y.1 t) (z.1 t)
      (congrArg (fun s : (firstSlice N x) _⦋0⦌ => s.1 t) hyz)
  choose g hg using fun t => (hN t).exists
  have hcommon : ∀ (t : Fin ((x 1).len + 1)) (v : Fin (m + n + 1)),
      N.map (SimplexCategory.const ⦋0⦌ ⦋m + n⦌ v).op (g t) =
        N.map (SimplexCategory.const ⦋0⦌ ⦋m + n⦌ v).op (g 0) := fun t v =>
    map_const_eq_of_faces N (g t) (g 0)
      (fun j => by rw [(hg t).1, (hg 0).1]; exact y.2 t j)
      (fun j => by rw [(hg t).2, (hg 0).2]; exact z.2 t j) v
  refine ⟨⟨g, hcommon⟩, ⟨Subtype.ext (funext fun t => (hg t).1),
    Subtype.ext (funext fun t => (hg t).2)⟩, fun w' hw' => Subtype.ext (funext fun t => ?_)⟩
  exact (hN t).unique ⟨congrArg (fun s : (firstSlice N x) _⦋m⦌ => s.1 t) hw'.1,
    congrArg (fun s : (firstSlice N x) _⦋n⦌ => s.1 t) hw'.2⟩ (hg t)

/-- The simplicial set of the tuples of simplices with common vertices in the second direction:
the simplices have a fixed dimension and the length of the tuples varies. -/
abbrev secondSlice (x : Fin 2 → SimplexCategory) : SSet.{u} :=
  (sliceFunctor 1 x).op ⋙ chaoticCells N

/-- In the second direction a map of simplices acts on a tuple by reindexing. -/
theorem secondSlice_map_val (x : Fin 2 → SimplexCategory) {b b' : ℕ} (φ : ⦋b'⦌ ⟶ ⦋b⦌)
    (s : (secondSlice N x) _⦋b⦌) (t : Fin (b' + 1)) :
    ((secondSlice N x).map φ.op s).1 t = s.1 (φ.toOrderHom t) :=
  (congrArg (fun ψ : N.obj (op (x 0)) ⟶ N.obj (op (x 0)) => ψ (s.1 (φ.toOrderHom t)))
    (N.map_id (op (x 0)))).trans rfl

/-- In the second direction the tuples of simplices with common vertices form a strict Segal
simplicial set: a tuple of `m + 1` simplices and a tuple of `n + 1` simplices whose last and
first entries agree are the two parts of exactly one tuple of `m + n + 1` simplices. -/
theorem secondSlice_isStrictSegal (x : Fin 2 → SimplexCategory) :
    (secondSlice N x).IsStrictSegal := by
  rw [isStrictSegal_iff_forall_isPullback]
  intro m n
  rw [isPullback_glue_iff]
  intro y z hyz
  let y' : Fin (m + 1) → N.obj (op (x 0)) := y.1
  let z' : Fin (n + 1) → N.obj (op (x 0)) := z.1
  have hyz' : y' (Fin.last m) = z' 0 :=
    ((secondSlice_map_val N x (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)) y 0).symm.trans
      (congrArg (fun s : (secondSlice N x) _⦋0⦌ => s.1 0) hyz)).trans
      (secondSlice_map_val N x (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) z 0)
  let g : Fin (m + n + 1) → N.obj (op (x 0)) := fun v =>
    if h : v.1 ≤ m then y' ⟨v.1, by omega⟩ else z' ⟨v.1 - m, by omega⟩
  have hg₁ : ∀ t : Fin (m + 1), g ((subinterval (n := m + n) 0 m (by omega)).toOrderHom t) =
      y' t := fun t => by
    have ht : ((subinterval (n := m + n) 0 m (by omega)).toOrderHom t).1 = t.1 := rfl
    have ht' : ((subinterval (n := m + n) 0 m (by omega)).toOrderHom t).1 ≤ m := by omega
    exact (dif_pos ht').trans (congrArg y' (Fin.ext ht))
  have hg₂ : ∀ t : Fin (n + 1), g ((subinterval (n := m + n) m n le_rfl).toOrderHom t) =
      z' t := fun t => by
    have ht : ((subinterval (n := m + n) m n le_rfl).toOrderHom t).1 = t.1 + m := rfl
    by_cases h0 : t.1 = 0
    · have ht' : ((subinterval (n := m + n) m n le_rfl).toOrderHom t).1 ≤ m := by omega
      refine (dif_pos ht').trans ((congrArg y' (Fin.ext ?_)).trans
        (hyz'.trans (congrArg z' (Fin.ext h0.symm))))
      show ((subinterval (n := m + n) m n le_rfl).toOrderHom t).1 = m
      omega
    · have ht' : ¬ ((subinterval (n := m + n) m n le_rfl).toOrderHom t).1 ≤ m := by omega
      refine (dif_neg ht').trans (congrArg z' (Fin.ext ?_))
      show ((subinterval (n := m + n) m n le_rfl).toOrderHom t).1 - m = t.1
      omega
  have h0 : g 0 = y' 0 := dif_pos (Nat.zero_le m)
  have hcommon : ∀ (v : Fin (m + n + 1)) (j : Fin ((x 0).len + 1)),
      N.map (SimplexCategory.const ⦋0⦌ (x 0) j).op (g v) =
        N.map (SimplexCategory.const ⦋0⦌ (x 0) j).op (g 0) := fun v j => by
    rw [h0]
    by_cases h : v.1 ≤ m
    · exact (congrArg _ (dif_pos h)).trans (y.2 _ j)
    · exact (congrArg _ (dif_neg h)).trans
        ((z.2 _ j).trans ((congrArg _ hyz'.symm).trans (y.2 _ j)))
  refine ⟨⟨g, hcommon⟩, ⟨Subtype.ext (funext fun t => ?_), Subtype.ext (funext fun t => ?_)⟩,
    fun w' hw' => Subtype.ext (funext fun v => ?_)⟩
  · exact (secondSlice_map_val N x _ ⟨g, hcommon⟩ t).trans (hg₁ t)
  · exact (secondSlice_map_val N x _ ⟨g, hcommon⟩ t).trans (hg₂ t)
  · let w : Fin (m + n + 1) → N.obj (op (x 0)) := w'.1
    have hw₁ : ∀ t : Fin (m + 1),
        w ((subinterval (n := m + n) 0 m (by omega)).toOrderHom t) = y' t := fun t =>
      (secondSlice_map_val N x _ w' t).symm.trans
        (congrArg (fun s : (secondSlice N x) _⦋m⦌ => s.1 t) hw'.1)
    have hw₂ : ∀ t : Fin (n + 1),
        w ((subinterval (n := m + n) m n le_rfl).toOrderHom t) = z' t := fun t =>
      (secondSlice_map_val N x _ w' t).symm.trans
        (congrArg (fun s : (secondSlice N x) _⦋n⦌ => s.1 t) hw'.2)
    have key : ∀ v : Fin (m + n + 1), w v = g v := fun v => by
      by_cases h : v.1 ≤ m
      · have e : v = (subinterval (n := m + n) 0 m (by omega)).toOrderHom
            (⟨v.1, by omega⟩ : Fin (m + 1)) := Fin.ext (by show v.1 = v.1 + 0; omega)
        rw [e]
        exact (hw₁ _).trans (hg₁ _).symm
      · have e : v = (subinterval (n := m + n) m n le_rfl).toOrderHom
            (⟨v.1 - m, by omega⟩ : Fin (n + 1)) :=
          Fin.ext (by show v.1 = v.1 - m + m; omega)
        rw [e]
        exact (hw₂ _).trans (hg₂ _).symm
    exact key v

/-- Behind a `0` in the first direction the 2-uple simplicial space of tuples of simplices is
essentially constant: a tuple of vertices with common vertices is constant. -/
theorem isEssentiallyConstant_freeze_zero (x : Fin 2 → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor 0 x).op ⋙ chaoticNerve.obj N) := by
  intro y
  have hval : ∀ (s : (chaoticCells N).obj (op ((freezeFunctor 0 x).obj (zeroIndex 2))))
      (i : Fin ((y 1).len + 1)),
      (((chaoticCells N).map ((freezeFunctor 0 x).map (toZero y)).op) s).1 i = s.1 0 :=
    fun s i => (congrArg (fun ψ : N _⦋0⦌ ⟶ N _⦋0⦌ => ψ (s.1 0)) (N.map_id (op ⦋0⦌))).trans rfl
  have hbij : Function.Bijective
      ((chaoticCells N).map ((freezeFunctor 0 x).map (toZero y)).op) := by
    refine ⟨fun s s' h => Subtype.ext (funext fun i => ?_), fun s' => ?_⟩
    · obtain rfl : i = 0 := @Subsingleton.elim (Fin 1) _ _ _
      exact ((hval s 0).symm.trans (congrArg (fun t => t.1 0) h)).trans (hval s' 0)
    · have hs' : ∀ i : Fin ((y 1).len + 1), s'.1 i = s'.1 0 := fun i => by
        have h : N.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (s'.1 i) =
            N.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (s'.1 0) := s'.2 i 0
        have e : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := SimplexCategory.const_eq_id
        rw [e] at h
        have hid : ∀ a : N _⦋0⦌, N.map (𝟙 ⦋0⦌).op a = a := fun a =>
          congrArg (fun ψ : N _⦋0⦌ ⟶ N _⦋0⦌ => ψ a) (N.map_id (op ⦋0⦌))
        exact ((hid _).symm.trans h).trans (hid _)
      exact ⟨⟨fun _ => s'.1 0, fun _ _ => rfl⟩,
        Subtype.ext (funext fun i => (hval _ i).trans (hs' i).symm)⟩
  have : IsIso ((chaoticCells N).map ((freezeFunctor 0 x).map (toZero y)).op) :=
    (isIso_iff_bijective _).2 hbij
  show IsWeakEquivalence
    (discrete.map ((chaoticCells N).map ((freezeFunctor 0 x).map (toZero y)).op))
  exact isWeakEquivalence_of_isIso _

/-- The 2-uple simplicial space of tuples of simplices of a strict Segal simplicial set, such
as the nerve of a category, is a 2-fold Segal space. -/
theorem isNFoldSegal [N.IsStrictSegal] : IsNFoldSegal (chaoticNerve.obj N) := by
  refine ⟨fun i x => ?_, fun i x => ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      have := secondSlice_isStrictSegal N x
      exact isSegalSpace_comp_discrete_of_isStrictSegal (secondSlice N x)
    | cast i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have := firstSlice_isStrictSegal N x
      exact isSegalSpace_comp_discrete_of_isStrictSegal (firstSlice N x)
  · induction i using Fin.lastCases with
    | last => exact isEssentiallyConstant_freeze_last _ x
    | cast i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact isEssentiallyConstant_freeze_zero N x

end chaoticNerve

end HigherCat
