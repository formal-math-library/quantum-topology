import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.OrderSpaceAntisymm
import Canon.Lemmas.HigherCat.ZeroLineCube
import Canon.Lemmas.HigherCat.ZeroLineSquareComplete

/-!
# The 3-category of the zero space and the line is symmetric monoidal complete

The functor `zeroCubeGamma` from Segal's category to 3-uple simplicial spaces
(`Canon.Lemmas.HigherCat.ZeroLineCube`) sends `⟨m⟩` to the triple nerve of the 3-category of
`m`-tuples of the unit and the object `Z`: the 2-category of
`Canon.Lemmas.HigherCat.ZeroLineSquare` with one 3-morphism between parallel 2-morphisms whose
truth values increase. A chain of 3-morphisms between pasting diagrams is a monotone family of
diagrams, and a diagram is below another as soon as the pieces of its spine are, in the
direction of the 1-morphisms and in that of the 2-morphisms. So the triple nerve is strict
Segal in its three directions. Between objects and between 1-morphisms there are only identity
3-morphisms, and two 2-morphisms with 3-morphisms in both directions between them are equal.
So `zeroCubeGamma` is a symmetric monoidal complete 3-fold Segal space: a symmetric monoidal
3-category.

## Main definitions

* `HigherCat.zeroCubeCol m j l`, `HigherCat.zeroCubeRow m i l`: the nerves in the directions
  of the 1-morphisms and of the 2-morphisms.

## Main results

* `HigherCat.isStrictSegal_of_orderHom`: monotone families in a strict Segal simplicial set
  whose order is detected on spines form a strict Segal simplicial set.
* `HigherCat.isNFoldSegal_zeroCubeSpace`, `HigherCat.isCompleteNFoldSegal_zeroCubeSpace`: the
  space of `m`-tuples is a complete 3-fold Segal space.
* `HigherCat.isSymmetricMonoidalComplete_zeroCubeGamma`: `zeroCubeGamma` is a symmetric
  monoidal complete 3-fold Segal space.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

universe u

section Families

/-- Monotone families in a strict Segal simplicial set form a strict Segal simplicial set, when
the levels are ordered, the simplicial maps are monotone and a simplex is below another as soon
as its vertices and the edges of its spine are. Here `T` is a simplicial set whose simplices are
the monotone families of `l + 1` simplices of `S`, by the bijections `e`. -/
theorem isStrictSegal_of_orderHom {S T : SSet.{u}} [S.IsStrictSegal] (l : ℕ)
    [∀ n : SimplexCategoryᵒᵖ, Preorder (S.obj n)]
    (e : ∀ n : SimplexCategoryᵒᵖ, T.obj n ≃ (Fin (l + 1) →o S.obj n))
    (he : ∀ {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n') (x : T.obj n) (q : Fin (l + 1)),
      e n' (T.map f x) q = S.map f (e n x q))
    (hdet : ∀ (n : ℕ) (x y : S _⦋n⦌),
      (∀ i : Fin (n + 1), S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x ≤
        S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op y) →
      (∀ i : Fin n, S.map (SimplexCategory.mkOfSucc i).op x ≤
        S.map (SimplexCategory.mkOfSucc i).op y) → x ≤ y) :
    T.IsStrictSegal where
  segal n := by
    constructor
    · intro c c' h
      apply (e _).injective
      apply OrderHom.ext
      funext q
      apply (SSet.IsStrictSegal.segal (X := S) n).1
      apply SSet.Path.ext
      · funext i
        rw [SSet.spine_vertex, SSet.spine_vertex, ← he, ← he]
        exact congrArg (fun p : T.Path n => e _ (p.vertex i) q) h
      · funext i
        rw [SSet.spine_arrow, SSet.spine_arrow, ← he, ← he]
        exact congrArg (fun p : T.Path n => e _ (p.arrow i) q) h
    · intro p
      let pq : Fin (l + 1) → S.Path n := fun q =>
        { vertex := fun i => e _ (p.vertex i) q
          arrow := fun i => e _ (p.arrow i) q
          arrow_src := fun i => (he _ _ q).symm.trans
            (congrArg (fun z => e _ z q) (p.arrow_src i))
          arrow_tgt := fun i => (he _ _ q).symm.trans
            (congrArg (fun z => e _ z q) (p.arrow_tgt i)) }
      choose y hy using fun q => (SSet.IsStrictSegal.segal (X := S) n).2 (pq q)
      have hmono : Monotone y := by
        intro q q' hqq'
        refine hdet n _ _ (fun i => ?_) fun i => ?_
        · have h1 := congrArg (fun p : S.Path n => p.vertex i) (hy q)
          have h2 := congrArg (fun p : S.Path n => p.vertex i) (hy q')
          rw [SSet.spine_vertex] at h1 h2
          rw [h1, h2]
          exact (e _ (p.vertex i)).monotone hqq'
        · have h1 := congrArg (fun p : S.Path n => p.arrow i) (hy q)
          have h2 := congrArg (fun p : S.Path n => p.arrow i) (hy q')
          rw [SSet.spine_arrow] at h1 h2
          rw [h1, h2]
          exact (e _ (p.arrow i)).monotone hqq'
      refine ⟨(e _).symm ⟨y, hmono⟩, ?_⟩
      apply SSet.Path.ext
      · funext i
        apply (e _).injective
        apply OrderHom.ext
        funext q
        rw [SSet.spine_vertex, he, Equiv.apply_symm_apply]
        exact congrArg (fun p : S.Path n => p.vertex i) (hy q)
      · funext i
        apply (e _).injective
        apply OrderHom.ext
        funext q
        rw [SSet.spine_arrow, he, Equiv.apply_symm_apply]
        exact congrArg (fun p : S.Path n => p.arrow i) (hy q)

end Families

section Order

/-- A chain of maps whose spaces and consecutive maps are below those of another chain is
below it, entry by entry. -/
theorem ZeroLineChain.val_le_of_steps {l : ℕ} {d d' : ZeroLineChain l}
    (h0 : ∀ i, d.val i i ≤ d'.val i i)
    (h1 : ∀ i : Fin l, d.val i.castSucc i.succ ≤ d'.val i.castSucc i.succ)
    (a b : Fin (l + 1)) : d.val a b ≤ d'.val a b := by
  have key : ∀ b a : Fin (l + 1), a ≤ b → d.val a b ≤ d'.val a b := by
    intro b
    induction b using Fin.induction with
    | zero =>
      intro a ha
      obtain rfl : a = 0 := Fin.le_zero_iff.1 ha
      exact h0 0
    | succ i ih =>
      intro a ha
      rcases eq_or_lt_of_le ha with rfl | hlt
      · exact h0 _
      · have hai : a ≤ i.castSucc := Fin.le_castSucc_iff.2 hlt
        have e1 := ih a hai
        have e2 := h1 i
        rw [← d.and_val a i.castSucc i.succ hai (Fin.castSucc_le_succ i),
          ← d'.and_val a i.castSucc i.succ hai (Fin.castSucc_le_succ i)]
        revert e1 e2
        cases d.val a i.castSucc <;> cases d.val i.castSucc i.succ <;>
          cases d'.val a i.castSucc <;> cases d'.val i.castSucc i.succ <;> decide
  rcases le_total a b with h | h
  · exact key b a h
  · rw [d.symm a b, d'.symm a b]
    exact key a b h

variable {i j : ℕ}

/-- Two pasting diagrams with 3-morphisms in both directions between them are equal. -/
theorem ZeroLineSquare.Glob.eq_of_le_of_le {s t : ZeroLineSquare.Glob i j} (h : s ≤ t)
    (h' : t ≤ s) : s = t :=
  ZeroLineSquare.ext (funext fun a => funext fun b => funext fun u => funext fun v =>
    le_antisymm (h.2 a b u v) (h'.2 a b u v))

/-- Between pasting diagrams without 2-morphisms the only 3-morphisms are identities. -/
theorem ZeroLineSquare.Glob.eq_of_le_right_zero {s t : ZeroLineSquare.Glob i 0} (h : s ≤ t) :
    s = t := by
  apply ZeroLineSquare.ext
  funext a b u v
  obtain rfl : u = 0 := Fin.fin_one_eq_zero u
  obtain rfl : v = 0 := Fin.fin_one_eq_zero v
  exact h.1 a b 0

/-- Between pasting diagrams without 1-morphisms the only 3-morphisms are identities. -/
theorem ZeroLineSquare.Glob.eq_of_le_left_zero {s t : ZeroLineSquare.Glob 0 j} (h : s ≤ t) :
    s = t :=
  ZeroLineSquare.ext_of_zero (h.1 0 0 0)

/-- A pasting diagram is below another, for the order of the 3-morphisms, as soon as its
objects and its consecutive 1-morphisms, with the 2-morphisms between them, are. -/
theorem ZeroLineSquare.Glob.le_of_cols {s t : ZeroLineSquare.Glob i j}
    (h0 : ∀ (w : Fin (i + 1)) (u : Fin (j + 1)), s.square.val w w u u = t.square.val w w u u)
    (h0' : ∀ (w : Fin (i + 1)) (u v : Fin (j + 1)),
      s.square.val w w u v ≤ t.square.val w w u v)
    (h1 : ∀ (w : Fin i) (u : Fin (j + 1)),
      s.square.val w.castSucc w.succ u u = t.square.val w.castSucc w.succ u u)
    (h1' : ∀ (w : Fin i) (u v : Fin (j + 1)),
      s.square.val w.castSucc w.succ u v ≤ t.square.val w.castSucc w.succ u v) : s ≤ t :=
  ⟨fun a b u => congrArg (fun d : ZeroLineChain i => d.val a b)
      (ZeroLineChain.ext_steps (d := ZeroLineSquare.col u u s.square)
        (d' := ZeroLineSquare.col u u t.square) (fun w => h0 w u) fun w => h1 w u),
    fun a b u v => ZeroLineChain.val_le_of_steps (d := ZeroLineSquare.col u v s.square)
      (d' := ZeroLineSquare.col u v t.square) (fun w => h0' w u v) (fun w => h1' w u v) a b⟩

/-- A pasting diagram is below another, for the order of the 3-morphisms, as soon as it has
the same chains of 1-morphisms and its consecutive 2-morphisms are below those of the
other. -/
theorem ZeroLineSquare.Glob.le_of_rows {s t : ZeroLineSquare.Glob i j}
    (h0 : ∀ (a b : Fin (i + 1)) (w : Fin (j + 1)), s.square.val a b w w = t.square.val a b w w)
    (h1 : ∀ (a b : Fin (i + 1)) (w : Fin j),
      s.square.val a b w.castSucc w.succ ≤ t.square.val a b w.castSucc w.succ) : s ≤ t :=
  ⟨fun a b u => h0 a b u,
    fun a b u v => ZeroLineChain.val_le_of_steps (d := ZeroLineSquare.row a b s.square)
      (d' := ZeroLineSquare.row a b t.square) (fun w => (h0 a b w).le) (fun w => h1 a b w) u v⟩

end Order

section Slices

variable (m : ℕ)

/-- The nerve, in the direction of the 1-morphisms, of the `m`-tuples of the 3-category of the
unit and the object `Z` with `j` composable 2-morphisms and `l` composable 3-morphisms: an
`i`-simplex is a chain of `l` composable 3-morphisms between `m`-tuples of pasting diagrams
of `j` composable 2-morphisms between chains of `i` composable 1-morphisms. -/
def zeroCubeCol (j l : ℕ) : SSet.{0} where
  obj a := Fin (l + 1) →o MonoidChain (ZeroLineSquare.Glob a.unop.len j) m
  map ψ := ↾fun c => (MonoidChain.mapHom
    (ZeroLineSquare.Glob.reindex ψ.unop.toOrderHom OrderHom.id)
    (ZeroLineSquare.Glob.reindex_monotone _ _) m).comp c
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The nerve, in the direction of the 2-morphisms, of the `m`-tuples with chains of `i`
composable 1-morphisms and `l` composable 3-morphisms. -/
def zeroCubeRow (i l : ℕ) : SSet.{0} where
  obj b := Fin (l + 1) →o MonoidChain (ZeroLineSquare.Glob i b.unop.len) m
  map φ := ↾fun c => (MonoidChain.mapHom
    (ZeroLineSquare.Glob.reindex OrderHom.id φ.unop.toOrderHom)
    (ZeroLineSquare.Glob.reindex_monotone _ _) m).comp c
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The nerve in the direction of the 1-morphisms is strict Segal: a chain of 3-morphisms
between pasting diagrams is a chain of 3-morphisms between their objects and between their
consecutive 1-morphisms with the 2-morphisms between them. -/
instance zeroCubeCol.isStrictSegal (j l : ℕ) : (zeroCubeCol m j l).IsStrictSegal :=
  letI : ∀ n : SimplexCategoryᵒᵖ, Preorder ((zeroSquareCol m j).obj n) := fun n =>
    (inferInstance : Preorder (MonoidChain (ZeroLineSquare.Glob n.unop.len j) m))
  isStrictSegal_of_orderHom (S := zeroSquareCol m j) (T := zeroCubeCol m j l) l
    (fun _ => Equiv.refl _) (fun _ _ _ => rfl) fun _ _ _ hv ha P Q =>
      ZeroLineSquare.Glob.le_of_cols (fun w u => (hv w P Q).1 0 0 u)
        (fun w u v => (hv w P Q).2 0 0 u v) (fun w u => (ha w P Q).1 0 1 u)
        (fun w u v => (ha w P Q).2 0 1 u v)

/-- The nerve in the direction of the 2-morphisms is strict Segal: a chain of 3-morphisms
between pasting diagrams is a chain of 3-morphisms between their chains of 1-morphisms and
between their consecutive 2-morphisms. -/
instance zeroCubeRow.isStrictSegal (i l : ℕ) : (zeroCubeRow m i l).IsStrictSegal :=
  letI : ∀ n : SimplexCategoryᵒᵖ, Preorder ((zeroSquareRow m i).obj n) := fun n =>
    (inferInstance : Preorder (MonoidChain (ZeroLineSquare.Glob i n.unop.len) m))
  isStrictSegal_of_orderHom (S := zeroSquareRow m i) (T := zeroCubeRow m i l) l
    (fun _ => Equiv.refl _) (fun _ _ _ => rfl) fun _ _ _ hv ha P Q =>
      ZeroLineSquare.Glob.le_of_rows (fun a b w => (hv w P Q).1 a b 0)
        (fun a b w => (ha w P Q).2 a b 0 1)

/-- A chain of no 3-morphisms is a tuple of pasting diagrams: the nerves in the direction of
the 1-morphisms are those of the 2-category. -/
def zeroCubeColZeroIso (j : ℕ) : zeroSquareCol m j ≅ zeroCubeCol m j 0 :=
  NatIso.ofComponents (fun a => Equiv.toIso
    { toFun := fun c : MonoidChain (ZeroLineSquare a.unop.len j) m =>
        OrderHom.const (Fin (0 + 1))
          (show MonoidChain (ZeroLineSquare.Glob a.unop.len j) m from c)
      invFun := fun d : Fin (0 + 1) →o MonoidChain (ZeroLineSquare.Glob a.unop.len j) m =>
        (show MonoidChain (ZeroLineSquare a.unop.len j) m from d 0)
      left_inv := fun _ => rfl
      right_inv := fun d => OrderHom.ext _ _ (funext fun p => by
        obtain rfl : p = 0 := Fin.fin_one_eq_zero p
        rfl) }) fun _ => rfl

/-- A chain of no 3-morphisms is a tuple of pasting diagrams: the nerves in the direction of
the 2-morphisms are those of the 2-category. -/
def zeroCubeRowZeroIso (i : ℕ) : zeroSquareRow m i ≅ zeroCubeRow m i 0 :=
  NatIso.ofComponents (fun b => Equiv.toIso
    { toFun := fun c : MonoidChain (ZeroLineSquare i b.unop.len) m =>
        OrderHom.const (Fin (0 + 1))
          (show MonoidChain (ZeroLineSquare.Glob i b.unop.len) m from c)
      invFun := fun d : Fin (0 + 1) →o MonoidChain (ZeroLineSquare.Glob i b.unop.len) m =>
        (show MonoidChain (ZeroLineSquare i b.unop.len) m from d 0)
      left_inv := fun _ => rfl
      right_inv := fun d => OrderHom.ext _ _ (funext fun p => by
        obtain rfl : p = 0 := Fin.fin_one_eq_zero p
        rfl) }) fun _ => rfl

end Slices

section Segal

open NUpleSimplicialSpace

variable (m : ℕ)

/-- Behind a `0` in the direction of the 1-morphisms the 3-uple simplicial space of `m`-tuples
is essentially constant: a pasting diagram without 1-morphisms is an object, and between
objects there are only identity 3-morphisms. -/
theorem zeroCubeSpace.isEssentiallyConstant_freeze_zero (x : Fin 3 → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor 0 x).op ⋙ zeroCubeSpace m) := by
  intro y
  let f : (Fin (0 + 1) →o MonoidChain (ZeroLineSquare.Glob 0 0) m) →
      (Fin ((y 2).len + 1) →o MonoidChain (ZeroLineSquare.Glob 0 (y 1).len) m) := fun c =>
    (MonoidChain.mapHom (ZeroLineSquare.Glob.reindex (i := 0) (j := 0) (i' := 0)
      (j' := (y 1).len) OrderHom.id ((toZero y) 1).toOrderHom)
      (ZeroLineSquare.Glob.reindex_monotone _ _) m).comp (c.comp ((toZero y) 2).toOrderHom)
  have hbij : Function.Bijective f := by
    constructor
    · intro c c' h
      refine OrderHom.ext _ _ (funext fun p => ?_)
      obtain rfl : p = 0 := Fin.fin_one_eq_zero p
      refine Subtype.ext (funext fun P => funext fun Q => ZeroLineSquare.ext_of_zero ?_)
      exact congrArg (fun d : Fin ((y 2).len + 1) →o
        MonoidChain (ZeroLineSquare.Glob 0 (y 1).len) m => ((d 0).1 P Q).square.val 0 0 0 0) h
    · intro d
      refine ⟨OrderHom.const _ (MonoidChain.mapHom (ZeroLineSquare.Glob.reindex OrderHom.id
        (OrderHom.const (Fin 1) (0 : Fin ((y 1).len + 1))))
        (ZeroLineSquare.Glob.reindex_monotone _ _) m (d 0)), ?_⟩
      refine OrderHom.ext _ _ (funext fun p => ?_)
      have hp : d 0 = d p := Subtype.ext (funext fun P => funext fun Q =>
        ZeroLineSquare.Glob.eq_of_le_left_zero (d.monotone (Fin.zero_le p) P Q))
      refine Eq.trans ?_ hp
      exact Subtype.ext (funext fun P => funext fun Q => ZeroLineSquare.ext_of_zero rfl)
  have : IsIso (↾f) := (isIso_iff_bijective _).2 hbij
  show IsWeakEquivalence (discrete.map (↾f))
  exact isWeakEquivalence_of_isIso _

/-- Behind a `0` in the direction of the 2-morphisms the 3-uple simplicial space of `m`-tuples
is essentially constant: between pasting diagrams without 2-morphisms there are only identity
3-morphisms. -/
theorem zeroCubeSpace.isEssentiallyConstant_freeze_one (x : Fin 3 → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor 1 x).op ⋙ zeroCubeSpace m) := by
  intro y
  let f : (Fin (0 + 1) →o MonoidChain (ZeroLineSquare.Glob (x 0).len 0) m) →
      (Fin ((y 2).len + 1) →o MonoidChain (ZeroLineSquare.Glob (x 0).len 0) m) := fun c =>
    (MonoidChain.mapHom (ZeroLineSquare.Glob.reindex OrderHom.id OrderHom.id)
      (ZeroLineSquare.Glob.reindex_monotone _ _) m).comp (c.comp ((toZero y) 2).toOrderHom)
  have hbij : Function.Bijective f := by
    constructor
    · intro c c' h
      refine OrderHom.ext _ _ (funext fun p => ?_)
      obtain rfl : p = 0 := Fin.fin_one_eq_zero p
      exact congrArg (fun d : Fin ((y 2).len + 1) →o
        MonoidChain (ZeroLineSquare.Glob (x 0).len 0) m => d 0) h
    · intro d
      refine ⟨OrderHom.const _ (d 0), OrderHom.ext _ _ (funext fun p => ?_)⟩
      exact Subtype.ext (funext fun P => funext fun Q =>
        ZeroLineSquare.Glob.eq_of_le_right_zero (d.monotone (Fin.zero_le p) P Q))
  have : IsIso (↾f) := (isIso_iff_bijective _).2 hbij
  show IsWeakEquivalence (discrete.map (↾f))
  exact isWeakEquivalence_of_isIso _

/-- The 3-uple simplicial space of `m`-tuples is a 3-fold Segal space. -/
theorem isNFoldSegal_zeroCubeSpace : IsNFoldSegal (zeroCubeSpace m) := by
  refine ⟨fun i x => ?_, fun i x => ?_⟩
  · fin_cases i
    · exact isSegalSpace_comp_discrete_of_isStrictSegal (zeroCubeCol m (x 1).len (x 2).len)
    · exact isSegalSpace_comp_discrete_of_isStrictSegal (zeroCubeRow m (x 0).len (x 2).len)
    · exact isSegalSpace_comp_discrete_of_isStrictSegal
        (orderNerve (MonoidChain (ZeroLineSquare.Glob (x 0).len (x 1).len) m))
  · fin_cases i
    · exact zeroCubeSpace.isEssentiallyConstant_freeze_zero m x
    · exact zeroCubeSpace.isEssentiallyConstant_freeze_one m x
    · exact isEssentiallyConstant_freeze_last _ x

/-- The 3-category of the unit and the object `Z`, under its product, is a symmetric monoidal
3-fold Segal space: its values are triple nerves, and a chain of 3-morphisms between
`m`-tuples is determined by its `m` components, which are arbitrary. -/
theorem isSymmetricMonoidal_zeroCubeGamma : IsSymmetricMonoidal zeroCubeGamma :=
  ⟨fun m => isNFoldSegal_zeroCubeSpace m, fun m k =>
    (isWeakEquivalence_pi_lift_discrete_map_iff
      (fun (β : Fin m) (c : Fin ((k.unop 2).len + 1) →o
          MonoidChain (ZeroLineSquare.Glob (k.unop 0).len (k.unop 1).len) m) =>
        (MonoidChain.pushHom (SegalGamma.segalMorphism m β).hom.toFun).comp c)).2
      (bijective_pushHom_segalMorphism _ m (k.unop 2).len)⟩

/-- The 3-uple simplicial space of `m`-tuples is a complete 3-fold Segal space: a 1-morphism
with a left and a right inverse is an identity, so is a 2-morphism, and two 2-morphisms with
3-morphisms in both directions between them are equal. -/
theorem isCompleteNFoldSegal_zeroCubeSpace : IsCompleteNFoldSegal (zeroCubeSpace m) := by
  refine ⟨isNFoldSegal_zeroCubeSpace m, fun k => discrete_kanComplex _, fun i k => ?_⟩
  fin_cases i
  · exact (isCompleteSegalSpace_zeroSquareCol_zero m).of_iso
      (Functor.isoWhiskerRight (zeroCubeColZeroIso m 0) discrete)
  · exact (isCompleteSegalSpace_zeroSquareRow m (k 0).len).of_iso
      (Functor.isoWhiskerRight (zeroCubeRowZeroIso m (k 0).len) discrete)
  · exact (isCompleteSegalSpace_orderSpace_iff
      (MonoidChain (ZeroLineSquare.Glob (k 0).len (k 1).len) m)).2 fun c c' h h' =>
        Subtype.ext (funext fun P => funext fun Q =>
          ZeroLineSquare.Glob.eq_of_le_of_le (h P Q) (h' P Q))

/-- The 3-category of the unit and the object `Z`, under its product, is a symmetric monoidal
complete 3-fold Segal space. -/
theorem isSymmetricMonoidalComplete_zeroCubeGamma :
    IsSymmetricMonoidalComplete zeroCubeGamma :=
  ⟨isSymmetricMonoidal_zeroCubeGamma, isCompleteNFoldSegal_zeroCubeSpace⟩

end Segal

end HigherCat
