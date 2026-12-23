import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.OrderedBar
import Canon.Lemmas.HigherCat.ZeroLineSquare

/-!
# The 2-category of the zero space and the line is a symmetric monoidal 2-fold Segal space

The functor `zeroSquareGamma` from Segal's category to 2-uple simplicial spaces
(`Canon.Lemmas.HigherCat.ZeroLineSquare`) sends `⟨m⟩` to the double nerve of the 2-category of
`m`-tuples of the unit and the object `Z`. A pasting diagram is a family of chains of
2-morphisms, one for each composite of its 1-morphisms, and also a family of chains of
1-morphisms, one for each composite of its 2-morphisms. Since a chain is determined by its
spaces and consecutive maps, which are arbitrary, the double nerve is strict Segal in both
directions; a pasting diagram without 1-morphisms is an object; and a diagram of `m`-tuples is
a tuple of `m` diagrams.

## Main definitions

* `HigherCat.ZeroLineSquare.ofRows`, `HigherCat.ZeroLineSquare.ofCols`: the pasting diagram
  with given chains in one of the two directions.
* `HigherCat.zeroSquareCol m j`: the nerve in the direction of the 1-morphisms.

## Main results

* `HigherCat.zeroSquareRow.isStrictSegal`, `HigherCat.zeroSquareCol.isStrictSegal`: the nerves
  in the two directions are strict Segal.
* `HigherCat.isNFoldSegal_zeroSquareSpace`: the space of `m`-tuples is a 2-fold Segal space.
* `HigherCat.MonoidChain.bijective_push_segalMorphism`: the Segal maps of the chains of a
  commutative monoid are bijective.
* `HigherCat.isSymmetricMonoidal_zeroSquareGamma`: `zeroSquareGamma` is a symmetric monoidal
  2-fold Segal space.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

section Constructors

variable {i j : ℕ}

/-- The chain with given spaces and consecutive maps all equal to `x` has all entries `x`. -/
theorem ZeroLineChain.ofSteps_val_of_forall {l : ℕ} (o : Fin (l + 1) → Bool)
    (s : Fin l → Bool)
    (ht : ∀ i, s i = true → o i.succ = true) (x : Bool) (ho : ∀ w, o w = x)
    (hs : ∀ t, s t = x) (u v : Fin (l + 1)) : (ZeroLineChain.ofSteps o s ht).val u v = x := by
  change (o u && o v &&
    decide (∀ t : Fin l, u ⊓ v ≤ t.castSucc → t.succ ≤ u ⊔ v → s t = true)) = x
  rw [ho u, ho v]
  cases x
  · rfl
  · simp [hs]

/-- The pasting diagram with given chains of 2-morphisms between the composites of its
1-morphisms. -/
def ZeroLineSquare.ofRows (r : Fin (i + 1) → Fin (i + 1) → ZeroLineChain j)
    (hsymm : ∀ a b, r a b = r b a)
    (hmul : ∀ a b c, a ≤ b → b ≤ c → r a b * r b c = r a c)
    (hglob : ∀ a u v, (r a a).val u v = (r a a).val 0 0) : ZeroLineSquare i j where
  val a b u v := (r a b).val u v
  symm₁ a b u v := by rw [hsymm a b]
  symm₂ a b u v := (r a b).symm u v
  and₁ a b c u v hab hbc := by rw [← hmul a b c hab hbc]; rfl
  and₂ a b u v w huv hvw := (r a b).and_val u v w huv hvw
  glob := hglob

/-- The pasting diagram with given chains of 1-morphisms and of composite 2-morphisms between
them. -/
def ZeroLineSquare.ofCols (c : Fin (j + 1) → Fin (j + 1) → ZeroLineChain i)
    (hsymm : ∀ u v, c u v = c v u)
    (hmul : ∀ u v w, u ≤ v → v ≤ w → c u v * c v w = c u w)
    (hglob : ∀ a u v, (c u v).val a a = (c 0 0).val a a) : ZeroLineSquare i j where
  val a b u v := (c u v).val a b
  symm₁ a b u v := (c u v).symm a b
  symm₂ a b u v := by rw [hsymm u v]
  and₁ a b c' u v hab hbc := (c u v).and_val a b c' hab hbc
  and₂ a b u v w huv hvw := by rw [← hmul u v w huv hvw]; rfl
  glob := hglob

/-- The chain of composite 1-morphisms of a pasting diagram between the chains `u` and `v`,
with the composite 2-morphisms between them. -/
def ZeroLineSquare.col (u v : Fin (j + 1)) : ZeroLineSquare i j →* ZeroLineChain i where
  toFun s := ⟨fun a b => s.val a b u v, fun _ _ => s.symm₁ _ _ _ _,
    fun _ _ _ hab hbc => s.and₁ _ _ _ _ _ hab hbc⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A pasting diagram is determined by its chains of 2-morphisms. -/
theorem ZeroLineSquare.ext_row {s t : ZeroLineSquare i j}
    (h : ∀ a b, ZeroLineSquare.row a b s = ZeroLineSquare.row a b t) : s = t :=
  ZeroLineSquare.ext (funext fun a => funext fun b => funext fun u => funext fun v =>
    congrArg (fun d : ZeroLineChain j => d.val u v) (h a b))

/-- A pasting diagram is determined by its chains of 1-morphisms and composite 2-morphisms. -/
theorem ZeroLineSquare.ext_col {s t : ZeroLineSquare i j}
    (h : ∀ u v, ZeroLineSquare.col u v s = ZeroLineSquare.col u v t) : s = t :=
  ZeroLineSquare.ext (funext fun a => funext fun b => funext fun u => funext fun v =>
    congrArg (fun d : ZeroLineChain i => d.val a b) (h u v))

end Constructors

section Rows

variable (m i : ℕ)

/-- The nerve of the category of `m`-tuples of chains of `i` composable 1-morphisms is strict
Segal: a pasting diagram is determined by its chains of 1-morphisms and the 2-morphisms between
consecutive ones, and every path of such 2-morphisms is the spine of a pasting diagram. -/
instance zeroSquareRow.isStrictSegal : (zeroSquareRow m i).IsStrictSegal where
  segal n := by
    constructor
    · intro c c' h
      apply Subtype.ext
      funext P Q
      refine ZeroLineSquare.ext_row fun a b => ZeroLineChain.ext_steps (fun w => ?_) fun w => ?_
      · exact congrArg (fun p =>
          ((show MonoidChain (ZeroLineSquare i 0) m from p.vertex w).1 P Q).val a b 0 0) h
      · exact congrArg (fun p =>
          ((show MonoidChain (ZeroLineSquare i 1) m from p.arrow w).1 P Q).val a b 0 1) h
    · intro p
      have hsrc : ∀ (t : Fin n) (P Q : Fin (m + 1)) (a b : Fin (i + 1)),
          ((show MonoidChain (ZeroLineSquare i 1) m from p.arrow t).1 P Q).val a b 0 0 =
            ((show MonoidChain (ZeroLineSquare i 0) m from p.vertex t.castSucc).1 P Q).val a b
              0 0 :=
        fun t P Q a b => congrArg
          (fun v => ((show MonoidChain (ZeroLineSquare i 0) m from v).1 P Q).val a b 0 0)
          (p.arrow_src t)
      have htgt : ∀ (t : Fin n) (P Q : Fin (m + 1)) (a b : Fin (i + 1)),
          ((show MonoidChain (ZeroLineSquare i 1) m from p.arrow t).1 P Q).val a b 1 1 =
            ((show MonoidChain (ZeroLineSquare i 0) m from p.vertex t.succ).1 P Q).val a b
              0 0 :=
        fun t P Q a b => congrArg
          (fun v => ((show MonoidChain (ZeroLineSquare i 0) m from v).1 P Q).val a b 0 0)
          (p.arrow_tgt t)
      have hs : ∀ (P Q : Fin (m + 1)) (a b : Fin (i + 1)) (t : Fin n),
          ((show MonoidChain (ZeroLineSquare i 1) m from p.arrow t).1 P Q).val a b 0 1 = true →
            ((show MonoidChain (ZeroLineSquare i 0) m from p.vertex t.castSucc).1 P Q).val a b
              0 0 = true := by
        intro P Q a b t h
        have h' := ((show MonoidChain (ZeroLineSquare i 1) m from p.arrow t).1 P Q).and₂ a b
          0 0 1 (by decide) (by decide)
        rw [h, Bool.and_true] at h'
        exact (hsrc t P Q a b).symm.trans h'
      have ht : ∀ (P Q : Fin (m + 1)) (a b : Fin (i + 1)) (t : Fin n),
          ((show MonoidChain (ZeroLineSquare i 1) m from p.arrow t).1 P Q).val a b 0 1 = true →
            ((show MonoidChain (ZeroLineSquare i 0) m from p.vertex t.succ).1 P Q).val a b
              0 0 = true := by
        intro P Q a b t h
        have h' := ((show MonoidChain (ZeroLineSquare i 1) m from p.arrow t).1 P Q).and₂ a b
          0 1 1 (by decide) (by decide)
        rw [h, Bool.true_and] at h'
        exact (htgt t P Q a b).symm.trans h'
      let r : Fin (m + 1) → Fin (m + 1) → Fin (i + 1) → Fin (i + 1) → ZeroLineChain n :=
        fun P Q a b => ZeroLineChain.ofSteps
          (fun w => ((show MonoidChain (ZeroLineSquare i 0) m from p.vertex w).1 P Q).val a b
            0 0)
          (fun t => ((show MonoidChain (ZeroLineSquare i 1) m from p.arrow t).1 P Q).val a b
            0 1)
          (ht P Q a b)
      have hr0 : ∀ P Q a b w, (r P Q a b).val w w =
          ((show MonoidChain (ZeroLineSquare i 0) m from p.vertex w).1 P Q).val a b 0 0 :=
        fun P Q a b w => ZeroLineChain.ofSteps_self _ _ _ w
      have hr1 : ∀ P Q a b (t : Fin n), (r P Q a b).val t.castSucc t.succ =
          ((show MonoidChain (ZeroLineSquare i 1) m from p.arrow t).1 P Q).val a b 0 1 :=
        fun P Q a b t => ZeroLineChain.ofSteps_step _ _ (hs P Q a b) _ t
      have hconst : ∀ (P Q : Fin (m + 1)) (a : Fin (i + 1)) (w : Fin (n + 1)),
          ((show MonoidChain (ZeroLineSquare i 0) m from p.vertex w).1 P Q).val a a 0 0 =
            ((show MonoidChain (ZeroLineSquare i 0) m from p.vertex 0).1 P Q).val a a 0 0 := by
        intro P Q a w
        induction w using Fin.induction with
        | zero => rfl
        | succ t ih =>
          rw [← htgt t P Q a a,
            ((show MonoidChain (ZeroLineSquare i 1) m from p.arrow t).1 P Q).glob a 1 1,
            hsrc t P Q a a, ih]
      let G : Fin (m + 1) → Fin (m + 1) → ZeroLineSquare i n := fun P Q =>
        ZeroLineSquare.ofRows (r P Q)
          (fun a b => ZeroLineChain.ext_steps
            (fun w => by
              rw [hr0, hr0]
              exact ((show MonoidChain (ZeroLineSquare i 0) m from p.vertex w).1 P Q).symm₁ _ _
                _ _)
            (fun t => by
              rw [hr1, hr1]
              exact ((show MonoidChain (ZeroLineSquare i 1) m from p.arrow t).1 P Q).symm₁ _ _
                _ _))
          (fun a b c hab hbc => ZeroLineChain.ext_steps
            (fun w => by
              rw [ZeroLineChain.mul_val, hr0, hr0, hr0]
              exact ((show MonoidChain (ZeroLineSquare i 0) m from p.vertex w).1 P Q).and₁ _ _
                _ _ _ hab hbc)
            (fun t => by
              rw [ZeroLineChain.mul_val, hr1, hr1, hr1]
              exact ((show MonoidChain (ZeroLineSquare i 1) m from p.arrow t).1 P Q).and₁ _ _
                _ _ _ hab hbc))
          (fun a u v => by
            have hx : ∀ u v, (r P Q a a).val u v =
                ((show MonoidChain (ZeroLineSquare i 0) m from p.vertex 0).1 P Q).val a a 0
                  0 := fun u v =>
              ZeroLineChain.ofSteps_val_of_forall _ _ _ _ (hconst P Q a) (fun t => by
                rw [((show MonoidChain (ZeroLineSquare i 1) m from p.arrow t).1 P Q).glob a 0
                  1, hsrc t P Q a a, hconst P Q a]) u v
            rw [hx, hx])
      have hG0 : ∀ P Q a b w, (G P Q).val a b w w =
          ((show MonoidChain (ZeroLineSquare i 0) m from p.vertex w).1 P Q).val a b 0 0 :=
        fun P Q a b w => hr0 P Q a b w
      have hG1 : ∀ P Q a b (t : Fin n), (G P Q).val a b t.castSucc t.succ =
          ((show MonoidChain (ZeroLineSquare i 1) m from p.arrow t).1 P Q).val a b 0 1 :=
        fun P Q a b t => hr1 P Q a b t
      let c : MonoidChain (ZeroLineSquare i n) m := ⟨G, fun P Q h => by
          refine ZeroLineSquare.ext_row fun a b => ZeroLineChain.ext_steps (fun w => ?_)
            fun t => ?_
          · change (G P Q).val a b w w = _
            rw [hG0, (show MonoidChain (ZeroLineSquare i 0) m from p.vertex w).2.1 P Q h]
            rfl
          · change (G P Q).val a b t.castSucc t.succ = _
            rw [hG1, (show MonoidChain (ZeroLineSquare i 1) m from p.arrow t).2.1 P Q h]
            rfl,
        fun P Q R h h' => by
          refine ZeroLineSquare.ext_row fun a b => ZeroLineChain.ext_steps (fun w => ?_)
            fun t => ?_
          · change ((G P Q).val a b w w && (G Q R).val a b w w) = (G P R).val a b w w
            rw [hG0, hG0, hG0,
              ← (show MonoidChain (ZeroLineSquare i 0) m from p.vertex w).2.2 P Q R h h']
            rfl
          · change ((G P Q).val a b t.castSucc t.succ && (G Q R).val a b t.castSucc t.succ) =
              (G P R).val a b t.castSucc t.succ
            rw [hG1, hG1, hG1,
              ← (show MonoidChain (ZeroLineSquare i 1) m from p.arrow t).2.2 P Q R h h']
            rfl⟩
      refine ⟨c, ?_⟩
      apply SSet.Path.ext
      · funext w
        apply Subtype.ext
        funext P Q
        apply ZeroLineSquare.ext
        funext a b u v
        obtain rfl : u = 0 := Fin.fin_one_eq_zero u
        obtain rfl : v = 0 := Fin.fin_one_eq_zero v
        exact hG0 P Q a b w
      · funext t
        apply Subtype.ext
        funext P Q
        refine ZeroLineSquare.ext_row fun a b => ZeroLineChain.ext_steps (fun u => ?_)
          fun u => ?_
        · fin_cases u
          · exact (hG0 P Q a b t.castSucc).trans (hsrc t P Q a b).symm
          · exact (hG0 P Q a b t.succ).trans (htgt t P Q a b).symm
        · obtain rfl : u = 0 := Fin.fin_one_eq_zero u
          exact hG1 P Q a b t

end Rows

section Cols

variable (m j : ℕ)

/-- The nerve of the category whose objects are the `m`-tuples of objects and whose morphisms
are the pasting diagrams of `j` composable 2-morphisms between 1-morphisms: an `i`-simplex is
an `m`-tuple of pasting diagrams of `j` composable 2-morphisms between chains of `i`
composable 1-morphisms, recorded with the products of its consecutive entries. -/
def zeroSquareCol : SSet.{0} where
  obj i := MonoidChain (ZeroLineSquare i.unop.len j) m
  map ψ := ↾(MonoidChain.mapHom (ZeroLineSquare.reindex ψ.unop.toOrderHom OrderHom.id)
    (ZeroLineSquare.reindex_monotone _ _) m)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The nerve in the direction of the 1-morphisms is strict Segal: a pasting diagram is
determined by its objects and its consecutive 1-morphisms with the 2-morphisms between them,
and every path of these is the spine of a pasting diagram. -/
instance zeroSquareCol.isStrictSegal : (zeroSquareCol m j).IsStrictSegal where
  segal n := by
    constructor
    · intro c c' h
      apply Subtype.ext
      funext P Q
      refine ZeroLineSquare.ext_col fun u v => ZeroLineChain.ext_steps (fun w => ?_) fun w => ?_
      · exact congrArg (fun p =>
          ((show MonoidChain (ZeroLineSquare 0 j) m from p.vertex w).1 P Q).val 0 0 u v) h
      · exact congrArg (fun p =>
          ((show MonoidChain (ZeroLineSquare 1 j) m from p.arrow w).1 P Q).val 0 1 u v) h
    · intro p
      have hsrc : ∀ (t : Fin n) (P Q : Fin (m + 1)) (u v : Fin (j + 1)),
          ((show MonoidChain (ZeroLineSquare 1 j) m from p.arrow t).1 P Q).val 0 0 u v =
            ((show MonoidChain (ZeroLineSquare 0 j) m from p.vertex t.castSucc).1 P Q).val 0 0
              u v :=
        fun t P Q u v => congrArg
          (fun x => ((show MonoidChain (ZeroLineSquare 0 j) m from x).1 P Q).val 0 0 u v)
          (p.arrow_src t)
      have htgt : ∀ (t : Fin n) (P Q : Fin (m + 1)) (u v : Fin (j + 1)),
          ((show MonoidChain (ZeroLineSquare 1 j) m from p.arrow t).1 P Q).val 1 1 u v =
            ((show MonoidChain (ZeroLineSquare 0 j) m from p.vertex t.succ).1 P Q).val 0 0
              u v :=
        fun t P Q u v => congrArg
          (fun x => ((show MonoidChain (ZeroLineSquare 0 j) m from x).1 P Q).val 0 0 u v)
          (p.arrow_tgt t)
      have hs : ∀ (P Q : Fin (m + 1)) (u v : Fin (j + 1)) (t : Fin n),
          ((show MonoidChain (ZeroLineSquare 1 j) m from p.arrow t).1 P Q).val 0 1 u v = true →
            ((show MonoidChain (ZeroLineSquare 0 j) m from p.vertex t.castSucc).1 P Q).val 0 0
              u v = true := by
        intro P Q u v t h
        have h' := ((show MonoidChain (ZeroLineSquare 1 j) m from p.arrow t).1 P Q).and₁ 0 0 1
          u v (by decide) (by decide)
        rw [h, Bool.and_true] at h'
        exact (hsrc t P Q u v).symm.trans h'
      have ht : ∀ (P Q : Fin (m + 1)) (u v : Fin (j + 1)) (t : Fin n),
          ((show MonoidChain (ZeroLineSquare 1 j) m from p.arrow t).1 P Q).val 0 1 u v = true →
            ((show MonoidChain (ZeroLineSquare 0 j) m from p.vertex t.succ).1 P Q).val 0 0
              u v = true := by
        intro P Q u v t h
        have h' := ((show MonoidChain (ZeroLineSquare 1 j) m from p.arrow t).1 P Q).and₁ 0 1 1
          u v (by decide) (by decide)
        rw [h, Bool.true_and] at h'
        exact (htgt t P Q u v).symm.trans h'
      let r : Fin (m + 1) → Fin (m + 1) → Fin (j + 1) → Fin (j + 1) → ZeroLineChain n :=
        fun P Q u v => ZeroLineChain.ofSteps
          (fun w => ((show MonoidChain (ZeroLineSquare 0 j) m from p.vertex w).1 P Q).val 0 0
            u v)
          (fun t => ((show MonoidChain (ZeroLineSquare 1 j) m from p.arrow t).1 P Q).val 0 1
            u v)
          (ht P Q u v)
      have hr0 : ∀ P Q u v w, (r P Q u v).val w w =
          ((show MonoidChain (ZeroLineSquare 0 j) m from p.vertex w).1 P Q).val 0 0 u v :=
        fun P Q u v w => ZeroLineChain.ofSteps_self _ _ _ w
      have hr1 : ∀ P Q u v (t : Fin n), (r P Q u v).val t.castSucc t.succ =
          ((show MonoidChain (ZeroLineSquare 1 j) m from p.arrow t).1 P Q).val 0 1 u v :=
        fun P Q u v t => ZeroLineChain.ofSteps_step _ _ (hs P Q u v) _ t
      let G : Fin (m + 1) → Fin (m + 1) → ZeroLineSquare n j := fun P Q =>
        ZeroLineSquare.ofCols (r P Q)
          (fun u v => ZeroLineChain.ext_steps
            (fun w => by
              rw [hr0, hr0]
              exact ((show MonoidChain (ZeroLineSquare 0 j) m from p.vertex w).1 P Q).symm₂ _ _
                _ _)
            (fun t => by
              rw [hr1, hr1]
              exact ((show MonoidChain (ZeroLineSquare 1 j) m from p.arrow t).1 P Q).symm₂ _ _
                _ _))
          (fun u v w huv hvw => ZeroLineChain.ext_steps
            (fun x => by
              rw [ZeroLineChain.mul_val, hr0, hr0, hr0]
              exact ((show MonoidChain (ZeroLineSquare 0 j) m from p.vertex x).1 P Q).and₂ _ _
                _ _ _ huv hvw)
            (fun t => by
              rw [ZeroLineChain.mul_val, hr1, hr1, hr1]
              exact ((show MonoidChain (ZeroLineSquare 1 j) m from p.arrow t).1 P Q).and₂ _ _
                _ _ _ huv hvw))
          (fun a u v => by
            rw [hr0, hr0]
            exact ((show MonoidChain (ZeroLineSquare 0 j) m from p.vertex a).1 P Q).glob 0 u v)
      have hG0 : ∀ P Q u v w, (G P Q).val w w u v =
          ((show MonoidChain (ZeroLineSquare 0 j) m from p.vertex w).1 P Q).val 0 0 u v :=
        fun P Q u v w => hr0 P Q u v w
      have hG1 : ∀ P Q u v (t : Fin n), (G P Q).val t.castSucc t.succ u v =
          ((show MonoidChain (ZeroLineSquare 1 j) m from p.arrow t).1 P Q).val 0 1 u v :=
        fun P Q u v t => hr1 P Q u v t
      let c : MonoidChain (ZeroLineSquare n j) m := ⟨G, fun P Q h => by
          refine ZeroLineSquare.ext_col fun u v => ZeroLineChain.ext_steps (fun w => ?_)
            fun t => ?_
          · change (G P Q).val w w u v = _
            rw [hG0, (show MonoidChain (ZeroLineSquare 0 j) m from p.vertex w).2.1 P Q h]
            rfl
          · change (G P Q).val t.castSucc t.succ u v = _
            rw [hG1, (show MonoidChain (ZeroLineSquare 1 j) m from p.arrow t).2.1 P Q h]
            rfl,
        fun P Q R h h' => by
          refine ZeroLineSquare.ext_col fun u v => ZeroLineChain.ext_steps (fun w => ?_)
            fun t => ?_
          · change ((G P Q).val w w u v && (G Q R).val w w u v) = (G P R).val w w u v
            rw [hG0, hG0, hG0,
              ← (show MonoidChain (ZeroLineSquare 0 j) m from p.vertex w).2.2 P Q R h h']
            rfl
          · change ((G P Q).val t.castSucc t.succ u v && (G Q R).val t.castSucc t.succ u v) =
              (G P R).val t.castSucc t.succ u v
            rw [hG1, hG1, hG1,
              ← (show MonoidChain (ZeroLineSquare 1 j) m from p.arrow t).2.2 P Q R h h']
            rfl⟩
      refine ⟨c, ?_⟩
      apply SSet.Path.ext
      · funext w
        apply Subtype.ext
        funext P Q
        apply ZeroLineSquare.ext
        funext a b u v
        obtain rfl : a = 0 := Fin.fin_one_eq_zero a
        obtain rfl : b = 0 := Fin.fin_one_eq_zero b
        exact hG0 P Q u v w
      · funext t
        apply Subtype.ext
        funext P Q
        refine ZeroLineSquare.ext_col fun u v => ZeroLineChain.ext_steps (fun a => ?_)
          fun a => ?_
        · fin_cases a
          · exact (hG0 P Q u v t.castSucc).trans (hsrc t P Q u v).symm
          · exact (hG0 P Q u v t.succ).trans (htgt t P Q u v).symm
        · obtain rfl : a = 0 := Fin.fin_one_eq_zero a
          exact hG1 P Q u v t

end Cols

section Segal

open NUpleSimplicialSpace

variable (m : ℕ)

/-- A pasting diagram without 1-morphisms is determined by its object. -/
theorem ZeroLineSquare.ext_of_zero {j : ℕ} {s t : ZeroLineSquare 0 j}
    (h : s.val 0 0 0 0 = t.val 0 0 0 0) : s = t := by
  apply ZeroLineSquare.ext
  funext a b u v
  obtain rfl : a = 0 := Fin.fin_one_eq_zero a
  obtain rfl : b = 0 := Fin.fin_one_eq_zero b
  rw [s.glob 0 u v, t.glob 0 u v, h]

/-- Behind a `0` in the direction of the 1-morphisms the 2-uple simplicial space of `m`-tuples
is essentially constant: a pasting diagram without 1-morphisms is an object. -/
theorem zeroSquareSpace.isEssentiallyConstant_freeze_zero (x : Fin 2 → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor 0 x).op ⋙ zeroSquareSpace m) := by
  intro y
  have hbij : Function.Bijective (MonoidChain.mapHom
      (ZeroLineSquare.reindex (i := 0) (j := 0) (i' := 0) (j' := (y 1).len) OrderHom.id
        ((toZero y) 1).toOrderHom) (ZeroLineSquare.reindex_monotone _ _) m) := by
    refine ⟨fun c c' h => Subtype.ext (funext fun P => funext fun Q =>
      ZeroLineSquare.ext_of_zero ?_), fun d => ?_⟩
    · have h' := congrArg (fun d : MonoidChain (ZeroLineSquare 0 (y 1).len) m =>
        (d.1 P Q).val 0 0 0 0) h
      exact ((c.1 P Q).glob 0 _ _).symm.trans (h'.trans ((c'.1 P Q).glob 0 _ _))
    · exact ⟨MonoidChain.mapHom (ZeroLineSquare.reindex OrderHom.id
          (OrderHom.const (Fin 1) (0 : Fin ((y 1).len + 1))))
          (ZeroLineSquare.reindex_monotone _ _) m d,
        Subtype.ext (funext fun P => funext fun Q => ZeroLineSquare.ext_of_zero rfl)⟩
  have : IsIso (↾(MonoidChain.mapHom
      (ZeroLineSquare.reindex (i := 0) (j := 0) (i' := 0) (j' := (y 1).len) OrderHom.id
        ((toZero y) 1).toOrderHom) (ZeroLineSquare.reindex_monotone _ _) m)) :=
    (isIso_iff_bijective _).2 hbij
  show IsWeakEquivalence (discrete.map (↾(MonoidChain.mapHom
      (ZeroLineSquare.reindex (i := 0) (j := 0) (i' := 0) (j' := (y 1).len) OrderHom.id
        ((toZero y) 1).toOrderHom) (ZeroLineSquare.reindex_monotone _ _) m)))
  exact isWeakEquivalence_of_isIso _

/-- The 2-uple simplicial space of `m`-tuples is a 2-fold Segal space. -/
theorem isNFoldSegal_zeroSquareSpace : IsNFoldSegal (zeroSquareSpace m) := by
  refine ⟨fun i x => ?_, fun i x => ?_⟩
  · induction i using Fin.lastCases with
    | last => exact isSegalSpace_comp_discrete_of_isStrictSegal (zeroSquareRow m (x 0).len)
    | cast i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact isSegalSpace_comp_discrete_of_isStrictSegal (zeroSquareCol m (x 1).len)
  · induction i using Fin.lastCases with
    | last => exact isEssentiallyConstant_freeze_last _ x
    | cast i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact zeroSquareSpace.isEssentiallyConstant_freeze_zero m x

/-- The Segal maps of the chains of a commutative monoid are bijective: a chain of `m`
composable elements is the same as `m` elements. -/
theorem MonoidChain.bijective_push_segalMorphism (M : Type) [CommMonoid M] (m : ℕ) :
    Function.Bijective fun (c : MonoidChain M m) (β : Fin m) =>
      MonoidChain.push (SegalGamma.segalMorphism m β).hom.toFun c := by
  constructor
  · intro c c' h
    apply MonoidChain.ext_steps
    intro β
    have h1 := congrArg (fun d : Fin m → MonoidChain M 1 => (d β).1 0 1) h
    exact (MonoidChain.push_segalMorphism β c).symm.trans
      (h1.trans (MonoidChain.push_segalMorphism β c'))
  · intro d
    refine ⟨MonoidChain.ofList (List.ofFn fun β => (d β).1 0 1) m, ?_⟩
    funext β
    apply MonoidChain.ext_one
    exact (MonoidChain.push_segalMorphism β _).trans
      (MonoidChain.ofList_ofFn_step (fun β => (d β).1 0 1) β)

/-- The 2-category of the unit and the object `Z`, under its product, is a symmetric monoidal
2-fold Segal space: its values are double nerves of 2-categories, and a pasting diagram of
`m`-tuples is determined by its `m` components, which are arbitrary. -/
theorem isSymmetricMonoidal_zeroSquareGamma : IsSymmetricMonoidal zeroSquareGamma :=
  ⟨fun m => isNFoldSegal_zeroSquareSpace m, fun m k =>
    (isWeakEquivalence_pi_lift_discrete_map_iff
      (fun (β : Fin m)
          (c : MonoidChain (ZeroLineSquare (k.unop 0).len (k.unop 1).len) m) =>
        MonoidChain.push (SegalGamma.segalMorphism m β).hom.toFun c)).2
      (MonoidChain.bijective_push_segalMorphism _ m)⟩

end Segal

end HigherCat
