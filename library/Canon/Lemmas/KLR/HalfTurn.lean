import Canon.RepresentationTheory.Categorification.KLR.TwoCategory

/-!
# Half turns of diagrams

In the Khovanov–Lauda–Rouquier two-category a combination `f` of diagrams may be carried round
nested cups.  What comes out on the other legs of the cups is the half turn of `f`.  This file
computes it modulo the relations of biadjunction, for dots and crossings on two and three strands.

* `KLR.IsHalfTurn`: one combination of diagrams is the half turn of another, modulo an ideal.
* `KLR.isHalfTurn_dot`, `KLR.isHalfTurn_crossing`: the half turn of a downward dot is the upward
  dot, and that of a downward crossing of `i` and `j` is `tⱼᵢ` times the upward crossing.
* `KLR.IsHalfTurn.inIdeal_two`, `KLR.IsHalfTurn.inIdeal_three`: the half turn of a member of the
  ideal is a member.
-/

noncomputable section

open CategoryTheory

namespace KLR

variable {I : Type*} {k : Type*} [CommRing k] {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {C : Matrix I I ℤ} {D : C.RootDatum X Y}
  {R : X → ∀ {w w' : Word I}, LocalHom k w w' → Prop}

/-! ### Equality modulo an ideal -/

/-- The ideal is stable under negation. -/
theorem InIdeal.neg {L : X} {w w' : Word I} {a : LocalHom k w w'} (h : InIdeal D R L a) :
    InIdeal D R L (-a) := by
  rw [← neg_one_smul k]
  exact .smul _ h

/-- The ideal is stable under differences. -/
theorem InIdeal.sub {L : X} {w w' : Word I} {a b : LocalHom k w w'} (h : InIdeal D R L a)
    (h' : InIdeal D R L b) : InIdeal D R L (a - b) := by
  rw [sub_eq_add_neg]
  exact .add h h'.neg

/-- Equality modulo the ideal is symmetric. -/
theorem InIdeal.sub_comm {L : X} {w w' : Word I} {a b : LocalHom k w w'}
    (h : InIdeal D R L (a - b)) : InIdeal D R L (b - a) := by
  rw [← neg_sub]
  exact h.neg

/-- Equality modulo the ideal is transitive. -/
theorem InIdeal.sub_trans {L : X} {w w' : Word I} {a b c : LocalHom k w w'}
    (h : InIdeal D R L (a - b)) (h' : InIdeal D R L (b - c)) : InIdeal D R L (a - c) := by
  rw [← sub_add_sub_cancel a b c]
  exact .add h h'

/-- A larger family of relations has a larger ideal. -/
theorem InIdeal.mono {R' : X → ∀ {w w' : Word I}, LocalHom k w w' → Prop}
    (hR : ∀ {L : X} {w w' : Word I} {r : LocalHom k w w'}, R L r → R' L r) {L : X} {w w' : Word I}
    {a : LocalHom k w w'} (h : InIdeal D R L a) : InIdeal D R' L a := by
  induction h with
  | rel h => exact .rel (hR h)
  | zero => exact .zero
  | add _ _ h h' => exact .add h h'
  | smul c _ h => exact .smul c h
  | compLeft x _ h => exact .compLeft x h
  | compRight x _ h => exact .compRight x h
  | whiskerLeft u _ h => exact .whiskerLeft u h
  | whiskerRight v _ h => exact .whiskerRight v h

/-! ### Strands beside a combination of diagrams -/

/-- A combination of diagrams with the strands `u` on its left. -/
def besideLeft (u : Word I) {w w' : Word I} :
    LocalHom k w w' →ₗ[k] LocalHom k (u ++ w) (u ++ w') :=
  Free.mapHomLinear (DiagramCategory.whiskerLeft u).map

/-- A combination of diagrams with the strands `v` on its right. -/
def besideRight (v : Word I) {w w' : Word I} :
    LocalHom k w w' →ₗ[k] LocalHom k (w ++ v) (w' ++ v) :=
  Free.mapHomLinear (DiagramCategory.whiskerRight v).map

/-- The ideal is stable under adding strands on the left. -/
theorem InIdeal.leftStrands {L : X} (u : Word I) {w w' : Word I} {a : LocalHom k w w'}
    (h : InIdeal D R (L + D.wordWeight u) a) : InIdeal D R L (besideLeft u a) :=
  .whiskerLeft u h

/-- The ideal is stable under adding strands on the right. -/
theorem InIdeal.rightStrands {L : X} (v : Word I) {w w' : Word I} {a : LocalHom k w w'}
    (h : InIdeal D R L a) : InIdeal D R L (besideRight v a) :=
  .whiskerRight v h

/-- Strands on the left pass to both factors of a composite. -/
theorem besideLeft_comp (u : Word I) {w w' w'' : Word I} (a : LocalHom k w w')
    (b : LocalHom k w' w'') : besideLeft u (a ≫ b) = besideLeft u a ≫ besideLeft u b :=
  Free.mapHom_map_comp (DiagramCategory.whiskerLeft u) a b

/-- Strands on the right pass to both factors of a composite. -/
theorem besideRight_comp (v : Word I) {w w' w'' : Word I} (a : LocalHom k w w')
    (b : LocalHom k w' w'') : besideRight v (a ≫ b) = besideRight v a ≫ besideRight v b :=
  Free.mapHom_map_comp (DiagramCategory.whiskerRight v) a b

/-- Combinations of diagrams side by side may be drawn in either order of heights. -/
theorem beside_interchange {v v' w w' : Word I} (a : LocalHom k v v') (b : LocalHom k w w') :
    besideLeft v b ≫ besideRight w' a = besideRight w a ≫ besideLeft v' b :=
  Free.mapHom_interchange _ _ _ _ (fun y x => DiagramCategory.interchange x y) b a

/-- Without strands on the left a combination of diagrams is unchanged. -/
theorem besideLeft_nil {w w' : Word I} (a : LocalHom k w w') : besideLeft [] a = a := by
  have h : DiagramCategory.whiskerLeft ([] : Word I) = 𝟭 _ := whisker_nil _
  have e : ∀ x : DiagramCategory.mk w ⟶ DiagramCategory.mk w',
      (DiagramCategory.whiskerLeft ([] : Word I)).map x = x := fun x => by
    exact (CategoryTheory.Functor.congr_hom h x).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  refine (congrArg (fun φ => Free.mapHom (k := k) φ a) (funext e)).trans (Free.mapHom_id a)

/-- Four strands may be added on the left in two steps. -/
theorem besideLeft_besideLeft (a b c d : I × ℤˣ) {w w' : Word I} (f : LocalHom k w w') :
    besideLeft [a, b] (besideLeft [c, d] f) = besideLeft [a, b, c, d] f := by
  have h := DiagramCategory.whiskerLeft_append [a, b] [c, d]
  have e : ∀ x : DiagramCategory.mk w ⟶ DiagramCategory.mk w',
      (DiagramCategory.whiskerLeft [a, b]).map ((DiagramCategory.whiskerLeft [c, d]).map x) =
        (DiagramCategory.whiskerLeft [a, b, c, d]).map x := fun x => by
    exact ((CategoryTheory.Functor.congr_hom h x).trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm
  refine (Free.mapHom_mapHom _ _ f).trans
    (congrArg (fun φ => Free.mapHom (k := k) φ f) (funext e))

/-- Six strands may be added on the left in two steps. -/
theorem besideLeft_besideLeft_three (a b c d e f : I × ℤˣ) {w w' : Word I}
    (g : LocalHom k w w') :
    besideLeft [a, b, c] (besideLeft [d, e, f] g) = besideLeft [a, b, c, d, e, f] g := by
  have h := DiagramCategory.whiskerLeft_append [a, b, c] [d, e, f]
  have e : ∀ x : DiagramCategory.mk w ⟶ DiagramCategory.mk w',
      (DiagramCategory.whiskerLeft [a, b, c]).map ((DiagramCategory.whiskerLeft [d, e, f]).map x) =
        (DiagramCategory.whiskerLeft [a, b, c, d, e, f]).map x := fun x => by
    exact ((CategoryTheory.Functor.congr_hom h x).trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm
  refine (Free.mapHom_mapHom _ _ g).trans
    (congrArg (fun φ => Free.mapHom (k := k) φ g) (funext e))

/-! ### Half turns -/

variable (D R) in
/-- `g` is the half turn of `f` modulo the ideal of `R`: whatever the weight on the far left, `f` on
the left legs of the nested cups `p` equals `g` on the right legs of the nested cups `q`. -/
def IsHalfTurn {v v' w w' : Word I} (p : LocalHom k [] (v ++ v')) (q : LocalHom k [] (w ++ w'))
    (f : LocalHom k v w) (g : LocalHom k w' v') : Prop :=
  ∀ L, InIdeal D R L (p ≫ besideRight v' f - q ≫ besideLeft w g)

/-- The half turn of a composite is the composite of the half turns in the other order. -/
theorem IsHalfTurn.comp {u u' v v' w w' : Word I} {p : LocalHom k [] (u ++ u')}
    {q : LocalHom k [] (v ++ v')} {r : LocalHom k [] (w ++ w')} {f : LocalHom k u v}
    {f' : LocalHom k v' u'} {g : LocalHom k v w} {g' : LocalHom k w' v'}
    (hf : IsHalfTurn D R p q f f') (hg : IsHalfTurn D R q r g g') :
    IsHalfTurn D R p r (f ≫ g) (g' ≫ f') := by
  intro L
  have h1 := (hf L).comp_above (besideRight u' g)
  have h2 := (hg L).comp_above (besideLeft w f')
  rw [Preadditive.sub_comp, Category.assoc, Category.assoc] at h1 h2
  rw [← besideRight_comp, beside_interchange] at h1
  rw [← besideLeft_comp] at h2
  exact h1.sub_trans h2

/-- Half turns are additive. -/
theorem IsHalfTurn.add {v v' w w' : Word I} {p : LocalHom k [] (v ++ v')}
    {q : LocalHom k [] (w ++ w')} {f f' : LocalHom k v w} {g g' : LocalHom k w' v'}
    (h : IsHalfTurn D R p q f g) (h' : IsHalfTurn D R p q f' g') :
    IsHalfTurn D R p q (f + f') (g + g') := by
  intro L
  rw [map_add, map_add, Preadditive.comp_add, Preadditive.comp_add, add_sub_add_comm]
  exact (h L).add (h' L)

/-- Half turns respect differences. -/
theorem IsHalfTurn.sub {v v' w w' : Word I} {p : LocalHom k [] (v ++ v')}
    {q : LocalHom k [] (w ++ w')} {f f' : LocalHom k v w} {g g' : LocalHom k w' v'}
    (h : IsHalfTurn D R p q f g) (h' : IsHalfTurn D R p q f' g') :
    IsHalfTurn D R p q (f - f') (g - g') := by
  intro L
  rw [map_sub, map_sub, Preadditive.comp_sub, Preadditive.comp_sub, sub_sub_sub_comm]
  exact (h L).sub (h' L)

/-- Half turns commute with scalars. -/
theorem IsHalfTurn.smul {v v' w w' : Word I} {p : LocalHom k [] (v ++ v')}
    {q : LocalHom k [] (w ++ w')} {f : LocalHom k v w} {g : LocalHom k w' v'} (c : k)
    (h : IsHalfTurn D R p q f g) : IsHalfTurn D R p q (c • f) (c • g) := by
  intro L
  rw [map_smul, map_smul, Linear.comp_smul, Linear.comp_smul, ← smul_sub]
  exact .smul c (h L)

/-- Half turns respect sums. -/
theorem IsHalfTurn.sum {v v' w w' : Word I} {p : LocalHom k [] (v ++ v')}
    {q : LocalHom k [] (w ++ w')} {ι : Type*} (s : Finset ι) {f : ι → LocalHom k v w}
    {g : ι → LocalHom k w' v'} (h : ∀ i ∈ s, IsHalfTurn D R p q (f i) (g i)) :
    IsHalfTurn D R p q (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro L
    rw [Finset.sum_empty, Finset.sum_empty, map_zero, map_zero, Limits.comp_zero, Limits.comp_zero,
      sub_zero]
    exact .zero
  | insert a s ha ih =>
    intro L
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, map_add, Preadditive.comp_add,
      Preadditive.comp_add, add_sub_add_comm]
    exact .add (h a (Finset.mem_insert_self a s) L)
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) L)

/-- One diagram with strands on its left. -/
theorem besideLeft_lin (u : Word I) {w w' : Word I}
    (x : DiagramCategory.mk w ⟶ DiagramCategory.mk w') :
    besideLeft u (lin k x) = lin k (w := u ++ w) (w' := u ++ w')
      ((DiagramCategory.whiskerLeft u).map x) :=
  Finsupp.mapDomain_single

/-- One diagram with strands on its right. -/
theorem besideRight_lin (v : Word I) {w w' : Word I}
    (x : DiagramCategory.mk w ⟶ DiagramCategory.mk w') :
    besideRight v (lin k x) = lin k (w := w ++ v) (w' := w' ++ v)
      ((DiagramCategory.whiskerRight v).map x) :=
  Finsupp.mapDomain_single

/-- Stacking two diagrams. -/
theorem lin_comp_lin {w w' w'' : Word I} (x : DiagramCategory.mk w ⟶ DiagramCategory.mk w')
    (y : DiagramCategory.mk w' ⟶ DiagramCategory.mk w'') :
    lin k x ≫ lin k y = lin k (x ≫ y) :=
  (Free.single_comp_single k (DiagramCategory I) x y 1 1).trans
    (congrArg (Finsupp.single (x ≫ y)) (one_mul (1 : k)))

/-- A relation may be applied inside a diagram, between the strands `u` and `v`, with `x` below
and `y` above. -/
theorem InIdeal.inside {L : X} {w w' a b : Word I} (u v : Word I)
    (x : DiagramCategory.mk a ⟶ DiagramCategory.mk (u ++ w ++ v))
    (y : DiagramCategory.mk (u ++ w' ++ v) ⟶ DiagramCategory.mk b) {c c' : k}
    {p q : DiagramCategory.mk w ⟶ DiagramCategory.mk w'}
    (h : InIdeal D R (L + D.wordWeight u) (c • lin k p - c' • lin k q)) :
    InIdeal D R L
      (c • lin k (x ≫ (DiagramCategory.whiskerRight v).map
          ((DiagramCategory.whiskerLeft u).map p) ≫ y) -
        c' • lin k (x ≫ (DiagramCategory.whiskerRight v).map
          ((DiagramCategory.whiskerLeft u).map q) ≫ y)) := by
  have h1 : InIdeal D R L
      (lin k x ≫ besideRight v (besideLeft u (c • lin k p - c' • lin k q)) ≫ lin k y) :=
    .compLeft x (.compRight y (.whiskerRight v (.whiskerLeft u h)))
  have e : ∀ z : DiagramCategory.mk w ⟶ DiagramCategory.mk w',
      lin k x ≫ besideRight v (besideLeft u (lin k z)) ≫ lin k y =
        lin k (x ≫ (DiagramCategory.whiskerRight v).map
          ((DiagramCategory.whiskerLeft u).map z) ≫ y) := fun z =>
    (congrArg (fun t => lin k x ≫ besideRight v t ≫ lin k y) (besideLeft_lin u z)).trans
      ((congrArg (fun t => lin k x ≫ t ≫ lin k y)
        (besideRight_lin v (w := u ++ w) (w' := u ++ w') _)).trans
          ((congrArg (lin k x ≫ ·) (lin_comp_lin _ _)).trans (lin_comp_lin _ _)))
  rw [map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, Preadditive.sub_comp,
    Preadditive.comp_sub, Linear.smul_comp, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
    e, e] at h1
  exact h1

/-- A relation between two diagrams may be applied inside a diagram. -/
theorem InIdeal.inside_sub {L : X} {w w' a b : Word I} (u v : Word I)
    (x : DiagramCategory.mk a ⟶ DiagramCategory.mk (u ++ w ++ v))
    (y : DiagramCategory.mk (u ++ w' ++ v) ⟶ DiagramCategory.mk b)
    {p q : DiagramCategory.mk w ⟶ DiagramCategory.mk w'}
    (h : InIdeal D R (L + D.wordWeight u) (lin k p - lin k q)) :
    InIdeal D R L
      (lin k (x ≫ (DiagramCategory.whiskerRight v).map
          ((DiagramCategory.whiskerLeft u).map p) ≫ y) -
        lin k (x ≫ (DiagramCategory.whiskerRight v).map
          ((DiagramCategory.whiskerLeft u).map q) ≫ y)) := by
  rw [← one_smul k (lin k p), ← one_smul k (lin k q)] at h
  have h1 := InIdeal.inside u v x y h
  rwa [one_smul, one_smul] at h1

/-- A relation between a diagram and a multiple of another may be applied inside a diagram. -/
theorem InIdeal.inside_smul {L : X} {w w' a b : Word I} (u v : Word I)
    (x : DiagramCategory.mk a ⟶ DiagramCategory.mk (u ++ w ++ v))
    (y : DiagramCategory.mk (u ++ w' ++ v) ⟶ DiagramCategory.mk b) {c : k}
    {p q : DiagramCategory.mk w ⟶ DiagramCategory.mk w'}
    (h : InIdeal D R (L + D.wordWeight u) (lin k p - c • lin k q)) :
    InIdeal D R L
      (lin k (x ≫ (DiagramCategory.whiskerRight v).map
          ((DiagramCategory.whiskerLeft u).map p) ≫ y) -
        c • lin k (x ≫ (DiagramCategory.whiskerRight v).map
          ((DiagramCategory.whiskerLeft u).map q) ≫ y)) := by
  rw [← one_smul k (lin k p)] at h
  have h1 := InIdeal.inside u v x y h
  rwa [one_smul] at h1

/-- Equal diagrams may be exchanged on the left side. -/
theorem InIdeal.sub_of_eq {L : X} {w w' : Word I}
    {x y : DiagramCategory.mk w ⟶ DiagramCategory.mk w'}
    (h : x = y) {b : LocalHom k w w'} (hb : InIdeal D R L (lin k y - b)) :
    InIdeal D R L (lin k x - b) :=
  h ▸ hb

/-- Equal diagrams may be exchanged on the right side, with a scalar. -/
theorem InIdeal.smul_of_eq {L : X} {w w' : Word I}
    {x y : DiagramCategory.mk w ⟶ DiagramCategory.mk w'}
    (h : x = y) {c : k} {b : LocalHom k w w'} (hb : InIdeal D R L (b - c • lin k y)) :
    InIdeal D R L (b - c • lin k x) :=
  h ▸ hb

/-- Equal diagrams may be exchanged on the right side. -/
theorem InIdeal.lin_of_eq {L : X} {w w' : Word I}
    {x y : DiagramCategory.mk w ⟶ DiagramCategory.mk w'}
    (h : x = y) {b : LocalHom k w w'} (hb : InIdeal D R L (b - lin k y)) :
    InIdeal D R L (b - lin k x) :=
  h ▸ hb

/-- The half turn of two stacked diagrams. -/
theorem IsHalfTurn.comp_lin {u u' v v' w w' : Word I} {p : LocalHom k [] (u ++ u')}
    {q : LocalHom k [] (v ++ v')} {r : LocalHom k [] (w ++ w')}
    {x : DiagramCategory.mk u ⟶ DiagramCategory.mk v}
    {x' : DiagramCategory.mk v' ⟶ DiagramCategory.mk u'}
    {y : DiagramCategory.mk v ⟶ DiagramCategory.mk w}
    {y' : DiagramCategory.mk w' ⟶ DiagramCategory.mk v'}
    (hf : IsHalfTurn D R p q (lin k x) (lin k x')) (hg : IsHalfTurn D R q r (lin k y) (lin k y')) :
    IsHalfTurn D R p r (lin k (x ≫ y)) (lin k (y' ≫ x')) := by
  have h := hf.comp hg
  rwa [lin_comp_lin, lin_comp_lin] at h

/-- A diagram whose half turn is a multiple of a diagram. -/
theorem isHalfTurn_smul_iff {v v' w w' : Word I}
    {p : DiagramCategory.mk [] ⟶ DiagramCategory.mk (v ++ v')}
    {q : DiagramCategory.mk [] ⟶ DiagramCategory.mk (w ++ w')}
    {x : DiagramCategory.mk v ⟶ DiagramCategory.mk w}
    {y : DiagramCategory.mk w' ⟶ DiagramCategory.mk v'} {c : k} :
    IsHalfTurn D R (lin k p) (lin k q) (lin k x) (c • lin k y) ↔
      ∀ L, InIdeal D R L (lin k (p ≫ (DiagramCategory.whiskerRight v').map x :
          DiagramCategory.mk [] ⟶ DiagramCategory.mk (w ++ v')) -
        c • lin k (q ≫ (DiagramCategory.whiskerLeft w).map y :
          DiagramCategory.mk [] ⟶ DiagramCategory.mk (w ++ v'))) := by
  refine forall_congr' fun L => ?_
  rw [map_smul, Linear.comp_smul, besideLeft_lin, besideRight_lin]
  exact iff_of_eq (congrArg (InIdeal D R L)
    (congrArg₂ (· - ·) (lin_comp_lin _ _) (congrArg (c • ·) (lin_comp_lin _ _))))

/-- A diagram whose half turn is a diagram. -/
theorem isHalfTurn_lin_iff {v v' w w' : Word I}
    {p : DiagramCategory.mk [] ⟶ DiagramCategory.mk (v ++ v')}
    {q : DiagramCategory.mk [] ⟶ DiagramCategory.mk (w ++ w')}
    {x : DiagramCategory.mk v ⟶ DiagramCategory.mk w}
    {y : DiagramCategory.mk w' ⟶ DiagramCategory.mk v'} :
    IsHalfTurn D R (lin k p) (lin k q) (lin k x) (lin k y) ↔
      ∀ L, InIdeal D R L (lin k (p ≫ (DiagramCategory.whiskerRight v').map x :
          DiagramCategory.mk [] ⟶ DiagramCategory.mk (w ++ v')) -
        lin k (q ≫ (DiagramCategory.whiskerLeft w).map y :
          DiagramCategory.mk [] ⟶ DiagramCategory.mk (w ++ v'))) := by
  simpa only [one_smul] using isHalfTurn_smul_iff (D := D) (R := R) (p := p) (q := q) (x := x)
    (y := y) (c := (1 : k))

/-- Two pieces over disjoint parts of the strip may be drawn in either order. -/
theorem Slice.exchange (l m r : Word I) (g h : Generator I) {v u u' w : Word I} {a : Slice v u}
    {b : Slice u w} {c : Slice v u'} {d : Slice u' w} (ha : a.IsAt l g (m ++ h.bottom ++ r))
    (hb : b.IsAt (l ++ g.top ++ m) h r) (hc : c.IsAt (l ++ g.bottom ++ m) h r)
    (hd : d.IsAt l g (m ++ h.top ++ r)) : a.hom ≫ b.hom = c.hom ≫ d.hom :=
  CategoryTheory.Quotient.sound _ (Isotopy.exchange l m r g h a b c d ha hb hc hd)

/-! ### The half turns of dots and crossings -/

section Generators

variable {S : D.SymmetrizedForm} {P : QParameters S k}
  (hR : ∀ {L : X} {w w' : Word I} {r : LocalHom k w w'}, AdjunctionRelation P r → R L r)

include hR

/-- The half turn of the dot on a downward strand is the dot on an upward strand. -/
theorem isHalfTurn_dot (i : I) :
    IsHalfTurn D R (v := [(i, -1)]) (v' := [(i, 1)]) (w := [(i, -1)]) (w' := [(i, 1)])
      (lin k (gBetween [] (.cup i (-1)) []))
      (lin k (gBetween [] (.cup i (-1)) []))
      (lin k (gBetween [] (.dot (i, -1)) []))
      (lin k (gBetween [] (.dot (i, 1)) [])) := by
  refine isHalfTurn_lin_iff.2 fun L => ?_
  have e1 : gAt [] (.cup i (-1)) [] ≫ gAt [] (.cup i (-1)) [(i, -1), (i, 1)] =
      gAt [] (.cup i (-1)) [] ≫ gAt [(i, -1), (i, 1)] (.cup i (-1)) [] :=
    (Slice.exchange [] [] [] (.cup i (-1)) (.cup i (-1)) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩).symm
  have e2 : gAt [] (.dot (i, -1)) [(i, 1)] ≫ gAt [] (.cup i (-1)) [(i, -1), (i, 1)] =
      gAt [] (.cup i (-1)) [(i, -1), (i, 1)] ≫ gAt [(i, -1), (i, 1)] (.dot (i, -1)) [(i, 1)] :=
    (Slice.exchange [] [] [(i, 1)] (.cup i (-1)) (.dot (i, -1)) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩).symm
  have e : gAt [] (.cup i (-1)) [] ≫ gAt [] (.dot (i, -1)) [(i, 1)] ≫
        gAt [] (.cup i (-1)) [(i, -1), (i, 1)] ≫ gAt [(i, -1)] (.cap i 1) [(i, 1)] =
      gAt [] (.cup i (-1)) [] ≫ gAt [(i, -1), (i, 1)] (.cup i (-1)) [] ≫
        gAt [(i, -1), (i, 1)] (.dot (i, -1)) [(i, 1)] ≫ gAt [(i, -1)] (.cap i 1) [(i, 1)] :=
    (congrArg (fun z => gAt [] (.cup i (-1)) [] ≫ z ≫ gAt [(i, -1)] (.cap i 1) [(i, 1)]) e2).trans
      (congrArg (fun z => z ≫ gAt [(i, -1), (i, 1)] (.dot (i, -1)) [(i, 1)] ≫
        gAt [(i, -1)] (.cap i 1) [(i, 1)]) e1)
  have h1 := InIdeal.inside_sub (D := D) (R := R) (k := k) (L := L) [] [(i, 1)]
    (gAt [] (.cup i (-1)) [] ≫ gAt [] (.dot (i, -1)) [(i, 1)]) (𝟙 _)
    (.rel (hR (.zigzagRight i (-1))))
  have h2 := InIdeal.inside_sub (D := D) (R := R) (k := k) (L := L) [(i, -1)] []
    (gAt [] (.cup i (-1)) []) (𝟙 _) (.rel (hR (.dotCyclic i)))
  refine h1.sub_comm.sub_trans ?_
  exact .sub_of_eq e h2

omit hR in
/-- The two nested cups from which the downward strands `i`, `j` and the upward ones `j`, `i`
grow. -/
abbrev cupTwo (i j : I) :
    DiagramCategory.mk [] ⟶ DiagramCategory.mk ([(i, -1), (j, -1)] ++ [(j, 1), (i, 1)]) :=
  gAt [] (.cup i (-1)) [] ≫ gAt [(i, -1)] (.cup j (-1)) [(i, 1)]

/-- The half turn of a downward crossing is the upward crossing times the scalar of the
pitchforks. -/
theorem isHalfTurn_crossing (i j : I) :
    IsHalfTurn D R (v := [(i, -1), (j, -1)]) (v' := [(j, 1), (i, 1)]) (w := [(j, -1), (i, -1)])
      (w' := [(i, 1), (j, 1)]) (lin k (cupTwo i j)) (lin k (cupTwo j i))
      (lin k (gAt [] (.crossing (i, -1) (j, -1)) []))
      (P.t j i • lin k (gAt [] (.crossing (i, 1) (j, 1)) [])) := by
  refine isHalfTurn_smul_iff.2 fun L => ?_
  have r1 : AdjunctionRelation P _ := .pitchfork (.cup j i (-1) (-1))
  have r2 : AdjunctionRelation P _ := .pitchfork (.cup i j (-1) 1)
  rw [show pitchforkLeft P j i (-1) (-1) = 1 from if_neg (by decide),
    show pitchforkRight P j i (-1) (-1) = 1 from if_neg (by decide), one_smul, one_smul] at r1
  rw [show pitchforkLeft P i j (-1) 1 = 1 from if_neg (by decide),
    show pitchforkRight P i j (-1) 1 = P.t j i from if_pos (by decide)] at r2
  have h1 := InIdeal.inside_sub (D := D) (R := R) (k := k) (L := L) [] [(i, 1)]
    (gAt [] (.cup i (-1)) []) (𝟙 _) (.rel (hR r1))
  have h2 := InIdeal.inside (D := D) (R := R) (k := k) (L := L) [(j, -1)] []
    (gAt [] (.cup j (-1)) []) (𝟙 _) (.rel (hR r2))
  have e : gAt [] (.cup i (-1)) [] ≫ gAt [] (.cup j (-1)) [(i, -1), (i, 1)] =
      gAt [] (.cup j (-1)) [] ≫ gAt [(j, -1), (j, 1)] (.cup i (-1)) [] :=
    (Slice.exchange [] [] [] (.cup j (-1)) (.cup i (-1)) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩).symm
  refine h1.sub_trans (.sub_of_eq
    (congrArg (· ≫ gAt [(j, -1)] (.crossing (j, 1) (i, -1)) [(i, 1)]) e) ?_)
  rw [one_smul] at h2
  exact h2

/-- The half turn of a dot on the second of two downward strands. -/
theorem isHalfTurn_dot_second (i j : I) :
    IsHalfTurn D R (v := [(i, -1), (j, -1)]) (v' := [(j, 1), (i, 1)]) (w := [(i, -1), (j, -1)])
      (w' := [(j, 1), (i, 1)]) (lin k (cupTwo i j)) (lin k (cupTwo i j))
      (lin k (gAt [(i, -1)] (.dot (j, -1)) []))
      (lin k (gAt [] (.dot (j, 1)) [(i, 1)])) := by
  refine isHalfTurn_lin_iff.2 fun L => ?_
  have h := InIdeal.inside_sub (D := D) (R := R) (k := k) (L := L) [(i, -1)] [(i, 1)]
    (gAt [] (.cup i (-1)) []) (𝟙 _) (isHalfTurn_lin_iff.1 (isHalfTurn_dot hR j) _)
  exact h

/-- The half turn of a dot on the first of two downward strands. -/
theorem isHalfTurn_dot_first (i j : I) :
    IsHalfTurn D R (v := [(i, -1), (j, -1)]) (v' := [(j, 1), (i, 1)]) (w := [(i, -1), (j, -1)])
      (w' := [(j, 1), (i, 1)]) (lin k (cupTwo i j)) (lin k (cupTwo i j))
      (lin k (gAt [] (.dot (i, -1)) [(j, -1)]))
      (lin k (gAt [(j, 1)] (.dot (i, 1)) [])) := by
  refine isHalfTurn_lin_iff.2 fun L => ?_
  have h := InIdeal.inside_sub (D := D) (R := R) (k := k) (L := L) [] [] (𝟙 _)
    (gAt [(i, -1)] (.cup j (-1)) [(i, 1)]) (isHalfTurn_lin_iff.1 (isHalfTurn_dot hR i) _)
  have e1 : gAt [(i, -1)] (.cup j (-1)) [(i, 1)] ≫ gAt [] (.dot (i, -1)) [(j, -1), (j, 1), (i, 1)] =
      gAt [] (.dot (i, -1)) [(i, 1)] ≫ gAt [(i, -1)] (.cup j (-1)) [(i, 1)] :=
    (Slice.exchange [] [] [(i, 1)] (.dot (i, -1)) (.cup j (-1)) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩).symm
  have e2 : gAt [(i, -1)] (.dot (i, 1)) [] ≫ gAt [(i, -1)] (.cup j (-1)) [(i, 1)] =
      gAt [(i, -1)] (.cup j (-1)) [(i, 1)] ≫ gAt [(i, -1), (j, -1), (j, 1)] (.dot (i, 1)) [] :=
    (Slice.exchange [(i, -1)] [] [] (.cup j (-1)) (.dot (i, 1)) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩).symm
  exact .sub_of_eq (congrArg (gAt [] (.cup i (-1)) [] ≫ ·) e1)
    (.lin_of_eq (congrArg (gAt [] (.cup i (-1)) [] ≫ ·) e2.symm) h)

omit hR in
/-- The two nested caps that close the upward strands `j`, `i` with the downward ones `i`, `j`. -/
abbrev capTwo (i j : I) :
    DiagramCategory.mk ([(j, 1), (i, 1)] ++ [(i, -1), (j, -1)]) ⟶ DiagramCategory.mk [] :=
  gAt [(j, 1)] (.cap i 1) [(j, -1)] ≫ gAt [] (.cap j 1) []

/-- Two nested zigzags are straight. -/
theorem nestedZigzag (L : X) (i j : I) :
    InIdeal D R L (lin k (w := [(j, 1), (i, 1)]) (w' := [(j, 1), (i, 1)])
      ((DiagramCategory.whiskerLeft [(j, 1), (i, 1)]).map (cupTwo i j) ≫
        (DiagramCategory.whiskerRight [(j, 1), (i, 1)]).map (capTwo i j)) - lin k (𝟙 _)) := by
  have h1 := InIdeal.inside_sub (D := D) (R := R) (k := k) (L := L) [(j, 1)] []
    (𝟙 _) (gAt [(j, 1)] (.cup j (-1)) [(i, 1)] ≫ gAt [] (.cap j 1) [(j, 1), (i, 1)])
    (.rel (hR (.zigzagLeft i 1)))
  have h2 := InIdeal.inside_sub (D := D) (R := R) (k := k) (L := L) [] [(i, 1)]
    (𝟙 _) (𝟙 _) (.rel (hR (.zigzagLeft j 1)))
  have e : gAt [(j, 1), (i, 1), (i, -1)] (.cup j (-1)) [(i, 1)] ≫
      gAt [(j, 1)] (.cap i 1) [(j, -1), (j, 1), (i, 1)] =
      gAt [(j, 1)] (.cap i 1) [(i, 1)] ≫ gAt [(j, 1)] (.cup j (-1)) [(i, 1)] :=
    (Slice.exchange [(j, 1)] [] [(i, 1)] (.cap i 1) (.cup j (-1)) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩).symm
  exact .sub_of_eq (congrArg (fun z => gAt [(j, 1), (i, 1)] (.cup i (-1)) [] ≫ z ≫
    gAt [] (.cap j 1) [(j, 1), (i, 1)]) e) (h1.sub_trans h2)

/-- If a combination of diagrams that ends on two downward strands is in the ideal, so is its half
turn. -/
theorem IsHalfTurn.inIdeal_two {i j : I} {v v' : Word I} {p : LocalHom k [] (v ++ v')}
    {f : LocalHom k v [(i, -1), (j, -1)]} {g : LocalHom k [(j, 1), (i, 1)] v'}
    (h : IsHalfTurn D R (w := [(i, -1), (j, -1)]) p (lin k (cupTwo i j)) f g)
    (hf : ∀ L, InIdeal D R L f) (L : X) : InIdeal D R L g := by
  have h1 := ((hf (L + D.wordWeight [(j, 1), (i, 1)])).rightStrands v').comp_below p
  have h2 := (h (L + D.wordWeight [(j, 1), (i, 1)])).sub_comm.add h1
  rw [sub_add_cancel] at h2
  have h3 := (h2.leftStrands [(j, 1), (i, 1)]).comp_above (besideRight v' (lin k (capTwo i j)))
  have h4 := (nestedZigzag (R := R) hR L i j).comp_above g
  have e : besideLeft [(j, 1), (i, 1)] (lin k (cupTwo i j) ≫ besideLeft [(i, -1), (j, -1)] g) ≫
      besideRight v' (lin k (capTwo i j)) =
      lin k (w := [(j, 1), (i, 1)]) (w' := [(j, 1), (i, 1)])
      ((DiagramCategory.whiskerLeft [(j, 1), (i, 1)]).map (cupTwo i j) ≫
        (DiagramCategory.whiskerRight [(j, 1), (i, 1)]).map (capTwo i j)) ≫ g := by
    have e1 := besideLeft_comp (k := k) [(j, 1), (i, 1)] (lin k (cupTwo i j))
      (besideLeft [(i, -1), (j, -1)] g)
    have e2 := besideLeft_besideLeft (k := k) (j, 1) (i, 1) (i, -1) (j, -1) g
    have e3 := beside_interchange (lin k (capTwo i j)) g
    have e4 : lin k (w := [(j, 1), (i, 1)]) (w' := [(j, 1), (i, 1)])
      ((DiagramCategory.whiskerLeft [(j, 1), (i, 1)]).map (cupTwo i j) ≫
        (DiagramCategory.whiskerRight [(j, 1), (i, 1)]).map (capTwo i j)) =
        besideLeft [(j, 1), (i, 1)] (lin k (cupTwo i j)) ≫
          besideRight [(j, 1), (i, 1)] (lin k (capTwo i j)) := by
      rw [besideLeft_lin, besideRight_lin]
      exact (lin_comp_lin _ _).symm
    rw [besideLeft_nil] at e3
    rw [e4, e1]
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (besideLeft [(j, 1), (i, 1)] (lin k (cupTwo i j)) ≫ ·) ?_
    exact (congrArg (· ≫ besideRight v' (lin k (capTwo i j))) e2).trans e3
  rw [Preadditive.sub_comp] at h4
  have h5 := (h4.neg).add (e ▸ h3)
  rw [neg_sub, sub_add_cancel] at h5
  exact (Category.id_comp g) ▸ h5

omit hR in
/-- The half turn of an identity is an identity. -/
theorem isHalfTurn_id {v v' : Word I} (p : LocalHom k [] (v ++ v')) :
    IsHalfTurn D R p p (𝟙 (Free.of k (DiagramCategory.mk v))) (𝟙 _) := by
  intro L
  have e1 : besideRight v' (𝟙 (Free.of k (DiagramCategory.mk v))) =
      𝟙 (Free.of k (DiagramCategory.mk (v ++ v'))) :=
    Free.mapHom_map_id (DiagramCategory.whiskerRight v') _
  have e2 : besideLeft v (𝟙 (Free.of k (DiagramCategory.mk v'))) =
      𝟙 (Free.of k (DiagramCategory.mk (v ++ v'))) :=
    Free.mapHom_map_id (DiagramCategory.whiskerLeft v) _
  erw [e1, e2]
  rw [sub_self]
  exact .zero

omit hR in
/-- The first of `n + 1` dots may be split off at the bottom. -/
theorem dotsOn_succ (u : Word I) (a : I × ℤˣ) (v : Word I) (n : ℕ) :
    dotsOn u a v (n + 1) = gAt u (.dot a) v ≫ dotsOn u a v n := by
  induction n with
  | zero => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | succ n ih =>
    exact (congrArg (· ≫ gAt u (.dot a) v) ih).trans (Category.assoc _ _ _)

/-- The half turn of dots on the first of two strands. -/
theorem isHalfTurn_dotsOn_first (i j : I) (n : ℕ) :
    IsHalfTurn D R (v := [(i, -1), (j, -1)]) (v' := [(j, 1), (i, 1)]) (w := [(i, -1), (j, -1)])
      (w' := [(j, 1), (i, 1)]) (lin k (cupTwo i j)) (lin k (cupTwo i j))
      (lin k (dotsOn [] (i, -1) [(j, -1)] n)) (lin k (dotsOn [(j, 1)] (i, 1) [] n)) := by
  induction n with
  | zero => exact isHalfTurn_id _
  | succ n ih =>
    rw [dotsOn_succ [(j, 1)]]
    exact ih.comp_lin (isHalfTurn_dot_first hR i j)

/-- The half turn of dots on the second of two strands. -/
theorem isHalfTurn_dotsOn_second (i j : I) (n : ℕ) :
    IsHalfTurn D R (v := [(i, -1), (j, -1)]) (v' := [(j, 1), (i, 1)]) (w := [(i, -1), (j, -1)])
      (w' := [(j, 1), (i, 1)]) (lin k (cupTwo i j)) (lin k (cupTwo i j))
      (lin k (dotsOn [(i, -1)] (j, -1) [] n)) (lin k (dotsOn [] (j, 1) [(i, 1)] n)) := by
  induction n with
  | zero => exact isHalfTurn_id _
  | succ n ih =>
    rw [dotsOn_succ []]
    exact ih.comp_lin (isHalfTurn_dot_second hR i j)

omit hR in
/-- Exchanging the variables of a polynomial exchanges the dots. -/
theorem sum_rename_swap {M : Type*} [AddCommMonoid M] [Module k M] (p : MvPolynomial (Fin 2) k)
    (F : ℕ → ℕ → M) :
    ∑ m ∈ (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p).support,
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p).coeff m • F (m 0) (m 1) =
      ∑ m ∈ p.support, p.coeff m • F (m 1) (m 0) := by
  classical
  rw [MvPolynomial.support_rename_of_injective (Equiv.injective _),
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective (Equiv.injective _) h]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _), Finsupp.mapDomain_equiv_apply,
    Finsupp.mapDomain_equiv_apply]
  simp

/-- The half turn of a polynomial in the dots of two strands has its variables exchanged. -/
theorem isHalfTurn_polyDots (i j : I) (p : MvPolynomial (Fin 2) k) :
    IsHalfTurn D R (v := [(i, -1), (j, -1)]) (v' := [(j, 1), (i, 1)]) (w := [(i, -1), (j, -1)])
      (w' := [(j, 1), (i, 1)]) (lin k (cupTwo i j)) (lin k (cupTwo i j)) (polyDots (-1) i j p)
      (polyDots 1 j i (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p)) := by
  have e := sum_rename_swap p fun a b => lin k (w := [(j, 1), (i, 1)]) (w' := [(j, 1), (i, 1)])
    (dotsOn [] (j, 1) [(i, 1)] a ≫ dotsOn [(j, 1)] (i, 1) [] b)
  rw [polyDots, polyDots, e]
  exact .sum _ fun m _ => .smul _
    ((isHalfTurn_dotsOn_first hR i j (m 0)).comp_lin (isHalfTurn_dotsOn_second hR i j (m 1)))

/-! ### Three strands -/

omit hR in
/-- The three nested cups from which three downward strands and their mirror images grow. -/
abbrev cupThree (i j l : I) :
    DiagramCategory.mk [] ⟶
      DiagramCategory.mk ([(i, -1), (j, -1), (l, -1)] ++ [(l, 1), (j, 1), (i, 1)]) :=
  cupTwo i j ≫ gAt [(i, -1), (j, -1)] (.cup l (-1)) [(j, 1), (i, 1)]

/-- The half turn of a crossing of the first two of three strands. -/
theorem isHalfTurn_crossing_first (i j l : I) :
    IsHalfTurn D R (v := [(i, -1), (j, -1), (l, -1)]) (v' := [(l, 1), (j, 1), (i, 1)])
      (w := [(j, -1), (i, -1), (l, -1)]) (w' := [(l, 1), (i, 1), (j, 1)])
      (lin k (cupThree i j l)) (lin k (cupThree j i l))
      (lin k (gAt [] (.crossing (i, -1) (j, -1)) [(l, -1)]))
      (P.t j i • lin k (gAt [(l, 1)] (.crossing (i, 1) (j, 1)) [])) := by
  refine isHalfTurn_smul_iff.2 fun L => ?_
  have h := InIdeal.inside_smul (D := D) (R := R) (k := k) (L := L) [] [] (𝟙 _)
    (gAt [(j, -1), (i, -1)] (.cup l (-1)) [(j, 1), (i, 1)])
    (isHalfTurn_smul_iff.1 (isHalfTurn_crossing hR i j) _)
  have e1 : gAt [(i, -1), (j, -1)] (.cup l (-1)) [(j, 1), (i, 1)] ≫
      gAt [] (.crossing (i, -1) (j, -1)) [(l, -1), (l, 1), (j, 1), (i, 1)] =
      gAt [] (.crossing (i, -1) (j, -1)) [(j, 1), (i, 1)] ≫
        gAt [(j, -1), (i, -1)] (.cup l (-1)) [(j, 1), (i, 1)] :=
    (Slice.exchange [] [] [(j, 1), (i, 1)] (.crossing (i, -1) (j, -1)) (.cup l (-1))
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩).symm
  have e2 : gAt [(j, -1), (i, -1)] (.cup l (-1)) [(i, 1), (j, 1)] ≫
      gAt [(j, -1), (i, -1), (l, -1), (l, 1)] (.crossing (i, 1) (j, 1)) [] =
      gAt [(j, -1), (i, -1)] (.crossing (i, 1) (j, 1)) [] ≫
        gAt [(j, -1), (i, -1)] (.cup l (-1)) [(j, 1), (i, 1)] :=
    Slice.exchange [(j, -1), (i, -1)] [] [] (.cup l (-1)) (.crossing (i, 1) (j, 1))
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  exact .sub_of_eq (congrArg (cupTwo i j ≫ ·) e1) (.smul_of_eq (congrArg (cupTwo j i ≫ ·) e2) h)

/-- The half turn of a crossing of the last two of three strands. -/
theorem isHalfTurn_crossing_second (i j l : I) :
    IsHalfTurn D R (v := [(i, -1), (j, -1), (l, -1)]) (v' := [(l, 1), (j, 1), (i, 1)])
      (w := [(i, -1), (l, -1), (j, -1)]) (w' := [(j, 1), (l, 1), (i, 1)])
      (lin k (cupThree i j l)) (lin k (cupThree i l j))
      (lin k (gAt [(i, -1)] (.crossing (j, -1) (l, -1)) []))
      (P.t l j • lin k (gAt [] (.crossing (j, 1) (l, 1)) [(i, 1)])) := by
  refine isHalfTurn_smul_iff.2 fun L => ?_
  have h := InIdeal.inside_smul (D := D) (R := R) (k := k) (L := L) [(i, -1)] [(i, 1)]
    (gAt [] (.cup i (-1)) []) (𝟙 _) (isHalfTurn_smul_iff.1 (isHalfTurn_crossing hR j l) _)
  exact h

/-- The half turn of dots on the first of three strands. -/
theorem isHalfTurn_dotsOn_one (i j l : I) (n : ℕ) :
    IsHalfTurn D R (v := [(i, -1), (j, -1), (l, -1)]) (v' := [(l, 1), (j, 1), (i, 1)])
      (w := [(i, -1), (j, -1), (l, -1)]) (w' := [(l, 1), (j, 1), (i, 1)])
      (lin k (cupThree i j l)) (lin k (cupThree i j l))
      (lin k (dotsOn [] (i, -1) [(j, -1), (l, -1)] n))
      (lin k (dotsOn [(l, 1), (j, 1)] (i, 1) [] n)) := by
  induction n with
  | zero => exact isHalfTurn_id _
  | succ n ih =>
    rw [dotsOn_succ [(l, 1), (j, 1)]]
    refine ih.comp_lin (isHalfTurn_lin_iff.2 fun L => ?_)
    have h := InIdeal.inside_sub (D := D) (R := R) (k := k) (L := L) [] [] (𝟙 _)
      (gAt [(i, -1), (j, -1)] (.cup l (-1)) [(j, 1), (i, 1)])
      (isHalfTurn_lin_iff.1 (isHalfTurn_dot_first hR i j) _)
    have e1 : gAt [(i, -1), (j, -1)] (.cup l (-1)) [(j, 1), (i, 1)] ≫
        gAt [] (.dot (i, -1)) [(j, -1), (l, -1), (l, 1), (j, 1), (i, 1)] =
        gAt [] (.dot (i, -1)) [(j, -1), (j, 1), (i, 1)] ≫
          gAt [(i, -1), (j, -1)] (.cup l (-1)) [(j, 1), (i, 1)] :=
      (Slice.exchange [] [(j, -1)] [(j, 1), (i, 1)] (.dot (i, -1)) (.cup l (-1))
        ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩).symm
    have e2 : gAt [(i, -1), (j, -1)] (.cup l (-1)) [(j, 1), (i, 1)] ≫
        gAt [(i, -1), (j, -1), (l, -1), (l, 1), (j, 1)] (.dot (i, 1)) [] =
        gAt [(i, -1), (j, -1), (j, 1)] (.dot (i, 1)) [] ≫
          gAt [(i, -1), (j, -1)] (.cup l (-1)) [(j, 1), (i, 1)] :=
      Slice.exchange [(i, -1), (j, -1)] [(j, 1)] [] (.cup l (-1)) (.dot (i, 1))
        ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    exact .sub_of_eq (congrArg (cupTwo i j ≫ ·) e1) (.lin_of_eq (congrArg (cupTwo i j ≫ ·) e2) h)

/-- The half turn of dots on the second of three strands. -/
theorem isHalfTurn_dotsOn_two (i j l : I) (n : ℕ) :
    IsHalfTurn D R (v := [(i, -1), (j, -1), (l, -1)]) (v' := [(l, 1), (j, 1), (i, 1)])
      (w := [(i, -1), (j, -1), (l, -1)]) (w' := [(l, 1), (j, 1), (i, 1)])
      (lin k (cupThree i j l)) (lin k (cupThree i j l))
      (lin k (dotsOn [(i, -1)] (j, -1) [(l, -1)] n))
      (lin k (dotsOn [(l, 1)] (j, 1) [(i, 1)] n)) := by
  induction n with
  | zero => exact isHalfTurn_id _
  | succ n ih =>
    rw [dotsOn_succ [(l, 1)]]
    refine ih.comp_lin (isHalfTurn_lin_iff.2 fun L => ?_)
    have h := InIdeal.inside_sub (D := D) (R := R) (k := k) (L := L) [(i, -1)] [(i, 1)]
      (gAt [] (.cup i (-1)) []) (𝟙 _) (isHalfTurn_lin_iff.1 (isHalfTurn_dot_first hR j l) _)
    exact h

/-- The half turn of dots on the last of three strands. -/
theorem isHalfTurn_dotsOn_three (i j l : I) (n : ℕ) :
    IsHalfTurn D R (v := [(i, -1), (j, -1), (l, -1)]) (v' := [(l, 1), (j, 1), (i, 1)])
      (w := [(i, -1), (j, -1), (l, -1)]) (w' := [(l, 1), (j, 1), (i, 1)])
      (lin k (cupThree i j l)) (lin k (cupThree i j l))
      (lin k (dotsOn [(i, -1), (j, -1)] (l, -1) [] n))
      (lin k (dotsOn [] (l, 1) [(j, 1), (i, 1)] n)) := by
  induction n with
  | zero => exact isHalfTurn_id _
  | succ n ih =>
    rw [dotsOn_succ []]
    refine ih.comp_lin (isHalfTurn_lin_iff.2 fun L => ?_)
    have h := InIdeal.inside_sub (D := D) (R := R) (k := k) (L := L) [(i, -1)] [(i, 1)]
      (gAt [] (.cup i (-1)) []) (𝟙 _) (isHalfTurn_lin_iff.1 (isHalfTurn_dot_second hR j l) _)
    exact h

omit hR in
/-- The three nested caps that close the upward strands with the downward ones. -/
abbrev capThree (i j l : I) :
    DiagramCategory.mk ([(l, 1), (j, 1), (i, 1)] ++ [(i, -1), (j, -1), (l, -1)]) ⟶
      DiagramCategory.mk [] :=
  gAt [(l, 1), (j, 1)] (.cap i 1) [(j, -1), (l, -1)] ≫ capTwo j l

/-- Three nested zigzags are straight. -/
theorem nestedZigzag_three (L : X) (i j l : I) :
    InIdeal D R L (lin k (w := [(l, 1), (j, 1), (i, 1)]) (w' := [(l, 1), (j, 1), (i, 1)])
      ((DiagramCategory.whiskerLeft [(l, 1), (j, 1), (i, 1)]).map (cupThree i j l) ≫
        (DiagramCategory.whiskerRight [(l, 1), (j, 1), (i, 1)]).map (capThree i j l)) -
          lin k (𝟙 _)) := by
  have h1 := InIdeal.inside_sub (D := D) (R := R) (k := k) (L := L) [(l, 1), (j, 1)] []
    (𝟙 _) (gAt [(l, 1), (j, 1)] (.cup j (-1)) [(i, 1)] ≫
      gAt [(l, 1), (j, 1), (j, -1)] (.cup l (-1)) [(j, 1), (i, 1)] ≫
      gAt [(l, 1)] (.cap j 1) [(l, -1), (l, 1), (j, 1), (i, 1)] ≫
      gAt [] (.cap l 1) [(l, 1), (j, 1), (i, 1)])
    (.rel (hR (.zigzagLeft i 1)))
  have h2 := InIdeal.inside_sub (D := D) (R := R) (k := k) (L := L) [] [(i, 1)]
    (𝟙 _) (𝟙 _) (nestedZigzag hR _ j l)
  have e1 : gAt [(l, 1), (j, 1), (i, 1), (i, -1), (j, -1)] (.cup l (-1)) [(j, 1), (i, 1)] ≫
      gAt [(l, 1), (j, 1)] (.cap i 1) [(j, -1), (l, -1), (l, 1), (j, 1), (i, 1)] =
      gAt [(l, 1), (j, 1)] (.cap i 1) [(j, -1), (j, 1), (i, 1)] ≫
        gAt [(l, 1), (j, 1), (j, -1)] (.cup l (-1)) [(j, 1), (i, 1)] :=
    (Slice.exchange [(l, 1), (j, 1)] [(j, -1)] [(j, 1), (i, 1)] (.cap i 1) (.cup l (-1))
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩).symm
  have e2 : gAt [(l, 1), (j, 1), (i, 1), (i, -1)] (.cup j (-1)) [(i, 1)] ≫
      gAt [(l, 1), (j, 1)] (.cap i 1) [(j, -1), (j, 1), (i, 1)] =
      gAt [(l, 1), (j, 1)] (.cap i 1) [(i, 1)] ≫ gAt [(l, 1), (j, 1)] (.cup j (-1)) [(i, 1)] :=
    (Slice.exchange [(l, 1), (j, 1)] [] [(i, 1)] (.cap i 1) (.cup j (-1))
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩).symm
  refine .sub_of_eq (congrArg (fun z => gAt [(l, 1), (j, 1), (i, 1)] (.cup i (-1)) [] ≫
    gAt [(l, 1), (j, 1), (i, 1), (i, -1)] (.cup j (-1)) [(i, 1)] ≫ z ≫
      gAt [(l, 1)] (.cap j 1) [(l, -1), (l, 1), (j, 1), (i, 1)] ≫
      gAt [] (.cap l 1) [(l, 1), (j, 1), (i, 1)]) e1) ?_
  refine .sub_of_eq (congrArg (fun z => gAt [(l, 1), (j, 1), (i, 1)] (.cup i (-1)) [] ≫
    z ≫ gAt [(l, 1), (j, 1), (j, -1)] (.cup l (-1)) [(j, 1), (i, 1)] ≫
      gAt [(l, 1)] (.cap j 1) [(l, -1), (l, 1), (j, 1), (i, 1)] ≫
      gAt [] (.cap l 1) [(l, 1), (j, 1), (i, 1)]) e2) ?_
  exact h1.sub_trans h2

/-- If a combination of diagrams that ends on three downward strands is in the ideal, so is its half
turn. -/
theorem IsHalfTurn.inIdeal_three {i j l : I} {v v' : Word I} {p : LocalHom k [] (v ++ v')}
    {f : LocalHom k v [(i, -1), (j, -1), (l, -1)]} {g : LocalHom k [(l, 1), (j, 1), (i, 1)] v'}
    (h : IsHalfTurn D R (w := [(i, -1), (j, -1), (l, -1)]) p (lin k (cupThree i j l)) f g)
    (hf : ∀ L, InIdeal D R L f) (L : X) : InIdeal D R L g := by
  have h1 := ((hf (L + D.wordWeight [(l, 1), (j, 1), (i, 1)])).rightStrands v').comp_below p
  have h2 := (h (L + D.wordWeight [(l, 1), (j, 1), (i, 1)])).sub_comm.add h1
  rw [sub_add_cancel] at h2
  have h3 := (h2.leftStrands [(l, 1), (j, 1), (i, 1)]).comp_above
    (besideRight v' (lin k (capThree i j l)))
  have h4 := (nestedZigzag_three (R := R) hR L i j l).comp_above g
  have e : besideLeft [(l, 1), (j, 1), (i, 1)]
        (lin k (cupThree i j l) ≫ besideLeft [(i, -1), (j, -1), (l, -1)] g) ≫
      besideRight v' (lin k (capThree i j l)) =
      lin k (w := [(l, 1), (j, 1), (i, 1)]) (w' := [(l, 1), (j, 1), (i, 1)])
      ((DiagramCategory.whiskerLeft [(l, 1), (j, 1), (i, 1)]).map (cupThree i j l) ≫
        (DiagramCategory.whiskerRight [(l, 1), (j, 1), (i, 1)]).map (capThree i j l)) ≫ g := by
    have e1 := besideLeft_comp (k := k) [(l, 1), (j, 1), (i, 1)] (lin k (cupThree i j l))
      (besideLeft [(i, -1), (j, -1), (l, -1)] g)
    have e2 := besideLeft_besideLeft_three (k := k) (l, 1) (j, 1) (i, 1) (i, -1) (j, -1) (l, -1) g
    have e3 := beside_interchange (lin k (capThree i j l)) g
    have e4 : lin k (w := [(l, 1), (j, 1), (i, 1)]) (w' := [(l, 1), (j, 1), (i, 1)])
      ((DiagramCategory.whiskerLeft [(l, 1), (j, 1), (i, 1)]).map (cupThree i j l) ≫
        (DiagramCategory.whiskerRight [(l, 1), (j, 1), (i, 1)]).map (capThree i j l)) =
        besideLeft [(l, 1), (j, 1), (i, 1)] (lin k (cupThree i j l)) ≫
          besideRight [(l, 1), (j, 1), (i, 1)] (lin k (capThree i j l)) := by
      rw [besideLeft_lin, besideRight_lin]
      exact (lin_comp_lin _ _).symm
    rw [besideLeft_nil] at e3
    rw [e4, e1]
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (besideLeft [(l, 1), (j, 1), (i, 1)] (lin k (cupThree i j l)) ≫ ·) ?_
    exact (congrArg (· ≫ besideRight v' (lin k (capThree i j l))) e2).trans e3
  rw [Preadditive.sub_comp] at h4
  have h5 := (h4.neg).add (e ▸ h3)
  rw [neg_sub, sub_add_cancel] at h5
  exact (Category.id_comp g) ▸ h5

/-- The half turn of the divided difference in the corrected braid relation is the same divided
difference in the upward dots. -/
theorem isHalfTurn_braidCorrection (i j : I) (p : MvPolynomial (Fin 2) k) :
    IsHalfTurn D R (v := [(i, -1), (j, -1), (i, -1)]) (v' := [(i, 1), (j, 1), (i, 1)])
      (w := [(i, -1), (j, -1), (i, -1)]) (w' := [(i, 1), (j, 1), (i, 1)])
      (lin k (cupThree i j i)) (lin k (cupThree i j i))
      (braidCorrection (-1) i j p) (braidCorrection 1 i j p) := by
  have e : braidCorrection 1 i j p = ∑ m ∈ p.support, ∑ c ∈ Finset.range (m 0), p.coeff m •
      lin k (w := [(i, 1), (j, 1), (i, 1)]) (w' := [(i, 1), (j, 1), (i, 1)])
        ((dotsOn [] (i, 1) [(j, 1), (i, 1)] c ≫ dotsOn [(i, 1)] (j, 1) [(i, 1)] (m 1)) ≫
          dotsOn [(i, 1), (j, 1)] (i, 1) [] (m 0 - 1 - c)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [show m 0 - 1 - (m 0 - 1 - c) = c by have := Finset.mem_range.1 hc; omega, Category.assoc]
  rw [e]
  exact .sum _ fun m _ => .sum _ fun c _ => .smul _ ((isHalfTurn_dotsOn_one hR i j i _).comp_lin
    ((isHalfTurn_dotsOn_two hR i j i _).comp_lin (isHalfTurn_dotsOn_three hR i j i _)))

end Generators

end KLR
