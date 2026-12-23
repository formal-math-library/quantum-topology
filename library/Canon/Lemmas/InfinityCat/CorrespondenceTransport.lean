import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.OrderedCorrespondence
import Mathlib.Algebra.Order.Quantale

/-!
# Pushing forward along correspondences of sets

Let a functor `F` give sets of points over the operations, and let the coefficients be a commutative
quantale `G`.  An operation is then a correspondence between the sets of its inputs and the set of
its output, and functions with values in `G` are carried along it: they are pulled back, multiplied
and joined over the fibres.  If the points satisfy base change, this is a functor on the operators,
and the family on correspondences is the coCartesian fibration that it classifies.

## Main definitions and results

* `InfinityCat.OrderedCorrespondence.HasBaseChange F`: compatible points over the members of a
  composite come from points over the composite.
* `InfinityCat.OrderedCorrespondence.transport`: the functor of pulling back, multiplying and
  joining, whose ordered elements are the family by `isPullback_ofElements`.
* `InfinityCat.OrderedCorrespondence.isCoCartesianFibration_proj`, with the coCartesian edges in
  `exists_isCoCartesianEdge_iff`.
* `InfinityCat.OrderedCorrespondence.powers M`: the points of a commutative monoid `M`, along whose
  product functions are pushed forward by convolution, `push_multiply`.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.OrderedCorrespondence

open OrderedMonoidModule (monoidFunctor)

/-- A product of least upper bounds lies below every bound of the products. -/
theorem prod_iSup_le {S G : Type*} [Fintype S] [CommMonoid G] [CompleteLattice G] [IsQuantale G]
    {ι : S → Type*} (φ : ∀ s, ι s → G) {d : G}
    (h : ∀ u : ∀ s, ι s, ∏ s, φ s (u s) ≤ d) : ∏ s, ⨆ u, φ s u ≤ d := by
  classical
  by_cases hι : ∀ s, Nonempty (ι s)
  · have key (t : Finset S) (u : ∀ s, ι s) :
        (∏ s ∈ t, ⨆ u, φ s u) * ∏ s ∈ tᶜ, φ s (u s) ≤ d := by
      induction t using Finset.induction_on generalizing u with
      | empty => simpa using h u
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, mul_assoc, Quantale.iSup_mul_distrib, iSup_le_iff]
        intro v
        have h₁ := ih (Function.update u a v)
        have h₂ : ∏ s ∈ tᶜ, φ s (Function.update u a v s) =
            φ a v * ∏ s ∈ (insert a t)ᶜ, φ s (u s) := by
          rw [← Finset.insert_compl_insert ha, Finset.prod_insert (by simp),
            Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun s hs => ?_
          rw [Function.update_of_ne]
          rintro rfl
          simp at hs
        rw [h₂] at h₁
        exact (mul_left_comm _ _ _).trans_le h₁
    simpa using key Finset.univ fun s => (hι s).some
  · obtain ⟨s, hs⟩ := not_forall.1 hι
    have := not_nonempty_iff.1 hs
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), iSup_of_empty, Quantale.bot_mul]
    exact bot_le

variable {O : Type 1} [Category.{0} O] {π : O ⥤ FinPtd.{1}} {X Y Z : O}

/-- A product over the positions that the identity carries to a position has one factor. -/
theorem prod_positionMap_id {M : Type*} [CommMonoid M] {o : Fin (π.obj X).card}
    (φ : {r // positionMap π (𝟙 X) r = some o} → M) :
    ∏ r, φ r = φ ⟨o, congrFun (positionMap_id π X) o⟩ := by
  have h {r : Fin (π.obj X).card} (hr : positionMap π (𝟙 X) r = some o) : r = o :=
    Option.some_injective _ ((congrFun (positionMap_id π X) r).symm.trans hr)
  have : Subsingleton {r // positionMap π (𝟙 X) r = some o} :=
    ⟨fun r s => Subtype.ext ((h r.2).trans (h s.2).symm)⟩
  exact Fintype.prod_subsingleton _ _

/-- The inputs of the members of a composite are inputs of the composite. -/
theorem positionMap_comp_eq_some {f : X ⟶ Y} {g : Y ⟶ Z} {o : Fin (π.obj Z).card}
    {s : Fin (π.obj Y).card} {r : Fin (π.obj X).card} (hs : positionMap π g s = some o)
    (hr : positionMap π f r = some s) : positionMap π (f ≫ g) r = some o := by
  rw [positionMap_comp, hr]
  exact hs

/-- A product over the inputs of a composite is a product over the inputs of its second member of
products over those of the first. -/
theorem prod_positionMap_comp {M : Type*} [CommMonoid M] (f : X ⟶ Y) (g : Y ⟶ Z)
    (o : Fin (π.obj Z).card) (φ : {r // positionMap π (f ≫ g) r = some o} → M) :
    ∏ r, φ r = ∏ s : {s // positionMap π g s = some o}, ∏ r : {r // positionMap π f r = some s.1},
      φ ⟨r.1, positionMap_comp_eq_some s.2 r.2⟩ := by
  rw [← Fintype.prod_sigma']
  refine (Fintype.prod_bijective (fun x : Σ s : {s // positionMap π g s = some o},
    {r // positionMap π f r = some s.1} => (⟨x.2.1, positionMap_comp_eq_some x.1.2 x.2.2⟩ :
      {r // positionMap π (f ≫ g) r = some o})) ⟨?_, ?_⟩ _ _ fun _ => rfl).symm
  · rintro ⟨⟨s, hs⟩, ⟨r, hr⟩⟩ ⟨⟨s', hs'⟩, ⟨r', hr'⟩⟩ h
    obtain rfl : r = r' := congrArg Subtype.val h
    obtain rfl : s = s' := Option.some_injective _ (hr.symm.trans hr')
    rfl
  · rintro ⟨r, hr⟩
    obtain ⟨s, hs, hs'⟩ := Option.bind_eq_some_iff.1 ((positionMap_comp π f g r).symm.trans hr)
    exact ⟨⟨⟨s, hs'⟩, ⟨r, hs⟩⟩, rfl⟩

variable (F : Operation π ⥤ Type)

/-- A composite contains the operation of its first member over an input of the second. -/
def toFirst (f : X ⟶ Y) {g : Y ⟶ Z} {s : Fin (π.obj Y).card} {o : Fin (π.obj Z).card}
    (h : positionMap π g s = some o) : (⟨X, Z, f ≫ g, o⟩ : Operation π) ⟶ ⟨X, Y, f, s⟩ :=
  ⟨𝟙 X, g, Category.id_comp _, h⟩

/-- A composite contains the operation of its second member. -/
def toSecond (f : X ⟶ Y) (g : Y ⟶ Z) (o : Fin (π.obj Z).card) :
    (⟨X, Z, f ≫ g, o⟩ : Operation π) ⟶ ⟨Y, Z, g, o⟩ :=
  ⟨f, 𝟙 Z, congrArg (f ≫ ·) (Category.comp_id g), congrFun (positionMap_id π Z) o⟩

variable {F} in
/-- The inputs of a composite are those of its first member. -/
theorem map_toInput_comp {f : X ⟶ Y} {g : Y ⟶ Z} {o : Fin (π.obj Z).card} {s : Fin (π.obj Y).card}
    {r : Fin (π.obj X).card} (hs : positionMap π g s = some o) (hr : positionMap π f r = some s)
    (v : F.obj ⟨X, Z, f ≫ g, o⟩) : F.map (toInput (f ≫ g) (positionMap_comp_eq_some hs hr)) v =
      F.map (toInput f hr) (F.map (toFirst f hs) v) := by
  rw [← Functor.map_comp_apply]
  exact congrArg (F.map · v) (Operation.Hom.ext (Category.id_comp _).symm rfl)

variable {F} in
/-- The output of the first member of a composite is an input of the second. -/
theorem map_toOutput_toFirst {f : X ⟶ Y} {g : Y ⟶ Z} {o : Fin (π.obj Z).card}
    {s : Fin (π.obj Y).card} (hs : positionMap π g s = some o) (v : F.obj ⟨X, Z, f ≫ g, o⟩) :
    F.map (toOutput f s) (F.map (toFirst f hs) v) =
      F.map (toInput g hs) (F.map (toSecond f g o) v) := by
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  exact congrArg (F.map · v) (Operation.Hom.ext
    ((Category.id_comp f).trans (Category.comp_id f).symm)
    ((Category.id_comp g).trans (Category.comp_id g).symm))

variable {F} in
/-- The output of a composite is that of its second member. -/
theorem map_toOutput_comp (f : X ⟶ Y) (g : Y ⟶ Z) {o : Fin (π.obj Z).card}
    (v : F.obj ⟨X, Z, f ≫ g, o⟩) :
    F.map (toOutput (f ≫ g) o) v = F.map (toOutput g o) (F.map (toSecond f g o) v) := by
  rw [← Functor.map_comp_apply]
  exact congrArg (F.map · v) (Operation.Hom.ext rfl (Category.id_comp _).symm)

/-- *Base change*: a point over an operation and points over operations into its inputs, with the
same restrictions to the inputs, come from a point over the composite. -/
def HasBaseChange : Prop :=
  ∀ ⦃X Y Z : O⦄ (f : X ⟶ Y) (g : Y ⟶ Z) (o : Fin (π.obj Z).card) (w : F.obj ⟨Y, Z, g, o⟩)
    (u : ∀ s : {s // positionMap π g s = some o}, F.obj ⟨X, Y, f, s.1⟩),
    (∀ s, F.map (toOutput f s.1) (u s) = F.map (toInput g s.2) w) →
      ∃ v : F.obj ⟨X, Z, f ≫ g, o⟩, F.map (toSecond f g o) v = w ∧
        ∀ s, F.map (toFirst f s.2) v = u s

variable {F} {G : Type 1} [CommMonoid G] [CompleteLattice G] [IsQuantale G]

/-- The functions of the inputs of an operation, carried to its output: they are pulled back to the
points over the operation, multiplied, and joined over the fibres of the map to the output. -/
def push (f : X ⟶ Y) (a : Functions F G X) : Functions F G Y := fun o y =>
  ⨆ w : {w : F.obj ⟨X, Y, f, o⟩ // F.map (toOutput f o) w = y},
    ∏ r : {r // positionMap π f r = some o}, a r.1 (F.map (toInput f r.2) w.1)

omit [IsQuantale G] in
theorem push_le_iff (f : X ⟶ Y) (a : Functions F G X) (b : Functions F G Y) :
    push f a ≤ b ↔ ∀ (o : Fin (π.obj Y).card) (w : F.obj ⟨X, Y, f, o⟩),
      ∏ r : {r // positionMap π f r = some o}, a r.1 (F.map (toInput f r.2) w) ≤
        b o (F.map (toOutput f o) w) :=
  ⟨fun h o w => (le_iSup_of_le ⟨w, rfl⟩ le_rfl).trans (h o _),
    fun h o _ => iSup_le fun ⟨w, hw⟩ => hw ▸ h o w⟩

theorem push_mono (f : X ⟶ Y) {a b : Functions F G X} (h : a ≤ b) : push f a ≤ push f b :=
  fun _ _ => iSup_mono fun _ => Finset.prod_le_prod' fun r _ => h r.1 _

omit [CompleteLattice G] [IsQuantale G] in
/-- The only input of a unit is its output. -/
theorem prod_unit {o : Fin (π.obj X).card} (a : Functions F G X) (w : F.obj (unitOperation o)) :
    ∏ r : {r // positionMap π (𝟙 X) r = some o}, a r.1 (F.map (toInput (𝟙 X) r.2) w) = a o w :=
  (prod_positionMap_id _).trans (congrArg (a o) (Functor.map_id_apply F _ w))

omit [IsQuantale G] in
theorem push_id (a : Functions F G X) : push (𝟙 X) a = a :=
  le_antisymm ((push_le_iff _ _ _).2 fun _ w => (prod_unit a w).le.trans_eq
    (congrArg (a _) (Functor.map_id_apply F _ w).symm)) fun _ w =>
      (prod_unit a w).ge.trans (le_iSup_of_le ⟨w, Functor.map_id_apply F _ w⟩ le_rfl)

theorem push_comp (hF : HasBaseChange F) (f : X ⟶ Y) (g : Y ⟶ Z) (a : Functions F G X) :
    push (f ≫ g) a = push g (push f a) := by
  have key {o : Fin (π.obj Z).card} (v : F.obj ⟨X, Z, f ≫ g, o⟩) :
      ∏ r : {r // positionMap π (f ≫ g) r = some o}, a r.1 (F.map (toInput (f ≫ g) r.2) v) =
        ∏ s : {s // positionMap π g s = some o}, ∏ r : {r // positionMap π f r = some s.1},
          a r.1 (F.map (toInput f r.2) (F.map (toFirst f s.2) v)) :=
    (prod_positionMap_comp f g o _).trans (Fintype.prod_congr _ _ fun s =>
      Fintype.prod_congr _ _ fun r => congrArg (a r.1) (map_toInput_comp s.2 r.2 v))
  refine le_antisymm ((push_le_iff _ _ _).2 fun o v => ?_) ((push_le_iff _ _ _).2 fun o w => ?_)
  · rw [key, map_toOutput_comp]
    refine le_trans (Finset.prod_le_prod' fun s _ => ?_) ((push_le_iff g _ _).1 le_rfl o _)
    rw [← map_toOutput_toFirst]
    exact (push_le_iff f _ _).1 le_rfl _ _
  · refine prod_iSup_le _ fun u => ?_
    obtain ⟨v, rfl, hv⟩ := hF f g o w (fun s => (u s).1) fun s => (u s).2
    refine Eq.trans_le ?_ (((push_le_iff (f ≫ g) a _).1 le_rfl o v).trans_eq
      (congrArg _ (map_toOutput_comp f g v)))
    rw [key]
    exact Fintype.prod_congr _ _ fun s => by rw [hv]

variable (G) in
/-- The functor of pulling back, multiplying and joining over the fibres. -/
def transport (hF : HasBaseChange F) : O ⥤ PartOrd.{1} where
  obj X := PartOrd.of (Functions F G X)
  map f := PartOrd.ofHom ⟨push f, fun _ _ h => push_mono f h⟩
  map_id _ := PartOrd.Hom.ext (OrderHom.ext _ _ (funext push_id))
  map_comp f g := PartOrd.Hom.ext (OrderHom.ext _ _ (funext (push_comp hF f g)))

/-! ### Simplices -/

section Simplices

variable {G : Type 1} {n : ℕ} {σ : ComposableArrows O n}

variable (σ) in
/-- The unit of a colour in a chain contains the unit of the colour. -/
def ofUnitPart (l : Fin (n + 1)) (r : Fin (π.obj (σ.obj l)).card) :
    (SubOperation.toOperation σ).obj (unitPart σ l r) ⟶ unitOperation r :=
  ⟨𝟙 _, 𝟙 _, (Category.id_comp _).trans ((Category.comp_id _).trans (σ.map_id l).symm),
    congrFun (positionMap_id π _) r⟩

/-- Functions on the points over the colours of the members of a chain, as functions at its
levels. -/
def levels (a : ∀ l, Functions F G (σ.obj l)) : LevelFunctions F G σ :=
  fun l r w => a l r (F.map (ofUnitPart σ l r) w)

theorem levels_unitHom (a : ∀ l, Functions F G (σ.obj l)) (l r w) :
    levels a l r (F.map (unitHom σ l r) w) = a l r w :=
  congrArg (a l r) ((Functor.map_comp_apply F (unitHom σ l r) _ w).symm.trans
    ((congrArg (F.map · w) (Operation.Hom.ext (Category.id_comp _) (Category.id_comp _))).trans
      (Functor.map_id_apply F _ w)))

theorem exists_levels (c : LevelFunctions F G σ) : ∃ a : ∀ l, Functions F G (σ.obj l),
    levels a = c := by
  refine ⟨fun l r w => c l r (F.map (unitHom σ l r) w), funext fun l => funext fun r => funext
    fun w => congrArg (c l r) ((Functor.map_comp_apply F _ (unitHom σ l r) w).symm.trans
      ((congrArg (F.map · w) (Operation.Hom.ext (Category.id_comp _) (Category.id_comp _))).trans
        (Functor.map_id_apply F _ w)))⟩

section

variable {x y : Point F σ} (g : x ⟶ y) {j : Fin y.1.leaves.card}
  {b : Fin (π.obj (σ.obj y.1.level)).card} (hb : y.1.leaves.orderEmbOfFin rfl j = b)

/-- A part contains the operations from its level to that of a smaller part. -/
def toStep : x.1 ⟶ ⟨x.1.level, x.1.level, y.1.level, le_rfl, g.1.level_le, b⟩ :=
  ⟨x.1.first_le, le_rfl, y.1.le_last.trans g.1.last_le, by
    rw [← SubOperation.map_map y.1.le_last g.1.last_le, positionMap_comp, ← hb,
      SubOperation.mem_leaves.1 (y.1.leaves.orderEmbOfFin_mem rfl j), Option.bind_some,
      g.1.map_root]⟩

/-- The point over the operation from one level to another. -/
def stepPoint : F.obj ⟨σ.obj x.1.level, σ.obj y.1.level, σ.map (homOfLE g.1.level_le), b⟩ :=
  F.map ((SubOperation.toOperation σ).map (toStep g hb)) x.2

variable [CommMonoid G] [PartialOrder G] [MulLeftMono G]

theorem spread_levels (a : ∀ l, Functions F G (σ.obj l)) :
    a y.1.level b (F.map (toOutput _ b) (stepPoint g hb)) =
      (spread (levels a) y : Fin y.1.leaves.card → G) j := by
  subst hb
  refine congrArg (a y.1.level _) ?_
  have hj := y.1.leaves.orderEmbOfFin_mem rfl j
  have hy : F.map ((SubOperation.toOperation σ).map g.1) x.2 = y.2 := g.2
  refine (Functor.map_comp_apply F ((SubOperation.toOperation σ).map (toStep g rfl)) _
    x.2).symm.trans (Eq.trans (congrArg (F.map · x.2) (Operation.Hom.ext ?_ ?_))
      ((Functor.map_comp_apply F _ ((SubOperation.toOperation σ).map (toLeaf y.1 hj) ≫
        ofUnitPart σ _ _) x.2).trans ((congrArg (F.map _) hy).trans
          (Functor.map_comp_apply F _ _ y.2))))
  · exact (SubOperation.map_map _ _).trans
      ((congrArg (σ.map (homOfLE g.1.first_le) ≫ ·) (Category.comp_id _)).trans
        (SubOperation.map_map _ _)).symm
  · exact (Category.id_comp _).trans
      ((congrArg (· ≫ σ.map (homOfLE g.1.last_le)) (Category.id_comp _)).trans
        (SubOperation.map_map _ _)).symm

theorem map_spread_levels (a : ∀ l, Functions F G (σ.obj l)) :
    ∏ r : {r // positionMap π (σ.map (homOfLE g.1.level_le)) r = some b},
      a x.1.level r.1 (F.map (toInput _ r.2) (stepPoint g hb)) =
        (monoidFunctor G).map ((positions F σ).map g) (spread (levels a) x) j := by
  subst hb
  have hx (i : Fin x.1.leaves.card) : SubOperation.leavesMap g.1 i = some j ↔
      positionMap π (σ.map (homOfLE g.1.level_le)) (x.1.leaves.orderEmbOfFin rfl i) =
        some (y.1.leaves.orderEmbOfFin rfl j) :=
    SubOperation.leavesMap_eq_some_iff g.1 i j
  change _ = ∏ i : Fin x.1.leaves.card with SubOperation.leavesMap g.1 i = some j,
    levels a _ _ (leafPoint x (x.1.leaves.orderEmbOfFin_mem rfl i))
  refine (Finset.prod_bij (fun i hi => ⟨x.1.leaves.orderEmbOfFin rfl i,
    (hx i).1 (Finset.mem_filter.1 hi).2⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ e => (x.1.leaves.orderEmbOfFin rfl).injective (by injection e))
    (fun r _ => ?_) fun i hi => ?_).symm
  · have hr := SubOperation.mem_leaves_of_map g.1 r.2 (y.1.leaves.orderEmbOfFin_mem rfl j)
    have e : x.1.leaves.orderEmbOfFin rfl ((x.1.leaves.orderIsoOfFin rfl).symm ⟨r.1, hr⟩) = r.1 :=
      congrArg Subtype.val ((x.1.leaves.orderIsoOfFin rfl).apply_symm_apply ⟨r.1, hr⟩)
    exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hx _).2 (e.symm ▸ r.2)⟩, Subtype.ext e⟩
  · refine congrArg (a x.1.level _) ?_
    refine (Functor.map_comp_apply F _ _ x.2).symm.trans (Eq.trans (congrArg (F.map · x.2)
      (Operation.Hom.ext ?_ ?_)) (Functor.map_comp_apply F
        ((SubOperation.toOperation σ).map (toStep g rfl)) (toInput _ _) x.2))
    · rfl
    · exact (Category.id_comp _).trans (SubOperation.map_map _ _).symm

end

variable [CommMonoid G] [PartialOrder G] [MulLeftMono G]

/-- Functions on the points over the colours of the members of a chain form a simplex just when
between any two members the product of the functions of the inputs is at most the function of the
output. -/
theorem isTuple_levels_iff {a : ∀ l, Functions F G (σ.obj l)} :
    IsTuple (spread (levels a)) ↔ ∀ {l l'} (h : l ≤ l') (o : Fin (π.obj (σ.obj l')).card)
      (w : F.obj ⟨σ.obj l, σ.obj l', σ.map (homOfLE h), o⟩),
      ∏ r : {r // positionMap π (σ.map (homOfLE h)) r = some o}, a l r.1 (F.map (toInput _ r.2) w) ≤
        a l' o (F.map (toOutput _ o) w) := by
  refine ⟨fun hv {l l'} h o w => ?_, fun h => isTuple_spread fun {x y} g _ (j : Fin _) => ?_⟩
  · let k : (⟨l, l, l', le_rfl, h, o⟩ : SubOperation π σ) ⟶ unitPart σ l' o :=
      ⟨h, h, le_rfl, (congrFun (congrArg (positionMap π) (σ.map_id l')) o).trans
        (congrFun (positionMap_id π _) o)⟩
    let x : Point F σ := ⟨⟨l, l, l', le_rfl, h, o⟩, w⟩
    let g : x ⟶ (⟨unitPart σ l' o, F.map ((SubOperation.toOperation σ).map k) w⟩ : Point F σ) :=
      ⟨k, rfl⟩
    have hg := hv.le g (unitIndex σ l' o)
    have hw : stepPoint g (orderEmbOfFin_unitPart σ (unitIndex σ l' o)) = w :=
      (congrArg (F.map · w) ((SubOperation.toOperation σ).map_id _)).trans
        (Functor.map_id_apply F _ w)
    have h₁ := map_spread_levels g (orderEmbOfFin_unitPart σ (unitIndex σ l' o)) a
    have h₂ := spread_levels g (orderEmbOfFin_unitPart σ (unitIndex σ l' o)) a
    rw [hw] at h₁ h₂
    exact h₁.trans_le (hg.trans_eq h₂.symm)
  · exact (map_spread_levels g rfl a).symm.trans_le ((h g.1.level_le _ _).trans_eq
      (spread_levels g rfl a))

/-- A section is coCartesian along a map of points just when the values are multiplied along it. -/
theorem isCoCartesianEdge_toSection_iff {B : SSet.{1}} (β : nerve F.Elements ⟶ B)
    {v : ∀ x, (monoidFunctor G).obj ((positions F σ).obj x)} (hv : IsTuple v) {x y : Point F σ}
    (g : x ⟶ y) :
    IsCoCartesianEdge (coefficients G B) ((toSection β hv).app _ ((pointsIso F σ).hom.app _
      (ComposableArrows.mk₁ g : (nerve (Point F σ)) _⦋1⦌))) ↔
        (monoidFunctor G).map ((positions F σ).map g) (v x) = v y := by
  have h : ((toSection β hv).app (op ⦋1⦌) ((pointsIso F σ).hom.app (op ⦋1⦌)
      (ComposableArrows.mk₁ g))).2 = ComposableArrows.mk₁
        ((OrderedElements.liftFunctor _ (positions F σ) v hv.le).map g) := by
    have h₁ := congr(((pointsIso F σ).hom ≫ $(toSection_snd β hv)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ g))
    rw [Iso.hom_inv_id_assoc] at h₁
    exact h₁.trans (nerveMap_app_mk₁ _ _)
  rw [isCoCartesianEdge_whiskerLeft_iff, h]
  exact OrderedElements.isCoCartesianEdge_iff _ _

theorem restrictTuple_spread_levels (a : ∀ l, Functions F G (σ.obj l)) {m : ℕ}
    (τ : Fin (m + 1) →o Fin (n + 1)) :
    restrictTuple (spread (levels a)) τ =
      spread (σ := σ.whiskerLeft τ.monotone.functor) (levels fun l => a (τ l)) := by
  funext x (i : Fin x.1.leaves.card)
  rfl

end Simplices

/-! ### The family as ordered elements -/

variable (hF : HasBaseChange F) {B : SSet.{1}} (β : nerve F.Elements ⟶ B) {n : ℕ}

theorem isTuple_chain (x : ComposableArrows (OrderedElements (transport G hF)) n) :
    IsTuple (spread (levels (σ := x ⋙ OrderedElements.π _) fun l => (x.obj l).val)) :=
  isTuple_levels_iff.2 fun h o w => (push_le_iff _ _ _).1 (x.map (homOfLE h)).2 o w

omit [CompleteLattice G] [IsQuantale G] in
theorem toSection_congr [PartialOrder G] [MulLeftMono G] {σ : ComposableArrows O n}
    {v v' : ∀ x, (monoidFunctor G).obj ((positions F σ).obj x)} (hv : IsTuple v) (hv' : IsTuple v')
    (h : v = v') : toSection β hv = toSection β hv' := by
  subst h
  rfl

/-- The simplex of a chain of ordered elements. -/
def ofChain (x : ComposableArrows (OrderedElements (transport G hF)) n) :
    (correspondenceFamily (spaces F) β (coefficients G B)) _⦋n⦌ :=
  ⟨x ⋙ OrderedElements.π _, toSection β (isTuple_chain hF x),
    isCorrespondenceSection_toSection β (isTuple_chain hF x)⟩

theorem map_ofChain {m : ℕ} (x : ComposableArrows (OrderedElements (transport G hF)) n)
    (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (correspondenceFamily (spaces F) β (coefficients G B)).map θ.op (ofChain hF β x) =
      ofChain hF β (x.whiskerLeft θ.toOrderHom.monotone.functor) := by
  let σ : ComposableArrows O n := x ⋙ OrderedElements.π _
  have h : partPoints.restrict (spaces F) _ θ.toOrderHom ≫ toSection β (isTuple_chain hF x) =
      toSection β (isTuple_chain hF (x.whiskerLeft θ.toOrderHom.monotone.functor)) :=
    (restrict_toSection β (isTuple_chain hF x) θ.toOrderHom).trans
      (toSection_congr β _ _ (restrictTuple_spread_levels _ _))
  exact congrArg (fun s => (⟨σ.whiskerLeft θ.toOrderHom.monotone.functor, s⟩ :
    CorrespondenceSimplex (spaces F) β (coefficients G B) (op ⦋m⦌))) (Subtype.ext h)

theorem ofChain_injective : Function.Injective (ofChain (n := n) (G := G) hF β) := by
  intro x y h
  have h₁ : x ⋙ OrderedElements.π _ = y ⋙ OrderedElements.π _ := congrArg Sigma.fst h
  obtain ⟨a, ha, rfl⟩ := OrderedElements.exists_eq_liftFunctor _ _ x h₁
  obtain ⟨b, hb, hy⟩ := OrderedElements.exists_eq_liftFunctor _ _ y rfl
  clear h₁
  generalize y ⋙ OrderedElements.π _ = σ at *
  subst hy
  have h₁ := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  have h₂ := toSection_injective β (isTuple_chain hF (OrderedElements.liftFunctor _ σ a ha))
    (isTuple_chain hF (OrderedElements.liftFunctor _ σ b hb)) h₁
  have h₃ : levels (σ := σ) a = levels b := (levelFunctions_spread _).symm.trans
    ((congrArg levelFunctions h₂).trans (levelFunctions_spread _))
  obtain rfl : a = b := funext fun l => funext fun r => funext fun w =>
    (levels_unitHom (σ := σ) a l r w).symm.trans
      ((congrFun (congrFun (congrFun h₃ l) r) _).trans (levels_unitHom (σ := σ) b l r w))
  rfl

theorem ofChain_surjective : Function.Surjective (ofChain (n := n) (G := G) hF β) := by
  rintro ⟨σ, s, hs⟩
  obtain ⟨v, hv, rfl⟩ := exists_toSection β hs
  obtain ⟨a, ha⟩ := exists_levels (levelFunctions v)
  obtain rfl : spread (levels a) = v := (congrArg spread ha).trans (spread_levelFunctions hv)
  exact ⟨OrderedElements.liftFunctor (transport G hF) σ a fun g =>
    (push_le_iff _ _ _).2 (isTuple_levels_iff.1 hv (leOfHom g)), rfl⟩

/-- The map from the ordered elements to the family. -/
def ofElements : nerve (OrderedElements (transport G hF)) ⟶
    correspondenceFamily (spaces F) β (coefficients G B) where
  app d := ↾fun x : ComposableArrows (OrderedElements (transport G hF)) d.unop.len =>
    ofChain hF β x
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => (map_ofChain hF β x θ.unop).symm

instance : IsIso (ofElements (G := G) hF β) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun d => (isIso_iff_bijective _).2 ⟨ofChain_injective hF β, ofChain_surjective hF β⟩

/-- The family and the ordered elements, over the operators. -/
theorem isPullback_ofElements :
    IsPullback (ofElements (G := G) hF β) (nerveMap (OrderedElements.π (transport G hF)))
      (correspondenceFamily.proj (spaces F) β (coefficients G B)) (𝟙 _) :=
  IsPullback.of_horiz_isIso ⟨rfl⟩

theorem isPullback_inv_ofElements :
    IsPullback (inv (ofElements (G := G) hF β))
      (correspondenceFamily.proj (spaces F) β (coefficients G B))
      (nerveMap (OrderedElements.π (transport G hF))) (𝟙 _) :=
  IsPullback.of_horiz_isIso ⟨(IsIso.inv_comp_eq _).2 rfl⟩

include hF in
/-- With points that satisfy base change and coefficients that have joins, the family is a
coCartesian fibration. -/
theorem isCoCartesianFibration_proj :
    IsCoCartesianFibration (correspondenceFamily.proj (spaces F) β (coefficients G B)) :=
  .of_isPullback (isPullback_inv_ofElements hF β)
    (OrderedElements.isCoCartesianFibration_nerveMap_π _)

theorem object_eq_ofChain (a : Functions F G X) :
    object β a = ofChain hF β (ComposableArrows.mk₀ ⟨X, a⟩) := by
  have h : spread a.level = spread (levels (σ := ComposableArrows.mk₀ X) fun _ => a) :=
    congrArg spread (funext fun _ => funext fun r => funext fun w =>
      congrArg (a r) (Functor.map_id_apply F _ w).symm)
  exact congrArg (fun s => (⟨ComposableArrows.mk₀ X, s⟩ :
    CorrespondenceSimplex (spaces F) β (coefficients G B) (op ⦋0⦌)))
      (Subtype.ext (toSection_congr β a.isTuple (isTuple_chain hF (ComposableArrows.mk₀ ⟨X, a⟩)) h))

include hF in
/-- The coCartesian edges carry functions to their push-forward. -/
theorem isCoCartesianEdge_iff {f : X ⟶ Y} {a : Functions F G X} {b : Functions F G Y}
    (e : SSet.Edge (object β a) (object β b))
    (he : (correspondenceFamily.proj (spaces F) β (coefficients G B)).app _ e.edge =
      ComposableArrows.mk₁ f) :
    IsCoCartesianEdge (correspondenceFamily.proj (spaces F) β (coefficients G B)) e.edge ↔
      push f a = b := by
  obtain ⟨x, hx⟩ := ofChain_surjective hF β e.edge
  obtain ⟨p, q, φ, rfl⟩ := ComposableArrows.mk₁_surjective x
  have h₁ : (correspondenceFamily (spaces F) β (coefficients G B)).δ 1
      (ofChain hF β (ComposableArrows.mk₁ φ)) = ofChain hF β (ComposableArrows.mk₀ p) :=
    (map_ofChain hF β (ComposableArrows.mk₁ φ) (SimplexCategory.δ 1)).trans
      (congrArg (ofChain hF β) (ComposableArrows.ext₀ rfl))
  have h₀ : (correspondenceFamily (spaces F) β (coefficients G B)).δ 0
      (ofChain hF β (ComposableArrows.mk₁ φ)) = ofChain hF β (ComposableArrows.mk₀ q) :=
    (map_ofChain hF β (ComposableArrows.mk₁ φ) (SimplexCategory.δ 0)).trans
      (congrArg (ofChain hF β) (ComposableArrows.ext₀ rfl))
  rw [hx] at h₁ h₀
  have hp := ofChain_injective hF β (h₁.symm.trans (e.src_eq.trans (object_eq_ofChain hF β a)))
  have hq := ofChain_injective hF β (h₀.symm.trans (e.tgt_eq.trans (object_eq_ofChain hF β b)))
  obtain rfl : p = ⟨X, a⟩ := congrArg (fun s : ComposableArrows _ 0 => s.obj 0) hp
  obtain rfl : q = ⟨Y, b⟩ := congrArg (fun s : ComposableArrows _ 0 => s.obj 0) hq
  have h : ComposableArrows.mk₁ φ.1 = ComposableArrows.mk₁ f :=
    (nerveMap_app_mk₁ (OrderedElements.π _) φ).symm.trans
      ((congrArg ((correspondenceFamily.proj _ _ _).app _) hx).trans he)
  obtain rfl : φ.1 = f := (Functor.congr_hom h (homOfLE (Fin.zero_le (1 : Fin 2)))).trans
    ((Category.id_comp _).trans (Category.comp_id f))
  rw [← hx]
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (OrderedElements.isCoCartesianEdge_iff _ φ)
  · exact .of_isPullback (isPullback_ofElements hF β) h
  · refine .of_isPullback (isPullback_inv_ofElements hF β) ?_
    have h₂ := congr($(IsIso.hom_inv_id (ofElements (G := G) hF β)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ φ))
    exact h₂.symm ▸ h

include hF in
/-- There is a coCartesian edge over an operator just from functions to their push-forward. -/
theorem exists_isCoCartesianEdge_iff (f : X ⟶ Y) (a : Functions F G X) (b : Functions F G Y) :
    (∃ e : SSet.Edge (object β a) (object β b),
      (correspondenceFamily.proj (spaces F) β (coefficients G B)).app _ e.edge =
        ComposableArrows.mk₁ f ∧
      IsCoCartesianEdge (correspondenceFamily.proj (spaces F) β (coefficients G B)) e.edge) ↔
        push f a = b := by
  refine ⟨fun ⟨e, he, h⟩ => (isCoCartesianEdge_iff hF β e he).1 h, ?_⟩
  rintro rfl
  obtain ⟨e, he⟩ := (exists_edge_iff β f a (push f a)).2 ((push_le_iff f a _).1 le_rfl)
  exact ⟨e, he, (isCoCartesianEdge_iff hF β e he).2 rfl⟩

/-! ### Convolution -/

section Convolution

omit F in
/-- An input of a part that is the image of an input comes from an input of the whole. -/
theorem mem_inputs {ρ ρ' : Operation π} (φ : ρ ⟶ ρ') {r : Fin (π.obj ρ.src).card}
    {r' : Fin (π.obj ρ'.src).card} (h : positionMap π ρ'.hom r' = some ρ'.root)
    (hr : positionMap π φ.pre r = some r') : positionMap π ρ.hom r = some ρ.root :=
  φ.fac ▸ positionMap_comp_eq_some (positionMap_comp_eq_some φ.map_root h) hr

variable (π) in
/-- The points of a commutative monoid: over an operation, the families indexed by its inputs. -/
def powers (M : Type) [CommMonoid M] : Operation π ⥤ Type where
  obj ρ := {r // positionMap π ρ.hom r = some ρ.root} → M
  map φ := ↾fun x s => ∏ r : {r // positionMap π φ.pre r = some s.1}, x ⟨r.1, mem_inputs φ s.2 r.2⟩
  map_id ρ := ConcreteCategory.hom_ext _ _ fun x => funext
    fun s : {s // positionMap π ρ.hom s = some ρ.root} =>
      prod_positionMap_id fun r => x ⟨r.1, mem_inputs (𝟙 ρ) s.2 r.2⟩
  map_comp {_ _ ρ} φ ψ := ConcreteCategory.hom_ext _ _ fun x => funext
    fun s : {s // positionMap π ρ.hom s = some ρ.root} =>
      prod_positionMap_comp φ.pre ψ.pre s.1 fun r => x ⟨r.1, mem_inputs (φ ≫ ψ) s.2 r.2⟩

theorem hasBaseChange_powers (M : Type) [CommMonoid M] : HasBaseChange (powers π M) := by
  intro X Y Z f g o (w : {s // positionMap π g s = some o} → M)
    (u : ∀ s : {s // positionMap π g s = some o}, {r // positionMap π f r = some s.1} → M) h
  have hr (r : {r // positionMap π (f ≫ g) r = some o}) :
      ∃ s : {s // positionMap π g s = some o}, positionMap π f r.1 = some s.1 := by
    obtain ⟨s, hs, hs'⟩ := Option.bind_eq_some_iff.1 ((positionMap_comp π f g r.1).symm.trans r.2)
    exact ⟨⟨s, hs'⟩, hs⟩
  choose s hs using hr
  have hu (s' : {s // positionMap π g s = some o}) (r : {r // positionMap π f r = some s'.1}) :
      u (s ⟨r.1, positionMap_comp_eq_some s'.2 r.2⟩) ⟨r.1, hs ⟨r.1, _⟩⟩ = u s' r := by
    have key {t} (e : t = s') (ht : positionMap π f r.1 = some t.1) : u t ⟨r.1, ht⟩ = u s' r := by
      subst e
      rfl
    exact key (Subtype.ext (Option.some_injective _ ((hs ⟨r.1, _⟩).symm.trans r.2))) _
  refine ⟨fun r => u (s r) ⟨r.1, hs r⟩, funext fun s' => ?_, fun s' => funext fun r => ?_⟩
  · have hs' := congrFun (positionMap_id π Y) s'.1
    exact (Fintype.prod_congr _ _ fun r => hu s' r).trans ((congrFun (h s') ⟨s'.1, hs'⟩).trans
      (prod_positionMap_id fun q => w ⟨q.1, mem_inputs (toInput g s'.2) hs' q.2⟩))
  · exact (prod_positionMap_id fun q => u (s ⟨q.1, mem_inputs (toFirst f s'.2) r.2 q.2⟩)
      ⟨q.1, hs ⟨q.1, _⟩⟩).trans (hu s' r)

/-- The value of a point over the unit of a colour. -/
abbrev valueAt {M : Type} [CommMonoid M] (r : Fin (π.obj X).card)
    (w : (powers π M).obj (unitOperation r)) : M :=
  (w : {s // positionMap π (𝟙 X) s = some r} → M) ⟨r, congrFun (positionMap_id π X) r⟩

theorem valueAt_injective {M : Type} [CommMonoid M] (r : Fin (π.obj X).card) :
    Function.Injective (valueAt (π := π) (M := M) r) := by
  refine fun w w' h => funext fun s : {s // positionMap π (𝟙 X) s = some r} => ?_
  obtain rfl : ⟨r, congrFun (positionMap_id π X) r⟩ = s := Subtype.ext
    (Option.some_injective _ (s.2.symm.trans (congrFun (positionMap_id π X) s.1)))
  exact h

theorem valueAt_toInput {M : Type} [CommMonoid M] {f : X ⟶ Y} {r : Fin (π.obj X).card}
    {o : Fin (π.obj Y).card} (h : positionMap π f r = some o)
    (v : {r // positionMap π f r = some o} → M) :
    valueAt r ((powers π M).map (toInput f h) v) = v ⟨r, h⟩ :=
  prod_positionMap_id fun q =>
    v ⟨q.1, mem_inputs (toInput f h) (congrFun (positionMap_id π X) r) q.2⟩

theorem valueAt_toOutput {M : Type} [CommMonoid M] (f : X ⟶ Y) (o : Fin (π.obj Y).card)
    (v : {r // positionMap π f r = some o} → M) :
    valueAt o ((powers π M).map (toOutput f o) v) = ∏ r, v r :=
  rfl

/-- The product of two elements, as an operator. -/
def multiply : FinPtd.of.{1} 2 ⟶ FinPtd.of 1 := fun _ => some 0

theorem prod_multiply {M : Type*} [CommMonoid M]
    (φ : {q // positionMap (𝟭 FinPtd.{1}) multiply q = some (0 : Fin 1)} → M) :
    ∏ q, φ q = φ ⟨(0 : Fin 2), rfl⟩ * φ ⟨(1 : Fin 2), rfl⟩ :=
  (Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun _ : Fin 2 => rfl) φ (fun q => φ ⟨q, rfl⟩)
    fun _ => rfl).trans (Fin.prod_univ_two _)

omit [IsQuantale G] in
/-- The push-forward along the product of a commutative monoid is the convolution. -/
theorem push_multiply {M : Type} [CommMonoid M] (a b : M → G) :
    push (F := powers (𝟭 FinPtd.{1}) M) multiply (fun r w => ![a, b] r (valueAt r w)) = fun r w =>
      ⨆ p : {p : M × M // p.1 * p.2 = valueAt r w}, a p.1.1 * b p.1.2 := by
  funext (r : Fin 1) w
  obtain rfl : r = 0 := Subsingleton.elim _ _
  have h₁ (v : {q // positionMap (𝟭 FinPtd.{1}) multiply q = some (0 : Fin 1)} → M) :
      ∏ q : {q // positionMap (𝟭 FinPtd.{1}) multiply q = some (0 : Fin 1)}, ![a, b] q.1
        (valueAt q.1 ((powers (𝟭 FinPtd.{1}) M).map (toInput multiply q.2) v)) =
          a (v ⟨(0 : Fin 2), rfl⟩) * b (v ⟨(1 : Fin 2), rfl⟩) :=
    (prod_multiply _).trans (congrArg₂ (· * ·) (congrArg a (valueAt_toInput _ v))
      (congrArg b (valueAt_toInput _ v)))
  refine le_antisymm (iSup_le fun ⟨v, hv⟩ => ?_) (iSup_le fun ⟨⟨x, y⟩, h⟩ => ?_)
  · subst hv
    refine (h₁ v).trans_le (le_iSup_of_le ⟨⟨v ⟨(0 : Fin 2), rfl⟩, v ⟨(1 : Fin 2), rfl⟩⟩, ?_⟩ le_rfl)
    exact ((valueAt_toOutput _ _ v).trans (prod_multiply v)).symm
  · refine le_iSup_of_le ⟨fun q => ![x, y] q.1, valueAt_injective _ ?_⟩ (h₁ fun q => ![x, y] q.1).ge
    exact (valueAt_toOutput _ _ _).trans ((prod_multiply _).trans h)

end Convolution

end InfinityCat.OrderedCorrespondence
