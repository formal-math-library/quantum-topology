import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.SlicePushout
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.SpanTails

/-!
# The squares under a span and the arrows out of a universal apex

In the full subcategory of a differential graded nerve on a set of objects let a cocone on a span
be universal.  The squares with this span, with the simplices of their last corners, are the fibre
product of the arrows out of the two sides of the span, and they are the same as the simplices out
of the apex of the cocone.

## Main definitions and results

* `FurtherTheory.DerivedInfinityCategory.spanSlice`: the squares under a span.
* `FurtherTheory.DerivedInfinityCategory.exists_isIso_spanSlice`: the isomorphism.
-/

universe w v u t

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.DGNerve Limits

noncomputable section

namespace FurtherTheory.DerivedInfinityCategory

open EnrichedDGCategory Simplex

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {P : Set C} {T : C}

/-- The vertices of a join of an edge with a simplex, in one row. -/
def armHom (n : ℕ) : Fin (1 + n + 1 + 1) →o Fin (n + 1 + 1 + 1) :=
  ⟨fun i => ⟨i, by omega⟩, fun _ _ h => h⟩

/-- The vertices of a simplex, as those of a join of an edge with the rest. -/
def armInv (n : ℕ) : Fin (n + 1 + 1 + 1) →o Fin (1 + n + 1 + 1) :=
  ⟨fun i => ⟨i, by omega⟩, fun _ _ h => h⟩

/-- The edge of a span as an arrow out of its first corner. -/
def spanArrow {Y : SSet.{t}} (q : (squareSpan : SSet.{t}) ⟶ Y) (e : (squareSpan : SSet.{t}) _⦋1⦌)
    (he : (squareSpan : SSet.{t}).δ 1 e = spanVertex 0 0) :
    (underVertex (q.app _ (spanVertex 0 0))) _⦋0⦌ :=
  ⟨q.app _ e, by
    refine (NatTrans.naturality_apply q _ _).symm.trans (congrArg (q.app _) (Eq.trans ?_ he))
    exact congrArg (fun f => (squareSpan : SSet.{t}).map f e)
      (Quiver.Hom.unop_inj (by ext i : 3; fin_cases i; rfl))⟩

variable {q : (squareSpan : SSet.{max u v}) ⟶ (objectsIn k P : SSet.{max u v})}

/-- The simplex of an arrow out of an edge, as a simplex of a join. -/
def armSimplex {Y : (dgNerve k C).Subcomplex} {a : (Y : SSet.{max u v}) _⦋0⦌}
    {f : (underVertex a) _⦋0⦌} {n : ℕ} (s : (underVertex f) _⦋n⦌) : Simplex k C (1 + n + 1) :=
  Simplex.map s.1.1.1 (armHom n)

section Arm

variable {Y : (dgNerve k C).Subcomplex} {a : (Y : SSet.{max u v}) _⦋0⦌} {f : (underVertex a) _⦋0⦌}
  {n m : ℕ}

/-- The first edge of the simplex of an arrow out of an edge. -/
theorem armSimplex_left (s : (underVertex f) _⦋n⦌) :
    (armSimplex s).map (joinLeft 1 n) = f.1.1 := by
  refine Eq.trans ?_ (congrArg (fun x => x.1.1) s.2)
  exact congrArg (Simplex.map s.1.1.1) (a₁ := (armHom n).comp (joinLeft 1 n))
    (a₂ := (underVertex.cons (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)).toOrderHom)
    (OrderHom.ext _ _ (funext (Fin.cases rfl fun i => by
      obtain rfl := Fin.fin_one_eq_zero i
      rfl)))

/-- An arrow out of an edge is determined by its simplex. -/
theorem armSimplex_injective {s s' : (underVertex f) _⦋n⦌} (h : armSimplex s = armSimplex s') :
    s = s' := by
  have e := congrArg (Simplex.map · (armInv n)) h
  have key : ∀ x : Simplex k C (n + 1 + 1), (x.map (armHom n)).map (armInv n) = x := fun x =>
    (congrArg x.map (OrderHom.ext _ _ (funext fun i => rfl))).trans (map_self x)
  exact Subtype.ext (Subtype.ext (Subtype.ext ((key _).symm.trans (e.trans (key _)))))

/-- Restriction of an arrow out of an edge restricts its simplex. -/
theorem armSimplex_map (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (s : (underVertex f) _⦋n⦌) :
    armSimplex ((underVertex f).map θ.op s) =
      (armSimplex s).map (joinHom OrderHom.id θ.toOrderHom) := by
  refine congrArg (Simplex.map s.1.1.1)
    (a₁ := (underVertex.cons (underVertex.cons θ)).toOrderHom.comp (armHom m))
    (a₂ := (armHom n).comp (joinHom OrderHom.id θ.toOrderHom))
    (OrderHom.ext _ _ (funext fun i => ?_))
  rcases Nat.lt_or_ge (i : ℕ) (1 + 1) with hi | hi
  · obtain ⟨j, rfl⟩ : ∃ j, joinLeft 1 m j = i := ⟨⟨i, hi⟩, rfl⟩
    refine Eq.trans ?_ (congrArg (armHom n) (joinHom_joinLeft OrderHom.id θ.toOrderHom j)).symm
    fin_cases j <;> rfl
  · obtain ⟨j, rfl⟩ : ∃ j, joinRight 1 m j = i :=
      ⟨⟨i - (1 + 1), by omega⟩, Fin.ext (Nat.add_sub_cancel' hi)⟩
    refine Eq.trans ?_ (congrArg (armHom n) (joinHom_joinRight OrderHom.id θ.toOrderHom j)).symm
    have e : armHom m (joinRight 1 m j) = j.succ.succ := Fin.ext (show 1 + 1 + (j : ℕ) = j + 1 + 1 by omega)
    show (underVertex.cons (underVertex.cons θ)).toOrderHom (armHom m (joinRight 1 m j)) = _
    rw [e]
    exact Fin.ext (show (θ.toOrderHom j : ℕ) + 1 + 1 = 1 + 1 + (θ.toOrderHom j : ℕ) by omega)

/-- The arrow to the end of the rest, in one row. -/
def restHom (n : ℕ) : Fin (0 + n + 1 + 1) →o Fin (n + 1 + 1) :=
  ⟨fun i => ⟨i, by omega⟩, fun _ _ h => h⟩

/-- Leaving out the end of the edge. -/
theorem armSimplex_common (s : (underVertex f) _⦋n⦌) :
    (armSimplex s).map (joinHom (b := 0) (OrderHom.const _ 0) OrderHom.id) =
      Simplex.map ((underVertex.forget f).app _ s).1.1 (restHom n) := by
  refine congrArg (Simplex.map s.1.1.1)
    (a₁ := (armHom n).comp (joinHom (b := 0) (OrderHom.const _ 0) OrderHom.id))
    (a₂ := (underVertex.cons (underVertex.tailFace ⦋n⦌)).toOrderHom.comp (restHom n))
    (OrderHom.ext _ _ (funext fun i => ?_))
  rcases Nat.lt_or_ge (i : ℕ) (0 + 1) with hi | hi
  · obtain ⟨j, rfl⟩ : ∃ j, joinLeft 0 n j = i := ⟨⟨i, hi⟩, rfl⟩
    obtain rfl := Fin.fin_one_eq_zero j
    exact congrArg (armHom n) (joinHom_joinLeft _ _ _)
  · obtain ⟨j, rfl⟩ : ∃ j, joinRight 0 n j = i :=
      ⟨⟨i - (0 + 1), by omega⟩, Fin.ext (Nat.add_sub_cancel' hi)⟩
    refine (congrArg (armHom n) (joinHom_joinRight _ _ j)).trans ?_
    have e : restHom n (joinRight 0 n j) = j.succ := Fin.ext (show 0 + 1 + (j : ℕ) = j + 1 by omega)
    show _ = (underVertex.cons (underVertex.tailFace ⦋n⦌)).toOrderHom (restHom n (joinRight 0 n j))
    rw [e]
    exact Fin.ext (show 1 + 1 + (j : ℕ) = (j : ℕ) + 1 + 1 by omega)

/-- The rest. -/
theorem armSimplex_right (s : (underVertex f) _⦋n⦌) :
    (armSimplex s).map (joinRight 1 n) =
      ((underVertex.forget a).app _ ((underVertex.forget f).app _ s)).1 := by
  refine congrArg (Simplex.map s.1.1.1)
    (a₁ := (armHom n).comp (joinRight 1 n))
    (a₂ := (underVertex.cons (underVertex.tailFace ⦋n⦌)).toOrderHom.comp
      (underVertex.tailFace ⦋n⦌).toOrderHom) (OrderHom.ext _ _ (funext fun j => ?_))
  exact Fin.ext (show 1 + 1 + (j : ℕ) = (j : ℕ) + 1 + 1 by omega)

/-- A simplex with the given first edge is that of an arrow out of the edge. -/
theorem exists_armSimplex (x : Simplex k C (1 + n + 1)) (hx : x.map (joinLeft 1 n) = f.1.1)
    (hY : x.map (armInv n) ∈ Y.obj (op ⦋n + 1 + 1⦌)) :
    ∃ s : (underVertex f) _⦋n⦌, armSimplex s = x := by
  have h₂ : (x.map (armInv n)).map
      (underVertex.cons (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)).toOrderHom = f.1.1 := by
    refine Eq.trans ?_ hx
    exact congrArg x.map (a₁ := (armInv n).comp
        (underVertex.cons (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)).toOrderHom)
      (a₂ := joinLeft 1 n) (OrderHom.ext _ _ (funext (Fin.cases rfl fun i => by
        obtain rfl := Fin.fin_one_eq_zero i
        rfl)))
  have h₁ : (x.map (armInv n)).map (SimplexCategory.const ⦋0⦌ ⦋n + 1 + 1⦌ 0).toOrderHom = a.1 :=
    (congrArg (Simplex.map · (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom) h₂).trans
      (congrArg Subtype.val f.2)
  refine ⟨⟨⟨⟨x.map (armInv n), hY⟩, Subtype.ext h₁⟩, Subtype.ext (Subtype.ext h₂)⟩, ?_⟩
  exact (congrArg x.map (a₁ := (armInv n).comp (armHom n)) (a₂ := OrderHom.id)
    (OrderHom.ext _ _ (funext fun i => rfl))).trans (map_self x)

end Arm

variable {c : TopCocone (q ≫ (objectsIn k P).ι) T}

/-- The side of the span below its first corner, as an arrow. -/
abbrev lowerArrow {Y : SSet.{t}} (q : (squareSpan : SSet.{t}) ⟶ Y) :
    (underVertex (q.app _ (spanVertex 0 0))) _⦋0⦌ :=
  spanArrow q spanEdge₂ (squareSpan_ext fun l => by
    obtain rfl := Fin.fin_one_eq_zero l
    exact ⟨rfl, rfl⟩)

/-- The side of the span to the right of its first corner, as an arrow. -/
abbrev upperArrow {Y : SSet.{t}} (q : (squareSpan : SSet.{t}) ⟶ Y) :
    (underVertex (q.app _ (spanVertex 0 0))) _⦋0⦌ :=
  spanArrow q spanEdge₁ (squareSpan_ext fun l => by
    obtain rfl := Fin.fin_one_eq_zero l
    exact ⟨rfl, rfl⟩)

/-- The squares under the span, with the simplices of their last corners. -/
abbrev spanSlice {Y : SSet.{t}} (q : (squareSpan : SSet.{t}) ⟶ Y) : SSet.{t} :=
  pullback (underVertex.forget (lowerArrow q)) (underVertex.forget (upperArrow q))

/-- The part over the lower side. -/
abbrev spanSlice.lower {Y : SSet.{t}} (q : (squareSpan : SSet.{t}) ⟶ Y) :
    spanSlice q ⟶ underVertex (lowerArrow q) :=
  pullback.fst _ _

/-- The part over the upper side. -/
abbrev spanSlice.upper {Y : SSet.{t}} (q : (squareSpan : SSet.{t}) ⟶ Y) :
    spanSlice q ⟶ underVertex (upperArrow q) :=
  pullback.snd _ _

/-- The part of a simplex under the span over its lower side. -/
abbrev lowerPart {n : ℕ} (x : (spanSlice q) _⦋n⦌) : Simplex k C (1 + n + 1) :=
  armSimplex ((spanSlice.lower q).app _ x)

/-- The part of a simplex under the span over its upper side. -/
abbrev upperPart {n : ℕ} (x : (spanSlice q) _⦋n⦌) : Simplex k C (1 + n + 1) :=
  armSimplex ((spanSlice.upper q).app _ x)

/-- The two parts agree away from the sides. -/
theorem forget_lower_eq {n : ℕ} (x : (spanSlice q) _⦋n⦌) :
    (underVertex.forget (lowerArrow q)).app _ ((spanSlice.lower q).app _ x) =
      (underVertex.forget (upperArrow q)).app _ ((spanSlice.upper q).app _ x) :=
  congrArg (fun φ : spanSlice q ⟶ _ => φ.app _ x) pullback.condition

/-- The two parts form a pair. -/
theorem spanPair_parts {n : ℕ} (x : (spanSlice q) _⦋n⦌) :
    SpanPair (q ≫ (objectsIn k P).ι) n (upperPart x) (lowerPart x) := by
  refine ⟨armSimplex_left ((spanSlice.upper q).app _ x),
    armSimplex_left ((spanSlice.lower q).app _ x), ?_⟩
  rw [armSimplex_common, armSimplex_common, forget_lower_eq]

/-- Restriction of a simplex under the span restricts its upper part. -/
theorem upperPart_map {m n : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (x : (spanSlice q) _⦋n⦌) :
    upperPart ((spanSlice q).map θ.op x) =
      (upperPart x).map (joinHom OrderHom.id θ.toOrderHom) :=
  (congrArg armSimplex (NatTrans.naturality_apply (spanSlice.upper q) θ.op x)).trans
    (armSimplex_map θ _)

/-- Restriction of a simplex under the span restricts its lower part. -/
theorem lowerPart_map {m n : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (x : (spanSlice q) _⦋n⦌) :
    lowerPart ((spanSlice q).map θ.op x) =
      (lowerPart x).map (joinHom OrderHom.id θ.toOrderHom) :=
  (congrArg armSimplex (NatTrans.naturality_apply (spanSlice.lower q) θ.op x)).trans
    (armSimplex_map θ _)

/-- Simplices read through a cocone restrict along maps of their last vertices. -/
theorem isThrough_map_right {K : SSet.{max u v}} {p : K ⟶ dgNerve k C} {c : TopCocone p T}
    {a m n : ℕ} {κ : K _⦋a⦌} {y : Simplex k C (n + 1)} {z : Simplex k C (a + n + 1)}
    (h : IsThrough (c.simplex κ) y z) (θ : Fin (m + 1) →o Fin (n + 1)) :
    IsThrough (c.simplex κ) (y.map (extendFirst θ)) (z.map (joinHom OrderHom.id θ)) := by
  have e := h.map OrderHom.id θ
  rw [c.map_extendLast] at e
  convert e
  exact (ConcreteCategory.congr_hom (K.map_id (op ⦋a⦌)) κ).symm

/-- The row of a join of a vertex with a simplex, in the other direction. -/
def restInv (n : ℕ) : Fin (n + 1 + 1) →o Fin (0 + n + 1 + 1) :=
  ⟨fun i => ⟨i, by omega⟩, fun _ _ h => h⟩

/-- A simplex is determined by its vertices in a row. -/
theorem map_restHom_injective {n : ℕ} {x y : Simplex k C (n + 1)}
    (h : x.map (restHom n) = y.map (restHom n)) : x = y := by
  have key : ∀ x : Simplex k C (n + 1), (x.map (restHom n)).map (restInv n) = x := fun x =>
    (congrArg x.map (OrderHom.ext _ _ (funext fun i => rfl))).trans (map_self x)
  exact (key x).symm.trans ((congrArg (Simplex.map · (restInv n)) h).trans (key y))

/-- The vertices of a join are those of its two parts. -/
theorem obj_mem_of_join {a n : ℕ} {x : Simplex k C (a + n + 1)}
    (hl : ∀ i, (x.map (joinLeft a n)).obj i ∈ P) (hr : ∀ j, (x.map (joinRight a n)).obj j ∈ P)
    (z : Fin (a + n + 1 + 1)) : x.obj z ∈ P := by
  rcases Nat.lt_or_ge (z : ℕ) (a + 1) with hz | hz
  · obtain ⟨w, rfl⟩ : ∃ w, joinLeft a n w = z := ⟨⟨z, hz⟩, rfl⟩
    exact hl w
  · obtain ⟨w, rfl⟩ : ∃ w, joinRight a n w = z :=
      ⟨⟨z - (a + 1), by omega⟩, Fin.ext (Nat.add_sub_cancel' hz)⟩
    exact hr w

/-- **Simplices under a span are read from simplices out of a universal apex.** -/
theorem exists_isIso_spanSlice (hc : c.IsUniversal P) :
    ∃ φ : spanSlice q ⟶ apexSlice k P T, IsIso φ ∧ ∀ n (x : (spanSlice q) _⦋n⦌),
      Simplex.map (φ.app _ x).1 (Fin.succOrderEmb _).toOrderHom =
          (upperPart x).map (joinRight 1 n) ∧
        IsThrough (c.simplex spanEdge₁) (φ.app _ x).1 (upperPart x) ∧
        IsThrough (c.simplex spanEdge₂) (φ.app _ x).1 (lowerPart x) := by
  refine exists_isIso_of_relation (W := spanSlice q) (U := apexSlice k P T) (fun n x y =>
    Simplex.map y.1 (Fin.succOrderEmb _).toOrderHom = (upperPart x).map (joinRight 1 n) ∧
      IsThrough (c.simplex spanEdge₁) y.1 (upperPart x) ∧
      IsThrough (c.simplex spanEdge₂) y.1 (lowerPart x)) ?_ ?_ ?_ ?_ ?_
  · rintro m n θ x y ⟨h₀, h₁, h₂⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [upperPart_map, map_map, joinHom_comp_joinRight]
      exact congrArg (Simplex.map · θ.toOrderHom) h₀
    · rw [upperPart_map]
      exact isThrough_map_right h₁ θ.toOrderHom
    · rw [lowerPart_map]
      exact isThrough_map_right h₂ θ.toOrderHom
  · intro n x
    have hP : ∀ j, ((upperPart x).map (joinRight 1 n)).obj j ∈ P := by
      rw [armSimplex_right]
      exact (mem_objectsIn_iff _).1 (((underVertex.forget _).app _
        ((underVertex.forget _).app _ ((spanSlice.upper q).app _ x))).2)
    obtain ⟨y, h₀, h₁, hy₁, hy₂⟩ := (spanPair_parts x).exists_tail hc hP
    refine ⟨⟨y, h₀, fun j => ?_⟩, h₁, hy₁, hy₂⟩
    have e := hP j
    rw [← h₁] at e
    exact e
  · rintro n x y y' ⟨h₀, h₁, h₂⟩ ⟨h₀', h₁', h₂'⟩
    exact Subtype.ext ((spanPair_parts x).tail_unique hc y.2.1 y'.2.1 y.2.2 (h₀.trans h₀'.symm)
      h₁ h₂ h₁' h₂')
  · intro n y
    have hl : ∀ κ : (squareSpan : SSet.{max u v}) _⦋1⦌,
        (c.simplex κ).obj (Fin.last (1 + 1)) = Simplex.obj y.1 0 := fun κ =>
      (c.last κ).trans y.2.1.symm
    obtain ⟨x₁, h₁⟩ := exists_isThrough (c.simplex spanEdge₁) y.1 (hl _)
    obtain ⟨x₂, h₂⟩ := exists_isThrough (c.simplex spanEdge₂) y.1 (hl _)
    have hp := spanPair_of_isThrough h₁ h₂
    have hr : ∀ j, Simplex.obj (Simplex.map y.1 (Fin.succOrderEmb _).toOrderHom) j ∈ P := y.2.2
    obtain ⟨s₁, rfl⟩ := exists_armSimplex (f := upperArrow q) x₁ hp.left₁
      ((mem_objectsIn_iff _).2 fun w => obj_mem_of_join (x := x₁)
        (by rw [hp.left₁]; exact (mem_objectsIn_iff _).1 (q.app _ spanEdge₁).2)
        (by rw [h₁.map_right]; exact hr) (armInv n w))
    obtain ⟨s₂, rfl⟩ := exists_armSimplex (f := lowerArrow q) x₂ hp.left₂
      ((mem_objectsIn_iff _).2 fun w => obj_mem_of_join (x := x₂)
        (by rw [hp.left₂]; exact (mem_objectsIn_iff _).1 (q.app _ spanEdge₂).2)
        (by rw [h₂.map_right]; exact hr) (armInv n w))
    obtain ⟨x, hx₂, hx₁⟩ := exists_pullback_simplex (underVertex.forget (lowerArrow q))
      (underVertex.forget (upperArrow q)) (a := s₂) (b := s₁)
      (Subtype.ext (Subtype.ext (map_restHom_injective (by
        have e := hp.common
        rw [armSimplex_common, armSimplex_common] at e
        exact e.symm))))
    refine ⟨x, ?_, ?_, ?_⟩
    · rw [upperPart, hx₁]
      exact h₁.map_right.symm
    · rw [upperPart, hx₁]
      exact h₁
    · rw [lowerPart, hx₂]
      exact h₂
  · rintro n x x' y ⟨-, h₁, h₂⟩ ⟨-, h₁', h₂'⟩
    exact pullback_simplex_ext (armSimplex_injective (h₂.unique h₂'))
      (armSimplex_injective (h₁.unique h₁'))

end FurtherTheory.DerivedInfinityCategory
