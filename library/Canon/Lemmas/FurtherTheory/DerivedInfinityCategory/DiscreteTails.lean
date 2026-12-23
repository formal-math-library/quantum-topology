import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.CorepresentedFamilies
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.SpanSlice

/-!
# Coproducts in a differential graded nerve

In the full subcategory of a differential graded nerve on a set of objects let a cocone on a
discrete diagram be universal.  The families of arrows out of the vertices of the diagram with a
common end are the same as the simplices out of the apex, so the diagram has an initial cocone as
soon as there is an initial one among these.

## Main results

* `FurtherTheory.DerivedInfinityCategory.exists_isIso_discreteSlice`: the isomorphism.
* `FurtherTheory.DerivedInfinityCategory.exists_isStronglyInitial_discrete`: the initial cocone.
-/

universe w v u t

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.DGNerve Limits

noncomputable section

namespace FurtherTheory.DerivedInfinityCategory

open EnrichedDGCategory Simplex

/-- A discrete simplicial set. -/
abbrev discreteSSet (J : Type t) : SSet.{t} :=
  ∐ fun _ : J => (Δ[0] : SSet.{t})

/-- A vertex of a discrete simplicial set. -/
def point {J : Type t} (j : J) : (discreteSSet J) _⦋0⦌ :=
  SSet.yonedaEquiv (Sigma.ι (fun _ : J => (Δ[0] : SSet.{t})) j)

/-- Every simplex of a discrete simplicial set is degenerate or a vertex. -/
theorem exists_map_point {J : Type t} {a : ℕ} (κ : (discreteSSet J) _⦋a⦌) :
    ∃ j, (discreteSSet J).map (X := op ⦋0⦌) (Y := op ⦋a⦌)
      (SimplexCategory.mkHom (OrderHom.const _ 0)).op (point j) = κ := by
  obtain ⟨⟨j⟩, x, hx⟩ := Types.jointly_surjective_of_isColimit (isColimitOfPreserves
    ((evaluation _ _).obj (op ⦋a⦌)) (coproductIsCoproduct fun _ : J => (Δ[0] : SSet.{t}))) κ
  refine ⟨j, Eq.trans ?_ hx⟩
  refine (NatTrans.naturality_apply (Sigma.ι (fun _ : J => (Δ[0] : SSet.{t})) j) _ _).symm.trans ?_
  exact congrArg ((Sigma.ι (fun _ : J => (Δ[0] : SSet.{t})) j).app (op ⦋a⦌))
    (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {P : Set C} {T : C}

variable (k C) in
/-- The simplices on joins with a given simplex on the right. -/
def joinFamilies (n : ℕ) : SSet.{max u v} where
  obj a := Simplex k C (a.unop.len + n + 1)
  map f := ↾fun x => x.map (joinHom f.unop.toOrderHom OrderHom.id)
  map_id _ := ConcreteCategory.hom_ext _ _ fun x =>
    (congrArg x.map (joinHom_id _ _)).trans (map_self x)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => congrArg x.map
    (joinHom_comp f.unop.toOrderHom OrderHom.id g.unop.toOrderHom OrderHom.id).symm

variable {J : Type (max u v)} {d : discreteSSet J ⟶ dgNerve k C} {c : TopCocone d T} {n : ℕ}

/-- The family on a discrete simplicial set with given values. -/
def discreteFamily (x : J → Simplex k C (0 + n + 1)) : discreteSSet J ⟶ joinFamilies k C n :=
  Sigma.desc fun j => SSet.yonedaEquiv.symm (x j)

/-- The value of the family at a vertex. -/
theorem discreteFamily_point (x : J → Simplex k C (0 + n + 1)) (j : J) :
    (discreteFamily x).app _ (point j) = x j := by
  rw [point, ← SSet.yonedaEquiv_comp, discreteFamily, Sigma.ι_desc]
  exact Equiv.apply_symm_apply _ _

/-- The value of the family at a simplex. -/
theorem discreteFamily_map (x : J → Simplex k C (0 + n + 1)) {a : ℕ} (j : J)
    (f : Fin (a + 1) →o Fin (0 + 1)) :
    (discreteFamily x).app (op ⦋a⦌) ((discreteSSet J).map (X := op ⦋0⦌) (Y := op ⦋a⦌)
      (SimplexCategory.mkHom f).op (point j)) = (x j).map (joinHom f OrderHom.id) :=
  (NatTrans.naturality_apply (discreteFamily x) _ _).trans
    (congrArg (Simplex.map · (joinHom f OrderHom.id)) (discreteFamily_point x j))

/-- **The tail of a family of simplices** over the vertices of a discrete diagram. -/
theorem exists_tail_of_family (hc : c.IsUniversal P) (s : Simplex k C n) (hs : ∀ j, s.obj j ∈ P)
    (x : J → Simplex k C (0 + n + 1)) (hl : ∀ j, (x j).map (joinLeft 0 n) = d.app _ (point j))
    (hr : ∀ j, (x j).map (joinRight 0 n) = s) :
    ∃ y : Simplex k C (n + 1), y.obj 0 = T ∧ y.map (Fin.succOrderEmb _).toOrderHom = s ∧
      ∀ j, IsThrough (c.simplex (point j)) y (x j) := by
  have hl' : ∀ a (κ : (discreteSSet J) _⦋a⦌), Simplex.map ((discreteFamily x).app (op ⦋a⦌) κ)
      (joinLeft a n) = d.app (op ⦋a⦌) κ := fun a κ => by
    obtain ⟨j, rfl⟩ := exists_map_point κ
    rw [discreteFamily_map, map_map, joinHom_comp_joinLeft, ← map_map, hl]
    exact (NatTrans.naturality_apply d (X := op ⦋0⦌) (Y := op ⦋a⦌)
      (SimplexCategory.mkHom (OrderHom.const _ 0)).op (point j)).symm
  have hr' : ∀ a (κ : (discreteSSet J) _⦋a⦌), Simplex.map ((discreteFamily x).app (op ⦋a⦌) κ)
      (joinRight a n) = s := fun a κ => by
    obtain ⟨j, rfl⟩ := exists_map_point κ
    rw [discreteFamily_map, map_map, joinHom_comp_joinRight, ← map_map, hr, map_self]
  obtain ⟨y, h₀, h₁, hy⟩ := hc.exists_tail s hs (fun a κ => (discreteFamily x).app (op ⦋a⦌) κ)
    hl' hr' fun f κ => NatTrans.naturality_apply (discreteFamily x) _ _
  refine ⟨y, h₀, h₁, fun j => ?_⟩
  have e := hy 0 (point j)
  rwa [discreteFamily_point] at e

/-- The tail of a family is unique. -/
theorem tail_of_family_unique (hc : c.IsUniversal P) {y y' : Simplex k C (n + 1)}
    (hy : y.obj 0 = T) (hy' : y'.obj 0 = T) (hP : ∀ j : Fin (n + 1), y.obj j.succ ∈ P)
    (e : y.map (Fin.succOrderEmb _).toOrderHom = y'.map (Fin.succOrderEmb _).toOrderHom)
    (x : J → Simplex k C (0 + n + 1)) (h : ∀ j, IsThrough (c.simplex (point j)) y (x j))
    (h' : ∀ j, IsThrough (c.simplex (point j)) y' (x j)) : y = y' := by
  have key : ∀ {y : Simplex k C (n + 1)}, (∀ j, IsThrough (c.simplex (point j)) y (x j)) →
      ∀ a (κ : (discreteSSet J) _⦋a⦌),
        IsThrough (c.simplex κ) y ((discreteFamily x).app (op ⦋a⦌) κ) := fun {y} h a κ => by
    obtain ⟨j, rfl⟩ := exists_map_point κ
    rw [discreteFamily_map, ← c.map_extendLast]
    have e := (h j).map (OrderHom.const (Fin (a + 1)) 0) OrderHom.id
    rwa [extendFirst_id, map_self] at e
  exact hc.eq_of_isThrough hy hy' e hP _ (key h) (key h')

section Point

variable {Y : (dgNerve k C).Subcomplex} {a : (Y : SSet.{max u v}) _⦋0⦌} {m : ℕ}

/-- The simplex of an arrow out of a vertex, as a simplex of a join. -/
def pointSimplex (s : (underVertex a) _⦋n⦌) : Simplex k C (0 + n + 1) :=
  Simplex.map s.1.1 (restHom n)

/-- The first vertex of the simplex of an arrow out of a vertex. -/
theorem pointSimplex_left (s : (underVertex a) _⦋n⦌) : (pointSimplex s).map (joinLeft 0 n) = a.1 := by
  refine Eq.trans ?_ (congrArg Subtype.val s.2)
  exact congrArg (Simplex.map s.1.1) (a₁ := (restHom n).comp (joinLeft 0 n))
    (a₂ := (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).toOrderHom)
    (OrderHom.ext _ _ (funext fun i => by obtain rfl := Fin.fin_one_eq_zero i; rfl))

/-- The rest of the simplex of an arrow out of a vertex. -/
theorem pointSimplex_right (s : (underVertex a) _⦋n⦌) :
    (pointSimplex s).map (joinRight 0 n) = ((underVertex.forget a).app _ s).1 :=
  congrArg (Simplex.map s.1.1) (a₁ := (restHom n).comp (joinRight 0 n))
    (a₂ := (underVertex.tailFace ⦋n⦌).toOrderHom)
    (OrderHom.ext _ _ (funext fun j => Fin.ext (show 0 + 1 + (j : ℕ) = j + 1 by omega)))

/-- An arrow out of a vertex is determined by its simplex. -/
theorem pointSimplex_injective {s s' : (underVertex a) _⦋n⦌} (h : pointSimplex s = pointSimplex s') :
    s = s' :=
  Subtype.ext (Subtype.ext (map_restHom_injective h))

/-- Restriction of an arrow out of a vertex restricts its simplex. -/
theorem pointSimplex_map (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (s : (underVertex a) _⦋n⦌) :
    pointSimplex ((underVertex a).map θ.op s) =
      (pointSimplex s).map (joinHom OrderHom.id θ.toOrderHom) := by
  refine congrArg (Simplex.map s.1.1) (a₁ := (underVertex.cons θ).toOrderHom.comp (restHom m))
    (a₂ := (restHom n).comp (joinHom OrderHom.id θ.toOrderHom))
    (OrderHom.ext _ _ (funext fun i => ?_))
  rcases Nat.lt_or_ge (i : ℕ) (0 + 1) with hi | hi
  · obtain ⟨j, rfl⟩ : ∃ j, joinLeft 0 m j = i := ⟨⟨i, hi⟩, rfl⟩
    refine Eq.trans ?_ (congrArg (restHom n) (joinHom_joinLeft OrderHom.id θ.toOrderHom j)).symm
    obtain rfl := Fin.fin_one_eq_zero j
    rfl
  · obtain ⟨j, rfl⟩ : ∃ j, joinRight 0 m j = i :=
      ⟨⟨i - (0 + 1), by omega⟩, Fin.ext (Nat.add_sub_cancel' hi)⟩
    refine Eq.trans ?_ (congrArg (restHom n) (joinHom_joinRight OrderHom.id θ.toOrderHom j)).symm
    have e : restHom m (joinRight 0 m j) = j.succ := Fin.ext (show 0 + 1 + (j : ℕ) = j + 1 by omega)
    show (underVertex.cons θ).toOrderHom (restHom m (joinRight 0 m j)) = _
    rw [e]
    exact Fin.ext (show (θ.toOrderHom j : ℕ) + 1 = 0 + 1 + (θ.toOrderHom j : ℕ) by omega)

/-- A simplex with the given first vertex is that of an arrow out of the vertex. -/
theorem exists_pointSimplex (x : Simplex k C (0 + n + 1)) (hx : x.map (joinLeft 0 n) = a.1)
    (hY : x.map (restInv n) ∈ Y.obj (op ⦋n + 1⦌)) :
    ∃ s : (underVertex a) _⦋n⦌, pointSimplex s = x := by
  refine ⟨⟨⟨x.map (restInv n), hY⟩, Subtype.ext (Eq.trans ?_ hx)⟩, ?_⟩
  · exact congrArg x.map (a₁ := (restInv n).comp (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).toOrderHom)
      (a₂ := joinLeft 0 n)
      (OrderHom.ext _ _ (funext fun i => by obtain rfl := Fin.fin_one_eq_zero i; rfl))
  · exact (congrArg x.map (a₁ := (restInv n).comp (restHom n)) (a₂ := OrderHom.id)
      (OrderHom.ext _ _ (funext fun i => rfl))).trans (map_self x)

end Point

section Slice

variable (d : discreteSSet J ⟶ (objectsIn k P : SSet.{max u v}))

/-- The families of arrows out of the vertices of a discrete diagram with a common end. -/
abbrev discreteSlice : SSet.{max u v} :=
  widePullback (objectsIn k P : SSet.{max u v}) (fun j => underVertex (d.app _ (point j)))
    fun j => underVertex.forget (d.app _ (point j))

/-- A member of a family of arrows with a common end. -/
abbrev discreteSlice.leg (j : J) : discreteSlice d ⟶ underVertex (d.app _ (point j)) :=
  WidePullback.π _ j

/-- The common end of a family of arrows. -/
abbrev discreteSlice.base : discreteSlice d ⟶ (objectsIn k P : SSet.{max u v}) :=
  WidePullback.base _

variable {d} {c : TopCocone (d ≫ (objectsIn k P).ι) T}

/-- The legs end in the common end. -/
theorem discreteSlice.forget_leg {n : ℕ} (x : (discreteSlice d) _⦋n⦌) (j : J) :
    (underVertex.forget _).app _ ((discreteSlice.leg d j).app _ x) =
      (discreteSlice.base d).app _ x :=
  congrArg (fun φ : discreteSlice d ⟶ _ => φ.app _ x) (WidePullback.π_arrow _ j)

/-- **Families of arrows with a common end are read from simplices out of a universal apex.** -/
theorem exists_isIso_discreteSlice (hc : c.IsUniversal P) :
    ∃ φ : discreteSlice d ⟶ apexSlice k P T, IsIso φ ∧ ∀ n (x : (discreteSlice d) _⦋n⦌),
      Simplex.map (φ.app _ x).1 (Fin.succOrderEmb _).toOrderHom =
          ((discreteSlice.base d).app _ x).1 ∧
        ∀ j, IsThrough (c.simplex (point j)) (φ.app _ x).1
          (pointSimplex ((discreteSlice.leg d j).app _ x)) := by
  refine exists_isIso_of_relation (W := discreteSlice d) (U := apexSlice k P T) (fun n x y =>
    Simplex.map y.1 (Fin.succOrderEmb _).toOrderHom = ((discreteSlice.base d).app _ x).1 ∧
      ∀ j, IsThrough (c.simplex (point j)) y.1
        (pointSimplex ((discreteSlice.leg d j).app _ x))) ?_ ?_ ?_ ?_ ?_
  · rintro m n θ x y ⟨h₀, h⟩
    refine ⟨?_, fun j => ?_⟩
    · rw [NatTrans.naturality_apply]
      exact congrArg (Simplex.map · θ.toOrderHom) h₀
    · rw [NatTrans.naturality_apply, pointSimplex_map]
      exact isThrough_map_right (h j) θ.toOrderHom
  · intro n x
    have hs := (mem_objectsIn_iff _).1 ((discreteSlice.base d).app _ x).2
    obtain ⟨y, h₀, h₁, hy⟩ := exists_tail_of_family hc ((discreteSlice.base d).app _ x).1 hs
      (fun j => pointSimplex ((discreteSlice.leg d j).app _ x)) (fun j => pointSimplex_left _)
      fun j => by rw [pointSimplex_right, discreteSlice.forget_leg]
    refine ⟨⟨y, h₀, fun j => ?_⟩, h₁, hy⟩
    have e := hs j
    rw [← h₁] at e
    exact e
  · rintro n x y y' ⟨h₀, h⟩ ⟨h₀', h'⟩
    exact Subtype.ext (tail_of_family_unique hc y.2.1 y'.2.1 y.2.2 (h₀.trans h₀'.symm) _ h h')
  · intro n y
    have hl : ∀ j, (c.simplex (point j)).obj (Fin.last (0 + 1)) = Simplex.obj y.1 0 := fun j =>
      (c.last (point j)).trans y.2.1.symm
    choose z hz using fun j => exists_isThrough (c.simplex (point j)) y.1 (hl j)
    let b : (objectsIn k P : SSet.{max u v}) _⦋n⦌ :=
      ⟨Simplex.map y.1 (Fin.succOrderEmb _).toOrderHom, (mem_objectsIn_iff _).2 y.2.2⟩
    have hz₀ : ∀ j, (z j).map (joinLeft 0 n) = (d.app _ (point j)).1 := fun j =>
      (hz j).map_left.trans (c.map_castSucc _)
    choose s hs using fun j => exists_pointSimplex (a := d.app _ (point j)) (z j) (hz₀ j)
      ((mem_objectsIn_iff _).2 fun w => obj_mem_of_join (x := z j)
        (by rw [hz₀]; exact (mem_objectsIn_iff _).1 (d.app _ (point j)).2)
        (by rw [(hz j).map_right]; exact y.2.2) (restInv n w))
    have hsb : ∀ j, SSet.yonedaEquiv.symm (s j) ≫ underVertex.forget (d.app _ (point j)) =
        SSet.yonedaEquiv.symm b := fun j => by
      rw [SSet.yonedaEquiv_symm_comp]
      refine congrArg _ (Subtype.ext ?_)
      rw [← pointSimplex_right, hs]
      exact (hz j).map_right
    let f : Δ[n] ⟶ discreteSlice d :=
      WidePullback.lift (SSet.yonedaEquiv.symm b) (fun j => SSet.yonedaEquiv.symm (s j)) hsb
    refine ⟨SSet.yonedaEquiv f, ?_, fun j => ?_⟩
    · rw [← SSet.yonedaEquiv_comp, WidePullback.lift_base, Equiv.apply_symm_apply]
    · rw [← SSet.yonedaEquiv_comp, WidePullback.lift_π, Equiv.apply_symm_apply, hs]
      exact hz j
  · rintro n x x' y ⟨h₀, h⟩ ⟨h₀', h'⟩
    refine SSet.yonedaEquiv.symm.injective (WidePullback.hom_ext _ _ _ (fun j => ?_) ?_)
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      exact congrArg _ (pointSimplex_injective ((h j).unique (h' j)))
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      exact congrArg _ (Subtype.ext (h₀.symm.trans h₀'))

/-- **Discrete diagrams with a universal apex.**  An initial simplex out of the apex gives an
initial cocone. -/
theorem exists_isStronglyInitial_discrete [Quasicategory (objectsIn k P : SSet.{max u v})]
    (hc : c.IsUniversal P) {y : (apexSlice k P T) _⦋0⦌} (hy : IsStronglyInitial y) :
    ∃ c : (altSlice d) _⦋0⦌, IsStronglyInitial c := by
  obtain ⟨φ, hφ, -⟩ := exists_isIso_discreteSlice hc
  obtain ⟨x, rfl⟩ := ((isIso_iff_bijective (φ.app (op ⦋0⦌))).1 inferInstance).2 y
  refine exists_isStronglyInitial_coproduct d (fun j => underVertex.leftFibrations_forget _)
    (fun j => underVertex.isStronglyInitial_idVertex _) (fun j => SSet.yonedaEquiv.injective ?_)
    ((isStronglyInitial_app_iff_of_isIso φ x).1 hy)
  rw [SSet.yonedaEquiv_const, underVertex.forget_idVertex, SSet.yonedaEquiv_comp]
  rfl

end Slice

end FurtherTheory.DerivedInfinityCategory
