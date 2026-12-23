import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.SpanSlice
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.SSet.NerveSquare

/-!
# Pushout squares in a differential graded nerve and their tails

In the full subcategory of a differential graded nerve on a set of objects let a cocone on a span
be universal.  A square with this span has a tail, a simplex from the apex to its last corner, and
it is a pushout square when the tail is initial among the simplices out of the apex.  If the apex
lies in the class, this is so when the tail is invertible.

## Main results

* `FurtherTheory.DerivedInfinityCategory.exists_tail_of_square`: the tail of a square.
* `FurtherTheory.DerivedInfinityCategory.exists_isPushoutSquare_of_isUniversal`: pushouts exist.
* `FurtherTheory.DerivedInfinityCategory.apexSlice.isStronglyInitial_of_isInvertibleEdge`.
-/

universe w v u t

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.DGNerve Limits

noncomputable section

namespace FurtherTheory.DerivedInfinityCategory

open EnrichedDGCategory Simplex

/-- A map out of the span is determined by its values on the two edges. -/
theorem squareSpan_hom_ext {Y : SSet.{t}} {f g : (squareSpan : SSet.{t}) ⟶ Y}
    (h₁ : f.app _ spanEdge₁ = g.app _ spanEdge₁) (h₂ : f.app _ spanEdge₂ = g.app _ spanEdge₂) :
    f = g := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun κ => ?_
  obtain ⟨⟨a⟩⟩ := d
  obtain hκ | hκ := SpanPair.coord_cases κ
  · have e : (squareSpan : SSet.{t}).map (SimplexCategory.mkHom (coord₂ κ.1)).op spanEdge₂ = κ :=
      squareSpan_ext fun l =>
        ⟨((by decide : ∀ i : Fin 2, ![0, 0] i = (0 : Fin 2)) _).trans (hκ l).symm,
          (by decide : ∀ i : Fin 2, ![0, 1] i = i) _⟩
    rw [← e]
    exact (NatTrans.naturality_apply f _ _).trans
      ((congrArg _ h₂).trans (NatTrans.naturality_apply g _ _).symm)
  · have e : (squareSpan : SSet.{t}).map (SimplexCategory.mkHom (coord₁ κ.1)).op spanEdge₁ = κ :=
      squareSpan_ext fun l =>
        ⟨(by decide : ∀ i : Fin 2, ![0, 1] i = i) _,
          ((by decide : ∀ i : Fin 2, ![0, 0] i = (0 : Fin 2)) _).trans (hκ l).symm⟩
    rw [← e]
    exact (NatTrans.naturality_apply f _ _).trans
      ((congrArg _ h₁).trans (NatTrans.naturality_apply g _ _).symm)

/-- The span of a square. -/
abbrev spanOf {Y : SSet.{t}} (z : (Δ[1] : SSet.{t}) ⊗ Δ[1] ⟶ Y) : (squareSpan : SSet.{t}) ⟶ Y :=
  squareSpan.ι ≫ z

/-- Restriction of a triangle of a square. -/
theorem map_square_eq {Y : SSet.{t}} (z : (Δ[1] : SSet.{t}) ⊗ Δ[1] ⟶ Y) {m n : ℕ}
    (f : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (x : ((Δ[1] : SSet.{t}) ⊗ Δ[1]) _⦋n⦌)
    (y : ((Δ[1] : SSet.{t}) ⊗ Δ[1]) _⦋m⦌)
    (h : ∀ l, coord₁ x (f.toOrderHom l) = coord₁ y l ∧ coord₂ x (f.toOrderHom l) = coord₂ y l) :
    Y.map f.op (z.app _ x) = z.app _ y := by
  refine (NatTrans.naturality_apply z f.op x).symm.trans (congrArg (z.app (op ⦋m⦌)) ?_)
  exact Prod.ext (SSet.stdSimplex.ext _ _ fun l => (h l).1)
    (SSet.stdSimplex.ext _ _ fun l => (h l).2)

/-- **A square is a vertex under its span.** -/
theorem exists_spanSlice_vertex {Y : SSet.{t}} {q : (squareSpan : SSet.{t}) ⟶ Y}
    (z : (Δ[1] : SSet.{t}) ⊗ Δ[1] ⟶ Y) (hz : spanOf z = q) :
    ∃ x : (spanSlice q) _⦋0⦌,
      ((spanSlice.lower q).app _ x).1.1 = z.app _ (unitSquareTriangle 0 1).simplex ∧
        ((spanSlice.upper q).app _ x).1.1 = z.app _ (unitSquareTriangle 1 0).simplex := by
  subst hz
  let a : (underVertex (lowerArrow (spanOf z))) _⦋0⦌ :=
    ⟨⟨z.app _ (unitSquareTriangle 0 1).simplex,
        map_square_eq z _ _ _ fun l => by fin_cases l; exact ⟨rfl, rfl⟩⟩,
      Subtype.ext (map_square_eq z _ _ _ fun l => by fin_cases l <;> exact ⟨rfl, rfl⟩)⟩
  let b : (underVertex (upperArrow (spanOf z))) _⦋0⦌ :=
    ⟨⟨z.app _ (unitSquareTriangle 1 0).simplex,
        map_square_eq z _ _ _ fun l => by fin_cases l; exact ⟨rfl, rfl⟩⟩,
      Subtype.ext (map_square_eq z _ _ _ fun l => by fin_cases l <;> exact ⟨rfl, rfl⟩)⟩
  obtain ⟨x, h₁, h₂⟩ := exists_pullback_simplex (underVertex.forget (lowerArrow (spanOf z)))
    (underVertex.forget (upperArrow (spanOf z))) (a := a) (b := b) (Subtype.ext (Eq.trans
      (map_square_eq z _ _ (unitSquareEdge 0 0 1 1).edge fun l => by
        fin_cases l <;> exact ⟨rfl, rfl⟩)
      (map_square_eq z _ _ (unitSquareEdge 0 0 1 1).edge fun l => by
        fin_cases l <;> exact ⟨rfl, rfl⟩).symm))
  exact ⟨x, congrArg (fun s => s.1.1) h₁, congrArg (fun s => s.1.1) h₂⟩

/-- A square whose vertex under its span is initial is a pushout square. -/
theorem isPushoutSquare_of_isStronglyInitial {Y : SSet.{t}} [Quasicategory Y]
    {q : (squareSpan : SSet.{t}) ⟶ Y} {x : (spanSlice q) _⦋0⦌} (hx : IsStronglyInitial x)
    {z : (Δ[1] : SSet.{t}) ⊗ Δ[1] ⟶ Y}
    (h₁ : ((spanSlice.lower q).app _ x).1.1 = z.app _ (unitSquareTriangle 0 1).simplex)
    (h₂ : ((spanSlice.upper q).app _ x).1.1 = z.app _ (unitSquareTriangle 1 0).simplex) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  obtain ⟨z', h₁', h₂', hz'⟩ := exists_isPushoutSquare hx
  exact (NerveSquare.isPushoutSquare_congr (τ₁ := (unitSquareTriangle 0 1).map z')
    (τ₂ := (unitSquareTriangle 1 0).map z') (σ₁ := (unitSquareTriangle 0 1).map z)
    (σ₂ := (unitSquareTriangle 1 0).map z) (h₁'.trans h₁) (h₂'.trans h₂)).2.2.1 hz'

/-- An initial vertex under a span is a pushout square with this span. -/
theorem exists_isPushoutSquare_of_isStronglyInitial {Y : SSet.{t}} [Quasicategory Y]
    {q : (squareSpan : SSet.{t}) ⟶ Y} {x : (spanSlice q) _⦋0⦌} (hx : IsStronglyInitial x) :
    ∃ z : (Δ[1] : SSet.{t}) ⊗ Δ[1] ⟶ Y, spanOf z = q ∧
      ((spanSlice.lower q).app _ x).1.1 = z.app _ (unitSquareTriangle 0 1).simplex ∧
      ((spanSlice.upper q).app _ x).1.1 = z.app _ (unitSquareTriangle 1 0).simplex ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  obtain ⟨z, h₁, h₂, hz⟩ := exists_isPushoutSquare hx
  refine ⟨z, squareSpan_hom_ext ?_ ?_, h₁.symm, h₂.symm, hz⟩
  · refine Eq.trans ?_ (congrArg Subtype.val ((spanSlice.upper q).app _ x).2)
    refine Eq.trans ?_ (congrArg (Y.map (underVertex.cons
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op) h₂)
    exact (map_square_eq z _ _ _ fun l => by fin_cases l <;> exact ⟨rfl, rfl⟩).symm
  · refine Eq.trans ?_ (congrArg Subtype.val ((spanSlice.lower q).app _ x).2)
    refine Eq.trans ?_ (congrArg (Y.map (underVertex.cons
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op) h₁)
    exact (map_square_eq z _ _ _ fun l => by fin_cases l <;> exact ⟨rfl, rfl⟩).symm

/-- An arrow out of a vertex is initial among them when it is invertible. -/
theorem isStronglyInitial_of_invertible {Y : SSet.{t}} [Quasicategory Y] {a : Y _⦋0⦌}
    {s : (underVertex a) _⦋0⦌} (hs : Y.IsInvertibleEdge s.1) : IsStronglyInitial s := by
  have hq := underVertex.leftFibrations_forget a
  have := hq.innerFibration
  have : Quasicategory (underVertex a) := quasicategory_of_innerFibration (underVertex.forget a)
  obtain ⟨I⟩ := hq.isInvertibleEdge_of_map (e := (unitEdge s).edge)
    (by rwa [show (underVertex.forget a).app _ (unitEdge s).edge = s.1 from forget_repeatFirst s])
  exact (underVertex.isStronglyInitial_idVertex a).of_invStruct
    (I.ofEq (hom' := unitEdge s) rfl)

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {P : Set C} {T : C}

/-- An edge out of an apex in the class, as a simplex out of the apex, is initial when it is
invertible. -/
theorem apexSlice.isStronglyInitial_of_isInvertibleEdge
    [Quasicategory (objectsIn k P : SSet.{max u v})] (hT : T ∈ P) (y : (apexSlice k P T) _⦋0⦌)
    (e : (objectsIn k P : SSet.{max u v}) _⦋1⦌) (he : e.1 = y.1)
    (h : SSet.IsInvertibleEdge (X := (objectsIn k P : SSet.{max u v})) e) :
    IsStronglyInitial y := by
  let a : (objectsIn k P : SSet.{max u v}) _⦋0⦌ :=
    (objectsIn k P : SSet.{max u v}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e
  have ha : Simplex.obj a.1 0 = T := (congrArg (fun x => Simplex.obj x 0) he).trans y.2.1
  obtain ⟨φ, hφ, h'⟩ : ∃ φ : underVertex a ⟶ apexSlice k P T, IsIso φ ∧
      ∀ n (s : (underVertex a) _⦋n⦌), s.1.1 = (φ.app _ s).1 := by
    refine exists_isIso_of_relation (W := underVertex a) (U := apexSlice k P T)
      (fun n s y => s.1.1 = y.1) (fun {m n} θ {x y} h => ?_)
      (fun n x => ?_) (fun n x y y' h h' => Subtype.ext (h.symm.trans h')) (fun n y => ?_)
      (fun n x x' y h h' => Subtype.ext (Subtype.ext (h.trans h'.symm)))
    · refine congrArg₂ Simplex.map h (OrderHom.ext _ _ (funext fun i => ?_))
      refine Fin.cases rfl (fun i => rfl) i
    · have h₀ : Simplex.obj x.1.1 0 = T :=
        (congrArg (fun s => Simplex.obj (Subtype.val s) 0) x.2).trans ha
      exact ⟨⟨x.1.1, h₀, fun j => (mem_objectsIn_iff _).1 x.1.2 j.succ⟩, rfl⟩
    · exact ⟨⟨⟨y.1, (mem_objectsIn_iff _).2 (Fin.cases (by rwa [y.2.1]) y.2.2)⟩,
        Subtype.ext (simplex_zero_ext (y.2.1.trans ha.symm))⟩, rfl⟩
  have hs := isStronglyInitial_of_invertible (a := a) (s := ⟨e, rfl⟩) h
  have := (isStronglyInitial_app_iff_of_isIso φ (⟨e, rfl⟩ : (underVertex a) _⦋0⦌)).2 hs
  rwa [show φ.app _ (⟨e, rfl⟩ : (underVertex a) _⦋0⦌) = y from
    Subtype.ext ((h' 0 _).symm.trans he)] at this

variable {q : (squareSpan : SSet.{max u v}) ⟶ (objectsIn k P : SSet.{max u v})}
  {c : TopCocone (q ≫ (objectsIn k P).ι) T}

/-- The simplex of an edge over an edge is the triangle. -/
theorem armSimplex_zero {Y : (dgNerve k C).Subcomplex} {a : (Y : SSet.{max u v}) _⦋0⦌}
    {f : (underVertex a) _⦋0⦌} (s : (underVertex f) _⦋0⦌) : armSimplex s = s.1.1.1 :=
  (congrArg (Simplex.map s.1.1.1) (OrderHom.ext _ _ (funext fun _ => rfl))).trans (map_self _)

/-- **The tail of a square.**  Under a universal apex a square has a tail, and it is a pushout
square when its tail is initial. -/
theorem exists_tail_of_square [Quasicategory (objectsIn k P : SSet.{max u v})]
    (hc : c.IsUniversal P) {z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ (objectsIn k P : SSet.{max u v})}
    (hz : spanOf z = q) :
    ∃ y : (apexSlice k P T) _⦋0⦌,
      IsThrough (c.simplex spanEdge₁) y.1 (z.app _ (unitSquareTriangle 1 0).simplex).1 ∧
      IsThrough (c.simplex spanEdge₂) y.1 (z.app _ (unitSquareTriangle 0 1).simplex).1 ∧
      (IsStronglyInitial y →
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) := by
  obtain ⟨φ, hφ, h⟩ := exists_isIso_spanSlice hc
  obtain ⟨x, h₁, h₂⟩ := exists_spanSlice_vertex z hz
  obtain ⟨-, e₁, e₂⟩ := h 0 x
  refine ⟨φ.app _ x, ?_, ?_, fun hy =>
    isPushoutSquare_of_isStronglyInitial ((isStronglyInitial_app_iff_of_isIso φ x).1 hy) h₁ h₂⟩
  · rw [← h₂, ← armSimplex_zero]
    exact e₁
  · rw [← h₁, ← armSimplex_zero]
    exact e₂

/-- **Pushout squares under a universal apex.**  An initial simplex out of the apex is the tail of
a pushout square. -/
theorem exists_isPushoutSquare_of_isUniversal [Quasicategory (objectsIn k P : SSet.{max u v})]
    (hc : c.IsUniversal P) {y : (apexSlice k P T) _⦋0⦌} (hy : IsStronglyInitial y) :
    ∃ z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ (objectsIn k P : SSet.{max u v}), spanOf z = q ∧
      IsThrough (c.simplex spanEdge₁) y.1 (z.app _ (unitSquareTriangle 1 0).simplex).1 ∧
      IsThrough (c.simplex spanEdge₂) y.1 (z.app _ (unitSquareTriangle 0 1).simplex).1 ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  obtain ⟨φ, hφ, h⟩ := exists_isIso_spanSlice hc
  obtain ⟨x, rfl⟩ := ((isIso_iff_bijective (φ.app (op ⦋0⦌))).1 inferInstance).2 y
  obtain ⟨z, hz, h₁, h₂, hpo⟩ := exists_isPushoutSquare_of_isStronglyInitial
    ((isStronglyInitial_app_iff_of_isIso φ x).1 hy)
  obtain ⟨-, e₁, e₂⟩ := h 0 x
  refine ⟨z, hz, ?_, ?_, hpo⟩
  · rw [← h₂, ← armSimplex_zero]
    exact e₁
  · rw [← h₁, ← armSimplex_zero]
    exact e₂

end FurtherTheory.DerivedInfinityCategory
