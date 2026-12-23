import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.SquareData
import Canon.Lemmas.InfinityCat.DerivedCategory.FilteredHomology.CoconeFiltration

/-!
# Universal square data and tails

A square gives a cocone on its span.  If morphisms out of the last corner of square data are the
families on the first corner, its two neighbours and the two cells, this cocone is universal.  A
second square with the same first sides then has a tail, a cycle between the last corners that
carries the first data to the second, and it is a pushout square when the edge of this cycle is
invertible.

## Main definitions and results

* `FurtherTheory.DerivedInfinityCategory.squareCocone`: the cocone of a square.
* `FurtherTheory.DerivedInfinityCategory.SquareData.IsUniversal`: universal data.
* `FurtherTheory.DerivedInfinityCategory.SquareData.exists_tail`: the tail.
-/

universe w v u t

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.DGNerve

noncomputable section

namespace FurtherTheory.DerivedInfinityCategory

open EnrichedDGCategory Simplex

/-- A coordinate continued by `1`. -/
def coneCoord {a : ℕ} (x : Fin (a + 1) →o Fin (1 + 1)) : Fin (a + 1 + 1) →o Fin (1 + 1) :=
  ⟨fun i => if h : (i : ℕ) < a + 1 then x ⟨i, h⟩ else 1, fun i j hij => by
    dsimp only
    split_ifs with hi hj hj
    · exact x.monotone hij
    · exact Fin.le_last _
    · exact absurd (Nat.lt_of_le_of_lt (Fin.le_def.1 hij) hj) hi
    · exact le_rfl⟩

/-- A continued coordinate on the old vertices. -/
theorem coneCoord_castSucc {a : ℕ} (x : Fin (a + 1) →o Fin (1 + 1)) (i : Fin (a + 1)) :
    coneCoord x i.castSucc = x i :=
  dif_pos i.isLt

/-- A continued coordinate at the new vertex. -/
theorem coneCoord_last {a : ℕ} (x : Fin (a + 1) →o Fin (1 + 1)) :
    coneCoord x (Fin.last (a + 1)) = 1 :=
  dif_neg (by simp)

/-- A simplex of the span, followed by the last corner of the square. -/
def coneSimplex {a : ℕ} (κ : (squareSpan : SSet.{t}) _⦋a⦌) :
    ((Δ[1] : SSet.{t}) ⊗ Δ[1]) _⦋a + 1⦌ :=
  (stdSimplex.objMk (coneCoord (coord₁ κ.1)), stdSimplex.objMk (coneCoord (coord₂ κ.1)))

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {P : Set C}

/-- **The cocone of a square** on its span. -/
def squareCocone (z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ (objectsIn k P : SSet.{max u v})) :
    TopCocone (spanOf z ≫ (objectsIn k P).ι) (Simplex.obj (z.app _ (unitSquareVertex 1 1)).1 0) where
  simplex κ := (z.app _ (coneSimplex κ)).1
  last {a} κ := congrArg (fun x => Simplex.obj (Subtype.val x) 0) (map_square_eq z
    (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ (Fin.last (a + 1))) (coneSimplex κ) (unitSquareVertex 1 1)
    fun l => ⟨coneCoord_last _, coneCoord_last _⟩)
  map_castSucc {a} κ := congrArg Subtype.val (map_square_eq z
    (SimplexCategory.mkHom Fin.castSuccOrderEmb.toOrderHom) (coneSimplex κ) κ.1
    fun l => ⟨coneCoord_castSucc _ l, coneCoord_castSucc _ l⟩)
  map_extendLast {a b} f κ := congrArg Subtype.val (map_square_eq z
    (SimplexCategory.mkHom (extendLast f)) (coneSimplex κ) (coneSimplex _) fun l => by
      induction l using Fin.lastCases with
      | last =>
        exact ⟨(congrArg (coneCoord _) (extendLast_last f)).trans
            ((coneCoord_last _).trans (coneCoord_last _).symm),
          (congrArg (coneCoord _) (extendLast_last f)).trans
            ((coneCoord_last _).trans (coneCoord_last _).symm)⟩
      | cast l =>
        exact ⟨(congrArg (coneCoord _) (extendLast_castSucc f l)).trans
            ((coneCoord_castSucc _ _).trans (coneCoord_castSucc ((coord₁ κ.1).comp f) l).symm),
          (congrArg (coneCoord _) (extendLast_castSucc f l)).trans
            ((coneCoord_castSucc _ _).trans (coneCoord_castSucc ((coord₂ κ.1).comp f) l).symm)⟩)

variable {z₀ z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ (objectsIn k P : SSet.{max u v})}

/-- The cocone of a square over the two edges of its span. -/
theorem squareCocone_spanEdge :
    (squareCocone z).simplex spanEdge₁ = (z.app _ (unitSquareTriangle 1 0).simplex).1 ∧
      (squareCocone z).simplex spanEdge₂ = (z.app _ (unitSquareTriangle 0 1).simplex).1 := by
  constructor <;>
  · refine congrArg (fun x => (z.app (op ⦋2⦌) x).1) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun r => by fin_cases r <;> rfl

/-- A map of joins with a vertex, at this vertex. -/
theorem joinHom_last {a b : ℕ} (f : Fin (b + 1) →o Fin (a + 1)) :
    joinHom (n := 0) (m := 0) f OrderHom.id (Fin.last (b + 1)) = Fin.last (a + 1) :=
  joinHom_joinRight f OrderHom.id 0

/-- A map of joins with a vertex, at the other vertices. -/
theorem joinHom_castSucc {a b : ℕ} (f : Fin (b + 1) →o Fin (a + 1)) (i : Fin (b + 1)) :
    joinHom (n := 0) (m := 0) f OrderHom.id i.castSucc = (f i).castSucc :=
  joinHom_joinLeft f OrderHom.id i

/-- **The tail of a square carries its cocone.** -/
theorem isThrough_squareCocone {T : C} {q : (squareSpan : SSet.{max u v}) ⟶ dgNerve k C}
    {c : TopCocone q T} {y : Simplex k C (0 + 1)}
    (h₁ : IsThrough (n := 0) (c.simplex spanEdge₁) y (z.app _ (unitSquareTriangle 1 0).simplex).1)
    (h₂ : IsThrough (n := 0) (c.simplex spanEdge₂) y (z.app _ (unitSquareTriangle 0 1).simplex).1)
    (a : ℕ) (κ : (squareSpan : SSet.{max u v}) _⦋a⦌) :
    IsThrough (n := 0) (c.simplex κ) y ((squareCocone z).simplex κ) := by
  have hp := spanPair_of_isThrough h₁ h₂
  have h := isThrough_spanFamily hp h₁ h₂ a κ
  convert h using 1
  obtain hκ | hκ := SpanPair.coord_cases κ
  · refine Eq.trans (congrArg Subtype.val (map_square_eq z
      (SimplexCategory.mkHom (joinHom (n := 0) (m := 0) (coord₂ κ.1) OrderHom.id))
      (unitSquareTriangle 0 1).simplex (coneSimplex κ) fun l => ?_)).symm
      (spanFamily_of_coord₁.{w, v, u} (n := 0)
        (x₁ := (z.app _ (unitSquareTriangle 1 0).simplex).1)
        (x₂ := (z.app _ (unitSquareTriangle 0 1).simplex).1) κ hκ).symm
    induction l using Fin.lastCases with
    | last =>
      exact ⟨(congrArg (coord₁ (unitSquareTriangle 0 1).simplex) (joinHom_last _)).trans
          (coneCoord_last _).symm,
        (congrArg (coord₂ (unitSquareTriangle 0 1).simplex) (joinHom_last _)).trans
          (coneCoord_last _).symm⟩
    | cast l =>
      exact ⟨(congrArg (coord₁ (unitSquareTriangle 0 1).simplex) (joinHom_castSucc _ l)).trans
          (((by decide : ∀ i : Fin 2, (![0, 0, 1] i.castSucc : Fin 2) = 0) _).trans
            ((hκ l).symm.trans (coneCoord_castSucc _ _).symm)),
        (congrArg (coord₂ (unitSquareTriangle 0 1).simplex) (joinHom_castSucc _ l)).trans
          (((by decide : ∀ i : Fin 2, (![0, 1, 1] i.castSucc : Fin 2) = i) _).trans
            (coneCoord_castSucc _ _).symm)⟩
  · refine Eq.trans (congrArg Subtype.val (map_square_eq z
      (SimplexCategory.mkHom (joinHom (n := 0) (m := 0) (coord₁ κ.1) OrderHom.id))
      (unitSquareTriangle 1 0).simplex (coneSimplex κ) fun l => ?_)).symm
      (hp.spanFamily_of_coord₂ κ hκ).symm
    induction l using Fin.lastCases with
    | last =>
      exact ⟨(congrArg (coord₁ (unitSquareTriangle 1 0).simplex) (joinHom_last _)).trans
          (coneCoord_last _).symm,
        (congrArg (coord₂ (unitSquareTriangle 1 0).simplex) (joinHom_last _)).trans
          (coneCoord_last _).symm⟩
    | cast l =>
      exact ⟨(congrArg (coord₁ (unitSquareTriangle 1 0).simplex) (joinHom_castSucc _ l)).trans
          (((by decide : ∀ i : Fin 2, (![0, 1, 1] i.castSucc : Fin 2) = i) _).trans
            (coneCoord_castSucc _ _).symm),
        (congrArg (coord₂ (unitSquareTriangle 1 0).simplex) (joinHom_castSucc _ l)).trans
          (((by decide : ∀ i : Fin 2, (![0, 0, 1] i.castSucc : Fin 2) = 0) _).trans
            ((hκ l).symm.trans (coneCoord_castSucc _ _).symm))⟩

/-- **Universality on the span is tested on five cells.** -/
theorem isUniversal_of_cells {q : (squareSpan : SSet.{max u v}) ⟶ dgNerve k C} {T : C}
    (c : TopCocone q T)
    (hinj : ∀ {V : C}, V ∈ P → ∀ (r : ℤ) (ψ : (hom (k := k) T V).X r),
      (∀ i j h, comp (k := k) r 0 r (add_zero r) ψ (c.leg (spanVertex i j h)) = 0) →
      comp (k := k) r 1 (r + 1) rfl ψ (c.leg spanEdge₁) = 0 →
      comp (k := k) r 1 (r + 1) rfl ψ (c.leg spanEdge₂) = 0 → ψ = 0)
    (hsurj : ∀ {V : C}, V ∈ P → ∀ (r : ℕ)
      (φ₀ : (hom (k := k) ((c.simplex (spanVertex 0 0)).obj 0) V).X (r : ℤ))
      (φ₁ : (hom (k := k) ((c.simplex (spanVertex 1 0)).obj 0) V).X (r : ℤ))
      (φ₂ : (hom (k := k) ((c.simplex (spanVertex 0 1)).obj 0) V).X (r : ℤ))
      (η₁ : (hom (k := k) ((c.simplex spanEdge₁).obj 0) V).X ((r + 1 : ℕ) : ℤ))
      (η₂ : (hom (k := k) ((c.simplex spanEdge₂).obj 0) V).X ((r + 1 : ℕ) : ℤ)),
      ∃ ψ, comp (k := k) (r : ℤ) 0 (r : ℤ) (add_zero _) ψ (c.leg (spanVertex 0 0)) = φ₀ ∧
        comp (k := k) (r : ℤ) 0 (r : ℤ) (add_zero _) ψ (c.leg (spanVertex 1 0)) = φ₁ ∧
        comp (k := k) (r : ℤ) 0 (r : ℤ) (add_zero _) ψ (c.leg (spanVertex 0 1)) = φ₂ ∧
        comp (k := k) (r : ℤ) 1 ((r + 1 : ℕ) : ℤ) (by omega) ψ (c.leg spanEdge₁) = η₁ ∧
        comp (k := k) (r : ℤ) 1 ((r + 1 : ℕ) : ℤ) (by omega) ψ (c.leg spanEdge₂) = η₂) :
    c.IsUniversal P := by
  refine ⟨fun {V} hV r ψ h => hinj hV r ψ (fun i j hij => h 0 _ r (add_zero r))
    (h 1 _ _ rfl) (h 1 _ _ rfl), fun {V} hV r φ hφ => ?_⟩
  obtain ⟨ψ, h₀, h₁, h₂, e₁, e₂⟩ := hsurj hV r (φ 0 (spanVertex 0 0)) (φ 0 (spanVertex 1 0))
    (φ 0 (spanVertex 0 1)) (φ 1 spanEdge₁) (φ 1 spanEdge₂)
  refine ⟨ψ, squareSpan_induction (fun a κ hκ => ?_) h₀ h₁ h₂ e₁ e₂⟩
  rw [c.leg_eq_zero κ hκ, map_zero, hφ a κ hκ]

/-- Composites with corresponding legs. -/
theorem comp_congr {U U' W V : C} (hU : U = U') {p q n : ℤ} (h : p + q = n)
    (ψ : (hom (k := k) W V).X p) {l : (hom (k := k) U W).X q} {l' : (hom (k := k) U' W).X q}
    (hl : HEq l l') :
    HEq (comp (k := k) p q n h ψ l) (comp (k := k) p q n h ψ l') := by
  subst hU
  rw [eq_of_heq hl]

/-- Zero morphisms out of equal objects. -/
theorem eq_zero_congr {U U' V : C} (hU : U = U') {q : ℤ} {x : (hom (k := k) U V).X q}
    {x' : (hom (k := k) U' V).X q} (h : HEq x x') (hx : x = 0) : x' = 0 := by
  subst hU
  exact (eq_of_heq h).symm.trans hx

/-- A chain without interior entries. -/
theorem isChain_elim0 {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    IsChain i j (Fin.elim0 : Fin 0 → Fin (n + 1)) :=
  ⟨h, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩

namespace SquareData

variable {a b c d₀ d : C} {D₀ : SquareData k a b c d₀} {D : SquareData k a b c d}

/-- Morphisms out of the last corner into the class are the five families. -/
structure IsUniversal (D : SquareData k a b c d₀) (P : Set C) : Prop where
  eq_zero {V : C} (_ : V ∈ P) (r : ℤ) (ψ : (hom (k := k) d₀ V).X r) :
    comp (k := k) r 0 r (add_zero r) ψ D.diag = 0 →
    comp (k := k) r 0 r (add_zero r) ψ D.right = 0 →
    comp (k := k) r 0 r (add_zero r) ψ D.bottom = 0 →
    comp (k := k) r 1 (r + 1) rfl ψ D.upperCell = 0 →
    comp (k := k) r 1 (r + 1) rfl ψ D.lowerCell = 0 → ψ = 0
  exists_comp_eq {V : C} (_ : V ∈ P) (r : ℕ) (φ₀ : (hom (k := k) a V).X (r : ℤ))
    (φ₁ : (hom (k := k) b V).X (r : ℤ)) (φ₂ : (hom (k := k) c V).X (r : ℤ))
    (η₁ η₂ : (hom (k := k) a V).X ((r + 1 : ℕ) : ℤ)) :
    ∃ ψ : (hom (k := k) d₀ V).X (r : ℤ),
      comp (k := k) (r : ℤ) 0 (r : ℤ) (add_zero _) ψ D.diag = φ₀ ∧
      comp (k := k) (r : ℤ) 0 (r : ℤ) (add_zero _) ψ D.right = φ₁ ∧
      comp (k := k) (r : ℤ) 0 (r : ℤ) (add_zero _) ψ D.bottom = φ₂ ∧
      comp (k := k) (r : ℤ) 1 ((r + 1 : ℕ) : ℤ) (by omega) ψ D.upperCell = η₁ ∧
      comp (k := k) (r : ℤ) 1 ((r + 1 : ℕ) : ℤ) (by omega) ψ D.lowerCell = η₂

/-- The five simplices of the cocone of a square, read off the data. -/
theorem IsValuesOf.cells (h : D.IsValuesOf z) :
    (squareCocone z).simplex (spanVertex 0 0) = D.upper.map (SimplexCategory.δ 1).toOrderHom ∧
      (squareCocone z).simplex (spanVertex 1 0) = D.upper.map (SimplexCategory.δ 0).toOrderHom ∧
      (squareCocone z).simplex (spanVertex 0 1) = D.lower.map (SimplexCategory.δ 0).toOrderHom ∧
      (squareCocone z).simplex spanEdge₁ = D.upper ∧
      (squareCocone z).simplex spanEdge₂ = D.lower := by
  rw [squareCocone_spanEdge.1, squareCocone_spanEdge.2, ← h.upper_eq, ← h.lower_eq]
  exact ⟨(congrArg Subtype.val (map_square_eq z (SimplexCategory.δ 1) _ _ fun l => by
      fin_cases l <;> exact ⟨rfl, rfl⟩)).symm,
    (congrArg Subtype.val (map_square_eq z (SimplexCategory.δ 0) _ _ fun l => by
      fin_cases l <;> exact ⟨rfl, rfl⟩)).symm,
    (congrArg Subtype.val (map_square_eq z (SimplexCategory.δ 0) _ _ fun l => by
      fin_cases l <;> exact ⟨rfl, rfl⟩)).symm, rfl, rfl⟩

/-- The legs of the cocone of a square, read off the data. -/
theorem IsValuesOf.legs (h : D.IsValuesOf z) :
    HEq ((squareCocone z).leg (spanVertex 0 0)) D.diag ∧
      HEq ((squareCocone z).leg (spanVertex 1 0)) D.right ∧
      HEq ((squareCocone z).leg (spanVertex 0 1)) D.bottom ∧
      HEq ((squareCocone z).leg spanEdge₁) D.upperCell ∧
      HEq ((squareCocone z).leg spanEdge₂) D.lowerCell := by
  obtain ⟨h₀, h₁, h₂, e₁, e₂⟩ := h.cells
  exact ⟨(valueAt_heq _ _ _ _).trans ((rawValue_heq h₀ rfl rfl rfl fun _ => rfl).trans
      (heq_of_eq (rawValue_eq (D.upper.map _) (isChain_midChain 0)))),
    (valueAt_heq _ _ _ _).trans ((rawValue_heq h₁ rfl rfl rfl fun _ => rfl).trans
      (heq_of_eq (rawValue_eq (D.upper.map _) (isChain_midChain 0)))),
    (valueAt_heq _ _ _ _).trans ((rawValue_heq h₂ rfl rfl rfl fun _ => rfl).trans
      (heq_of_eq (rawValue_eq (D.lower.map _) (isChain_midChain 0)))),
    (valueAt_heq _ _ _ _).trans ((rawValue_heq e₁ rfl rfl rfl fun _ => rfl).trans
      (heq_of_eq (rawValue_eq D.upper (isChain_midChain 1)))),
    (valueAt_heq _ _ _ _).trans ((rawValue_heq e₂ rfl rfl rfl fun _ => rfl).trans
      (heq_of_eq (rawValue_eq D.lower (isChain_midChain 1))))⟩

/-- The sources of the legs of the cocone of a square. -/
theorem IsValuesOf.sources (h : D.IsValuesOf z) :
    ((squareCocone z).simplex (spanVertex 0 0)).obj 0 = a ∧
      ((squareCocone z).simplex (spanVertex 1 0)).obj 0 = b ∧
      ((squareCocone z).simplex (spanVertex 0 1)).obj 0 = c ∧
      ((squareCocone z).simplex spanEdge₁).obj 0 = a ∧
      ((squareCocone z).simplex spanEdge₂).obj 0 = a := by
  obtain ⟨h₀, h₁, h₂, e₁, e₂⟩ := h.cells
  exact ⟨congrFun (congrArg Simplex.obj h₀) 0, congrFun (congrArg Simplex.obj h₁) 0,
    congrFun (congrArg Simplex.obj h₂) 0, congrFun (congrArg Simplex.obj e₁) 0,
    congrFun (congrArg Simplex.obj e₂) 0⟩

/-- Universal data give a universal cocone. -/
theorem IsValuesOf.isUniversal (h : D₀.IsValuesOf z₀) (hD : D₀.IsUniversal P) :
    (squareCocone z₀).IsUniversal P := by
  obtain rfl := h.obj₁₁
  obtain ⟨l₀, l₁, l₂, l₃, l₄⟩ := h.legs
  obtain ⟨o₀, o₁, o₂, o₃, o₄⟩ := h.sources
  refine isUniversal_of_cells _ (fun {V} hV r ψ hv h₃ h₄ => ?_)
    fun {V} hV r φ₀ φ₁ φ₂ η₁ η₂ => ?_
  · exact hD.eq_zero hV r ψ
      (eq_zero_congr o₀ (comp_congr o₀ _ ψ l₀) (hv 0 0 _))
      (eq_zero_congr o₁ (comp_congr o₁ _ ψ l₁) (hv 1 0 _))
      (eq_zero_congr o₂ (comp_congr o₂ _ ψ l₂) (hv 0 1 _))
      (eq_zero_congr o₃ (comp_congr o₃ _ ψ l₃) h₃)
      (eq_zero_congr o₄ (comp_congr o₄ _ ψ l₄) h₄)
  · obtain ⟨ψ, e₀, e₁, e₂, e₃, e₄⟩ := hD.exists_comp_eq hV r
      (cast (by rw [o₀]) φ₀) (cast (by rw [o₁]) φ₁) (cast (by rw [o₂]) φ₂)
      (cast (by rw [o₃]) η₁) (cast (by rw [o₄]) η₂)
    exact ⟨ψ, eq_of_heq ((comp_congr o₀ _ ψ l₀).trans ((heq_of_eq e₀).trans (cast_heq _ _))),
      eq_of_heq ((comp_congr o₁ _ ψ l₁).trans ((heq_of_eq e₁).trans (cast_heq _ _))),
      eq_of_heq ((comp_congr o₂ _ ψ l₂).trans ((heq_of_eq e₂).trans (cast_heq _ _))),
      eq_of_heq ((comp_congr o₃ _ ψ l₃).trans ((heq_of_eq e₃).trans (cast_heq _ _))),
      eq_of_heq ((comp_congr o₄ _ ψ l₄).trans ((heq_of_eq e₄).trans (cast_heq _ _)))⟩

end SquareData

/-- A simplex read through the apex of a cocone has the composite of the leg with the tail as its
value. -/
theorem leg_eq_comp {T : C} {q : (squareSpan : SSet.{max u v}) ⟶ dgNerve k C} {c : TopCocone q T}
    {y : Simplex k C (0 + 1)} (hy : y.obj 0 = T) {V : C} (hV : y.obj 1 = V) {a : ℕ}
    {κ : (squareSpan : SSet.{max u v}) _⦋a⦌} {q' : (squareSpan : SSet.{max u v}) ⟶ dgNerve k C}
    {c' : TopCocone q' V} (h : IsThrough (n := 0) (c.simplex κ) y (c'.simplex κ)) :
    HEq (c'.leg κ) (comp (k := k) ((0 : ℕ) : ℤ) a (a : ℤ) (zero_add _)
      (y.valueAt 0 hy hV Fin.elim0) (c.leg κ)) := by
  let z' : Simplex k C (a + 0 + 1) := c'.simplex κ
  have hd : IsStrictChain (n := 1) 0 (Fin.succ 0) (Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin 1)) :=
    ⟨Fin.succ_pos _, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
  have hi : z'.obj (joinLeft a 0 0) = (c.simplex κ).obj 0 :=
    congrFun (congrArg Simplex.obj h.map_left) 0
  have hj : z'.obj (joinRight a 0 0) = V := (congrFun (congrArg Simplex.obj h.map_right) 0).trans hV
  have key := TopCocone.valueAt_of_isThrough h hy 0 Fin.elim0 hd hV hi hj
  refine HEq.trans ?_ ((valueAt_heq (m := 0 + a) z' hi hj (fullTuple (n := 0) a Fin.elim0)).symm.trans
    ((heq_of_eq key).trans ?_))
  · refine (valueAt_heq _ _ _ _).trans ?_
    refine rawValue_heq rfl (Nat.zero_add a).symm rfl (Fin.ext rfl) fun t => Fin.ext ?_
    show (t : ℕ) + 1 = ((if h : (t : ℕ) < a then joinLeft a 0 ⟨t + 1, by omega⟩
      else joinRight a 0 (Fin.elim0 ⟨(t : ℕ) - a, by omega⟩)).val)
    rw [dif_pos t.isLt]
    rfl
  · refine comp_heq rfl rfl rfl rfl rfl _ _ ?_ HEq.rfl
    exact (valueAt_heq _ _ _ _).trans ((rawValue_heq rfl rfl rfl (Fin.ext rfl)
      fun t => t.elim0).trans (valueAt_heq _ _ _ _).symm)

namespace SquareData

variable {a b c d₀ d : C} {D₀ : SquareData k a b c d₀} {D : SquareData k a b c d}

/-- **The tail of data with the same first sides as universal data.**  It is a cycle between the
last corners that carries the first data to the second, and the second square is a pushout square
when the edge of this cycle is invertible. -/
theorem exists_tail [Quasicategory (objectsIn k P : SSet.{max u v})] (ha : a ∈ P) (hb : b ∈ P)
    (hc : c ∈ P) (hd₀ : d₀ ∈ P) (hD₀ : D₀.IsUniversal P) (h : D.IsValuesOf z)
    (htop : D₀.top = D.top) (hleft : D₀.left = D.left) :
    ∃ (ψ : (hom (k := k) d₀ d).X 0) (e : (objectsIn k P : SSet.{max u v}) _⦋1⦌)
      (h₀ : Simplex.obj e.1 0 = d₀) (h₁ : Simplex.obj e.1 1 = d),
      e.1.valueAt 0 h₀ h₁ Fin.elim0 = ψ ∧
      comp (k := k) 0 0 0 (add_zero _) ψ D₀.diag = D.diag ∧
      comp (k := k) 0 0 0 (add_zero _) ψ D₀.right = D.right ∧
      comp (k := k) 0 0 0 (add_zero _) ψ D₀.bottom = D.bottom ∧
      comp (k := k) 0 1 1 (zero_add _) ψ D₀.upperCell = D.upperCell ∧
      comp (k := k) 0 1 1 (zero_add _) ψ D₀.lowerCell = D.lowerCell ∧
      (SSet.IsInvertibleEdge (X := (objectsIn k P : SSet.{max u v})) e →
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) := by
  obtain ⟨z₀, hz₀⟩ := D₀.exists_square ha hb hc hd₀
  obtain rfl := hz₀.obj₁₁
  obtain rfl := h.obj₁₁
  obtain ⟨y, h₁, h₂, hpo⟩ := exists_tail_of_square (hz₀.isUniversal hD₀)
    (span_eq h hz₀ htop.symm hleft.symm)
  have hth := isThrough_squareCocone h₁ h₂
  have hV : Simplex.obj y.1 1 = Simplex.obj (z.app _ (unitSquareVertex 1 1)).1 0 :=
    ((congrFun (congrArg Simplex.obj (hth 0 (spanVertex 0 0)).map_right) 0).symm).trans
      ((squareCocone z).last (spanVertex 0 0))
  let e : (objectsIn k P : SSet.{max u v}) _⦋1⦌ :=
    ⟨y.1, (mem_objectsIn_iff _).2 (Fin.cases (by rw [y.2.1]; exact hd₀) y.2.2)⟩
  have hval := fun a κ => leg_eq_comp y.2.1 hV (hth a κ)
  obtain ⟨v₀, v₁, v₂, w₁, w₂⟩ := h.legs
  obtain ⟨u₀, u₁, u₂, x₁, x₂⟩ := hz₀.legs
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := hz₀.sources
  refine ⟨_, e, y.2.1, hV, rfl, ?_, ?_, ?_, ?_, ?_, fun he =>
    hpo (apexSlice.isStronglyInitial_of_isInvertibleEdge hd₀ y e rfl he)⟩
  · exact eq_of_heq ((comp_congr c₀ _ _ u₀).symm.trans ((hval 0 (spanVertex 0 0)).symm.trans v₀))
  · exact eq_of_heq ((comp_congr c₁ _ _ u₁).symm.trans ((hval 0 (spanVertex 1 0)).symm.trans v₁))
  · exact eq_of_heq ((comp_congr c₂ _ _ u₂).symm.trans ((hval 0 (spanVertex 0 1)).symm.trans v₂))
  · exact eq_of_heq ((comp_congr c₃ _ _ x₁).symm.trans ((hval 1 spanEdge₁).symm.trans w₁))
  · exact eq_of_heq ((comp_congr c₄ _ _ x₂).symm.trans ((hval 1 spanEdge₂).symm.trans w₂))

end SquareData

end FurtherTheory.DerivedInfinityCategory
