import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Polygon
import Canon.Published2.PolygonalRibbonGraph

/-!
# Patterns of polygonal ribbon graphs

The proof that a ribbon graph has one value in every ribbon category works with polygonal ribbon
graphs. Their combinatorial part, a `Canon.Skein.RibbonLevel.Shape`, allows any colours and coupons.
For the colours and coupons of a category it is an official pattern
`Published2.PolygonalRibbonGraph`.

## Main definitions

* `Published2.Links.PolygonalRibbonGraph.shapeEquiv`: official patterns are shapes.
-/

open CategoryTheory RibbonGraphB Canon Canon.Skein.RibbonLevel Published2.PolygonalRibbonGraph

universe v u

namespace Published2.Links.PolygonalRibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The colours of the coupons with given sides: morphisms from the product of the colours on the
bottom side to that on the top side. -/
abbrev CouponHom (s t : List (TangleEnd C)) : Type v :=
  tensorList (s.map RibbonDiagramB.signedObj) ⟶ tensorList (t.map RibbonDiagramB.signedObj)

/-- The rows of ends at the sides. -/
def sideRow {n : ℕ} (lower upper : Fin n → List (C × Bool)) (bottom top : List (C × Bool)) :
    Side n → List (C × Bool)
  | .face false => bottom
  | .face true => top
  | .base c false => lower c
  | .base c true => upper c

/-- What a coupon carries, in the form of the proof. -/
abbrev couponLabel {n : ℕ} {row : Side n → List (C × Bool)}
    (label : ∀ c : Fin n, CouponHom (row (.base c false)) (row (.base c true))) (c : Fin n) :
    CouponLabel C CouponHom :=
  ⟨row (.base c false), row (.base c true), label c⟩

/-- The places at the sides as stops of the proof. -/
def stopEquiv {n : ℕ} (row : Side n → List (C × Bool))
    (label : ∀ c : Fin n, CouponHom (row (.base c false)) (row (.base c true))) :
    Place row ≃
      Stop (couponLabel label) (row (.face false)).length (row (.face true)).length where
  toFun
    | ⟨.face false, i⟩ => .inr (.inl i)
    | ⟨.face true, i⟩ => .inr (.inr i)
    | ⟨.base c false, i⟩ => .inl ⟨c, .inl i⟩
    | ⟨.base c true, i⟩ => .inl ⟨c, .inr i⟩
  invFun
    | .inr (.inl i) => ⟨.face false, i⟩
    | .inr (.inr i) => ⟨.face true, i⟩
    | .inl ⟨c, .inl i⟩ => ⟨.base c false, i⟩
    | .inl ⟨c, .inr i⟩ => ⟨.base c true, i⟩
  left_inv := by rintro ⟨_ | ⟨c, _⟩, i⟩ <;> rename_i b <;> cases b <;> rfl
  right_inv := by rintro (⟨c, i | i⟩ | i | i) <;> rfl

variable {n : ℕ} {row : Side n → List (C × Bool)}
  (label : ∀ c : Fin n, CouponHom (row (.base c false)) (row (.base c true)))

/-- Strands run into the stops where they do not start. -/
theorem stopArrives_stopEquiv (p : Place row) :
    stopArrives (row (.face false)).get (row (.face true)).get (stopEquiv row label p) = false ↔
      p.IsStart := by
  obtain ⟨(_ | _) | ⟨c, _ | _⟩, i⟩ := p <;>
    simp [stopEquiv, stopArrives, Place.IsStart, Side.above, CouponLabel.arrives]

/-- The colours at the stops. -/
theorem stopEnd_stopEquiv (p : Place row) :
    stopEnd (row (.face false)).get (row (.face true)).get (stopEquiv row label p) =
      (row p.1).get p.2 := by
  obtain ⟨(_ | _) | ⟨c, _ | _⟩, i⟩ := p <;> rfl

/-- Corners and the places where strands start, as nodes of the proof. -/
def tailEquiv (k : ℕ) : Fin k ⊕ {p : Place row // p.IsStart} ≃
    Fin k ⊕ {a // stopArrives (label := couponLabel label) (row (.face false)).get
      (row (.face true)).get a = false} :=
  Equiv.sumCongr (Equiv.refl _)
    ((stopEquiv row label).subtypeEquiv fun p => (stopArrives_stopEquiv label p).symm)

/-- Corners and the places where strands end, as nodes of the proof. -/
def headEquiv (k : ℕ) : Fin k ⊕ {p : Place row // ¬ p.IsStart} ≃
    Fin k ⊕ {a // stopArrives (label := couponLabel label) (row (.face false)).get
      (row (.face true)).get a = true} :=
  Equiv.sumCongr (Equiv.refl _) ((stopEquiv row label).subtypeEquiv fun p => by
    rw [← Bool.not_eq_false, not_iff_not]
    exact (stopArrives_stopEquiv label p).symm)

/-- An official pattern as a shape of the proof. -/
abbrev toShape (Γ : PolygonalRibbonGraph C) : Shape C CouponHom where
  numVertices := Γ.corners
  numCoupons := Γ.coupons
  numBottom := (Γ.row (.face false)).length
  numTop := (Γ.row (.face true)).length
  numSegments := Γ.segments
  label := couponLabel Γ.label
  bottom := (Γ.row (.face false)).get
  top := (Γ.row (.face true)).get
  colour := Γ.colour
  tail := Γ.tail.trans (tailEquiv Γ.label Γ.corners)
  head := Γ.head.trans (headEquiv Γ.label Γ.corners)
  colour_vertex v := by
    refine (Γ.colour_corner _ _ v ?_ ?_).symm <;> simp [tailEquiv, headEquiv]
  colour_tail a := by
    obtain ⟨p, rfl⟩ := ((stopEquiv Γ.row Γ.label).subtypeEquiv fun p =>
      (stopArrives_stopEquiv Γ.label p).symm).surjective a
    refine (Γ.colour_tail _ p ?_).trans (congrArg Prod.fst (stopEnd_stopEquiv Γ.label p.1)).symm
    simp [tailEquiv]
  colour_head a := by
    obtain ⟨p, hp⟩ := (headEquiv Γ.label Γ.corners).surjective (.inr a)
    obtain v | p := p
    · exact absurd hp (by simp [headEquiv])
    obtain rfl := Sum.inr.inj hp
    refine (Γ.colour_head _ p ?_).trans (congrArg Prod.fst (stopEnd_stopEquiv Γ.label p.1)).symm
    simp [headEquiv]

/-- A list is determined by its entries. -/
theorem list_eq_of_get {α : Type*} {l l' : List α} (h : l.length = l'.length)
    (h' : l.get ≍ l'.get) : l = l' := by
  have h0 : (⟨l.length, l.get⟩ : Σ n, Fin n → α) = ⟨l'.length, l'.get⟩ := Sigma.ext h h'
  simpa using congrArg (fun x : Σ n, Fin n → α => List.ofFn x.2) h0

/-- Different patterns give different shapes. -/
theorem toShape_injective : Function.Injective (toShape (C := C)) := by
  rintro ⟨n, row, label, k, m, colour, tail, head, h1, h2, h3⟩
    ⟨n', row', label', k', m', colour', tail', head', h1', h2', h3'⟩ h
  simp only [toShape, Shape.mk.injEq] at h
  obtain ⟨rfl, rfl, hb, ht, rfl, hl, hb', ht', hc, htail, hhead⟩ := h
  obtain rfl : row = row' := by
    funext s
    obtain (_ | _) | ⟨c, _ | _⟩ := s
    · exact list_eq_of_get hb hb'
    · exact list_eq_of_get ht ht'
    · exact congrArg (fun l => (l c).bottom) (eq_of_heq hl)
    · exact congrArg (fun l => (l c).top) (eq_of_heq hl)
  obtain rfl : label = label' := by
    funext c
    simpa using congrFun (eq_of_heq hl) c
  obtain rfl := eq_of_heq hc
  obtain rfl : tail = tail' := Equiv.ext fun s =>
    (tailEquiv label k).injective (Equiv.congr_fun (eq_of_heq htail) s)
  obtain rfl : head = head' := Equiv.ext fun s =>
    (headEquiv label k).injective (Equiv.congr_fun (eq_of_heq hhead) s)
  rfl

/-- Every shape with colours and coupons from the category is a pattern. -/
theorem toShape_surjective : Function.Surjective (toShape (C := C)) := by
  rintro ⟨k, n, nb, nt, m, label, bottom, top, colour, tail, head, h1, h2, h3⟩
  obtain ⟨lb, hb⟩ : ∃ l : List (C × Bool), (⟨l.length, l.get⟩ : Σ n, Fin n → C × Bool) =
    ⟨nb, bottom⟩ := List.equivSigmaTuple.surjective ⟨nb, bottom⟩
  obtain ⟨lt, ht⟩ : ∃ l : List (C × Bool), (⟨l.length, l.get⟩ : Σ n, Fin n → C × Bool) =
    ⟨nt, top⟩ := List.equivSigmaTuple.surjective ⟨nt, top⟩
  cases hb
  cases ht
  set row := sideRow (fun c => (label c).bottom) (fun c => (label c).top) lb lt with hrow
  let lab : ∀ c, CouponHom (row (.base c false)) (row (.base c true)) := fun c => (label c).box
  refine ⟨⟨n, row, lab, k, m, colour, tail.trans (tailEquiv lab k).symm,
    head.trans (headEquiv lab k).symm, fun s p hp => ?_, fun s p hp => ?_, fun s s' v hs hs' => ?_⟩,
    ?_⟩
  · have h : tail s = tailEquiv lab k (.inr p) := (Equiv.symm_apply_eq _).1 hp
    rw [← tail.symm_apply_apply s, h]
    exact (h2 _).trans (congrArg Prod.fst (stopEnd_stopEquiv lab p.1))
  · have h : head s = headEquiv lab k (.inr p) := (Equiv.symm_apply_eq _).1 hp
    rw [← head.symm_apply_apply s, h]
    exact (h3 _).trans (congrArg Prod.fst (stopEnd_stopEquiv lab p.1))
  · have h : head s = headEquiv lab k (.inl v) := (Equiv.symm_apply_eq _).1 hs
    have h' : tail s' = tailEquiv lab k (.inl v) := (Equiv.symm_apply_eq _).1 hs'
    rw [← head.symm_apply_apply s, h, ← tail.symm_apply_apply s', h']
    exact (h1 v).symm
  · have key : ∀ tail' head' p1 p2 p3, tail' = tail → head' = head →
        (⟨k, n, lb.length, lt.length, m, label, lb.get, lt.get, colour, tail', head', p1, p2, p3⟩ :
          Shape C CouponHom) =
        ⟨k, n, lb.length, lt.length, m, label, lb.get, lt.get, colour, tail, head, h1, h2, h3⟩ := by
      rintro _ _ _ _ _ rfl rfl
      rfl
    exact key _ _ _ _ _ (Equiv.ext fun s => (tailEquiv lab k).apply_symm_apply (tail s))
      (Equiv.ext fun s => (headEquiv lab k).apply_symm_apply (head s))

/-- **Shapes are official patterns.** The official patterns correspond one to one to the shapes of
the proof with colours and coupons from the category. -/
noncomputable def shapeEquiv : PolygonalRibbonGraph C ≃ Shape C CouponHom :=
  Equiv.ofBijective toShape ⟨toShape_injective, toShape_surjective⟩

end Published2.Links.PolygonalRibbonGraph
