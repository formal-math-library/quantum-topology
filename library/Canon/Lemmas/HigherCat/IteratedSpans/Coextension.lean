import Canon.Lemmas.HigherCat.DiagramCoextension
import Canon.Lemmas.HigherCat.IteratedSpans.Invariance
import Canon.Lemmas.HigherCat.IteratedSpans.Steps
import Canon.Lemmas.HigherCat.PointOff

/-!
# Restriction of iterated spans to a place

Let `e : X →o Y` and `ν : Y →o X` be monotone with `ν (e x) = x`, such that `e (ν y) ≤ y` if some
`e x` is below `y`.  A diagram on `X` is extended to `Y` by its value at `ν y` at these `y` and by
points at all others.  This is right adjoint to the restriction of diagrams.  Hence equivalent grids
of iterated spans with one place in a direction have the same grids over them.

## Main definitions

* `HigherCat.coextend`: the extension, with its adjunction `HigherCat.coextendAdjunction`.
* `HigherCat.spanCoextension`: the same for families of grids of iterated spans.

## Main results

* `HigherCat.isWeakEquivalence_nerveMap_map_place`
-/

open CategoryTheory Simplicial Opposite Supplements

noncomputable section

namespace HigherCat

section

variable {J : Type} [SmallCategory J] {φ : J → Prop} (hφ : ∀ ⦃i j : J⦄, (i ⟶ j) → φ j → φ i)

/-- The extension of diagrams by points, as a functor. -/
def pointOffFunctor : (J ⥤ SSet.{0}) ⥤ J ⥤ SSet.{0} where
  obj := pointOff hφ
  map α := pointOff.lift hφ (fun j hj => pointOff.eval hφ _ hj ≫ α.app j) fun _ _ f hj =>
    congrArg (pointOff.eval hφ _ (hφ f hj) ≫ ·) (α.naturality f)

variable {X Y : Type} [PartialOrder X] [PartialOrder Y] (R : Type) [SmallCategory R]

/-- A monotone map as a functor between the shapes of diagrams. -/
abbrev reindexing (e : X →o Y) : Xᵒᵖ × R ⥤ Yᵒᵖ × R := e.monotone.functor.op.prod (𝟭 R)

variable {R} {e : X →o Y} {ν : Y →o X}

variable (e ν) in
/-- The elements of `Y` with an element of `X` below them. -/
def IsMet (d : Yᵒᵖ × R) : Prop := e (ν d.1.unop) ≤ d.1.unop

variable (h₁ : ∀ x, ν (e x) = x) (h₂ : ∀ x y, e x ≤ y → e (ν y) ≤ y)

include h₂ in
theorem IsMet.of_hom ⦃a b : Yᵒᵖ × R⦄ (f : a ⟶ b) (hb : IsMet e ν b) : IsMet e ν a :=
  h₂ _ _ (hb.trans (leOfHom f.1.unop))

include h₁ in
theorem isMet_apply (j : Xᵒᵖ × R) : IsMet e ν ((reindexing R e).obj j) :=
  (congrArg e (h₁ j.1.unop)).le

theorem map_comp_eq {F : Yᵒᵖ × R ⥤ SSet.{0}} {a b b' c : Yᵒᵖ × R} {f : a ⟶ b} {g : b ⟶ c}
    {f' : a ⟶ b'} {g' : b' ⟶ c} (h : f.2 ≫ g.2 = f'.2 ≫ g'.2) :
    F.map f ≫ F.map g = F.map f' ≫ F.map g' := by
  rw [← F.map_comp, ← F.map_comp]
  exact congrArg F.map (Prod.ext (Subsingleton.elim _ _) h)

theorem map_comp_eq_id (F : Yᵒᵖ × R ⥤ SSet.{0}) {a b : Yᵒᵖ × R} {f : a ⟶ b} {g : b ⟶ a}
    (h : f.2 ≫ g.2 = 𝟙 _) : F.map f ≫ F.map g = 𝟙 _ := by
  rw [← F.map_comp, ← F.map_id]
  exact congrArg F.map (Prod.ext (Subsingleton.elim _ _) h)

variable (R) in
/-- The extension of a diagram on `X` by points. -/
def coextend : (Xᵒᵖ × R ⥤ SSet.{0}) ⥤ Yᵒᵖ × R ⥤ SSet.{0} :=
  (Functor.whiskeringLeft _ _ _).obj (reindexing R ν) ⋙ pointOffFunctor (IsMet.of_hom h₂)

/-- Its values at the elements of `Y` with an element of `X` below them. -/
def coextendEval (G : Xᵒᵖ × R ⥤ SSet.{0}) {d : Yᵒᵖ × R} (hd : IsMet e ν d) :
    ((coextend R h₂).obj G).obj d ⟶ G.obj ((reindexing R ν).obj d) :=
  pointOff.eval (IsMet.of_hom h₂) _ hd

instance (G : Xᵒᵖ × R ⥤ SSet.{0}) {d : Yᵒᵖ × R} (hd : IsMet e ν d) :
    IsIso (coextendEval h₂ G hd) :=
  inferInstanceAs (IsIso (pointOff.eval _ _ hd))

/-- The extension is right adjoint to the restriction. -/
def coextendAdjunction : (Functor.whiskeringLeft (Xᵒᵖ × R) (Yᵒᵖ × R) SSet.{0}).obj
    (reindexing R e) ⊣ coextend R h₂ where
  unit :=
    { app F := pointOff.lift _ (fun d hd => F.map (Prod.mkHom (homOfLE hd).op (𝟙 d.2)))
        fun _ _ _ _ => map_comp_eq ((Category.comp_id _).trans (Category.id_comp _).symm)
      naturality _ _ α := NatTrans.ext (funext fun d => pointOff.hom_ext (IsMet.of_hom h₂)
        fun hd => (α.naturality (Prod.mkHom (homOfLE hd).op (𝟙 d.2))).symm) }
  counit :=
    { app G :=
        { app j := coextendEval h₂ G (isMet_apply h₁ j) ≫
            G.map (Prod.mkHom (homOfLE (h₁ _).ge).op (𝟙 j.2))
          naturality a _ f := congrArg (coextendEval h₂ G (isMet_apply h₁ a) ≫ ·)
            (map_comp_eq ((Category.comp_id f.2).trans (Category.id_comp f.2).symm)) }
      naturality G _ α := NatTrans.ext (funext fun d =>
        congrArg (coextendEval h₂ G (isMet_apply h₁ d) ≫ ·)
          (α.naturality (Prod.mkHom (homOfLE (h₁ d.1.unop).ge).op (𝟙 d.2))).symm) }
  left_triangle_components F := NatTrans.ext (funext fun _ =>
    map_comp_eq_id F (Category.comp_id _))
  right_triangle_components G := NatTrans.ext (funext fun _ =>
    pointOff.hom_ext (IsMet.of_hom h₂) fun hd =>
      congrArg (coextendEval h₂ G hd ≫ ·) (map_comp_eq_id G (Category.comp_id _)))

theorem isWeakEquivalence_coextend_map {G G' : Xᵒᵖ × R ⥤ SSet.{0}} (w : G ⟶ G')
    (hw : ∀ j, IsWeakEquivalence (w.app j)) (d : Yᵒᵖ × R) :
    IsWeakEquivalence (((coextend R h₂).map w).app d) := by
  by_cases hd : IsMet e ν d
  · exact (isWeakEquivalence_of_isIso (coextendEval h₂ G' hd)).of_comp_right
      ((isWeakEquivalence_of_isIso (coextendEval h₂ G hd)).comp (hw _))
  · exact @isWeakEquivalence_of_isIso _ _ _ (Limits.isIso_of_isTerminal
      (pointOff.isTerminal (IsMet.of_hom h₂) hd) (pointOff.isTerminal (IsMet.of_hom h₂) hd) _)

theorem isWeakEquivalence_coextend_counit (G : Xᵒᵖ × R ⥤ SSet.{0}) (j : Xᵒᵖ × R) :
    IsWeakEquivalence (((coextendAdjunction h₁ h₂).counit.app G).app j) :=
  (isWeakEquivalence_of_isIso (coextendEval h₂ G (isMet_apply h₁ j))).comp
    (@isWeakEquivalence_of_isIso _ _ _
      ⟨G.map (Prod.mkHom (homOfLE (h₁ j.1.unop).le).op (𝟙 j.2)),
        map_comp_eq_id G (Category.comp_id _), map_comp_eq_id G (Category.comp_id _)⟩)

end

variable {n : ℕ} {m : SegalGamma} {R : Type} [SmallCategory R] (S : Set R)

/-- The extension of families of grids of iterated spans by points. -/
def spanCoextension {k k' : Fin n → SimplexCategory} {κ : k' ⟶ k} {ν : k ⟶ k'}
    (h₁ : ∀ x, SpanShape.map (𝟙 m) ν (SpanShape.map (𝟙 m) κ x) = x)
    (h₂ : ∀ x y, SpanShape.map (𝟙 m) κ x ≤ y →
      SpanShape.map (𝟙 m) κ (SpanShape.map (𝟙 m) ν y) ≤ y) :
    EquivalenceCategory.Coextension (IsSpanDiagram S m k) (IsSpanDiagram S m k')
      (reindexing R (SpanShape.map (𝟙 m) κ)) where
  functor := coextend R h₂
  adj := coextendAdjunction h₁ h₂
  property_comp _ hF := ⟨fun r => (hF.1 r).comp (𝟙 m) κ, fun r hr _ => hF.2 r hr _⟩
  kanComplex hF d := (hF.1 d.2).kanComplex d.1
  of_isWeakEquivalence f hF hK hf :=
    (isSpanDiagram_iff f hf hK fun d => (hF.1 d.2).kanComplex d.1).2 hF
  kanComplex_functor hG d := pointOff.kanComplex _ fun _ => (hG.1 d.2).kanComplex _
  isWeakEquivalence_map := isWeakEquivalence_coextend_map h₂
  isWeakEquivalence_counit := isWeakEquivalence_coextend_counit h₁ h₂

variable {i : Fin n} {k : Fin n → SimplexCategory} {l : ℕ}

namespace SpanShape

theorem slice_const_zero (v : ⦋0⦌ ⟶ ⦋l⦌) (x : SliceShape m i k 0) :
    slice i k (SimplexCategory.const _ _ 0) (slice i k v x) = x := by
  rw [← slice_comp, Subsingleton.elim (_ ≫ _) (𝟙 _), slice_id]

/-- A shape with a place below it contains this place. -/
theorem slice_const_le (v : Fin (l + 1)) (x : SliceShape m i k 0) (y : SliceShape m i k l)
    (h : slice i k (SimplexCategory.const _ _ v) x ≤ y) :
    slice i k (SimplexCategory.const _ _ v) (slice i k (SimplexCategory.const _ ⦋0⦌ 0) y) ≤ y := by
  have e := val_slice (f := SimplexCategory.const _ _ v) (φ := fun _ => v) (fun _ => rfl) x
  have h' := slice_le_slice (f := SimplexCategory.const _ ⦋0⦌ 0 ≫ SimplexCategory.const _ _ v)
    (g := 𝟙 _) (φ := fun _ => v) (ψ := id) (fun _ => rfl) (fun _ => rfl) (x := y) (fun _ _ => rfl)
    rfl
  rw [slice_comp, slice_id] at h'
  exact h'.2 ⟨(Fin.le_def.1 (h.1 i).1).trans_eq e.1, e.2.symm.trans_le (Fin.le_def.1 (h.1 i).2)⟩

end SpanShape

/-- **Restriction of iterated spans to a place.** For equivalent `G` and `G'` the grids of iterated
spans whose restriction to a place of a direction is equivalent to `G` have the same nerve as those
whose restriction is equivalent to `G'`. -/
theorem isWeakEquivalence_nerveMap_map_place (v : Fin (l + 1))
    {G G' : EquivalenceCategory (IsSpanDiagram S m ((sliceFunctor i k).obj ⦋0⦌))} (w : G ⟶ G') :
    IsWeakEquivalence (nerveMap (CostructuredArrow.map w :
      CostructuredArrow (spanReindex S (𝟙 m)
        ((sliceFunctor i k).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ v))) G ⥤ CostructuredArrow _ G')) :=
  (spanCoextension S (SpanShape.slice_const_zero (SimplexCategory.const ⦋0⦌ ⦋l⦌ v))
    (SpanShape.slice_const_le v)).isWeakEquivalence_nerveMap_map w

end HigherCat
