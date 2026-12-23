import Canon.Lemmas.HigherCat.IteratedSpans.Basic
import Canon.Lemmas.HigherCat.PiAnodyne
import Canon.Lemmas.HigherCat.PiSquares
import Canon.Lemmas.InfinityCat.NerveProduct
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag

/-!
# Iterated spans with labels

A grid of iterated spans for each set of labels is the product of its parts with one label.

## Main definitions and results

* `HigherCat.IsSpanFamily.pi`: products of families of grids of iterated spans are such families.
* `HigherCat.spanJoin`: the product of grids with one label each.

* `HigherCat.isWeakEquivalence_lift_segalMorphism_spans`: the iterated spans with `m` labels are the
  families of `m` iterated spans.
-/

open CategoryTheory Opposite Limits MonoidalCategory CartesianMonoidalCategory Supplements
  FurtherProofs.MultifusionClassification InfinityCat

namespace HigherCat

noncomputable section

/-- The pointed map that takes the label `1` to `β + 1`. -/
def SegalGamma.labelHom (m : ℕ) (β : Fin m) : @Quiver.Hom SegalGamma _ (1 : ℕ) m :=
  InducedCategory.homMk { toFun := fun j => if j = 0 then 0 else β.succ, map_point := if_pos rfl }

variable {ι : Type} {n : ℕ}

/-! ### Maps to products of diagrams -/

section

variable {D : Type} [SmallCategory D] {F F' : D ⥤ SSet.{0}} {G G' : ι → D ⥤ SSet.{0}}

/-- The map to a product of diagrams with given components. -/
@[simps]
def piLift (f : ∀ i, F ⟶ G i) : F ⟶ Functor.pi' G ⋙ Pi.functor ι where
  app d := Pi.lift fun i => (f i).app d
  naturality d d' g := by
    change F.map g ≫ Pi.lift (fun i => (f i).app d') =
      Pi.lift _ ≫ Limits.Pi.map fun i => (G i).map g
    ext i
    simp

theorem comp_piLift {a : F ⟶ F'} {b : ∀ i, G i ⟶ G' i} {f : ∀ i, F ⟶ G i} {f' : ∀ i, F' ⟶ G' i}
    (w : ∀ i, a ≫ f' i = f i ≫ b i) : a ≫ piLift f' = piLift f ≫ Functor.whiskerRight
      (NatTrans.pi' (F := Functor.pi' G) (G := Functor.pi' G') b) (Pi.functor ι) := by
  ext d : 2
  change a.app d ≫ Pi.lift (fun i => (f' i).app d) = Pi.lift _ ≫ Limits.Pi.map fun i => (b i).app d
  ext i : 1
  simpa using NatTrans.congr_app (w i) d

end

/-! ### Products of families of grids -/

section

variable {m : ℕ} {k : Fin n → SimplexCategory} {F : (SpanShape m k)ᵒᵖ ⥤ SSet.{0}}

theorem IsSpanFamily.pi [Finite ι] {F : ι → (SpanShape m k)ᵒᵖ ⥤ SSet.{0}}
    (hF : ∀ i, IsSpanFamily (F i)) : IsSpanFamily (Functor.pi' F ⋙ Pi.functor ι) := by
  have h (x) (i : ι) : SSet.KanComplex ((Functor.pi' F).obj x i) := (hF i).kanComplex x
  refine ⟨fun x => kanComplex_pi ((Functor.pi' F).obj x), ?_, ?_, ?_⟩
  · intro i x y z w hc hy hz hwy hwz
    exact .pi fun i => (hF i).isHomotopyPullback hc hy hz hwy hwz
  · intro i x y hy hi hj hl
    exact isWeakEquivalence_pi_map fun i => (hF i).isWeakEquivalence hy hi hj hl
  · intro ι' _ x U hU
    have (i : ι) := (hF i).kanComplex (op x)
    have (i : ι) (j : ι') := (hF i).kanComplex (op (x.part (U j)))
    have := isWeakEquivalence_pi_lift_pi_map fun i => (hF i).isWeakEquivalence_lift x U hU
    exact this

theorem IsSpanFamily.isWeakEquivalence_pi_lift (hF : IsSpanFamily F) [Finite ι] {x : SpanShape m k}
    {y : ι → SpanShape m k} {U : ι → Set (Fin (m + 1))} (hy : ∀ j, y j = x.part (U j))
    (hU : ∀ a ∈ x.labels, ∃! j, a ∈ U j) (f : ∀ j, op x ⟶ op (y j)) :
    IsWeakEquivalence (Pi.lift fun j => F.map (f j)) := by
  obtain rfl := funext hy
  exact hF.isWeakEquivalence_lift x U hU

/-- A grid without labels is contractible. -/
theorem IsSpanFamily.isWeakEquivalence_toUnit (hF : IsSpanFamily F) {x : SpanShape m k}
    (hx : x.labels = ∅) : IsWeakEquivalence (toUnit (F.obj (op x))) := by
  have h := hF.isWeakEquivalence_lift (ι := Empty) x (fun _ => ∅) (by simp [hx])
  let t := isTerminalPi (fun j : Empty => F.obj (op (x.part ∅))) nofun
  rw [toUnit_unique (toUnit (F.obj (op x))) (_ ≫ (t.uniqueUpToIso isTerminalTensorUnit).hom)]
  exact h.comp (isWeakEquivalence_of_isIso _)

end

variable {m : ℕ} {k : Fin n → SimplexCategory} {R : Type} [SmallCategory R] (S : Set R)

variable (k) in
/-- The product of a family of diagrams of spaces. -/
def spanPi (ι : Type) [Finite ι] (m : ℕ) : (ι → EquivalenceCategory (IsSpanDiagram S m k)) ⥤
    EquivalenceCategory (IsSpanDiagram S m k) where
  obj F := ⟨Functor.pi' (fun i => (F i).diagram) ⋙ Pi.functor ι,
    fun r => .pi fun i => (F i).property.1 r, fun r hr x => by
      have (i : ι) : SSet.KanComplex ((F i).diagram.obj (x, r)) := ((F i).property.1 r).kanComplex x
      exact isWeakEquivalence_toUnit_pi (X := fun i => (F i).diagram.obj (x, r)) fun i =>
        (F i).property.2 r hr x⟩
  map {F G} f := ⟨Functor.whiskerRight (NatTrans.pi' (F := Functor.pi' fun i => (F i).diagram)
      (G := Functor.pi' fun i => (G i).diagram) fun i => (f i).1) (Pi.functor ι), fun x => by
    have (i : ι) : SSet.KanComplex ((F i).diagram.obj x) := ((F i).property.1 x.2).kanComplex x.1
    have (i : ι) : SSet.KanComplex ((G i).diagram.obj x) := ((G i).property.1 x.2).kanComplex x.1
    exact isWeakEquivalence_pi_map (X := fun i => (F i).diagram.obj x)
      (Y := fun i => (G i).diagram.obj x) fun i => (f i).2 x⟩
  map_id _ := Subtype.ext (NatTrans.ext (funext fun _ => Limits.Pi.map_id))
  map_comp f g := Subtype.ext (NatTrans.ext (funext fun _ =>
    (Limits.Pi.map_comp_map (fun i => (f i).1.app _) fun i => (g i).1.app _).symm))

variable (k) in
/-- One diagram with labels from diagrams with one label. -/
def spanJoin (m : ℕ) : (Fin m → EquivalenceCategory (IsSpanDiagram S (1 : ℕ) k)) ⥤
    EquivalenceCategory (IsSpanDiagram S m k) :=
  Functor.pi (fun β => spanReindex S (SegalGamma.labelHom m β) (𝟙 k)) ⋙ spanPi k S (Fin m) m

/-! ### Shapes with one label -/

theorem SpanShape.map_segalMorphism_labelHom (β : Fin m) (x : SpanShape m k) :
    SpanShape.map (SegalGamma.segalMorphism m β) (𝟙 k)
      (SpanShape.map (SegalGamma.labelHom m β) (𝟙 k) x) = x.part {β.succ} := by
  refine SpanShape.ext rfl (Set.ext fun j => ?_)
  change (if (if j.val = β.succ.val then 1 else 0 : Fin 2) = 0 then 0 else β.succ) ∈ x.labels ↔
    j ∈ x.labels ∧ j = β.succ
  by_cases h : j = β.succ
  · simp [h]
  · rw [if_neg (Fin.val_ne_of_ne h), if_pos rfl]
    exact iff_of_false x.zero_notMem fun h' => h h'.2

theorem SpanShape.map_labelHom_segalMorphism (β : Fin m) (x : SpanShape 1 k) :
    SpanShape.map (SegalGamma.labelHom m β) (𝟙 k)
      (SpanShape.map (SegalGamma.segalMorphism m β) (𝟙 k) x) = x := by
  refine SpanShape.ext rfl (Set.ext fun j => ?_)
  change (if (if j = 0 then 0 else β.succ : Fin (m + 1)).val = β.succ.val then 1 else 0 : Fin 2) ∈
    x.labels ↔ j ∈ x.labels
  obtain rfl | h := eq_or_ne j 0
  · simp
  · rw [if_neg h, if_pos rfl, Fin.eq_one_of_ne_zero j h]

theorem SpanShape.labels_map_labelHom_segalMorphism {β γ : Fin m} (h : γ ≠ β) (x : SpanShape 1 k) :
    (SpanShape.map (SegalGamma.labelHom m γ) (𝟙 k)
      (SpanShape.map (SegalGamma.segalMorphism m β) (𝟙 k) x)).labels = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun j => ?_
  change ¬ (if (if j = 0 then 0 else γ.succ : Fin (m + 1)).val = β.succ.val then 1 else 0 : Fin 2) ∈
    x.labels
  rw [if_neg]
  · exact x.zero_notMem
  · split_ifs
    · simp
    · exact Fin.val_ne_of_ne fun h' => h (Fin.succ_injective _ h')

variable (k R) in
/-- The part of a shape with one label. -/
def labelPart (β : Fin m) : 𝟭 ((SpanShape m k)ᵒᵖ × R) ⟶
    (SpanShape.map (SegalGamma.labelHom m β) (𝟙 k)).monotone.functor.op.prod (𝟭 R) ⋙
      (SpanShape.map (SegalGamma.segalMorphism m β) (𝟙 k)).monotone.functor.op.prod (𝟭 R) where
  app x := Prod.mkHom (homOfLE ((SpanShape.map_segalMorphism_labelHom β x.1.unop).trans_le
    (x.1.unop.part_le _))).op (𝟙 x.2)
  naturality _ _ _ := Prod.ext (Subsingleton.elim _ _) ((Category.comp_id _).trans
    (Category.id_comp _).symm)

variable (k R) in
/-- The part of a shape with one label. -/
def partLabel (β : Fin m) :
    (SpanShape.map (SegalGamma.segalMorphism m β) (𝟙 k)).monotone.functor.op.prod (𝟭 R) ⋙
      (SpanShape.map (SegalGamma.labelHom m β) (𝟙 k)).monotone.functor.op.prod (𝟭 R) ≅
        𝟭 ((SpanShape 1 k)ᵒᵖ × R) :=
  NatIso.ofComponents fun x =>
    (eqToIso (congrArg op (SpanShape.map_labelHom_segalMorphism β x.1.unop))).prod (Iso.refl x.2)

variable (k) in
/-- A diagram with labels maps to the product of its parts with one label. -/
def spanSplit (m : ℕ) : 𝟭 (EquivalenceCategory (IsSpanDiagram S m k)) ⟶
    Functor.pi' (fun β => spanReindex S (SegalGamma.segalMorphism m β) (𝟙 k)) ⋙ spanJoin k S m :=
  EquivalenceCategory.liftHom
    { app X := piLift fun β => Functor.whiskerRight (labelPart k R β) X.diagram
      naturality _ _ f := comp_piLift fun β => by
        ext x : 2
        exact (f.1.naturality ((labelPart k R β).app x)).symm } fun X x =>
    (X.property.1 x.2).isWeakEquivalence_pi_lift
      (fun β : Fin m => SpanShape.map_segalMorphism_labelHom β x.1.unop) (fun a ha => by
        obtain ⟨β, rfl⟩ := Fin.exists_succ_eq.2 (ne_of_mem_of_not_mem ha x.1.unop.zero_notMem)
        exact ⟨β, rfl, fun γ h => (Fin.succ_injective _ h).symm⟩) fun β =>
      ((labelPart k R β).app x).1

variable (k) in
/-- The part with one label of a product of diagrams with one label. -/
def spanPart (β : Fin m) : spanJoin k S m ⋙ spanReindex S (SegalGamma.segalMorphism m β) (𝟙 k) ⟶
    Pi.eval _ β :=
  EquivalenceCategory.liftHom
    { app X := Functor.whiskerLeft _ (Functor.whiskerLeft _ (Pi.functorπ β)) ≫
        Functor.whiskerRight (partLabel k R β).hom (X β).diagram
      naturality X Y f := by
        ext x : 2
        have h := Limits.Pi.map_π (fun γ : Fin m => (f γ).1.app (op (SpanShape.map
          (SegalGamma.labelHom m γ) (𝟙 k) (SpanShape.map (SegalGamma.segalMorphism m β) (𝟙 k)
            x.1.unop)), x.2)) β
        exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h).trans <|
          (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) ((f β).1.naturality _).symm).trans
            (Category.assoc _ _ _).symm } fun X x => by
    have (γ : Fin m) := ((X γ).property.1 x.2).kanComplex (op (SpanShape.map
      (SegalGamma.labelHom m γ) (𝟙 k) (SpanShape.map (SegalGamma.segalMorphism m β) (𝟙 k)
        x.1.unop)))
    have h := isWeakEquivalence_pi_π β fun γ hγ => ((X γ).property.1 x.2).isWeakEquivalence_toUnit
      (SpanShape.labels_map_labelHom_segalMorphism hγ x.1.unop)
    exact h.comp (isWeakEquivalence_of_isIso ((X β).diagram.map ((partLabel k R β).hom.app x)))

variable (k) in
/-- Diagrams with labels are families of diagrams with one label. -/
theorem isWeakEquivalence_pi_lift_nerveMap_spanReindex (m : ℕ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m =>
      nerveMap (spanReindex S (SegalGamma.segalMorphism m β) (𝟙 k))) := by
  let C (_ : Fin m) := EquivalenceCategory (IsSpanDiagram S (1 : ℕ) k)
  let F := Functor.pi' fun β : Fin m => spanReindex S (SegalGamma.segalMorphism m β) (𝟙 k)
  have h := isWeakEquivalence_nerveMap_of_zigzag F (spanJoin k S m) (.of_inv (spanSplit k S m))
    (.of_hom (NatTrans.pi' fun β => spanPart k S β))
  have := isIso_pi_lift_nerveMap_eval C
  have e : (Pi.lift fun β : Fin m => nerveMap (spanReindex S (SegalGamma.segalMorphism m β)
      (𝟙 k))) = nerveMap F ≫ Pi.lift fun β => nerveMap (Pi.eval C β) :=
    Limits.Pi.hom_ext _ _ fun β => by
      rw [Category.assoc, Pi.lift_π, Pi.lift_π]
      rfl
  rw [e]
  exact h.comp (isWeakEquivalence_of_isIso _)

/-- **Iterated spans of diagrams of spaces with labels** are families of iterated spans. -/
theorem isWeakEquivalence_lift_segalMorphism_spans (m : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence
      (Pi.lift fun β : Fin m => ((spans n S).map (SegalGamma.segalMorphism m β)).app k) :=
  isWeakEquivalence_pi_lift_kanReplacement_map
    (isWeakEquivalence_pi_lift_nerveMap_spanReindex k.unop S m)

end

end HigherCat
