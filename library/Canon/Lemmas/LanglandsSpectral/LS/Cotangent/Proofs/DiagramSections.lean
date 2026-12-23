import Canon.Lemmas.InfinityCat.LeftFibrationHom
import Canon.Lemmas.InfinityCat.LocalCospanSquare
import Canon.Lemmas.InfinityCat.Proofs.MapOverEquivalence
import Canon.Lemmas.InfinityCat.RelativeFibreMaps
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.FibreAlong

/-!
# Sections of a left fibration over a family of diagrams

For a left fibration `q : D ⟶ B` and a family of diagrams `θ : S ⊗ A ⟶ B` of shape `S`
parametrised by `A`, the sections of `q` over the diagrams form a left fibration over `A` whose
fibre at a parameter is the space of maps over `B` from that diagram.  Restriction along a map of
shapes is a map over `A`.

## Main definitions and results

* `LanglandsSpectral.shapeSections`, with `shapeSections.proj` and `shapeSections.restrict`.
* `LanglandsSpectral.shapeSections.leftFibrations_proj`.
* `LanglandsSpectral.shapeSections.evalAt`: the value at a vertex of the shape, a weak equivalence
  on fibres at a left anodyne vertex.
* `LanglandsSpectral.shapeSections.isWeakEquivalence_fibre_restrict`: restriction is a weak
  equivalence on a fibre when it is one on the maps out of the diagram there.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {A B D S S' : SSet.{u}} (q : D ⟶ B) (θ : S ⊗ A ⟶ B)

/-- The sections of `q` over the diagrams of the family `θ`. -/
abbrev shapeSections : SSet.{u} :=
  pullback ((ihom S).map q) (MonoidalClosed.curry θ)

/-- The parameter of a section. -/
abbrev shapeSections.proj : shapeSections q θ ⟶ A :=
  pullback.snd _ _

/-- The sections, as a map out of the shapes. -/
def shapeSections.value : S ⊗ shapeSections q θ ⟶ D :=
  MonoidalClosed.uncurry (pullback.fst _ _)

/-- The sections over the parameters form a left fibration. -/
theorem shapeSections.leftFibrations_proj (hq : SSet.leftFibrations q) :
    SSet.leftFibrations (shapeSections.proj q θ) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (IsPullback.of_hasPullback _ _) (SSet.leftFibrations_ihom_map hq S)

/-- The sections lie over their diagrams. -/
theorem shapeSections.value_comp :
    shapeSections.value q θ ≫ q = S ◁ shapeSections.proj q θ ≫ θ := by
  rw [value, ← MonoidalClosed.uncurry_natural_right, pullback.condition, proj,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]

variable (j : S' ⟶ S)

/-- The images of the parameters at a vertex of the shape. -/
abbrev alongVertex (v : S _⦋0⦌) : A ⟶ B :=
  lift (SSet.const v) (𝟙 A) ≫ θ

/-- The value of a section at a vertex of the shape. -/
def shapeSections.evalAt (v : S _⦋0⦌) : shapeSections q θ ⟶ D :=
  lift (SSet.const v) (𝟙 _) ≫ shapeSections.value q θ

/-- The value at a vertex lies over the image of the parameter. -/
@[reassoc]
theorem shapeSections.evalAt_comp (v : S _⦋0⦌) :
    shapeSections.evalAt q θ v ≫ q = shapeSections.proj q θ ≫ alongVertex θ v := by
  rw [evalAt, Category.assoc, value_comp, ← Category.assoc, lift_whiskerLeft, alongVertex,
    ← Category.assoc]
  congr 1

/-- Restriction of sections along a map of shapes. -/
abbrev shapeSections.restrict : shapeSections q θ ⟶ shapeSections q (j ▷ A ≫ θ) :=
  pullback.lift (pullback.fst _ _ ≫ (MonoidalClosed.pre j).app D) (pullback.snd _ _) (by
    rw [Category.assoc, ← (MonoidalClosed.pre j).naturality, ← Category.assoc, pullback.condition,
      Category.assoc]
    congr 1
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_curry])

/-- Restriction keeps the parameters. -/
@[reassoc (attr := simp)]
theorem shapeSections.restrict_proj :
    shapeSections.restrict q θ j ≫ shapeSections.proj q (j ▷ A ≫ θ) =
      shapeSections.proj q θ :=
  pullback.lift_snd _ _ _

/-- The value at a vertex of a restriction. -/
theorem shapeSections.restrict_evalAt (v : S' _⦋0⦌) :
    shapeSections.restrict q θ j ≫ shapeSections.evalAt q (j ▷ A ≫ θ) v =
      shapeSections.evalAt q θ (j.app _ v) := by
  have h : S' ◁ shapeSections.restrict q θ j ≫ shapeSections.value q (j ▷ A ≫ θ) =
      j ▷ shapeSections q θ ≫ shapeSections.value q θ := by
    rw [value, ← MonoidalClosed.uncurry_natural_left, restrict, pullback.lift_fst,
      MonoidalClosed.uncurry_pre_app]
    rfl
  rw [evalAt, evalAt, ← SSet.const_comp v j]
  have e : lift (SSet.const v ≫ j) (𝟙 (shapeSections q θ)) =
      lift (SSet.const v) (𝟙 _) ≫ j ▷ shapeSections q θ := by
    rw [lift_whiskerRight]
  rw [← Category.assoc]
  have e' : shapeSections.restrict q θ j ≫ lift (SSet.const v) (𝟙 _) =
      lift (SSet.const v) (𝟙 _) ≫ S' ◁ shapeSections.restrict q θ j := by
    ext : 1 <;> simp [SSet.comp_const]
  rw [e', Category.assoc, h, ← Category.assoc, ← e]

/-- The diagram of a family at a parameter. -/
abbrev diagramAt (a : A _⦋0⦌) : S ⟶ B :=
  lift (𝟙 S) (SSet.const a) ≫ θ

/-- The sections at a parameter are the maps over `B` from its diagram. -/
theorem shapeSections.exists_fibreIso (a : A _⦋0⦌) :
    ∃ e : (InfinityCat.mapOver (diagramAt θ a) q : SSet.{u}) ≅
        pullback (shapeSections.proj q θ) (SSet.const (X := Δ[0]) a),
      e.hom ≫ pullback.fst _ _ ≫ pullback.fst _ _ = InfinityCat.mapOver.toIhom _ q := by
  have sq := InfinityCat.mapOver.isPullback_ihom (diagramAt θ a) q
  have sq' := (IsPullback.of_hasPullback (shapeSections.proj q θ)
    (SSet.const (X := Δ[0]) a)).paste_horiz
      (IsPullback.of_hasPullback ((ihom S).map q) (MonoidalClosed.curry θ))
  have h : SSet.const (X := Δ[0]) a ≫ MonoidalClosed.curry θ =
      MonoidalClosed.curry (fst S Δ[0] ≫ diagramAt θ a) := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_curry, ← Category.assoc]
    rfl
  rw [h] at sq'
  exact ⟨sq.isoIsPullback _ _ sq', sq.isoIsPullback_hom_fst _ _ _ ⟩

/-- The diagram at a parameter has the image of the parameter at a vertex. -/
theorem diagramAt_app (v : S _⦋0⦌) (a : A _⦋0⦌) :
    (diagramAt θ a).app _ v = (alongVertex θ v).app _ a := by
  change θ.app _ ((v, A.map _ a) : (S ⊗ A) _⦋0⦌) = θ.app _ ((S.map _ v, a) : (S ⊗ A) _⦋0⦌)
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
  simp

/-- On maps out of the diagram the value at a vertex is evaluation there. -/
theorem shapeSections.fibreIso_evalAt (a : A _⦋0⦌)
    (e : (InfinityCat.mapOver (diagramAt θ a) q : SSet.{u}) ≅
      pullback (shapeSections.proj q θ) (SSet.const (X := Δ[0]) a))
    (he : e.hom ≫ pullback.fst _ _ ≫ pullback.fst _ _ = InfinityCat.mapOver.toIhom _ q)
    (v : S _⦋0⦌) :
    e.hom ≫ fibreMapAlong (X := Over.mk (shapeSections.proj q θ)) (Y := Over.mk q)
      (shapeSections.evalAt q θ v) (shapeSections.evalAt_comp q θ v) a =
      InfinityCat.mapOver.evalTo q (diagramAt_app θ v a) := by
  refine pullback.hom_ext (f := q) (g := SSet.const (X := Δ[0]) ((alongVertex θ v).app _ a)) ?_
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) (fibreMapAlong_fst
    (X := Over.mk (shapeSections.proj q θ)) (Y := Over.mk q) (shapeSections.evalAt q θ v)
    (shapeSections.evalAt_comp q θ v) a)).trans ?_)
  rw [evalAt, value, MonoidalClosed.uncurry_eq]
  have e' : ∀ {Z W : SSet.{u}} (g : Z ⟶ W), g ≫ lift (SSet.const v) (𝟙 _) =
      lift (SSet.const v) (𝟙 _) ≫ S ◁ g := fun g => by
    ext : 1 <;> simp [SSet.comp_const]
  refine Eq.trans ?_ (InfinityCat.mapOver.evalTo_fst q (diagramAt_app θ v a)).symm
  change e.hom ≫ pullback.fst (shapeSections.proj q θ) (SSet.const (X := Δ[0]) a) ≫ _ = _
  rw [reassoc_of% e', reassoc_of% e', ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, he, InfinityCat.mapOver.toIhom,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]

/-- **The value at a left anodyne vertex** is a weak equivalence on fibres. -/
theorem shapeSections.isWeakEquivalence_fibre_evalAt (hq : SSet.leftFibrations q) (v : S _⦋0⦌)
    (hv : SSet.leftAnodyne (SSet.const v : (Δ[0] : SSet.{u}) ⟶ S)) (a : A _⦋0⦌) :
    HigherCat.IsWeakEquivalence (fibreMapAlong (X := Over.mk (shapeSections.proj q θ))
      (Y := Over.mk q) (shapeSections.evalAt q θ v) (shapeSections.evalAt_comp q θ v) a) := by
  obtain ⟨e, he⟩ := shapeSections.exists_fibreIso q θ a
  refine HigherCat.IsWeakEquivalence.of_comp_left (HigherCat.isWeakEquivalence_of_isIso e.hom) ?_
  rw [shapeSections.fibreIso_evalAt q θ a e he v]
  exact InfinityCat.mapOver.isWeakEquivalence_evalTo (q := q) hq _ hv

/-- The diagram of a restricted family is the restricted diagram. -/
theorem comp_diagramAt (a : A _⦋0⦌) : j ≫ diagramAt θ a = diagramAt (j ▷ A ≫ θ) a := by
  simp only [diagramAt, ← Category.assoc]
  congr 1

/-- On maps out of the diagram restriction is composition with the map of shapes. -/
theorem shapeSections.fibreIso_restrict (a : A _⦋0⦌)
    (e : (InfinityCat.mapOver (diagramAt θ a) q : SSet.{u}) ≅
      pullback (shapeSections.proj q θ) (SSet.const (X := Δ[0]) a))
    (he : e.hom ≫ pullback.fst _ _ ≫ pullback.fst _ _ = InfinityCat.mapOver.toIhom _ q)
    (e' : (InfinityCat.mapOver (diagramAt (j ▷ A ≫ θ) a) q : SSet.{u}) ≅
      pullback (shapeSections.proj q (j ▷ A ≫ θ)) (SSet.const (X := Δ[0]) a))
    (he' : e'.hom ≫ pullback.fst _ _ ≫ pullback.fst _ _ = InfinityCat.mapOver.toIhom _ q) :
    e.hom ≫ SSet.pullbackFibreMap (shapeSections.restrict q θ j)
        (shapeSections.restrict_proj q θ j) (SSet.const (X := Δ[0]) a) =
      InfinityCat.mapOver.precomp j (comp_diagramAt θ j a) q ≫ e'.hom := by
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · simp only [restrict, Category.assoc, pullback.lift_fst]
    rw [he', reassoc_of% he]
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_pre_app, InfinityCat.mapOver.toIhom, InfinityCat.mapOver.toIhom,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, InfinityCat.mapOver.whiskerLeft_precomp_ev]
  · change _ ≫ _ ≫ shapeSections.proj q _ = _ ≫ _ ≫ shapeSections.proj q _
    rw [pullback.condition, ← Category.assoc, ← Category.assoc]
    congr 1
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **Restriction on the fibre at a parameter** is a weak equivalence when restriction of maps over
the base from the diagram there is one. -/
theorem shapeSections.isWeakEquivalence_fibre_restrict (a : A _⦋0⦌)
    (h : HigherCat.IsWeakEquivalence (InfinityCat.mapOver.precomp j (comp_diagramAt θ j a) q)) :
    HigherCat.IsWeakEquivalence (SSet.pullbackFibreMap (shapeSections.restrict q θ j)
      (shapeSections.restrict_proj q θ j) (SSet.const (X := Δ[0]) a)) := by
  obtain ⟨e, he⟩ := shapeSections.exists_fibreIso q θ a
  obtain ⟨e', he'⟩ := shapeSections.exists_fibreIso q (j ▷ A ≫ θ) a
  refine HigherCat.IsWeakEquivalence.of_comp_left (HigherCat.isWeakEquivalence_of_isIso e.hom) ?_
  rw [shapeSections.fibreIso_restrict q θ j a e he e' he']
  exact h.comp (HigherCat.isWeakEquivalence_of_isIso e'.hom)

end LanglandsSpectral

end
