/-
The edges at a crossing are large on the rows of the layers, checked cheaply.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.EdgeLarge
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.ResolutionKernels
import Canon.Lemmas.Diagram.StepEdges
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelModels.RowObjects

/-!
# The edges at a crossing on the rows

As in `Kh/EdgeLargeRows`: if the crossing kernel next to a map `δ` of the two resolutions exchanges
the dots at the places of the crossing, and the vertical resolution keeps them, the edge by `δ`
kills only what their sum kills, or reaches all that it reaches.  The maps of rows are compared
with transforms through a lemma on functors of rows that are variables, and the hypothesis on
their components is stated through `rowEval`, so that the kernel does not unfold transforms.

## Main results

* `KhovanovStudies.KernelModels.crossingStepEvalIso`, with `map_app_eq_conj` for its use
* `KhovanovStudies.KernelModels.ker_crossingEdge_le`, `range_crossingEdge_le`
-/

noncomputable section

open CategoryTheory Pretriangulated AlgebraicGeometry GradedRingDiagram Diagram

open CautisKamnitzer

namespace KhovanovStudies.KernelModels

/-- A factorisation of a natural morphism behind a map passes to isomorphic objects. -/
theorem exists_app_eq_comp_of_iso {C : Type*} [Category* C] {S : C ⥤ C} (τ : 𝟭 C ⟶ S)
    {X X' Z Z' : C} (e : X ≅ Z) (e' : X' ≅ Z') {f : Z ⟶ Z'} {η : X ⟶ X'}
    (hη : η = e.hom ≫ f ≫ e'.inv) (h : ∃ g, τ.app Z = f ≫ g) : ∃ g, τ.app X = η ≫ g := by
  obtain ⟨g, hg⟩ := h
  refine ⟨e'.hom ≫ g ≫ S.map e.inv, ?_⟩
  have hn := τ.naturality e.inv
  simp only [Functor.id_map, Functor.id_obj] at hn
  rw [hη, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc f, ← hg, ← hn,
    Iso.hom_inv_id_assoc]

/-- A factorisation of a natural morphism in front of a map passes to isomorphic objects. -/
theorem exists_app_eq_map_of_iso {C : Type*} [Category* C] {S : C ⥤ C} (τ : 𝟭 C ⟶ S)
    {X X' Z Z' : C} (e : X ≅ Z) (e' : X' ≅ Z') {f : Z ⟶ Z'} {η : X ⟶ X'}
    (hη : η = e.hom ≫ f ≫ e'.inv) (h : ∃ g, τ.app Z' = g ≫ S.map f) :
    ∃ g, τ.app X' = g ≫ S.map η := by
  obtain ⟨g, hg⟩ := h
  refine ⟨e'.hom ≫ g ≫ S.map e.inv, ?_⟩
  have hn := τ.naturality e'.inv
  simp only [Functor.id_map, Functor.id_obj] at hn
  rw [hη, S.map_comp, S.map_comp, Category.assoc, Category.assoc, ← Category.assoc (S.map e.inv),
    ← S.map_comp, Iso.inv_hom_id, S.map_id, Category.id_comp, ← Category.assoc g, ← hg, ← hn,
    Iso.hom_inv_id_assoc]

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The morphism of the unit direction at a place. -/
abbrev placeTheta {n : ℕ} (hn : n < N) (a : ℕ) :=
  directionTheta hn 2 w (Pi.single a 1)

variable {w}

/-- The dots at two neighbouring places add up to the difference of their morphisms, up to
sign. -/
theorem rowDot_add_apply {n : ℕ} (i : ℕ) (X : RowCategory w N n) (h : PLift (n < N)) :
    ((rowDot w N n i).app X + (rowDot w N n (i + 1)).app X) h =
      ((-1 : ℤ) ^ i) • (placeTheta w h.down i - placeTheta w h.down (i + 1)).app (X h) := by
  show ((-1 : ℤ) ^ i) • (placeTheta w h.down i).app (X h) +
    ((-1 : ℤ) ^ (i + 1)) • (placeTheta w h.down (i + 1)).app (X h) = _
  rw [NatTrans.app_sub, smul_sub, pow_succ, mul_neg_one, neg_smul, sub_eq_add_neg]

/-- The sum of two dots factors behind a map if it does on the rows that fit. -/
theorem exists_rowDot_add_eq_comp {n : ℕ} (i : ℕ) {X X' : RowCategory w N n} (η : X ⟶ X')
    (h : ∀ h : PLift (n < N), ∃ g, (placeTheta w h.down i - placeTheta w h.down (i + 1)).app (X h) =
      η h ≫ g) :
    ∃ g : X' ⟶ (rowShift w N n).obj X,
      (rowDot w N n i).app X + (rowDot w N n (i + 1)).app X = η ≫ g := by
  choose g hg using h
  refine ⟨fun h' => ((-1 : ℤ) ^ i) • g h', funext fun h' => ?_⟩
  show _ = η h' ≫ (((-1 : ℤ) ^ i) • g h')
  rw [rowDot_add_apply, hg h', Preadditive.comp_zsmul]

/-- The sum of two dots factors in front of a map if it does on the rows that fit. -/
theorem exists_rowDot_add_eq_map {n : ℕ} (i : ℕ) {X X' : RowCategory w N n} (η : X ⟶ X')
    (h : ∀ h : PLift (n < N), ∃ g,
      (placeTheta w h.down i - placeTheta w h.down (i + 1)).app (X' h) =
        g ≫ (rowDotShift w N n h).map (η h)) :
    ∃ g : X' ⟶ (rowShift w N n).obj X,
      (rowDot w N n i).app X' + (rowDot w N n (i + 1)).app X' = g ≫ (rowShift w N n).map η := by
  choose g hg using h
  refine ⟨fun h' => ((-1 : ℤ) ^ i) • g h', funext fun h' => ?_⟩
  show _ = (((-1 : ℤ) ^ i) • g h') ≫ (rowDotShift w N n h').map (η h')
  rw [rowDot_add_apply, hg h', Preadditive.zsmul_comp]

/-- The sum of additive functors to modules is additive on maps. -/
theorem ofHom_lmap_map_add {C : Type*} [Category* C] [Preadditive C] {I : Type}
    [DecidableEq I] (F : I → C ⥤ ModuleCat.{0} ℂ) (hF : ∀ i, (F i).Additive) {X Y : C}
    (f g : X ⟶ Y) :
    ModuleCat.ofHom (DirectSum.lmap fun i => ((F i).map (f + g)).hom) =
      ModuleCat.ofHom (DirectSum.lmap fun i => ((F i).map f).hom) +
        ModuleCat.ofHom (DirectSum.lmap fun i => ((F i).map g).hom) := by
  refine ModuleCat.hom_ext (DirectSum.linearMap_ext ℂ fun p => LinearMap.ext fun v => ?_)
  have := hF p
  simp [Functor.map_add]

/-- The total cohomology at the point is additive. -/
instance totalValue_additive : (totalValue w N).Additive where
  map_add {_ _ f g} :=
    ofHom_lmap_map_add (fun p : ℤ × ℤ => pointPiece w N p.1 p.2) (fun _ => inferInstance) f g

/-- The values of the words of layers are additive. -/
instance layerFunctors_along_additive (hN : 0 < N) : ∀ (B : List LayerStep) (n : ℕ),
    ((layerFunctors w hN).along B n).Additive
  | [], 0 => ⟨fun {_ _ f g} => (totalValue w N).map_add (f := f ⟨hN⟩) (g := g ⟨hN⟩)⟩
  | [], _ + 1 => ⟨fun {_ _ _ _} => ModuleCat.hom_ext (LinearMap.ext fun _ =>
      Subsingleton.elim (α := PUnit) _ _)⟩
  | s :: B, n => by
    have := layerFunctors_along_additive hN B (afterLayer s n)
    exact inferInstanceAs (layerStepFunctor w N s n ⋙ (layerFunctors w hN).along B _).Additive

/-- A natural map of functors of families whose component at `j` is compared with transforms is
the conjugate of the transform, after the transports along equalities of the transforms. -/
theorem map_app_eq_conj {R D D' : Type*} [Category* R] [Category* D] [Category* D'] {F F' : R ⥤ R}
    {E : R ⥤ D'} {E₀ : R ⥤ D} {T T' U U' : D ⥤ D'} {τ : F ⟶ F'} {ψ : T ⟶ T'} {φ : U ⟶ U'}
    {e : F ⋙ E ≅ E₀ ⋙ T} {e' : F' ⋙ E ≅ E₀ ⋙ T'} {h : T = U} {h' : T' = U'}
    (hk : ψ ≫ eqToHom h' = eqToHom h ≫ φ) {Y : R}
    (h₀ : E.map (τ.app Y) ≫ e'.hom.app Y = e.hom.app Y ≫ ψ.app (E₀.obj Y)) :
    E.map (τ.app Y) = (e ≪≫ Functor.isoWhiskerLeft E₀ (eqToIso h)).hom.app Y ≫
      φ.app (E₀.obj Y) ≫ (e' ≪≫ Functor.isoWhiskerLeft E₀ (eqToIso h')).inv.app Y := by
  subst h h'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hk
  subst hk
  simp [← reassoc_of% h₀]

variable {m i : ℕ}

variable (w) in
/-- A resolved layer at a crossing acts on a row that fits by the transform of its kernel. -/
def crossingStepEvalIso (hi : i < m + 1) (b e : Bool) (hm : m + 2 < N) :
    layerStepFunctor w N (.inr ((b, e), i)) (m + 2) ⋙ rowEval w N (m + 2) hm ≅
      rowEval w N (m + 2) hm ⋙
        (selfTransform hm.le 2 w).obj (resolutionKernel w hm.le b e ⟨i, hi⟩) :=
  @Iso.trans _ _ _ (rowEval w N (m + 2) hm ⋙
      (selfTransform hm.le 2 w).obj (layerKernel w N (.inr ((b, e), i)) (m + 2) hm.le hm.le)) _
    (rowTransformEvalIso hm hm)
    (Functor.isoWhiskerLeft _ (eqToIso (congrArg
      (fun K => (selfTransform hm.le 2 w).obj K)
      (layerKernel_resolution w b e (Nat.le_of_lt_succ hi) hm.le))))

/-- The sum of two dots factors in front of a map between values of functors of rows if it does
on their transforms. -/
theorem exists_rowDot_add_eq_map_transform {n : ℕ} (i : ℕ)
    {F F' : RowCategory w N n ⥤ RowCategory w N n}
    {G G' : ∀ hm : n < N,
      DerivedCategory (chartDiagram hm.le 2 w).Modules ⥤
        DerivedCategory (chartDiagram hm.le 2 w).Modules}
    (e : ∀ hm, F ⋙ rowEval w N n hm ≅ rowEval w N n hm ⋙ G hm)
    (e' : ∀ hm, F' ⋙ rowEval w N n hm ≅ rowEval w N n hm ⋙ G' hm)
    {Y : RowCategory w N n} {η : F.obj Y ⟶ F'.obj Y}
    {f : ∀ hm, (G hm).obj (Y ⟨hm⟩) ⟶ (G' hm).obj (Y ⟨hm⟩)}
    (hη : ∀ hm : n < N, (rowEval w N n hm).map η = (e hm).hom.app Y ≫ f hm ≫ (e' hm).inv.app Y)
    (h : ∀ hm : n < N, ∃ g,
      (placeTheta w hm i - placeTheta w hm (i + 1)).app ((G' hm).obj (Y ⟨hm⟩)) =
        g ≫ (rowDotShift w N n ⟨hm⟩).map (f hm)) :
    ∃ g : F'.obj Y ⟶ (rowShift w N n).obj (F.obj Y),
      (rowDot w N n i).app (F'.obj Y) + (rowDot w N n (i + 1)).app (F'.obj Y) =
        g ≫ (rowShift w N n).map η :=
  exists_rowDot_add_eq_map i η fun hm =>
    exists_app_eq_map_of_iso _ ((e hm.down).app Y) ((e' hm.down).app Y) (hη hm.down) (h hm.down)

/-- The sum of two dots factors behind a map between values of functors of rows if it does on
their transforms. -/
theorem exists_rowDot_add_eq_comp_transform {n : ℕ} (i : ℕ)
    {F F' : RowCategory w N n ⥤ RowCategory w N n}
    {G G' : ∀ hm : n < N,
      DerivedCategory (chartDiagram hm.le 2 w).Modules ⥤
        DerivedCategory (chartDiagram hm.le 2 w).Modules}
    (e : ∀ hm, F ⋙ rowEval w N n hm ≅ rowEval w N n hm ⋙ G hm)
    (e' : ∀ hm, F' ⋙ rowEval w N n hm ≅ rowEval w N n hm ⋙ G' hm)
    {Y : RowCategory w N n} {η : F.obj Y ⟶ F'.obj Y}
    {f : ∀ hm, (G hm).obj (Y ⟨hm⟩) ⟶ (G' hm).obj (Y ⟨hm⟩)}
    (hη : ∀ hm : n < N, (rowEval w N n hm).map η = (e hm).hom.app Y ≫ f hm ≫ (e' hm).inv.app Y)
    (h : ∀ hm : n < N, ∃ g,
      (placeTheta w hm i - placeTheta w hm (i + 1)).app ((G hm).obj (Y ⟨hm⟩)) = f hm ≫ g) :
    ∃ g : F'.obj Y ⟶ (rowShift w N n).obj (F.obj Y),
      (rowDot w N n i).app (F.obj Y) + (rowDot w N n (i + 1)).app (F.obj Y) = η ≫ g :=
  exists_rowDot_add_eq_comp i η fun hm =>
    exists_app_eq_comp_of_iso _ ((e hm.down).app Y) ((e' hm.down).app Y) (hη hm.down) (h hm.down)

variable (hN : 0 < N) (hi : i < m + 1) {B : List LayerStep}
  {Y : RowCategory w N (m + 2)}

/-- **An edge out of the vertical resolution is large**: it kills only what the sum of the two dots
above the crossing kills. -/
theorem ker_crossingEdge_le
    {η : (layerStepFunctor w N (.inr ((false, false), i)) (m + 2)).obj Y ⟶
      (layerStepFunctor w N (.inr ((true, true), i)) (m + 2)).obj Y}
    {δ : ∀ hm : m + 2 < N, resolutionKernel w hm.le false false ⟨i, hi⟩ ⟶
      resolutionKernel w hm.le true true ⟨i, hi⟩}
    (hη : ∀ hm : m + 2 < N, (rowEval w N (m + 2) hm).map η =
      (crossingStepEvalIso w hi false false hm).hom.app Y ≫
      ((selfTransform hm.le 2 w).map (δ hm)).app (Y ⟨hm⟩) ≫
        (crossingStepEvalIso w hi true true hm).inv.app Y)
    {K : ∀ hm : m + 2 < N, DerivedCategory (crossingProduct hm.le 2 w).Modules}
    {q : ∀ hm, K hm ⟶ resolutionKernel w hm.le false false ⟨i, hi⟩}
    {p : ∀ hm, resolutionKernel w hm.le true true ⟨i, hi⟩ ⟶ (K hm)⟦(1 : ℤ)⟧}
    (hT : ∀ hm, Triangle.mk (q hm) (δ hm) (p hm) ∈ distTriang _)
    (hK : ∀ hm, TransformsDot hm.le 2 w (K hm) (placeTheta w hm i) (placeTheta w hm (i + 1))
        (Y ⟨hm⟩) ∧ TransformsDot hm.le 2 w (K hm) (placeTheta w hm (i + 1)) (placeTheta w hm i)
        (Y ⟨hm⟩))
    (hA : ∀ (hm : m + 2 < N) (a : ℕ), TransformsDot hm.le 2 w
      (resolutionKernel w hm.le false false ⟨i, hi⟩) (placeTheta w hm a) (placeTheta w hm a)
      (Y ⟨hm⟩)) :
    LinearMap.ker (((layerFunctors w hN).along B (m + 2)).map η).hom ≤
      LinearMap.ker
        ((layerFunctors w hN).dotEnd (.inr ((false, false), i) :: B) Y (B.length, i) +
          (layerFunctors w hN).dotEnd (.inr ((false, false), i) :: B) Y (B.length, i + 1)) := by
  obtain ⟨g, hg⟩ := exists_rowDot_add_eq_comp_transform i
    (crossingStepEvalIso w hi false false) (crossingStepEvalIso w hi true true) hη fun hm =>
      exists_app_eq_map_comp (hT hm) (hK hm).1 (hK hm).2 (hA hm i) (hA hm (i + 1))
  rw [StepFunctors.dotEnd_cons _ B Y le_rfl, StepFunctors.dotEnd_cons _ B Y le_rfl]
  exact StepFunctors.ker_map_le_ker_dotEnd_add (F := layerFunctors w hN) B hg

/-- **An edge into the vertical resolution is large**: it reaches all that the sum of the two dots
above the crossing reaches. -/
theorem range_crossingEdge_le
    {η : (layerStepFunctor w N (.inr ((true, false), i)) (m + 2)).obj Y ⟶
      (layerStepFunctor w N (.inr ((false, true), i)) (m + 2)).obj Y}
    {δ : ∀ hm : m + 2 < N, resolutionKernel w hm.le true false ⟨i, hi⟩ ⟶
      resolutionKernel w hm.le false true ⟨i, hi⟩}
    (hη : ∀ hm : m + 2 < N, (rowEval w N (m + 2) hm).map η =
      (crossingStepEvalIso w hi true false hm).hom.app Y ≫
      ((selfTransform hm.le 2 w).map (δ hm)).app (Y ⟨hm⟩) ≫
        (crossingStepEvalIso w hi false true hm).inv.app Y)
    {K : ∀ hm : m + 2 < N, DerivedCategory (crossingProduct hm.le 2 w).Modules}
    {j : ∀ hm, resolutionKernel w hm.le false true ⟨i, hi⟩ ⟶ K hm}
    {p : ∀ hm, K hm ⟶ (resolutionKernel w hm.le true false ⟨i, hi⟩)⟦(1 : ℤ)⟧}
    (hT : ∀ hm, Triangle.mk (δ hm) (j hm) (p hm) ∈ distTriang _)
    (hK : ∀ hm, TransformsDot hm.le 2 w (K hm) (placeTheta w hm i) (placeTheta w hm (i + 1))
        (Y ⟨hm⟩) ∧ TransformsDot hm.le 2 w (K hm) (placeTheta w hm (i + 1)) (placeTheta w hm i)
        (Y ⟨hm⟩))
    (hB : ∀ (hm : m + 2 < N) (a : ℕ), TransformsDot hm.le 2 w
      (resolutionKernel w hm.le false true ⟨i, hi⟩) (placeTheta w hm a) (placeTheta w hm a)
      (Y ⟨hm⟩)) :
    LinearMap.range
        ((layerFunctors w hN).dotEnd (.inr ((false, true), i) :: B) Y (B.length, i) +
          (layerFunctors w hN).dotEnd (.inr ((false, true), i) :: B) Y (B.length, i + 1)) ≤
      LinearMap.range (((layerFunctors w hN).along B (m + 2)).map η).hom := by
  obtain ⟨g, hg⟩ := exists_rowDot_add_eq_map_transform i
    (crossingStepEvalIso w hi true false) (crossingStepEvalIso w hi false true) hη fun hm =>
      exists_app_eq_comp_map (hT hm) (hK hm).1 (hK hm).2 (hB hm i) (hB hm (i + 1))
  rw [StepFunctors.dotEnd_cons _ B Y le_rfl, StepFunctors.dotEnd_cons _ B Y le_rfl]
  exact StepFunctors.range_dotEnd_add_le_range_map (F := layerFunctors w hN) B hg

end KhovanovStudies.KernelModels

end
