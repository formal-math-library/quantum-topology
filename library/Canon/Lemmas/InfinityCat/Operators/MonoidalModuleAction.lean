import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.InfinityCat.Operators.MonoidalFunctor
import Canon.Lemmas.InfinityCat.Operators.TensorTriple
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Tensor triples of a monoidal infinity-category and of its modules

A tensor triple gives an isomorphism of its product with the tensor product of its factors in
the symmetric monoidal homotopy category, the one through which the operations of the triple
factor; so it is natural and compatible with symmetric monoidal functors.  In the monoidal
infinity-category underlying a symmetric monoidal one the three faces `[1] → [2]` give tensor
triples, so do the two faces out of an object over `[1]` of a tensored infinity-category, a
face pair.

See more: Lurie, *Higher algebra*, Remark 2.1.2.20 and Section 4.2.1.

## Main definitions and results

* `InfinityCat.Operators.tripleIso`, `InfinityCat.Operators.tripleIso_natural`,
  `InfinityCat.Operators.tripleIso_map`: the isomorphism of a tensor triple.
* `InfinityCat.Operators.assocColours`: the objects of the underlying infinity-category as
  objects over `{*, 1}`.
* `InfinityCat.Operators.isTensorTriple_associativeMonoidal`: tensor triples from faces.
* `InfinityCat.FacePair`: the two coCartesian faces out of an object over `[1]`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits

namespace InfinityCat

/-- The two coCartesian edges out of an object over `[1]` over the two faces `[0] → [1]`. -/
structure FacePair {M : SSet.{u}} (q : M ⟶ NDelta.{u} 1)
    (y : (fibre q (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌)
    (v₀ v₁ : (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌) where
  /-- The edge over the face that misses the first vertex. -/
  face₀ : Edge y.1 v₀.1
  /-- The edge over the face that misses the last vertex. -/
  face₁ : Edge y.1 v₁.1
  app_face₀ : q.app _ face₀.edge = (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge
  app_face₁ : q.app _ face₁.edge = (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))).edge
  isCoCartesian_face₀ : IsCoCartesianEdge q face₀.edge
  isCoCartesian_face₁ : IsCoCartesianEdge q face₁.edge

/-- The image of a face pair under a map over the base that preserves coCartesian edges. -/
def FacePair.map {M N : SSet.{u}} {q : M ⟶ NDelta.{u} 1} {q' : N ⟶ NDelta.{u} 1} {y v₀ v₁}
    (E : FacePair q y v₀ v₁) (F : M ⟶ N) (hF : F ≫ q' = q)
    (hc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (F.app _ e)) :
    FacePair q' ((fibreMap F hF _).app _ y) ((fibreMap F hF _).app _ v₀)
      ((fibreMap F hF _).app _ v₁) where
  face₀ := E.face₀.map F
  face₁ := E.face₁.map F
  app_face₀ := (congrArg (fun φ : M ⟶ _ => φ.app _ E.face₀.edge) hF).trans E.app_face₀
  app_face₁ := (congrArg (fun φ : M ⟶ _ => φ.app _ E.face₁.edge) hF).trans E.app_face₁
  isCoCartesian_face₀ := hc _ E.isCoCartesian_face₀
  isCoCartesian_face₁ := hc _ E.isCoCartesian_face₁

/-- In a coCartesian fibration every object over `[1]` has a face pair. -/
theorem FacePair.exists_facePair {M : SSet.{u}} {q : M ⟶ NDelta.{u} 1}
    (hq : IsCoCartesianFibration q)
    (y : (fibre q (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌) :
    ∃ v₀ v₁, Nonempty (FacePair q y v₀ v₁) := by
  have hy := (vertex_mem_fibre_iff _ _ _).1 y.2
  obtain ⟨e, he, hqe, hc⟩ := hq.2 y.1 (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge
    ((NDelta.edgeOf _).src_eq.trans hy.symm)
  obtain ⟨e', he', hqe', hc'⟩ := hq.2 y.1 (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))).edge
    ((NDelta.edgeOf _).src_eq.trans hy.symm)
  exact ⟨⟨M.δ 0 e, (vertex_mem_fibre_iff _ _ _).2
      ((δ_naturality_apply q 0 e).trans ((congrArg _ hqe).trans (NDelta.edgeOf _).tgt_eq))⟩,
    ⟨M.δ 0 e', (vertex_mem_fibre_iff _ _ _).2
      ((δ_naturality_apply q 0 e').trans ((congrArg _ hqe').trans (NDelta.edgeOf _).tgt_eq))⟩,
    ⟨⟨Edge.mk e he rfl, Edge.mk e' he' rfl, hqe, hqe', hc, hc'⟩⟩⟩

namespace Operators

open SymmetricMonoidalInfinityCategory

section Triple

variable {C : SymmetricMonoidalInfinityCategory.{u}} {x x' : C.total _⦋0⦌}
  {a b w a' b' w' : (underlying C.proj : SSet.{u}) _⦋0⦌} {r₀ : Edge x a.1} {r₁ : Edge x b.1}
  {t : Edge x w.1} {r₀' : Edge x' a'.1} {r₁' : Edge x' b'.1} {t' : Edge x' w'.1}

theorem disjoint_of_isTensorTriple (h : C.IsTensorTriple r₀ r₁ t) :
    Disjoint (selection (x := colourAt C a) (opClass C r₀))
      (selection (x := colourAt C b) (opClass C r₁)) :=
  (exists_iso_of_isTensorTriple h).choose

/-- The isomorphism of the product of a tensor triple with the tensor product of its factors. -/
noncomputable def tripleIso (h : C.IsTensorTriple r₀ r₁ t) :
    colourAt C w ≅ colourAt C a ⊗ colourAt C b :=
  (exists_iso_of_isTensorTriple h).choose_spec.choose.symm

/-- The operation of a tensor triple to its product, read in the tensor product. -/
@[reassoc]
theorem opClass_tripleIso (h : C.IsTensorTriple r₀ r₁ t) :
    opClass C t ≫ (tripleIso h).hom.1 = combine (isOperatorCategory_homotopyIndex C)
      (x := colourAt C a) (y := colourAt C b) (opClass C r₀) (opClass C r₁)
      (disjoint_of_isTensorTriple h) := by
  let θ := (exists_iso_of_isTensorTriple h).choose_spec.choose
  have e := (exists_iso_of_isTensorTriple h).choose_spec.choose_spec.2
  have hθ : θ.hom.1 ≫ θ.inv.1 = 𝟙 _ := congrArg Subtype.val θ.hom_inv_id
  refine (congrArg (· ≫ θ.inv.1) e.symm).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) hθ).trans (Category.comp_id _)

/-- The isomorphism is natural: commuting classes of the three operations give a commuting
square. -/
theorem tripleIso_natural (h : C.IsTensorTriple r₀ r₁ t) (h' : C.IsTensorTriple r₀' r₁' t')
    (u : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) x ⟶
      Truncated.HomotopyCategory.mk x')
    {α : colourAt C a ⟶ colourAt C a'} {β : colourAt C b ⟶ colourAt C b'}
    {γ : colourAt C w ⟶ colourAt C w'}
    (h₀ : u ≫ opClass C r₀' = opClass C r₀ ≫ α.1)
    (h₁ : u ≫ opClass C r₁' = opClass C r₁ ≫ β.1)
    (ht : u ≫ opClass C t' = opClass C t ≫ γ.1) :
    γ ≫ (tripleIso h').hom = (tripleIso h).hom ≫ (α ⊗ₘ β) := by
  refine colourHom_ext (f := opClass C t) (isUniversalArrow_edgeClass C h.2.2.2) ?_
  let hP := isOperatorCategory_homotopyIndex C
  have H : Disjoint (selection (x := colourAt C a') (opClass C r₀ ≫ α.1))
      (selection (x := colourAt C b') (opClass C r₁ ≫ β.1)) := by
    have e₀ := selection_comp_colourHom (x := colourAt C a) (y := colourAt C a') (opClass C r₀) α
    have e₁ := selection_comp_colourHom (x := colourAt C b) (y := colourAt C b') (opClass C r₁) β
    exact (congrArg₂ Disjoint e₀ e₁).mpr (disjoint_of_isTensorTriple h)
  calc opClass C t ≫ γ.1 ≫ (tripleIso h').hom.1
      = u ≫ opClass C t' ≫ (tripleIso h').hom.1 := by
        rw [← Category.assoc, ← ht, Category.assoc]
    _ = u ≫ combine hP (opClass C r₀') (opClass C r₁') (disjoint_of_isTensorTriple h') :=
        congrArg (u ≫ ·) (opClass_tripleIso h')
    _ = combine hP (x := colourAt C a') (y := colourAt C b') (opClass C r₀ ≫ α.1)
          (opClass C r₁ ≫ β.1) H :=
        (comp_combine hP u _ _ _).trans (combine_congr hP h₀ h₁ _)
    _ = combine hP (opClass C r₀) (opClass C r₁) (disjoint_of_isTensorTriple h) ≫
          (tensorMap hP α β).1 := (combine_tensorMap hP _ _ _ α β).symm
    _ = _ := (congrArg (· ≫ (tensorMap hP α β).1) (opClass_tripleIso h).symm).trans
        (Category.assoc _ _ _)

variable {D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f)

/-- A symmetric monoidal functor keeps tensor triples. -/
theorem isTensorTriple_map (h : C.IsTensorTriple r₀ r₁ t) :
    D.IsTensorTriple (a := ((underlyingMap f hf.1).app _ a).1)
      (b := ((underlyingMap f hf.1).app _ b).1) (w := ((underlyingMap f hf.1).app _ w).1)
      (r₀.map f) (r₁.map f) (t.map f) :=
  have hb : ∀ e, D.proj.app _ (f.app _ e) = C.proj.app (op ⦋1⦌) e := fun e =>
    congrArg (fun φ => φ.app _ e) hf.1
  ⟨⟨(hb _).trans h.1.1, hf.2 _ h.1.2⟩, ⟨(hb _).trans h.2.1.1, hf.2 _ h.2.1.2⟩,
    ⟨(hb _).trans h.2.2.1, hf.2 _ h.2.2.2⟩⟩

/-- The isomorphism of the image of a tensor triple is the image of the isomorphism, followed by
the comparison of tensor products. -/
theorem tripleIso_map (h : C.IsTensorTriple r₀ r₁ t) :
    (tripleIso (a := (underlyingMap f hf.1).app _ a) (b := (underlyingMap f hf.1).app _ b)
        (w := (underlyingMap f hf.1).app _ w) (isTensorTriple_map hf h)).hom ≫
        (tensorComparison (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
          (ofSymMon hf) (colourAt C a) (colourAt C b)).hom =
      (colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
        (ofSymMon hf)).map (tripleIso h).hom := by
  let hP := isOperatorCategory_homotopyIndex C
  let hP' := isOperatorCategory_homotopyIndex D
  let R := ofSymMon hf
  refine colourHom_ext (x := R.colour (colourAt C w))
    (f := R.op (x := colourAt C w) (opClass C t))
    (R.preservesUniversal _ (isUniversalArrow_edgeClass C h.2.2.2)) ?_
  have e₁ : R.op (x := colourAt C w) (opClass C t) ≫
      (tripleIso (a := (underlyingMap f hf.1).app _ a) (b := (underlyingMap f hf.1).app _ b)
        (w := (underlyingMap f hf.1).app _ w) (isTensorTriple_map hf h)).hom.1 =
        combine hP' (R.op (x := colourAt C a) (opClass C r₀))
          (R.op (x := colourAt C b) (opClass C r₁))
          (disjoint_op R (disjoint_of_isTensorTriple h)) :=
    opClass_tripleIso (a := (underlyingMap f hf.1).app _ a) (b := (underlyingMap f hf.1).app _ b)
      (w := (underlyingMap f hf.1).app _ w) (isTensorTriple_map hf h)
  have e₂ := combine_tensorComparison hP hP' R (x := colourAt C a) (y := colourAt C b)
    (opClass C r₀) (opClass C r₁) (disjoint_of_isTensorTriple h)
  have e₃ : R.functor.map (opClass C t ≫ (tripleIso h).hom.1) =
      R.functor.map (opClass C t) ≫ R.functor.map (tripleIso h).hom.1 := R.functor.map_comp _ _
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) e₁).trans (e₂.trans ?_)
  exact (congrArg R.functor.map (opClass_tripleIso h)).symm.trans e₃

end Triple

/-- The homotopy category of the underlying infinity-category of the monoidal infinity-category
of `C`, as the category of objects over `{*, 1}`. -/
noncomputable def assocColours (C : SymmetricMonoidalInfinityCategory.{u}) :
    ((truncation 2).obj
        (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u})).HomotopyCategory ⥤
      Colours (isOperatorCategory_homotopyIndex C) :=
  Truncated.mapHomotopyCategory ((truncation 2).map (associativeUnderlying C.proj)) ⋙
    underlyingToColours C

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- An edge over the cut of a map of `Δ` in the monoidal infinity-category, in the symmetric
monoidal one. -/
theorem proj_app_fst {e : (associativeMonoidalTotal C.proj) _⦋1⦌} {m n : ℕ}
    {φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌}
    (he : (associativeMonoidal C.proj).app _ e = (NDelta.edgeOf φ).edge) :
    C.proj.app _ ((pullback.fst C.proj (NDelta.cut 1)).app _ e) = ComposableArrows.mk₁
      ((DeltaN.cut.{u} 1).map (Quiver.Hom.op (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋m⦌) ⟶
        DeltaN.of (fun _ : Fin 1 => ⦋n⦌) from fun _ => φ))) :=
  ((congrArg (fun ψ : pullback C.proj (NDelta.cut.{u} 1) ⟶ NFin.{u} => ψ.app _ e)
    pullback.condition).trans (congrArg ((NDelta.cut 1).app _) he)).trans (nerveMap_app_mk₁ _ _)

/-- An edge that is coCartesian in the monoidal infinity-category is so in the symmetric
monoidal one. -/
theorem isCoCartesianEdge_fst {e : (associativeMonoidalTotal C.proj) _⦋1⦌}
    (he : IsCoCartesianEdge (associativeMonoidal C.proj) e) :
    IsCoCartesianEdge C.proj ((pullback.fst C.proj (NDelta.cut 1)).app _ e) :=
  (Straightening.isCoCartesianEdge_app_iff_of_isPullback
    C.isSymmetricMonoidal.isCoCartesianFibration (IsPullback.of_hasPullback _ _) e).2 he

/-- CoCartesian edges over the three faces `[1] → [2]` give a tensor triple. -/
theorem isTensorTriple_associativeMonoidal {s : (associativeMonoidalTotal C.proj) _⦋0⦌}
    {a b c : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) _⦋0⦌}
    {l : Edge s a.1} {r : Edge s b.1} {m : Edge s c.1}
    (hl : (associativeMonoidal C.proj).app _ l.edge =
      (NDelta.edgeOf (SimplexCategory.δ (2 : Fin 3))).edge)
    (hr : (associativeMonoidal C.proj).app _ r.edge =
      (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 3))).edge)
    (hm : (associativeMonoidal C.proj).app _ m.edge =
      (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 3))).edge)
    (cl : IsCoCartesianEdge (associativeMonoidal C.proj) l.edge)
    (cr : IsCoCartesianEdge (associativeMonoidal C.proj) r.edge)
    (cm : IsCoCartesianEdge (associativeMonoidal C.proj) m.edge) :
    C.IsTensorTriple (a := ((associativeUnderlying C.proj).app _ a).1)
      (b := ((associativeUnderlying C.proj).app _ b).1)
      (w := ((associativeUnderlying C.proj).app _ c).1)
      (l.map (pullback.fst C.proj (NDelta.cut 1))) (r.map (pullback.fst C.proj (NDelta.cut 1)))
      (m.map (pullback.fst C.proj (NDelta.cut 1))) := by
  refine ⟨⟨(proj_app_fst hl).trans (congrArg ComposableArrows.mk₁ ?_), isCoCartesianEdge_fst cl⟩,
    ⟨(proj_app_fst hr).trans (congrArg ComposableArrows.mk₁ ?_), isCoCartesianEdge_fst cr⟩,
    ⟨(proj_app_fst hm).trans (congrArg ComposableArrows.mk₁ ?_), isCoCartesianEdge_fst cm⟩⟩
  all_goals (funext (j : Fin 2); fin_cases j <;> rfl)

end Operators

end InfinityCat
