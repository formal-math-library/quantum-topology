import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCover
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.DerivedGeometry.SliceTriangle
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.MarkedDescent.SliceTransport

/-!
# Descent along sets of points that agree on clopen parts

Let `F` be a functor of sets on the points of a prestack in groupoids that is non-empty at every
point over a reduced algebra, and any two values of which agree on clopen parts of the spectrum.
Over the slice under a dg point the dg points of the elements of `F` have the sheet through a
chosen element, and every object is on it locally on clopen parts.  So sections descend along the
elements of `F`.

## Main results

* `LanglandsTheory.isIso_sheet_comp`: the sheet through an element is a section.
* `LanglandsTheory.descends_elementsProj_of_clopen`: descent.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  Limits DerivedGeometry DerivedGeometry.ClassicalPrestack
open InfinityCat.MarkedPair (Descends)
open InfinityCat.MappingFamily (family toBase toFamily toFamily_comp isPullback_toFamily_toBase)

noncomputable section

namespace LanglandsTheory

section Elements

variable {C : Type (u + 1)} [Category.{u} C] {F : C ⥤ Type u}

/-- Two morphisms of elements with the same source and the same morphism under them have the same
target. -/
theorem elements_tgt_eq {x x' y y' : F.Elements} (m : x ⟶ y) (m' : x' ⟶ y') (hx : x = x')
    (h₁ : x.1 = x'.1) (h₂ : y.1 = y'.1)
    (h : m.1 = eqToHom h₁ ≫ m'.1 ≫ eqToHom h₂.symm) : y = y' := by
  subst hx
  obtain ⟨b, v⟩ := y
  obtain ⟨b', v'⟩ := y'
  obtain rfl : b = b' := h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact congrArg (Sigma.mk b) (m.2.symm.trans ((congrArg (fun f => F.map f x.2) h).trans m'.2))

/-- A chain of elements is determined by its chain under it and its vertices. -/
theorem elements_chain_ext {n : ℕ} {s t : ComposableArrows F.Elements n}
    (hπ : s ⋙ CategoryOfElements.π F = t ⋙ CategoryOfElements.π F)
    (hobj : ∀ i, s.obj i = t.obj i) : s = t := by
  refine CategoryTheory.Functor.ext hobj fun i j f => (CategoryOfElements.π F).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom hπ f

/-- The chain of elements over a chain that starts at an element. -/
def chainOfElement {n : ℕ} (τ : ComposableArrows C n) (a : F.obj (τ.obj 0)) :
    ComposableArrows F.Elements n where
  obj i := ⟨τ.obj i, F.map (τ.map (homOfLE (Fin.zero_le i))) a⟩
  map {i j} f := CategoryOfElements.homMk _ _ (τ.map f) (by
    rw [← Functor.map_comp_apply, ← τ.map_comp]
    rfl)
  map_id i := CategoryOfElements.ext _ _ _ (τ.map_id i)
  map_comp f g := CategoryOfElements.ext _ _ _ (τ.map_comp f g)

/-- The element pushed along a morphism followed by a renaming. -/
theorem mk_map_comp_eqToHom {c a b : C} (g : c ⟶ a) (h : a = b) (v : F.obj c) :
    (⟨b, F.map (g ≫ eqToHom h) v⟩ : F.Elements) = ⟨a, F.map g v⟩ := by
  subst h
  simp

/-- An edge of a nerve that is the edge between two places of a chain gives the arrow between
them. -/
theorem homEquiv_eq_of_edge_eq {n : ℕ} (τ : ComposableArrows C n) {i j : Fin (n + 1)} (hij : i ≤ j)
    {x y : (nerve C) _⦋0⦌} (ε : SSet.Edge x y)
    (hε : ε.edge = (nerve C).map (SimplexCategory.mkOfLe i j hij).op τ) :
    ∃ (h₁ : nerveEquiv x = τ.obj i) (h₂ : nerveEquiv y = τ.obj j),
      nerve.homEquiv ε = eqToHom h₁ ≫ τ.map (homOfLE hij) ≫ eqToHom h₂.symm := by
  obtain ⟨e, rfl, rfl⟩ := ε
  subst hε
  exact ⟨rfl, rfl, rfl⟩

section Sheet

variable {K S : SSet.{u + 1}} {q : K ⟶ nerve F.Elements} {c : K ⟶ S} {G : S ⟶ nerve C}
  (sq : IsPullback q c (nerveMap (CategoryOfElements.π F)) G) {a₀ : C}
  (g : ∀ a : S _⦋0⦌, a₀ ⟶ nerveEquiv (G.app _ a))
  (hg : ∀ {a b : S _⦋0⦌} (s : SSet.Edge a b), g a ≫ nerve.homEquiv (s.map G) = g b)
  (v₀ : F.obj a₀)

/-- The element carried to an object along its morphism from the base. -/
def pushedElement (a : S _⦋0⦌) : F.Elements := ⟨_, F.map (g a) v₀⟩

/-- The objects whose element is the one carried there. -/
def sheet : Set (K _⦋0⦌) :=
  {κ | nerveEquiv (q.app _ κ) = pushedElement g v₀ (c.app _ κ)}

include sq in
/-- Elements lie over the objects. -/
theorem fst_nerveEquiv_app (κ : K _⦋0⦌) :
    (nerveEquiv (q.app _ κ)).1 = nerveEquiv (G.app _ (c.app _ κ)) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) κ
  exact congrArg nerveEquiv h

include sq hg in
/-- Along an arrow the element carried to the source goes to that carried to the target. -/
theorem mk_map_eq_pushedElement {κ κ' : K _⦋0⦌} (ε : SSet.Edge κ κ')
    (w : F.obj (nerveEquiv (q.app _ κ)).1)
    (hw : (⟨_, w⟩ : F.Elements) = pushedElement g v₀ (c.app _ κ)) :
    (⟨_, F.map (nerve.homEquiv (ε.map q)).1 w⟩ : F.Elements) =
      pushedElement g v₀ (c.app _ κ') := by
  let m' : pushedElement g v₀ (c.app _ κ) ⟶ pushedElement g v₀ (c.app _ κ') :=
    CategoryOfElements.homMk _ _ (nerve.homEquiv ((ε.map c).map G))
      ((Functor.map_comp_apply F _ _ v₀).symm.trans (congrArg (fun f => F.map f v₀) (hg (ε.map c))))
  refine elements_tgt_eq (CategoryOfElements.homMk (⟨_, w⟩ : F.Elements)
    ⟨_, F.map (nerve.homEquiv (ε.map q)).1 w⟩ _ rfl) m' hw (congrArg Sigma.fst hw)
    (fst_nerveEquiv_app sq κ') ?_
  have h₁ := InfinityCat.homEquiv_map_nerveMap (CategoryOfElements.π F) (ε.map q)
  exact h₁.symm.trans (homEquiv_map_eq sq.w ε)

include sq hg in
/-- The sheet is closed along arrows. -/
theorem mem_sheet_of_edge {κ κ' : K _⦋0⦌} (ε : SSet.Edge κ κ')
    (h : κ ∈ sheet g v₀ (q := q) (c := c)) :
    κ' ∈ sheet g v₀ (q := q) (c := c) :=
  (congrArg (Sigma.mk _) (nerve.homEquiv (ε.map q)).2.symm).trans
    (mk_map_eq_pushedElement sq g hg v₀ ε _ h)

include sq hg in
/-- **The sheet is a section.** -/
theorem isIso_sheet_comp :
    IsIso ((InfinityCat.fullSubcomplex K (sheet g v₀ (q := q) (c := c))).ι ≫ c) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun d => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · rintro ⟨κ, hκ⟩ ⟨κ', hκ'⟩ h
    refine Subtype.ext (Types.ext_of_isPullback (sq.map ((evaluation _ _).obj d)) ?_ h)
    have hπ := fun κ'' => ConcreteCategory.congr_hom (NatTrans.congr_app sq.w d) κ''
    refine elements_chain_ext ((hπ κ).trans ((congrArg (G.app d) h).trans (hπ κ').symm)) fun i => ?_
    have hi : ∀ κ'' : K.obj d,
        (show ComposableArrows F.Elements d.unop.len from q.app d κ'').obj i =
        nerveEquiv (q.app _ (K.map (SimplexCategory.const ⦋0⦌ d.unop i).op κ'')) := fun κ'' => by
      rw [NatTrans.naturality_apply]
      rfl
    refine (hi κ).trans (Eq.trans ?_ (hi κ').symm)
    refine ((hκ _).trans (congrArg (pushedElement g v₀) ?_)).trans (hκ' _).symm
    exact ((NatTrans.naturality_apply c _ κ).trans (congrArg _ h)).trans
      (NatTrans.naturality_apply c _ κ').symm
  · intro σ
    let n := d.unop.len
    let A : ComposableArrows C n := G.app d σ
    let v := fun i : Fin (n + 1) => S.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ
    have hA : ∀ i, nerveEquiv (G.app _ (v i)) = A.obj i := fun i => by
      rw [NatTrans.naturality_apply]
      rfl
    obtain ⟨κ, hκz, hκ⟩ := Types.exists_of_isPullback (sq.map ((evaluation _ _).obj d))
      (chainOfElement A (F.map (g (v 0) ≫ eqToHom (hA 0)) v₀)) σ rfl
    refine ⟨⟨κ, fun i => ?_⟩, hκ⟩
    let l : Fin (n + 1) := i.toOrderHom 0
    have h₁ : nerveEquiv (q.app _ (K.map i.op κ)) =
        (chainOfElement A (F.map (g (v 0) ≫ eqToHom (hA 0)) v₀)).obj l := by
      rw [NatTrans.naturality_apply]
      exact congrArg (fun s : ComposableArrows F.Elements n => s.obj l) hκz
    have h₂ : c.app _ (K.map i.op κ) = v l :=
      (NatTrans.naturality_apply c _ κ).trans ((congrArg _ hκ).trans
        (congrArg (fun f : ⦋0⦌ ⟶ d.unop => S.map f.op σ)
          (SimplexCategory.Hom.ext_zero_left i (SimplexCategory.const ⦋0⦌ d.unop l) rfl)))
    refine h₁.trans (Eq.trans ?_ (congrArg (pushedElement g v₀) h₂).symm)
    have hmk : ∀ (j : Fin (n + 1)) (δ : ⦋0⦌ ⟶ ⦋1⦌),
        (SimplexCategory.mkOfLe (n := n) 0 l (Fin.zero_le l)).toOrderHom (δ.toOrderHom 0) = j →
        S.map δ.op (S.map (SimplexCategory.mkOfLe (n := n) 0 l (Fin.zero_le l)).op σ) = v j :=
      fun j δ hj => (Functor.map_comp_apply S _ _ σ).symm.trans (congrArg
        (fun f : ⦋0⦌ ⟶ d.unop => S.map f.op σ) (SimplexCategory.Hom.ext_zero_left
          (δ ≫ SimplexCategory.mkOfLe (n := n) 0 l (Fin.zero_le l))
          (SimplexCategory.const ⦋0⦌ d.unop j) hj))
    let s : SSet.Edge (v 0) (v l) := SSet.Edge.mk
      (S.map (SimplexCategory.mkOfLe (n := n) 0 l (Fin.zero_le l)).op σ)
      (hmk 0 _ rfl) (hmk l _ rfl)
    obtain ⟨h₁', h₂', hs⟩ := homEquiv_eq_of_edge_eq A (Fin.zero_le l) (s.map G)
      (NatTrans.naturality_apply G _ _)
    have hgl := hg s
    rw [hs] at hgl
    refine Eq.trans ?_ (mk_map_comp_eqToHom (g (v l)) (hA l) v₀)
    refine congrArg (Sigma.mk (A.obj l)) ?_
    change F.map (A.map (homOfLE (Fin.zero_le l))) (F.map (g (v 0) ≫ eqToHom (hA 0)) v₀) = _
    rw [← Functor.map_comp_apply, ← hgl]
    simp

end Sheet

end Elements

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : ClassicalPrestack k} (F : X.obj ⥤ Type u)

/-- **Descent along sets of points that agree on clopen parts.** -/
theorem descends_elementsProj_of_clopen
    (hne : ∀ a, IsReduced (X.p.obj a) → Nonempty (F.obj a))
    (hloc : ∀ a, IsReduced (X.p.obj a) → ∀ v w : F.obj a, ∃ (n : ℕ) (e : Fin n → X.p.obj a),
      CompleteOrthogonalIdempotents e ∧ ∀ (i : Fin n) (b : X.obj) (φ : a ⟶ b),
        IsReduced (X.p.obj b) → (X.p.map φ).hom (e i) = 1 → F.map φ v = F.map φ w) :
    Descends (moduleFamilyProj k) (Prestack.dgPoints.algebra (deRham X) ≫
        lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
      (Prestack.dgPointsMap (deRhamMap (elementsProj X F))) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let Z := elementsPrestack X F
  let D : SSet.{u + 1} := Prestack.dgPoints (deRham X)
  let DZ : SSet.{u + 1} := Prestack.dgPoints (deRham Z)
  let al : D ⟶ DGAlgebra k := Prestack.dgPoints.algebra (deRham X)
  let dπ : DZ ⟶ D := Prestack.dgPointsMap (deRhamMap (elementsProj X F))
  let cX : D ⟶ nerve X.obj := classicalPoints X
  let cZ : DZ ⟶ nerve F.Elements := classicalPoints Z
  have hal : leftFibrations al := MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) (Prestack.isPullback_dgPoints (deRham X)) (deRham X).2
  have := hal.innerFibration
  have : Quasicategory D := quasicategory_of_innerFibration al
  have sqπ : IsPullback cZ dπ (nerveMap (CategoryOfElements.π F)) cX :=
    isPullback_dgPointsMap_classicalPoints (elementsProj X F)
  have hdπ : leftFibrations dπ := MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) sqπ (leftFibrations_pointsMap_elementsProj X F)
  obtain ⟨τX, hτX, -⟩ := exists_natural_reduction naturalOnEdges_toAnimatedPiZeroIso al
    (classicalPoints X) X.p ((isPullback_classicalPoints X).w.trans (by
      simp only [ClosedSupport.dgReducedPiZero, animatedAlgebras.reducedPiZero, Category.assoc,
        al]))
  refine MarkedPair.descends_of_forall_slice hq dπ fun x => ?_
  let y : (altSlice (SSet.const x : Δ[0] ⟶ D) : SSet.{u + 1}) ⟶ D := altSlice.forget _
  let c := toBase dπ y
  let p₁ := toFamily dπ y
  have sqK : IsPullback p₁ c dπ y := isPullback_toFamily_toBase dπ y
  have sq : IsPullback (p₁ ≫ cZ) c (nerveMap (CategoryOfElements.π F)) (y ≫ cX) :=
    sqK.paste_horiz sqπ
  let a₀ : X.obj := nerveEquiv (cX.app _ x)
  obtain ⟨v₀⟩ : Nonempty (F.obj a₀) := hne a₀ (hτX x).2.2
  let g : ∀ a : (altSlice (SSet.const x : Δ[0] ⟶ D) : SSet.{u + 1}) _⦋0⦌,
      a₀ ⟶ nerveEquiv ((y ≫ cX).app _ a) := fun a =>
    nerve.homEquiv ((slicePointEdge a).map cX)
  have hg : ∀ {a b} (s : SSet.Edge a b), g a ≫ nerve.homEquiv (s.map (y ≫ cX)) = g b :=
    fun s => homEquiv_map_slicePointEdge cX s
  let W := sheet g v₀ (q := p₁ ≫ cZ) (c := c)
  have hp : leftFibrations ((c ≫ y) ≫ al) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
        (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sqK hdπ)
        (altSlice.leftFibrations_forget _)) hal
  obtain ⟨τ, hτ, hτn⟩ := exists_natural_reduction naturalOnEdges_toAnimatedPiZeroIso
    ((c ≫ y) ≫ al) (p₁ ≫ classicalPoints Z) Z.p (by
      have h₂ : (c ≫ y) ≫ al = p₁ ≫ Prestack.dgPoints.algebra (deRham Z) := by
        rw [← sqK.w, Category.assoc]
        exact congrArg (p₁ ≫ ·) (Prestack.dgPointsMap_algebra _)
      rw [h₂, Category.assoc p₁]
      refine (congrArg (p₁ ≫ ·) (isPullback_classicalPoints Z).w).trans ?_
      simp only [ClosedSupport.dgReducedPiZero, animatedAlgebras.reducedPiZero, Category.assoc])
  have := isIso_sheet_comp sq g hg v₀
  refine MarkedPair.Descends.of_comp_right ?_ (MarkedPair.descends_of_isIso hq.1
    ((InfinityCat.fullSubcomplex _ W).ι ≫ c))
  have hsheet := descends_fullSubcomplex_of_forall_idempotents hp W
    (fun ε h => mem_sheet_of_edge sq g hg v₀ ε h) fun κ => by
      obtain ⟨v, hv⟩ : ∃ w : F.obj (nerveEquiv ((p₁ ≫ cZ).app _ κ)).1,
          (⟨_, w⟩ : F.Elements) = pushedElement g v₀ (c.app _ κ) :=
        ⟨F.map (g (c.app _ κ) ≫ eqToHom (fst_nerveEquiv_app sq κ).symm) v₀,
          mk_map_comp_eqToHom _ _ _⟩
      obtain ⟨n, e, he, heF⟩ := hloc _ (hτ κ).2.2 (nerveEquiv ((p₁ ≫ cZ).app _ κ)).2 v
      obtain ⟨r, hr, hre⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker
        (τ κ).hom.toRingHom (fun a ha => (hτ κ).2.1 a ha) he fun j => (hτ κ).1 (e j)
      refine ⟨n, r, hr, fun j κ' ε hy => ?_⟩
      have hφ : (X.p.map (nerve.homEquiv (ε.map (p₁ ≫ cZ))).1).hom (e j) = 1 := by
        rw [← congrFun hre j]
        have hn := congrArg (fun f => f.hom (r j)) (hτn ε)
        exact hn.symm.trans ((congrArg (τ κ').hom hy).trans (map_one _))
      exact (congrArg (Sigma.mk _) ((nerve.homEquiv (ε.map (p₁ ≫ cZ))).2.symm.trans
        (heF j _ _ (hτ κ').2.2 hφ))).trans (mk_map_eq_pushedElement sq g hg v₀ ε v hv)
  rw [Category.assoc, Category.assoc] at hsheet
  exact hsheet

end LanglandsTheory
