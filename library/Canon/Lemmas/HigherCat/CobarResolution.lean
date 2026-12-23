import Canon.Lemmas.HigherCat.CoherentPairing
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.ParallelPairsDiagonal

/-!
# The cobar resolution of a diagram of simplicial sets

For a small category `D` and a diagram `G : D ⥤ SSet`, the cobar resolution of `G` is the
diagram `d ↦ coherentNat (D(d, -)) G` of the simplicial sets of homotopy coherent natural
transformations out of the corepresentable diagrams of discrete simplicial sets. It turns
homotopy coherent natural transformations into natural ones: a homotopy coherent natural
transformation `Z` from `F` to `G` is the same as a natural transformation from `F` to the
cobar resolution of `G`, its transpose, and `G` itself maps to its cobar resolution by a
natural transformation whose components are weak homotopy equivalences, by the homotopy
coherent Yoneda lemma. So `Z` is represented by the two natural transformations
`F ⟶ cobar G ⟵ G`, the second a levelwise weak homotopy equivalence.

## Main definitions

* `HigherCat.cobar G`: the cobar resolution, a functor `D ⥤ SSet`.
* `HigherCat.cobar.unit G : G ⟶ cobar G` and `HigherCat.cobar.map β : cobar G ⟶ cobar G'`.
* `HigherCat.cobar.transpose Z : F ⟶ cobar G` for a vertex `Z` of `coherentNat F G`.
* `HigherCat.cobar.eval G d`: evaluation at the identity of `d`, a retraction of the unit at
  `d` that is not natural in `d`.

## Main results

* `HigherCat.cobar.isWeakEquivalence_unit_app`: the unit is a levelwise weak equivalence.
* `HigherCat.cobar.transpose_ofNatTrans`: the transpose of a natural transformation `a` is
  `a ≫ cobar.unit G`.
* `HigherCat.cobar.eval_transpose`, `HigherCat.cobar.π₀_mk_transpose`: the transpose of `Z`
  at a vertex `x` has the value of `Z` at `x` at the identity, and lies in the path component
  of the image of that value under the unit.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {D : Type} [SmallCategory D]

/-- The functor corepresented by an object `d` of a small category, with values in any
universe. -/
abbrev corepresented (d : D) : D ⥤ Type u :=
  coyoneda.obj (op d) ⋙ uliftFunctor.{u, 0}

/-- The identity of `d` is a universal element of the functor corepresented by `d`. -/
def corepresented.universalElement (d : D) : UniversalElement (corepresented.{u} d) d where
  elt := ULift.up (𝟙 d)
  arrow p := p.down
  map_arrow p := ULift.ext _ _ (Category.id_comp p.down)
  arrow_map f := Category.id_comp f

/-- A morphism `h : d ⟶ d'` induces, by composition, a natural transformation from the
functor corepresented by `d'` to the functor corepresented by `d`. -/
def corepresented.map {d d' : D} (h : d ⟶ d') : corepresented.{u} d' ⟶ corepresented.{u} d :=
  Functor.whiskerRight (coyoneda.map h.op) uliftFunctor.{u, 0}

/-- The identity induces the identity transformation. -/
theorem corepresented.map_id (d : D) : corepresented.map.{u} (𝟙 d) = 𝟙 _ := by
  ext e ⟨p⟩
  exact ULift.ext _ _ (Category.id_comp p)

/-- A composite induces the composite of the induced transformations, in the other order. -/
theorem corepresented.map_comp {d d' d'' : D} (h : d ⟶ d') (h' : d' ⟶ d'') :
    corepresented.map.{u} (h ≫ h') = corepresented.map h' ≫ corepresented.map h := by
  ext e ⟨p⟩
  exact ULift.ext _ _ (Category.assoc h h' p)

/-- The cobar resolution of a diagram `G` of simplicial sets on a small category `D`: the
diagram whose value at `d` is the simplicial set of homotopy coherent natural transformations
from the diagram of discrete simplicial sets corepresented by `d` to `G`; a morphism
`d ⟶ d'` acts by composition in the corepresented diagrams. -/
def cobar (G : D ⥤ SSet.{u}) : D ⥤ SSet.{u} where
  obj d := coherentNat (corepresented.{u} d ⋙ discrete) G
  map h := coherentNat.precomp (Functor.whiskerRight (corepresented.map h) discrete) G
  map_id d := by
    rw [corepresented.map_id, Functor.whiskerRight_id', coherentNat.precomp_id]
  map_comp h h' := by
    rw [corepresented.map_comp, Functor.whiskerRight_comp, coherentNat.precomp_comp]

/-- Precomposing the strict family of a map `g : K ⟶ G(c)` with a natural transformation
`α : P' ⟶ P`, where `P'` has a universal element at `c'`, gives the strict family of `g`
followed by the image under `G` of the arrow `c ⟶ c'` that classifies the image under `α` of
the universal element of `P'`. -/
theorem UniversalElement.sect_precomp {P P' : D ⥤ Type u} {c c' : D}
    (w : UniversalElement P c) (w' : UniversalElement P' c') (α : P' ⟶ P) {G : D ⥤ SSet.{u}}
    {K : SSet.{u}} (g : K ⟶ G.obj c) :
    (w.sect g).precomp (Functor.whiskerRight α discrete) =
      w'.sect (g ≫ G.map (w.arrow (α.app c' w'.elt))) := by
  funext n σ
  refine discrete_tensor_hom_ext fun p => ?_
  have e : w.arrow (α.app σ.left p) = w.arrow (α.app c' w'.elt) ≫ w'.arrow p := by
    have h1 : α.app σ.left p = P.map (w'.arrow p) (α.app c' w'.elt) := by
      have h2 := NatTrans.naturality_apply α (w'.arrow p) w'.elt
      rw [← h2, w'.map_arrow]
    rw [h1, w.arrow_map_apply]
  refine (lift_const_whiskerRight (A := discrete.obj (P'.obj σ.left))
    (A' := discrete.obj (P.obj σ.left)) p (𝟙 (Δ[n] ⊗ K))
    ((Functor.whiskerRight α discrete).app σ.left) (w.sect g n σ)).symm.trans ?_
  refine (w.lift_const_sect g n σ (α.app σ.left p)).trans ?_
  refine Eq.trans ?_ (w'.lift_const_sect _ n σ p).symm
  rw [e, Category.assoc, Category.assoc, ← G.map_comp]

/-- The strict family of a map `g : K ⟶ G(d)` out of the diagram corepresented by `d`: an
arrow `p : d ⟶ d₀` and a chain `d₀ ⟶ ⋯ ⟶ dₙ` go to `g` followed by the image under `G` of
the composite arrow `d ⟶ dₙ`. -/
def corepresented.sect {d : D} {G : D ⥤ SSet.{u}} {K : SSet.{u}} (g : K ⟶ G.obj d) :
    CoherentFamily (corepresented.{u} d ⋙ discrete) G K :=
  fun _ σ => discreteDesc fun p => snd _ _ ≫ g ≫ G.map (p.down ≫ σ.hom)

/-- The strict family out of a corepresented diagram is the strict family of the identity as
a universal element. -/
theorem corepresented.sect_eq {d : D} {G : D ⥤ SSet.{u}} {K : SSet.{u}} (g : K ⟶ G.obj d) :
    corepresented.sect g = (corepresented.universalElement.{u} d).sect g :=
  rfl

/-- The strict family out of a corepresented diagram is coherent. -/
theorem corepresented.sect_isCoherent {d : D} {G : D ⥤ SSet.{u}} {K : SSet.{u}}
    (g : K ⟶ G.obj d) : (corepresented.sect g).IsCoherent :=
  (corepresented.universalElement.{u} d).sect_isCoherent g

/-- The strict family of a simplex is compatible with the simplicial operators. -/
theorem corepresented.sect_yonedaEquiv_symm_map (G : D ⥤ SSet.{u}) (d : D)
    {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ') (y : (G.obj d).obj Δ) :
    corepresented.sect (SSet.yonedaEquiv.symm ((G.obj d).map f y)) =
      (corepresented.sect (SSet.yonedaEquiv.symm y)).comap (SSet.stdSimplex.map f.unop) := by
  rw [corepresented.sect_eq, corepresented.sect_eq, UniversalElement.sect_comap,
    SSet.yonedaEquiv_symm_naturality_left]
  rfl

/-- The strict family of the image of a simplex under `G(h)` is the strict family of the
simplex, restricted along the transformation of corepresented diagrams induced by `h`. -/
theorem corepresented.sect_yonedaEquiv_symm_app (G : D ⥤ SSet.{u}) {d d' : D} (h : d ⟶ d')
    {Δ : SimplexCategoryᵒᵖ} (y : (G.obj d).obj Δ) :
    corepresented.sect (SSet.yonedaEquiv.symm ((G.map h).app Δ y)) =
      (corepresented.sect (SSet.yonedaEquiv.symm y)).precomp
        (Functor.whiskerRight (corepresented.map h) discrete) := by
  rw [corepresented.sect_eq, corepresented.sect_eq,
    UniversalElement.sect_precomp _ (corepresented.universalElement.{u} d')]
  congr 1
  have e : (corepresented.universalElement.{u} d).arrow
      ((corepresented.map.{u} h).app d' (corepresented.universalElement.{u} d').elt) = h :=
    Category.comp_id h
  rw [e]
  exact (SSet.yonedaEquiv_symm_comp y (G.map h)).symm

/-- The unit of the cobar resolution: the natural transformation from `G` to its cobar
resolution whose component at `d` sends a simplex of `G(d)` to its strict family. -/
def cobar.unit (G : D ⥤ SSet.{u}) : G ⟶ cobar G where
  app d :=
    { app := fun _ => ↾fun y =>
        ⟨corepresented.sect (SSet.yonedaEquiv.symm y), corepresented.sect_isCoherent _⟩
      naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun y =>
        Subtype.ext (corepresented.sect_yonedaEquiv_symm_map G d f y) }
  naturality d d' h := by
    ext Δ y
    exact Subtype.ext (corepresented.sect_yonedaEquiv_symm_app G h y)

/-- The component of the unit at `d` is the section of evaluation at the identity of `d`, as
a universal element. -/
theorem cobar.unit_app (G : D ⥤ SSet.{u}) (d : D) :
    (cobar.unit G).app d = (corepresented.universalElement.{u} d).coherentNatSection G :=
  rfl

/-- The evaluation pairing of the diagram corepresented by `d` with the value `F(d)` of a
diagram `F`: an arrow `p : d ⟶ e` and a simplex `x` of `F(d)` go to `F(p)(x)`. -/
def corepresented.pairing (F : D ⥤ SSet.{u}) (d e : D) :
    (corepresented.{u} d ⋙ discrete).obj e ⊗ F.obj d ⟶ F.obj e :=
  discreteDesc fun p => F.map p.down

/-- The evaluation pairing is natural. -/
theorem corepresented.pairing_natural (F : D ⥤ SSet.{u}) (d e e' : D) (f : e ⟶ e') :
    (corepresented.{u} d ⋙ discrete).map f ▷ F.obj d ≫ corepresented.pairing F d e' =
      corepresented.pairing F d e ≫ F.map f := by
  refine NatTrans.ext (funext fun c => ?_)
  ext x
  exact congrArg (fun t : F.obj d ⟶ F.obj e' => t.app c x.2) (F.map_comp x.1.down f)

/-- The twists of the evaluation pairings at `d` and at `d'` are related by a morphism
`h : d ⟶ d'`. -/
theorem corepresented.whiskerRight_pairTwist (F : D ⥤ SSet.{u}) {d d' : D} (h : d ⟶ d')
    (e : D) (A : SSet.{u}) {K : SSet.{u}} (β : K ⟶ F.obj d) :
    (Functor.whiskerRight (corepresented.map.{u} h) discrete).app e ▷ (A ⊗ K) ≫
        pairTwist (F.obj d) A (corepresented.pairing F d e) β =
      pairTwist (F.obj d') A (corepresented.pairing F d' e) (β ≫ F.map h) := by
  refine NatTrans.ext (funext fun c => ?_)
  ext x
  exact Prod.ext
    (congrArg (fun t : F.obj d ⟶ F.obj e => t.app c (β.app c x.2.2)) (F.map_comp h x.1.down))
    rfl

/-- Restricting a family along the evaluation pairing at `d` and a map `β` to `F(d)`, and then
along the transformation of corepresented diagrams induced by `h : d ⟶ d'`, is restricting
it along the evaluation pairing at `d'` and `β` followed by `F(h)`. -/
theorem corepresented.pair_precomp_map (F : D ⥤ SSet.{u}) {G : D ⥤ SSet.{u}} {d d' : D}
    (h : d ⟶ d') {K : SSet.{u}} (β : K ⟶ F.obj d) (φ : CoherentFamily F G K) :
    (CoherentFamily.pair (corepresented.pairing F d) β φ).precomp
        (Functor.whiskerRight (corepresented.map h) discrete) =
      CoherentFamily.pair (corepresented.pairing F d') (β ≫ F.map h) φ := by
  funext n σ
  simp only [CoherentFamily.pair, CoherentFamily.precomp]
  rw [← Category.assoc, corepresented.whiskerRight_pairTwist]

/-- The transpose of a homotopy coherent natural transformation `Z` from `F` to `G`: the
natural transformation from `F` to the cobar resolution of `G` whose component at `d` sends a
simplex `x` of `F(d)` to the family `(p, t) ↦ Z (F(p)(x), t)`. -/
def cobar.transpose {F G : D ⥤ SSet.{u}} (Z : coherentNat F G _⦋0⦌) : F ⟶ cobar G where
  app d := coherentNat.restrict (corepresented.pairing F d) (corepresented.pairing_natural F d) Z
  naturality d d' h := by
    ext Δ x
    exact Subtype.ext ((congrArg (fun β => CoherentFamily.pair (corepresented.pairing F d') β _)
      (SSet.yonedaEquiv_symm_comp x (F.map h)).symm).trans
        (corepresented.pair_precomp_map F h (SSet.yonedaEquiv.symm x) _).symm)

/-- Evaluation of the cobar resolution at the identity: the map from its value at `d` to
`G(d)` that sends a family to its value at the identity of `d`. It is not natural in `d`. -/
def cobar.eval (G : D ⥤ SSet.{u}) (d : D) : (cobar G).obj d ⟶ G.obj d :=
  coherentNat.evalAt (F := corepresented.{u} d ⋙ discrete) d (ULift.up (𝟙 d))

/-- The unit of the cobar resolution followed by evaluation at the identity is the
identity. -/
theorem cobar.unit_eval (G : D ⥤ SSet.{u}) (d : D) :
    (cobar.unit G).app d ≫ cobar.eval G d = 𝟙 (G.obj d) :=
  (corepresented.universalElement.{u} d).coherentNatSection_evalAt G

/-- Evaluation of the cobar resolution at the identity is a weak homotopy equivalence: the
homotopy coherent Yoneda lemma. -/
theorem cobar.isWeakEquivalence_eval (G : D ⥤ SSet.{u}) (d : D) :
    IsWeakEquivalence (cobar.eval G d) :=
  (corepresented.universalElement.{u} d).isWeakEquivalence_evalAt G

/-- The components of the unit of the cobar resolution are weak homotopy equivalences. -/
theorem cobar.isWeakEquivalence_unit_app (G : D ⥤ SSet.{u}) (d : D) :
    IsWeakEquivalence ((cobar.unit G).app d) :=
  (cobar.isWeakEquivalence_eval G d).of_comp_right
    ((cobar.unit_eval G d).symm ▸ isWeakEquivalence_id _)

/-- The value at the identity of the transpose of `Z` at a vertex `x` is the value of `Z` at
`x`. -/
theorem cobar.eval_transpose {F G : D ⥤ SSet.{u}} (Z : coherentNat F G _⦋0⦌) (d : D)
    (x : F.obj d _⦋0⦌) :
    (cobar.eval G d).app (op ⦋0⦌) ((cobar.transpose Z).app d |>.app (op ⦋0⦌) x) =
      (coherentNat.evalAt d x).app (op ⦋0⦌) Z := by
  refine (coherentNat.evalAt_restrict (corepresented.pairing F d)
    (corepresented.pairing_natural F d) Z x d (ULift.up (𝟙 d))).trans ?_
  have e : (corepresented.pairing F d d).app (op ⦋0⦌) (ULift.up (𝟙 d), x) = x :=
    congrArg (fun t : F.obj d ⟶ F.obj d => t.app (op ⦋0⦌) x) (F.map_id d)
  rw [e]

/-- The transpose of the homotopy coherent transformation of a natural transformation `a` is
`a` followed by the unit of the cobar resolution. -/
theorem cobar.transpose_ofNatTrans {F G : D ⥤ SSet.{u}} (a : F ⟶ G) :
    cobar.transpose (coherentNat.ofNatTrans a) = a ≫ cobar.unit G := by
  ext d Δ x
  refine Subtype.ext ?_
  change CoherentFamily.pair (corepresented.pairing F d) (SSet.yonedaEquiv.symm x)
      (CoherentFamily.ofNatTrans a _) =
    (corepresented.universalElement.{u} d).sect (SSet.yonedaEquiv.symm ((a.app d).app Δ x))
  funext n σ
  refine discrete_tensor_hom_ext fun p => ?_
  refine Eq.trans ?_ ((corepresented.universalElement.{u} d).lift_const_sect _ n σ p).symm
  rw [(SSet.yonedaEquiv_symm_comp x (a.app d)).symm]
  refine NatTrans.ext (funext fun c => ?_)
  ext y
  have h := congrArg (fun t : F.obj d ⟶ G.obj σ.right =>
      t.app c ((SSet.yonedaEquiv.symm x).app c y.2))
    ((congrArg (· ≫ a.app σ.right) (F.map_comp p.down σ.hom).symm).trans
      (a.naturality (p.down ≫ σ.hom)))
  exact h

/-- The family of the transpose of `Z` at a simplex `x` of `F(d)`: the family of `Z`,
made constant in the parameter, restricted along the evaluation pairing and `x`. -/
theorem cobar.transpose_app_val {F G : D ⥤ SSet.{u}} (Z : coherentNat F G _⦋0⦌) (d : D)
    (Δ : SimplexCategoryᵒᵖ) (x : (F.obj d).obj Δ) :
    (((cobar.transpose Z).app d).app Δ x).1 =
      (Z.1.comap (SSet.stdSimplex.map (Δ.unop.const ⦋0⦌ 0))).pair (corepresented.pairing F d)
        (SSet.yonedaEquiv.symm x) :=
  rfl

/-- The map of cobar resolutions induced by a natural transformation of diagrams. -/
def cobar.map {G G' : D ⥤ SSet.{u}} (β : G ⟶ G') : cobar G ⟶ cobar G' where
  app d := coherentNat.postcomp (corepresented.{u} d ⋙ discrete) β
  naturality _ _ h :=
    (coherentNat.precomp_postcomp (Functor.whiskerRight (corepresented.map h) discrete) β).symm

/-- The map of cobar resolutions induced by the identity is the identity. -/
theorem cobar.map_id (G : D ⥤ SSet.{u}) : cobar.map (𝟙 G) = 𝟙 (cobar G) := by
  ext d : 2
  exact coherentNat.postcomp_id _ G

/-- The map of cobar resolutions induced by a composite is the composite of the maps. -/
theorem cobar.map_comp {G G' G'' : D ⥤ SSet.{u}} (β : G ⟶ G') (γ : G' ⟶ G'') :
    cobar.map (β ≫ γ) = cobar.map β ≫ cobar.map γ := by
  ext d : 2
  exact coherentNat.postcomp_comp _ β γ

/-- The unit of the cobar resolution is natural in the diagram. -/
theorem cobar.unit_map {G G' : D ⥤ SSet.{u}} (β : G ⟶ G') :
    cobar.unit G ≫ cobar.map β = β ≫ cobar.unit G' := by
  ext d Δ y
  refine Subtype.ext ?_
  change ((corepresented.universalElement.{u} d).sect (SSet.yonedaEquiv.symm y)).postcomp β =
    (corepresented.universalElement.{u} d).sect (SSet.yonedaEquiv.symm ((β.app d).app Δ y))
  funext n σ
  refine discrete_tensor_hom_ext fun p => ?_
  refine Eq.trans ?_ ((corepresented.universalElement.{u} d).lift_const_sect _ n σ p).symm
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ β.app σ.right)
    ((corepresented.universalElement.{u} d).lift_const_sect _ n σ p))).trans ?_
  rw [(SSet.yonedaEquiv_symm_comp y (β.app d)).symm]
  simp only [Category.assoc]
  rw [β.naturality]

/-- The transpose of a transformation followed by a natural transformation of the targets is
the transpose followed by the induced map of cobar resolutions. -/
theorem cobar.transpose_postcomp {F G G' : D ⥤ SSet.{u}} (β : G ⟶ G')
    (Z : coherentNat F G _⦋0⦌) :
    cobar.transpose ((coherentNat.postcomp F β).app _ Z) = cobar.transpose Z ≫ cobar.map β := by
  ext d Δ x
  refine Subtype.ext ?_
  exact (congrArg (fun φ => CoherentFamily.pair (corepresented.pairing F d)
      (SSet.yonedaEquiv.symm x) φ) (CoherentFamily.postcomp_comap β _ Z.1).symm).trans
    (funext fun n => funext fun σ => (Category.assoc _ _ _).symm)

/-- The transpose of a transformation preceded by a natural transformation of the sources is
the natural transformation followed by the transpose. -/
theorem cobar.transpose_precomp {F F' G : D ⥤ SSet.{u}} (α : F' ⟶ F)
    (Z : coherentNat F G _⦋0⦌) :
    cobar.transpose ((coherentNat.precomp α G).app _ Z) = α ≫ cobar.transpose Z := by
  ext d Δ x
  refine Subtype.ext ?_
  refine (congrArg (fun φ => CoherentFamily.pair (corepresented.pairing F' d)
    (SSet.yonedaEquiv.symm x) φ) (CoherentFamily.precomp_comap α _ Z.1).symm).trans ?_
  change CoherentFamily.pair (corepresented.pairing F' d) (SSet.yonedaEquiv.symm x)
      ((Z.1.comap (SSet.stdSimplex.map (Δ.unop.const ⦋0⦌ 0))).precomp α) =
    CoherentFamily.pair (corepresented.pairing F d)
      (SSet.yonedaEquiv.symm ((α.app d).app Δ x))
      (Z.1.comap (SSet.stdSimplex.map (Δ.unop.const ⦋0⦌ 0)))
  rw [(SSet.yonedaEquiv_symm_comp x (α.app d)).symm]
  funext n σ
  simp only [CoherentFamily.pair, CoherentFamily.precomp, ← Category.assoc]
  congr 1
  refine NatTrans.ext (funext fun c => ?_)
  ext y
  exact Prod.ext (congrArg (fun t : F'.obj d ⟶ F.obj σ.left =>
    t.app c ((SSet.yonedaEquiv.symm x).app c y.2.2)) (α.naturality y.1.down)) rfl

/-- At the end `0` of the interval, the contraction of the homotopy coherent natural
transformations out of a corepresentable diagram is evaluation at the universal element
followed by the section. -/
theorem UniversalElement.ι₀_coherentNatContraction {P : D ⥤ Type u} {c : D}
    (w : UniversalElement P c) (G : D ⥤ SSet.{u}) :
    SSet.ι₀ ≫ w.coherentNatContraction G =
      coherentNat.evalAt (F := P ⋙ discrete) c w.elt ≫ w.coherentNatSection G := by
  ext Δ φ
  refine Subtype.ext ?_
  change w.contract φ.1 (SSet.yonedaEquiv.symm
      ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)).app Δ φ)) =
    w.sect (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (φ.1.evalAt c w.elt)))
  rw [yonedaEquiv_symm_const_app, w.contract_const_zero φ.2, Equiv.symm_apply_apply]

/-- At the end `1` of the interval, the contraction is the identity. -/
theorem UniversalElement.ι₁_coherentNatContraction {P : D ⥤ Type u} {c : D}
    (w : UniversalElement P c) (G : D ⥤ SSet.{u}) :
    SSet.ι₁ ≫ w.coherentNatContraction G = 𝟙 _ := by
  ext Δ φ
  refine Subtype.ext ?_
  change w.contract φ.1 (SSet.yonedaEquiv.symm
      ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)).app Δ φ)) = φ.1
  rw [yonedaEquiv_symm_const_app, w.contract_const_one φ.2]

/-- A vertex of the cobar resolution lies in the path component of the image under the unit
of its value at the identity. -/
theorem cobar.π₀_mk_unit_eval (G : D ⥤ SSet.{u}) (d : D) (φ : (cobar G).obj d _⦋0⦌) :
    SSet.π₀.mk (((cobar.unit G).app d).app (op ⦋0⦌) ((cobar.eval G d).app (op ⦋0⦌) φ)) =
      SSet.π₀.mk φ := by
  have h := π₀_mk_app_ι₀_eq_ι₁
    ((corepresented.universalElement.{u} d).coherentNatContraction G) φ
  rw [UniversalElement.ι₀_coherentNatContraction,
    UniversalElement.ι₁_coherentNatContraction] at h
  exact h

/-- The value of the transpose of `Z` at a vertex `x` lies in the path component of the image
under the unit of the value of `Z` at `x`. -/
theorem cobar.π₀_mk_transpose {F G : D ⥤ SSet.{u}} (Z : coherentNat F G _⦋0⦌) (d : D)
    (x : F.obj d _⦋0⦌) :
    SSet.π₀.mk (((cobar.transpose Z).app d).app (op ⦋0⦌) x) =
      SSet.π₀.mk (((cobar.unit G).app d).app (op ⦋0⦌)
        ((coherentNat.evalAt d x).app (op ⦋0⦌) Z)) := by
  rw [← cobar.eval_transpose Z d x]
  exact (cobar.π₀_mk_unit_eval G d _).symm

end HigherCat
