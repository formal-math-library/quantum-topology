import Canon.InfinityCat.PreservesLimits
import Canon.InfinityCat.PrR
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.PrLLimits.DualityCones

/-!
# Colimits computed by the diagram of right adjoints

An equivalence `Φ` from the opposite of `L` to `R`, with `L` and `R` over the infinity-category
of infinity-categories by maps `iL` and `iR`, passes to right adjoints when equivalences `e x`
identify the values and the functor of the image of each edge is right adjoint to that of the
edge.  If `iR` keeps limits, the image of a colimit in `L` is then equivalent to the limit of the
diagram of right adjoints, each structure functor being left adjoint to the projection (Lurie,
*Higher topos theory*, Corollary 5.5.3.4 and Theorem 5.5.3.18).

## Main results

* `InfinityCat.exists_equivalence_colimit_limit`: the comparison.
* `InfinityCat.exists_colimit_limit_comparison_prL`: existence and comparison for `PrL`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

/-- An equivalence has a right adjoint that is an equivalence. -/
theorem exists_rightAdjoint_isEquivalence {C D : SSet.QCat.{u}} {F : C ⟶ D}
    (hF : IsEquivalence F.hom) :
    ∃ G : D ⟶ C, Nonempty (Adjunction F G) ∧ IsEquivalence G.hom := by
  obtain ⟨G, hadj, -, -, ⟨ε⟩⟩ := exists_adjoints_of_isEquivalence hF
  have := D.property
  have h : AreNaturallyEquivalent (G.hom ≫ F.hom) (𝟙 D.obj) :=
    areNaturallyEquivalent_of_isIso ε.hom (hm := ε.isIso_hom)
  exact ⟨G, (Adjunction.nonempty_iff_bicategory F G).2 hadj,
    hF.of_comp_right ((isEquivalence_of_isIso (𝟙 D.obj)).of_areNaturallyEquivalent h.symm)⟩

/-- A functor left adjoint to `G` is left adjoint to every functor naturally equivalent to `G`. -/
theorem nonempty_adjunction_of_areNaturallyEquivalent_right {C D : SSet.QCat.{u}} {F : C ⟶ D}
    {G G' : D ⟶ C} (adj : Adjunction F G) (h : AreNaturallyEquivalent G.hom G'.hom) :
    Nonempty (Adjunction F G') := by
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory F G).1 ⟨adj⟩
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent h
  exact (Adjunction.nonempty_iff_bicategory F G').2 (a.nonempty_of_isoRight i)

/-- A natural equivalence of composites, with the brackets of maps of infinity-categories. -/
theorem AreNaturallyEquivalent.trans_comp_hom {C₀ C₁ C₂ C₃ C₄ : SSet.QCat.{u}} {I₀ : C₀ ⟶ C₁}
    {A : C₁ ⟶ C₂} {F : C₂ ⟶ C₃} {e : C₃ ⟶ C₄} {g : C₀.obj ⟶ C₄.obj} {B : C₁.obj ⟶ C₃.obj}
    (h : AreNaturallyEquivalent g (I₀.hom ≫ B ≫ e.hom))
    (hB : AreNaturallyEquivalent (A.hom ≫ F.hom) B) :
    AreNaturallyEquivalent g ((I₀ ≫ A) ≫ F ≫ e).hom := by
  have := C₃.property
  have := C₄.property
  exact h.trans ((hB.symm.comp_right e.hom).comp_left I₀.hom)

/-- A limit with prescribed apex and projections is equivalent to every other limit, compatibly
with the projections. -/
theorem exists_isEquivalence_limit_edges {L : SSet.{u + 1}} {q : L ⟶ CatInfty.{u}}
    (d d₀ : DiagramLimit q) {a : CatInfty.{u} _⦋0⦌} (ha : d₀.apex = a)
    (g : ∀ k, Edge a (q.app _ k)) (hg : ∀ k, (d₀.leg k).edge = (g k).edge) :
    ∃ A : CatInfty.obj a ⟶ CatInfty.obj d.apex, IsEquivalence A.hom ∧
      ∀ k, AreNaturallyEquivalent (A.hom ≫ (CatInfty.functor (d.leg k)).hom)
        (CatInfty.functor (g k)).hom := by
  subst ha
  obtain rfl : g = fun k => d₀.leg k := funext fun k => Edge.ext (hg k).symm
  obtain ⟨A, hA, hk⟩ := CatTransfer.exists_isEquivalence_limit_legs d₀ d
  exact ⟨ObjectProperty.homMk A, hA, hk⟩

variable {L R : SSet.{u + 1}} {Φ : L.op ⟶ R} {iL : L ⟶ CatInfty.{u}} {iR : R ⟶ CatInfty.{u}}
  {e : ∀ x : L _⦋0⦌,
    CatInfty.obj (iR.app _ (Φ.app _ (opObjEquiv.symm x))) ⟶ CatInfty.obj (iL.app _ x)}

/-- **A colimit is the limit of the right adjoints.**  The image of a colimit is equivalent to
every limit of the diagram of right adjoints, by an equivalence under which the structure
functors are left adjoint to the projections. -/
theorem exists_equivalence_colimit_limit [Quasicategory L] (hΦ : IsEquivalence Φ)
    (he : ∀ x, IsEquivalence (e x).hom)
    (hadj : ∀ (x y : L _⦋0⦌) (f : Edge x y),
      ∃ I : CatInfty.obj (iL.app _ y) ⟶
          CatInfty.obj (iR.app _ (Φ.app _ (opObjEquiv.symm y))),
        Nonempty (Adjunction (e y) I) ∧
        Nonempty (Adjunction (CatInfty.functor (f.map iL))
          (I ≫ CatInfty.functor (((opEdge f).map Φ).map iR) ≫ e x)))
    {K : SSet.{u + 1}} {p : K ⟶ L}
    (hiR : ∀ d : DiagramLimit (opFunctor.map p ≫ Φ), MapsToLimit iR d.1)
    (c : DiagramColimit p) (d : DiagramLimit (opFunctor.map p ≫ Φ ≫ iR)) :
    ∃ E : CatInfty.obj (iL.app _ c.apex) ⟶ CatInfty.obj d.apex,
      IsEquivalence E.hom ∧ ∀ k : K _⦋0⦌, Nonempty (Adjunction
        (CatInfty.functor ((c.leg k).map iL))
        (E ≫ CatInfty.functor (d.leg (opObjEquiv.symm k)) ≫ e (p.app _ k))) := by
  obtain ⟨d₁, a₁, l₁⟩ := exists_diagramLimit_op c
  obtain ⟨d₂, a₂, l₂⟩ := exists_diagramLimit_comp Φ d₁ (hΦ.mapsToLimit d₁)
  obtain ⟨d₃, a₃, l₃⟩ := exists_diagramLimit_comp iR d₂ (hiR d₂)
  obtain ⟨A, hA, hk⟩ := exists_isEquivalence_limit_edges d d₃
    (a := iR.app _ (Φ.app _ (opObjEquiv.symm c.apex)))
    (a₃.trans (congrArg (iR.app _) (a₂.trans (congrArg (Φ.app _) a₁))))
    (fun k => ((opEdge (c.leg (opObjEquiv k))).map Φ).map iR)
    (fun k => (l₃ k).trans (congrArg (iR.app _) ((l₂ k).trans
      (congrArg (Φ.app _) (l₁ (opObjEquiv k))))))
  obtain ⟨I₀, ⟨adj₀⟩, hI₀⟩ := exists_rightAdjoint_isEquivalence (he c.apex)
  refine ⟨I₀ ≫ A, hI₀.comp hA, fun k => ?_⟩
  obtain ⟨I, ⟨adjI⟩, ⟨adjf⟩⟩ := hadj _ _ (c.leg k)
  refine nonempty_adjunction_of_areNaturallyEquivalent_right adjf ?_
  have := (CatInfty.obj (iL.app _ (p.app _ k))).property
  have := (CatInfty.obj ((opFunctor.map p ≫ Φ ≫ iR).app _ (opObjEquiv.symm k))).property
  have h₁ := (adjI.areNaturallyEquivalent_right adj₀ (areNaturallyEquivalent_refl _)).comp_right
    ((CatInfty.functor (((opEdge (c.leg k)).map Φ).map iR)).hom ≫ (e (p.app _ k)).hom)
  exact h₁.trans_comp_hom (hk (opObjEquiv.symm k))

/-- A limit of `f ≫ g` that `h` preserves gives a limit of `f ≫ g ≫ h`. -/
theorem nonempty_diagramLimit_comp_comp {K X Y Z : SSet.{u}} {f : K ⟶ X} {g : X ⟶ Y} (h : Y ⟶ Z)
    (d : DiagramLimit (f ≫ g)) (hd : MapsToLimit h d.1) : Nonempty (DiagramLimit (f ≫ g ≫ h)) :=
  ⟨(exists_diagramLimit_comp h d hd).choose⟩

/-- **Colimits in `PrL` from limits in `PrR`.**  An equivalence from the opposite of `PrL` to
`PrR` that passes to right adjoints gives every small diagram `p` of `PrL` a colimit and its
diagram of right adjoints a limit in large infinity-categories, equivalent compatibly with the
adjunctions, provided that `PrR` has small limits and its inclusion preserves them. -/
theorem exists_colimit_limit_comparison_prL {Φ : PrL.{w, w + 1}.op ⟶ PrR.{w, w + 1}}
    {e : ∀ x : PrL.{w, w + 1} _⦋0⦌,
      CatInfty.obj (PrR.inclusion.app _ (Φ.app _ (opObjEquiv.symm x))) ⟶
        CatInfty.obj (PrL.inclusion.app _ x)}
    (hΦ : IsEquivalence Φ) (he : ∀ x, IsEquivalence (e x).hom)
    (hadj : ∀ (x y : PrL.{w, w + 1} _⦋0⦌) (f : Edge x y),
      ∃ I : CatInfty.obj (PrL.inclusion.app _ y) ⟶
          CatInfty.obj (PrR.inclusion.app _ (Φ.app _ (opObjEquiv.symm y))),
        Nonempty (Adjunction (e y) I) ∧
        Nonempty (Adjunction (CatInfty.functor (f.map PrL.inclusion))
          (I ≫ CatInfty.functor (((opEdge f).map Φ).map PrR.inclusion) ≫ e x)))
    (hlim : ∀ (K : SSet.{w + 2}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ PrR.{w, w + 1}),
      Nonempty (DiagramLimit p))
    (hincl : PreservesSmallLimits.{w} PrR.inclusion.{w, w + 1})
    (K : SSet.{w + 2}) (hK : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ PrL.{w, w + 1}) :
    Nonempty (DiagramColimit p) ∧
      Nonempty (DiagramLimit (opFunctor.map p ≫ Φ ≫ PrR.inclusion)) ∧
      ∀ (c : DiagramColimit p) (d : DiagramLimit (opFunctor.map p ≫ Φ ≫ PrR.inclusion)),
        ∃ E : CatInfty.obj (PrL.inclusion.app _ c.apex) ⟶ CatInfty.obj d.apex,
          IsEquivalence E.hom ∧
          ∀ k : K _⦋0⦌, Nonempty (Adjunction
            (CatInfty.functor ((c.leg k).map PrL.inclusion))
            (E ≫ CatInfty.functor (d.leg (opObjEquiv.symm k)) ≫ e (p.app _ k))) := by
  have : Quasicategory PrL.{w, w + 1} := by
    have := hΦ.1
    let i : PrL.{w, w + 1}.op.op ≅ PrL.{w, w + 1} := opFunctorCompOpFunctorIso.app _
    have : Quasicategory PrL.{w, w + 1}.op.op := SSet.JoyalHorn.quasicategory_op
    exact quasicategory_of_iso i
  have hKop : ∀ n, Small.{w} (K.op.obj n) := fun n => hK _
  obtain ⟨l⟩ := hlim K.op hKop (opFunctor.map p ≫ Φ)
  have hmaps : ∀ d : DiagramLimit (opFunctor.map p ≫ Φ), MapsToLimit PrR.inclusion d.1 :=
    fun d => hincl K.op hKop _ d.1 d.2
  exact ⟨nonempty_diagramColimit_of_diagramLimit_op hΦ l,
    nonempty_diagramLimit_comp_comp PrR.inclusion l (hmaps l), fun c d =>
    exists_equivalence_colimit_limit hΦ he hadj hmaps c d⟩

end InfinityCat
