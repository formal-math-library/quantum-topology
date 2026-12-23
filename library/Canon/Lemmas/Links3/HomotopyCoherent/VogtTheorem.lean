import Canon.Lemmas.Checks.Localization.Hom
import Canon.Lemmas.HigherCat.CobarEvaluation
import Canon.Lemmas.HigherCat.LevelComponents
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance

/-!
# Homotopy coherent transformations as morphisms of the homotopy category

Let `L` be a localisation of the category of diagrams of simplicial sets at the levelwise weak
homotopy equivalences and `G` a diagram of Kan complexes. The homotopy classes of homotopy coherent
natural transformations from `F` to `G` are the morphisms from `L F` to `L G`.

## Main results

* `Published3.VogtTheorem.map_transpose_eq_of_edge`: homotopic transformations have transposes with
  the same image under `L`.
* `Published3.VogtTheorem.exists_equiv`: the bijection.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace Published3.VogtTheorem

variable {D : Type} [SmallCategory D]

variable (D) in
/-- The levelwise weak homotopy equivalences. -/
def levelwise : MorphismProperty (D ⥤ SSet.{u}) := fun _ _ f ↦ ∀ d, IsWeakEquivalence (f.app d)

variable {F G : D ⥤ SSet.{u}}

/-- A coherent transformation is its transpose followed by evaluation at the identities. -/
theorem precomp_transpose (Z : coherentNat F G _⦋0⦌) :
    (coherentNat.precomp (cobar.transpose Z) G).app _ (cobar.evaluation G) = Z := by
  refine Subtype.ext (funext fun n ↦ funext fun σ ↦ ?_)
  ext m ⟨x, t, κ⟩
  change (Z.1 n σ).app m ((F.map (𝟙 σ.left)).app m ((SSet.yonedaEquiv.symm x).app m
    (SSet.stdSimplex.objEquiv.symm (𝟙 m.unop))), t, _) = (Z.1 n σ).app m (x, t, κ)
  refine congrArg ((Z.1 n σ).app m) (Prod.ext ?_ (Prod.ext rfl ?_))
  · refine (congrArg (fun f : F.obj σ.left ⟶ F.obj σ.left ↦ f.app m _) (F.map_id _)).trans ?_
    exact (SSet.yonedaEquiv_symm_app_objEquiv_symm x _).trans (Functor.map_id_apply _ _ _)
  · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- A natural transformation followed by the coaugmentation of the cobar resolution and by
evaluation at the identities is the natural transformation. -/
theorem precomp_comp_unit (f : F ⟶ G) :
    (coherentNat.precomp (f ≫ cobar.unit G) G).app _ (cobar.evaluation G) =
      coherentNat.ofNatTrans f := by
  rw [← cobar.transpose_ofNatTrans, precomp_transpose]

variable (F G) in
/-- The pairing of a diagram `F` with the coherent transformations out of `F`: a point `x` of `F d`
and a transformation `φ` go to the point `(p, t) ↦ φ (F p x, t)` of the cobar resolution. -/
def action : F ⋙ tensorRight (coherentNat F G) ⟶ cobar G where
  app d := (β_ _ _).hom ≫ coherentNat.pair (corepresented.pairing F d)
    (corepresented.pairing_natural F d) G
  naturality d d' h := by
    ext Δ ⟨x, φ⟩
    refine Subtype.ext ?_
    exact (congrArg (fun β ↦ CoherentFamily.pair (corepresented.pairing F d') β φ.1)
      (SSet.yonedaEquiv_symm_comp x (F.map h)).symm).trans
        (corepresented.pair_precomp_map F h (SSet.yonedaEquiv.symm x) φ.1).symm

variable (F) in
/-- The inclusion of a diagram in its product with a simplicial set `K` at a vertex of `K`. -/
def cylinderEnd {K : SSet.{u}} (v : K _⦋0⦌) : F ⟶ F ⋙ tensorRight K where
  app j := lift (𝟙 _) (SSet.const v)
  naturality _ _ a := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- The pairing at one coherent transformation is its transpose. -/
theorem cylinderEnd_action {K : SSet.{u}} (m : K ⟶ coherentNat F G) (v : K _⦋0⦌) :
    cylinderEnd F v ≫ Functor.whiskerLeft F ((tensoringRight SSet.{u}).map m) ≫ action F G =
      cobar.transpose (m.app _ v) := by
  ext d : 2
  have h : (lift (𝟙 (F.obj d)) (SSet.const v) ≫ F.obj d ◁ m) ≫ (β_ _ _).hom =
      lift (SSet.const (m.app _ v)) (𝟙 (F.obj d)) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [SSet.const_comp]) (by simp)
  exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ coherentNat.pair (corepresented.pairing F d)
      (corepresented.pairing_natural F d) G) h))

variable {H : Type*} [Category* H] (L : (D ⥤ SSet.{u}) ⥤ H) [L.IsLocalization (levelwise D)]

/-- The two ends of the cylinder of a diagram have the same image in the localisation. -/
theorem map_cylinderEnd (v w : (Δ[1] : SSet.{u}) _⦋0⦌) :
    L.map (cylinderEnd F v) = L.map (cylinderEnd F w) := by
  let p : F ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ F :=
    { app := fun j ↦ fst _ _
      naturality := fun _ _ a ↦ by simp }
  have hp (v : (Δ[1] : SSet.{u}) _⦋0⦌) : cylinderEnd F v ≫ p = 𝟙 F := by
    ext j : 2
    simp [cylinderEnd, p]
  have : IsIso (L.map p) := Localization.inverts L (levelwise D) _ fun j ↦
    isWeakEquivalence_fst_stdSimplex_one (F.obj j)
  rw [← cancel_mono (L.map p), ← L.map_comp, ← L.map_comp, hp, hp]

/-- Coherent transformations joined by an edge have transposes with the same image. -/
theorem map_transpose_eq_of_edge {Z Z' : coherentNat F G _⦋0⦌} (e : SSet.Edge Z Z') :
    L.map (cobar.transpose Z) = L.map (cobar.transpose Z') := by
  let m : Δ[1] ⟶ coherentNat F G := SSet.yonedaEquiv.symm e.edge
  have h₀ : m.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = Z := by
    have h : (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 1) :=
      SSet.stdSimplex.obj₀Equiv.injective rfl
    rw [h]
    exact (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).trans e.src_eq
  have h₁ : m.app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = Z' := by
    have h : (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0) :=
      SSet.stdSimplex.obj₀Equiv.injective rfl
    rw [h]
    exact (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).trans e.tgt_eq
  rw [← h₀, ← h₁, ← cylinderEnd_action, ← cylinderEnd_action]
  refine (L.map_comp _ _).trans (Eq.trans ?_ (L.map_comp _ _).symm)
  rw [map_cylinderEnd L]

/-- The coaugmentation of the cobar resolution is invertible in the localisation. -/
instance isIso_map_unit (G : D ⥤ SSet.{u}) : IsIso (L.map (cobar.unit G)) :=
  Localization.inverts L (levelwise D) _ (cobar.isWeakEquivalence_unit_app G)

/-- The morphism of the localisation given by a homotopy class of coherent transformations: the
image of the transpose, followed by the inverse of the coaugmentation of the cobar resolution. -/
def toMorphism : SSet.π₀ (coherentNat F G) → (L.obj F ⟶ L.obj G) :=
  SSet.π₀.lift (fun Z ↦ L.map (cobar.transpose Z) ≫ inv (L.map (cobar.unit G)))
    fun _ _ e ↦ congrArg (· ≫ _) (map_transpose_eq_of_edge L e)

/-- The morphism of a class, followed by the coaugmentation. -/
theorem toMorphism_mk_comp (Z : coherentNat F G _⦋0⦌) :
    toMorphism L (SSet.π₀.mk Z) ≫ L.map (cobar.unit G) = L.map (cobar.transpose Z) := by
  change (L.map (cobar.transpose Z) ≫ inv (L.map (cobar.unit G))) ≫ _ = _
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- A natural transformation gives its own morphism. -/
theorem toMorphism_ofNatTrans (f : F ⟶ G) :
    toMorphism L (SSet.π₀.mk (coherentNat.ofNatTrans f)) = L.map f := by
  rw [← cancel_mono (L.map (cobar.unit G)), toMorphism_mk_comp, cobar.transpose_ofNatTrans,
    L.map_comp]

/-- Composition with a natural transformation of the targets. -/
theorem toMorphism_postcomp {G' : D ⥤ SSet.{u}} (g : G ⟶ G') (c : SSet.π₀ (coherentNat F G)) :
    toMorphism L (SSet.mapπ₀ (coherentNat.postcomp F g) c) = toMorphism L c ≫ L.map g := by
  obtain ⟨Z, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk, ← cancel_mono (L.map (cobar.unit G')), toMorphism_mk_comp,
    cobar.transpose_postcomp, L.map_comp, ← toMorphism_mk_comp, Category.assoc, Category.assoc,
    ← L.map_comp, ← L.map_comp, cobar.unit_map]

/-- The homotopy classes of coherent transformations to a diagram, as a presheaf. -/
def classes (G : D ⥤ SSet.{u}) : (D ⥤ SSet.{u})ᵒᵖ ⥤ Type u where
  obj F := SSet.π₀ (coherentNat F.unop G)
  map f := ↾SSet.mapπ₀ (coherentNat.precomp f.unop G)
  map_id F := by
    ext c
    change SSet.mapπ₀ (coherentNat.precomp (𝟙 F.unop) G) c = c
    rw [coherentNat.precomp_id, SSet.mapπ₀_id_apply]
  map_comp f g := by
    ext c
    change SSet.mapπ₀ (coherentNat.precomp (g.unop ≫ f.unop) G) c =
      SSet.mapπ₀ (coherentNat.precomp g.unop G) (SSet.mapπ₀ (coherentNat.precomp f.unop G) c)
    rw [coherentNat.precomp_comp, SSet.mapπ₀_comp_apply]

/-- **Vogt's theorem.** For a diagram `G` of Kan complexes the morphisms to `G` in the homotopy
category are the homotopy classes of homotopy coherent natural transformations to `G`. -/
theorem exists_equiv (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    ∃ e : ∀ F, (L.obj F ⟶ L.obj G) ≃ SSet.π₀ (coherentNat F G),
      (∀ {F} (f : F ⟶ G), e F (L.map f) = SSet.π₀.mk (coherentNat.ofNatTrans f)) ∧
        ∀ {F F'} (f : F ⟶ F') (m : L.obj F' ⟶ L.obj G),
          e F (L.map f ≫ m) = SSet.mapπ₀ (coherentNat.precomp f G) (e F' m) := by
  have hP : (levelwise D).op.IsInvertedBy (classes G) := fun _ _ f hf ↦
    (isIso_iff_bijective _).2
      (HigherFusion.coherentNat.isWeakEquivalence_precomp f.unop hf hG).bijective_mapπ₀
  obtain ⟨e, he, he'⟩ := Checks.LocalizedHom.exists_equiv L (levelwise D) hP (cobar.unit G)
    (cobar.isWeakEquivalence_unit_app G) (SSet.π₀.mk (cobar.evaluation G))
    (fun {F} c ↦ by
      obtain ⟨Z, rfl⟩ := c.mk_surjective
      exact ⟨cobar.transpose Z, congrArg SSet.π₀.mk (precomp_transpose Z)⟩)
    (fun {F} f g hfg ↦ by
      have := congrArg (SSet.π₀.lift (fun Z ↦ L.map (cobar.transpose Z))
        fun _ _ e ↦ map_transpose_eq_of_edge L e) hfg
      have h (f : F ⟶ cobar G) : cobar.transpose ((coherentNat.precomp f G).app _
          (cobar.evaluation G)) = f := by
        rw [cobar.transpose_precomp, cobar.transpose_evaluation, Category.comp_id]
      exact (congrArg L.map (h f)).symm.trans (this.trans (congrArg L.map (h g))))
  exact ⟨e, fun {F} f ↦ (he f).trans (congrArg SSet.π₀.mk (precomp_comp_unit f)),
    fun f m ↦ he' f m⟩

/-- For a diagram `G` of Kan complexes every morphism of the localisation is given by exactly one
homotopy class of coherent transformations. -/
theorem bijective_toMorphism (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    Function.Bijective (toMorphism L : SSet.π₀ (coherentNat F G) → _) := by
  obtain ⟨e, he, he'⟩ := exists_equiv L hG
  have hy : e (cobar G) (inv (L.map (cobar.unit G))) = SSet.π₀.mk (cobar.evaluation G) := by
    refine (HigherFusion.coherentNat.isWeakEquivalence_precomp (cobar.unit G)
      (cobar.isWeakEquivalence_unit_app G) hG).bijective_mapπ₀.1 ?_
    rw [← he', IsIso.hom_inv_id, ← L.map_id, he, SSet.mapπ₀_mk, ← precomp_comp_unit,
      Category.id_comp]
  have h : toMorphism L = (e F).symm := by
    funext c
    obtain ⟨Z, rfl⟩ := c.mk_surjective
    rw [Equiv.eq_symm_apply]
    refine (he' (cobar.transpose Z) (inv (L.map (cobar.unit G)))).trans ?_
    rw [hy, SSet.mapπ₀_mk, precomp_transpose]
  rw [h]
  exact (e F).symm.bijective

end Published3.VogtTheorem

end
