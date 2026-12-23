import Canon.Lemmas.AlgebraicTopology.KanRealization.Product

/-!
# The singular complex of the realisation commutes with products

The realisation of a product of simplicial sets maps bijectively to the product of the realisations.
The inverse need not be continuous, but it is so on the image of a simplex.  So the singular complex
of the realisation commutes with finite products.

## Main definitions and results

* `FurtherNotions.YonedaRigid.exists_realisation_inverse`: the inverse.
* `FurtherNotions.YonedaRigid.singular`: the singular complex of the realisation, as a functor.
* `FurtherNotions.YonedaRigid.preservesFiniteProducts_singular`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace FurtherNotions.YonedaRigid

/-- The realisation of a composite, at a point. -/
theorem toTop_map_comp_apply {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) (p : |A|) :
    toTop.map g (toTop.map f p) = toTop.map (f ≫ g) p := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]

variable (X Y : SSet.{u})

/-- The two coordinates determine a point of the realisation of a product with a simplex. -/
theorem toTop_whiskerLeft_symm {n : ℕ} {A : SSet.{u}} (f : A ⟶ Δ[n]) (g : A ⟶ X) (p : |A|) :
    (prodHomeomorph X n).symm (toTop.map g p, toTop.map f p) = toTop.map (lift g f) p := by
  rw [Homeomorph.symm_apply_eq, prodHomeomorph_apply, toTop_map_comp_apply, toTop_map_comp_apply,
    lift_fst, lift_snd]

/-- The coordinates are natural in the simplex. -/
theorem toTop_map_whiskerLeft_symm {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (p : |X|) (q : |(Δ[m] : SSet.{u})|) :
    toTop.map (X ◁ SSet.stdSimplex.map f) ((prodHomeomorph X m).symm (p, q)) =
      (prodHomeomorph X n).symm (p, toTop.map (SSet.stdSimplex.map f) q) := by
  obtain ⟨z, hz⟩ := (prodHomeomorph X m).surjective (p, q)
  rw [← hz, Homeomorph.symm_apply_apply, Homeomorph.eq_symm_apply]
  rw [prodHomeomorph_apply, Prod.mk.injEq] at hz ⊢
  obtain ⟨rfl, rfl⟩ := hz
  simp only [toTop_map_comp_apply, whiskerLeft_fst, whiskerLeft_snd, and_self]

variable {X Y}

/-- The family of maps that gives the inverse of the coordinates of the realisation of a product. -/
def cellMap {n : ℕ} (τ : Y _⦋n⦌) : C(_root_.stdSimplex ℝ (Fin (n + 1)), C(|X|, |X ⊗ Y|)) :=
  ContinuousMap.curry ⟨fun p => toTop.map (X ◁ yonedaEquiv.symm τ)
      ((prodHomeomorph X n).symm (p.2, (SimplexCategory.toTopHomeo ⦋n⦌).symm p.1)),
    (toTop.map (X ◁ yonedaEquiv.symm τ)).hom.continuous.comp
      ((prodHomeomorph X n).symm.continuous.comp (continuous_snd.prodMk
        ((SimplexCategory.toTopHomeo ⦋n⦌).symm.continuous.comp continuous_fst)))⟩

/-- The family is compatible with the simplicial operators. -/
theorem cellMap_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (τ : Y _⦋n⦌)
    (t : _root_.stdSimplex ℝ (Fin (m + 1))) :
    cellMap (X := X) (Y.map f.op τ) t = cellMap τ (_root_.stdSimplex.map f t) := by
  refine ContinuousMap.ext fun x => ?_
  change toTop.map (X ◁ yonedaEquiv.symm (Y.map f.op τ)) ((prodHomeomorph X m).symm
      (x, (SimplexCategory.toTopHomeo ⦋m⦌).symm t)) =
    toTop.map (X ◁ yonedaEquiv.symm τ) ((prodHomeomorph X n).symm
      (x, (SimplexCategory.toTopHomeo ⦋n⦌).symm (_root_.stdSimplex.map f t)))
  rw [← yonedaEquiv_symm_naturality_left, MonoidalCategory.whiskerLeft_comp,
    ← toTop_map_comp_apply, SimplexCategory.toTopHomeo_symm_naturality_apply,
    toTop_map_whiskerLeft_symm]

/-- **The realisation of a product.**  The two coordinates of a point of the realisation of a
product have an inverse, which is continuous in each of them. -/
theorem exists_realisation_inverse (X Y : SSet.{u}) : ∃ G : C(|Y|, C(|X|, |X ⊗ Y|)),
    (∀ z, G (toTop.map (snd X Y) z) (toTop.map (fst X Y) z) = z) ∧
      ∀ y x, toTop.map (fst X Y) (G y x) = x ∧ toTop.map (snd X Y) (G y x) = y := by
  obtain ⟨G, hG, -⟩ := existsUnique_desc (X := Y) (fun m σ => cellMap (X := X) σ.1)
    fun a b c σ f e τ h t => by rw [← cellMap_map, h, cellMap_map]
  have hG' : ∀ {m : ℕ} (σ : Y _⦋m⦌) (t), G (simplexMap σ t) = cellMap σ t := by
    intro m σ t
    obtain ⟨d, e, -, y, hy⟩ := Y.exists_nonDegenerate σ
    rw [hy, simplexMap_map, hG, cellMap_map]
  refine ⟨G, fun z => ?_, fun y x => ?_⟩
  · obtain ⟨k, y, t, rfl⟩ := exists_simplexMap_eq z
    rw [toTop_map_simplexMap, hG']
    change toTop.map (X ◁ yonedaEquiv.symm ((snd X Y).app _ y)) ((prodHomeomorph X k).symm
      (toTop.map (fst X Y) (simplexMap y t), (SimplexCategory.toTopHomeo ⦋k⦌).symm t)) = _
    have h := toTop_whiskerLeft_symm X (𝟙 Δ[k]) (yonedaEquiv.symm y ≫ fst X Y)
      ((SimplexCategory.toTopHomeo ⦋k⦌).symm t)
    rw [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply, ← toTop_map_comp_apply] at h
    rw [simplexMap_apply, h, toTop_map_comp_apply, lift_whiskerLeft, Category.id_comp]
    refine congrArg (fun f => toTop.map f _) (Eq.trans ?_ (Category.comp_id (yonedaEquiv.symm y)))
    rw [← lift_fst_snd, CartesianMonoidalCategory.comp_lift]
    exact congrArg (lift _) (yonedaEquiv_symm_comp y (snd X Y)).symm
  · obtain ⟨m, σ, t, rfl⟩ := exists_simplexMap_eq y
    rw [hG']
    change toTop.map _ (toTop.map (X ◁ yonedaEquiv.symm σ) ((prodHomeomorph X m).symm (x, _))) = _ ∧
      toTop.map _ (toTop.map (X ◁ yonedaEquiv.symm σ) ((prodHomeomorph X m).symm (x, _))) = _
    obtain ⟨z, hz⟩ := (prodHomeomorph X m).surjective (x, (SimplexCategory.toTopHomeo ⦋m⦌).symm t)
    rw [← hz, Homeomorph.symm_apply_apply, toTop_map_comp_apply, toTop_map_comp_apply,
      whiskerLeft_fst, whiskerLeft_snd, ← toTop_map_comp_apply, simplexMap_apply]
    rw [prodHomeomorph_apply, Prod.mk.injEq] at hz
    exact ⟨hz.1, congrArg _ hz.2⟩

/-- The singular complex of the realisation. -/
abbrev singular : SSet.{u} ⥤ SSet.{u} :=
  toTop ⋙ TopCat.toSSet

/-- The singular complex of the realisation commutes with products. -/
instance isIso_prodComparison_singular (X Y : SSet.{u}) : IsIso (prodComparison singular X Y) := by
  obtain ⟨G, hG, hG'⟩ := exists_realisation_inverse X Y
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun n => (isIso_iff_bijective _).2 ⟨fun s s' h => ?_, fun p => ?_⟩
  · refine (TopCat.toSSetObjEquiv _ n).injective (ContinuousMap.ext fun t => ?_)
    have h₁ := congrArg (fun q => TopCat.toSSetObjEquiv _ n (Prod.fst q) t) h
    have h₂ := congrArg (fun q => TopCat.toSSetObjEquiv _ n (Prod.snd q) t) h
    refine (hG _).symm.trans (Eq.trans ?_ (hG _))
    exact congrArg₂ (fun y x => G y x) h₂ h₁
  · let a := TopCat.toSSetObjEquiv _ n p.1
    let b := TopCat.toSSetObjEquiv _ n p.2
    let c : C(_root_.stdSimplex ℝ (Fin (n.unop.len + 1)), |X ⊗ Y|) :=
      ⟨fun t => ((G (b t)).comp a) t, by fun_prop⟩
    exact ⟨(TopCat.toSSetObjEquiv _ n).symm c, Prod.ext
      ((TopCat.toSSetObjEquiv _ n).injective (ContinuousMap.ext fun t => (hG' (b t) (a t)).1))
      ((TopCat.toSSetObjEquiv _ n).injective (ContinuousMap.ext fun t => (hG' (b t) (a t)).2))⟩

/-- The singular complex of the realisation of a point is a point. -/
instance isIso_terminalComparison_singular : IsIso (terminalComparison singular.{u}) := by
  let e : |(𝟙_ SSet.{u})| ≃ₜ |(Δ[0] : SSet.{u})| := TopCat.homeoOfIso
    (toTop.mapIso (isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀))
  have : Unique |(𝟙_ SSet.{u})| := e.toEquiv.unique
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun n => (isIso_iff_bijective _).2 ⟨fun s s' _ => ?_, fun p => ?_⟩
  · exact (TopCat.toSSetObjEquiv _ n).injective (ContinuousMap.ext fun t => Subsingleton.elim _ _)
  · exact ⟨(TopCat.toSSetObjEquiv _ n).symm (ContinuousMap.const _ default), rfl⟩

/-- The singular complex of the realisation commutes with finite products. -/
instance preservesFiniteProducts_singular : Limits.PreservesFiniteProducts singular.{u} :=
  have := preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison singular.{u}
  have := preservesLimit_empty_of_isIso_terminalComparison singular.{u}
  have := Limits.preservesLimitsOfShape_pempty_of_preservesTerminal singular.{u}
  .of_preserves_binary_and_terminal _

/-- So it is a monoidal functor. -/
abbrev monoidalSingular : singular.{u}.Monoidal := .ofChosenFiniteProducts _

end FurtherNotions.YonedaRigid
