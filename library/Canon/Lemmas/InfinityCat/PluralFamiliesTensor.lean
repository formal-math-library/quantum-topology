import Canon.Lemmas.InfinityCat.PluralFamiliesMonoidal
import Canon.Lemmas.InfinityCat.CoCartesianDescent
import Canon.Lemmas.InfinityCat.NerveCoproduct
import Canon.Lemmas.InfinityCat.TruthValuesCut

/-!
# Tensor products of plural types preserve connected colimits

The plural types are the types with no element or at least two, with the disjoint union as
tensor product.  A tensor product of plural types with one variable fixed is a coproduct with a
fixed plural type, so it preserves the colimits indexed by a connected simplicial set that exist
among the plural types.

## Main results

* `InfinityCat.PluralFam.preservesColimitsOfShape_of_isAssociatedFunctor_rho`: for the families
  of plural types over the pointed finite sets.
* `InfinityCat.PluralFam.preservesColimitsOfShape_of_tensorData`: for the plural types with one
  tensor product over the opposite of the simplex category.
-/

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

namespace PluralFam

/-- The disjoint union of `n` plural types. -/
def sigmaFunctor (n : ℕ) : (Fin n → PluralType) ⥤ PluralType where
  obj X := ⟨Σ i, (X i).obj, IsPlural.sigma fun i => (X i).property⟩
  map φ := ObjectProperty.homMk ((TypeFam.sigmaFunctor n).map fun i => (φ i).hom)

/-- The morphisms from the tuples of plural types to their disjoint unions. -/
def foldTransformation (n : ℕ) : fam n ⟶ sigmaFunctor n ⋙ single where
  app X := ObjectProperty.homMk (TypeFam.foldHom fun i => (X i).obj)
  naturality _ _ f := ObjectProperty.hom_ext _
    ((TypeFam.foldTransformation n).naturality fun i => (f i).hom)

/-- The morphisms to the disjoint unions lie over the pointed map that sends every point other
than the base point to `1`. -/
theorem transformationFunctor_foldTransformation_comp_index (n : ℕ) :
    transformationFunctor (foldTransformation n) ⋙ index =
      CategoryTheory.Prod.fst (Fin 2) (Fin n → PluralType) ⋙
        ComposableArrows.mk₁ (FinPtd.fold.{1} n) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, X⟩
    fin_cases i <;> rfl
  · rintro ⟨i, X⟩ ⟨j, Y⟩ ⟨f, g⟩
    fin_cases i <;> fin_cases j
    · exact heq_of_eq rfl
    · exact heq_of_eq (funext fun a => Option.bind_fun_some (FinPtd.fold.{1} n a))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq rfl

/-- The edge of the morphism to the disjoint union is coCartesian. -/
theorem isCoCartesianEdge_foldTransformation {n : ℕ} (X : Fin n → PluralType) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ ((foldTransformation n).app X)) := by
  refine isCoCartesianEdge_of_bijective _ fun (y : Σ _ : Fin 1, Σ i, (X i).obj) => ?_
  obtain ⟨j, a⟩ := y
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact ⟨a, rfl, fun b hb =>
    congrArg (fun z : Σ _ : Fin 1, Σ i, (X i).obj => z.2) (Option.some.inj hb)⟩

/-- The inclusion of the member of index `i` in the disjoint union. -/
def inclTransformation (n : ℕ) (i : Fin n) :
    Pi.eval (fun _ : Fin n => PluralType) i ⟶ sigmaFunctor n where
  app X := ObjectProperty.homMk (↾fun x => ⟨i, x⟩)

/-- The disjoint union of two plural types is a coproduct of them, in either order. -/
theorem nonempty_isColimit_inclTransformation {a b : Fin 2} (h : a ≠ b)
    (X : Fin 2 → PluralType) :
    Nonempty (IsColimit (BinaryCofan.mk ((inclTransformation 2 a).app X)
      ((inclTransformation 2 b).app X))) := by
  have key : IsColimit (BinaryCofan.mk ((inclTransformation 2 0).app X)
      ((inclTransformation 2 1).app X)) :=
    BinaryCofan.IsColimit.mk _
      (fun f g => ObjectProperty.homMk (↾fun x => match x with
        | ⟨0, x⟩ => f.hom x
        | ⟨1, x⟩ => g.hom x))
      (fun _ _ => rfl) (fun _ _ => rfl) fun f g m hf hg => by
        subst hf hg
        refine ObjectProperty.hom_ext _ (ConcreteCategory.hom_ext _ _ fun x => ?_)
        match x with
        | ⟨0, x⟩ => rfl
        | ⟨1, x⟩ => rfl
  fin_cases a <;> fin_cases b
  · exact absurd rfl h
  · exact ⟨key⟩
  · exact ⟨BinaryCofan.isColimitFlip key⟩
  · exact absurd rfl h

/-- Let `F` and `F'` be functors associated to the two edges `ρ` out of `⟨2⟩`, `T` a functor
associated to the edge of the map from `⟨2⟩` to `⟨1⟩` that keeps both points, and `L` a map from
the underlying infinity-category to the fibre over `⟨2⟩` whose coordinate `L ≫ F` is naturally
equivalent to the identity and whose coordinate `L ≫ F'` is naturally equivalent to a constant
map.  Then `L ≫ T` preserves the colimits indexed by a connected simplicial set: it is a
coproduct with a fixed plural type. -/
theorem preservesColimitsOfShape_of_isAssociatedFunctor_rho (K : SSet.{1}) [K.IsConnected]
    {a b : Fin 2} (hab : a ≠ b) {F F' T : (fibre proj (NFin.pt 2) : SSet.{1}) ⟶ underlying proj}
    {L : (underlying proj : SSet.{1}) ⟶ fibre proj (NFin.pt 2)}
    (hF : IsAssociatedFunctor proj (NFin.rho 2 a) F)
    (hF' : IsAssociatedFunctor proj (NFin.rho 2 b) F')
    (hT : IsAssociatedFunctor proj (NFin.fold 2) T) {y : (underlying proj : SSet.{1}) _⦋0⦌}
    (ha : AreNaturallyEquivalent (L ≫ F) (𝟙 _)) (hb : AreNaturallyEquivalent (L ≫ F') (const y)) :
    PreservesColimitsOfShape K (L ≫ T) := by
  have hev := fun (i : Fin 2) (G : (fibre proj (NFin.pt 2) : SSet.{1}) ⟶ underlying proj)
      (hG : IsAssociatedFunctor proj (NFin.rho 2 i) G) =>
    exists_iso_of_isAssociatedFunctor index (FinPtd.rho.{1} 2 i)
      (Pi.eval (fun _ : Fin 2 => PluralType) i) (evalTransformation 2 i)
      (fibreIso 2) (fibreIso_hom_ι 2) underlyingIso underlyingIso_hom_ι
      (transformationFunctor_evalTransformation_comp_index 2 i)
      (fun X => isCoCartesianEdge_of_bijective _
        (TypeFam.existsUnique_evalFun i fun j => (X j).obj)) hG
  obtain ⟨Φ, ⟨eΦ⟩, rfl⟩ := hev a F hF
  obtain ⟨Φ', ⟨eΦ'⟩, rfl⟩ := hev b F' hF'
  obtain ⟨Ψ, ⟨eΨ⟩, rfl⟩ := exists_iso_of_isAssociatedFunctor index (FinPtd.fold.{1} 2)
    (sigmaFunctor 2) (foldTransformation 2) (fibreIso 2) (fibreIso_hom_ι 2) underlyingIso
    underlyingIso_hom_ι (transformationFunctor_foldTransformation_comp_index 2)
    isCoCartesianEdge_foldTransformation hT
  have hΛ := nerveMap_functorOfNerveMap (underlyingIso.hom ≫ L ≫ (fibreIso 2).inv)
  generalize functorOfNerveMap (underlyingIso.hom ≫ L ≫ (fibreIso 2).inv) = Λ at hΛ
  have key : ∀ Θ : (Fin 2 → PluralType) ⥤ PluralType, nerveMap (Λ ⋙ Θ) =
      (underlyingIso.hom ≫ L ≫ (fibreIso 2).inv ≫ nerveMap Θ ≫ underlyingIso.hom) ≫
        underlyingIso.inv := by
    intro Θ
    rw [nerveMap_comp', hΛ]
    simp
  obtain ⟨α⟩ : Nonempty (Λ ⋙ Φ ≅ 𝟭 PluralType) := by
    refine nonempty_iso_of_areNaturallyEquivalent_nerveMap ?_
    rw [key]
    have h1 := (ha.comp_left underlyingIso.hom).comp_right underlyingIso.inv
    have h2 : (underlyingIso.hom ≫ 𝟙 (underlying proj : SSet.{1})) ≫ underlyingIso.inv =
        nerveMap (𝟭 PluralType) := by
      rw [Category.comp_id, Iso.hom_inv_id]
      rfl
    rwa [h2] at h1
  obtain ⟨β⟩ : Nonempty (Λ ⋙ Φ' ≅
      (Functor.const PluralType).obj (nerveEquiv (underlyingIso.inv.app _ y))) := by
    refine nonempty_iso_of_areNaturallyEquivalent_nerveMap ?_
    rw [key]
    have h1 := (hb.comp_left underlyingIso.hom).comp_right underlyingIso.inv
    have h2 : (underlyingIso.hom ≫ const y) ≫ underlyingIso.inv = nerveMap
        ((Functor.const PluralType).obj (nerveEquiv (underlyingIso.inv.app _ y))) := by
      rw [comp_const, const_comp]
      exact ((nerveMap_const _).trans
        (congrArg const (Equiv.symm_apply_apply nerveEquiv _))).symm
    rwa [h2] at h1
  let α' : 𝟭 PluralType ≅ Λ ⋙ Pi.eval (fun _ : Fin 2 => PluralType) a :=
    α.symm ≪≫ Functor.isoWhiskerLeft Λ eΦ
  let β' : (Functor.const PluralType).obj (nerveEquiv (underlyingIso.inv.app _ y)) ≅
      Λ ⋙ Pi.eval (fun _ : Fin 2 => PluralType) b :=
    β.symm ≪≫ Functor.isoWhiskerLeft Λ eΦ'
  have hcol : PreservesColimitsOfShape K (nerveMap (Λ ⋙ Ψ)) := by
    refine preservesColimitsOfShape_nerveMap_of_isColimit_binaryCofan.{0, 1} K (Λ ⋙ Ψ)
      (β'.hom ≫ Functor.whiskerLeft Λ (inclTransformation 2 b ≫ eΨ.inv))
      (α'.hom ≫ Functor.whiskerLeft Λ (inclTransformation 2 a ≫ eΨ.inv)) fun X => ?_
    have h1 := (nonempty_isColimit_inclTransformation hab.symm (Λ.obj X)).some
    have h2 := BinaryCofan.isColimitCompRightIso _ (α'.hom.app X)
      (BinaryCofan.isColimitCompLeftIso _ (β'.hom.app X) h1)
    exact h2.ofIsoColimit (BinaryCofan.ext (eΨ.symm.app (Λ.obj X)) (Category.assoc _ _ _)
      (Category.assoc _ _ _))
  have hL : L ≫ (fibreIso 2).inv ≫ nerveMap Ψ ≫ underlyingIso.hom =
      underlyingIso.inv ≫ nerveMap (Λ ⋙ Ψ) ≫ underlyingIso.hom := by
    rw [key]
    simp
  exact (congrArg (PreservesColimitsOfShape K) hL).mpr
    (hcol.iso_comp_iso underlyingIso.symm underlyingIso)

/-- The same for edges `ε`, `ε'` and `μ` of the nerve of pointed finite sets from a vertex `c` to
the vertex `⟨1⟩` such that `c` has two points, the maps of `ε` and `ε'` keep one of them each and
the map of `μ` keeps both. -/
theorem preservesColimitsOfShape_of_isAssociatedFunctor (K : SSet.{1}) [K.IsConnected]
    {c d : NFin.{1} _⦋0⦌} (hc : (nerveEquiv c).card = 2) (hd : d = NFin.pt 1) {ε ε' μ : Edge c d}
    {a b : Fin (nerveEquiv c).card} (hab : a ≠ b)
    (hε : ∀ x, (nerve.homEquiv ε x).isSome ↔ x = a)
    (hε' : ∀ x, (nerve.homEquiv ε' x).isSome ↔ x = b) (hμ : ∀ x, (nerve.homEquiv μ x).isSome)
    {F F' T : (fibre proj c : SSet.{1}) ⟶ fibre proj d}
    {L : (fibre proj d : SSet.{1}) ⟶ fibre proj c} (hF : IsAssociatedFunctor proj ε F)
    (hF' : IsAssociatedFunctor proj ε' F') (hT : IsAssociatedFunctor proj μ T)
    {y : (fibre proj d : SSet.{1}) _⦋0⦌} (ha : AreNaturallyEquivalent (L ≫ F) (𝟙 _))
    (hb : AreNaturallyEquivalent (L ≫ F') (const y)) :
    PreservesColimitsOfShape K (L ≫ T) := by
  obtain ⟨⟨m⟩, rfl⟩ := nerveEquiv.symm.surjective c
  subst hd
  obtain rfl : m = 2 := hc
  have hrho : ∀ (δ : Edge (NFin.pt.{1} 2) (NFin.pt 1)) (i : Fin 2),
      (∀ x, (nerve.homEquiv δ x).isSome ↔ x = i) → δ = NFin.rho 2 i := by
    intro δ i hδ
    apply nerve.homEquiv.injective
    refine (funext fun x => ?_).trans (nerve.homEquiv_edgeMk (FinPtd.rho.{1} 2 i)).symm
    by_cases hx : x = i
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((hδ x).2 hx)
      rw [hz, Subsingleton.elim (α := Fin 1) z (0 : Fin 1)]
      exact (if_pos hx).symm
    · have h1 : nerve.homEquiv δ x = none := by
        by_contra hne
        exact hx ((hδ x).1 (Option.isSome_iff_ne_none.2 hne))
      rw [h1]
      exact (if_neg hx).symm
  have hμ' : μ = NFin.fold 2 := by
    apply nerve.homEquiv.injective
    refine (funext fun x => ?_).trans (nerve.homEquiv_edgeMk (FinPtd.fold.{1} 2)).symm
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (hμ x)
    rw [hz, Subsingleton.elim (α := Fin 1) z (0 : Fin 1)]
    rfl
  exact preservesColimitsOfShape_of_isAssociatedFunctor_rho K hab (hrho ε a hε ▸ hF)
    (hrho ε' b hε' ▸ hF') (hμ' ▸ hT) ha hb

/-- The cut functor sends the active morphism `[1] ⟶ [2]` to a map that keeps both cells. -/
theorem cut_map_mul_isSome (m : DeltaN.corolla.{1} 1 ⟶ DeltaN.of fun _ => ⦋2⦌)
    (hm : ∀ k, m k = SimplexCategory.δ 1) (x : Fin (DeltaN.numCells fun _ : Fin 1 => ⦋2⦌)) :
    ((DeltaN.cut.{1} 1).map m.op x).isSome := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv _).surjective x
  refine (DeltaN.cut_map_isSome_iff m c).2 ⟨fun _ => (0 : Fin 1), fun k => ?_⟩
  have key : ∀ i : Fin 2, (SimplexCategory.δ (1 : Fin 3)).toOrderHom (0 : Fin 1).castSucc ≤
      i.castSucc ∧ i.succ ≤ (SimplexCategory.δ (1 : Fin 3)).toOrderHom (0 : Fin 1).succ := by
    decide
  rw [hm k]
  exact key (c k)

/-- In the plural types with one tensor product, a tensor product with one variable fixed
preserves the colimits indexed by a connected simplicial set. -/
theorem preservesColimitsOfShape_of_tensorData (K : SSet.{1}) [K.IsConnected] {i j : Fin 2}
    (hij : i ≠ j) (m : DeltaN.corolla.{1} 1 ⟶ DeltaN.of fun _ => ⦋2⦌)
    (hm : ∀ k, m k = SimplexCategory.δ 1)
    {F F' T : (fibre (deltaProj 1) (NDelta.pt fun _ => ⦋2⦌) : SSet.{1}) ⟶
      deltaUnderlying 1 (deltaProj 1)}
    {L : (deltaUnderlying 1 (deltaProj 1) : SSet.{1}) ⟶
      fibre (deltaProj 1) (NDelta.pt fun _ => ⦋2⦌)}
    (hF : IsAssociatedFunctor (deltaProj 1) (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => i) F)
    (hF' : IsAssociatedFunctor (deltaProj 1) (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => j) F')
    (hT : IsAssociatedFunctor (deltaProj 1) (nerve.edgeMk m.op) T)
    {y : (deltaUnderlying 1 (deltaProj 1) : SSet.{1}) _⦋0⦌}
    (hi : AreNaturallyEquivalent (L ≫ F) (𝟙 _))
    (hj : AreNaturallyEquivalent (L ≫ F') (const y)) :
    PreservesColimitsOfShape K (L ≫ T) := by
  have sq := isPullback_deltaProj 1
  let e₁ := fibreIsoOfIsPullback sq (NDelta.corolla 1)
  let e₂ := fibreIsoOfIsPullback sq (NDelta.pt fun _ => ⦋2⦌)
  have hdesc : ∀ e, IsCoCartesianEdge (deltaProj 1) e →
      IsCoCartesianEdge proj ((pullback.fst proj (NDelta.cut.{1} 1)).app _ e) := fun e he =>
    isCoCartesianEdge_app_of_isPullback index sq isCoCartesianFibration_proj he
  have h1 : ∀ m : DeltaN.corolla.{1} 1 ⟶ DeltaN.of fun _ => ⦋2⦌,
      nerve.homEquiv ((nerve.edgeMk m.op).map (NDelta.cut.{1} 1)) = (DeltaN.cut 1).map m.op :=
    fun m => nerve.homEquiv_edgeMk_map_nerveMap m.op (DeltaN.cut 1)
  have key : PreservesColimitsOfShape K ((e₁.inv ≫ L ≫ e₂.hom) ≫ e₂.inv ≫ T ≫ e₁.hom) := by
    refine preservesColimitsOfShape_of_isAssociatedFunctor K
      (c := (NDelta.cut.{1} 1).app _ (NDelta.pt fun _ => ⦋2⦌)) ?_ ?_
      (a := DeltaN.cellEquiv (fun _ => ⦋2⦌) fun _ => i)
      (b := DeltaN.cellEquiv (fun _ => ⦋2⦌) fun _ => j) ?_ (fun x => ?_)
      (fun x => ?_) (fun x => ?_) (hF.of_isPullback_of_forall sq hdesc _)
      (hF'.of_isPullback_of_forall sq hdesc _) (hT.of_isPullback_of_forall sq hdesc _)
      (y := e₁.hom.app _ y) ?_ ?_
    · exact (by simp [DeltaN.numCells] : DeltaN.numCells (fun _ : Fin 1 => ⦋2⦌) = 2)
    · exact nerveEquiv.injective (ULift.ext _ _ (DeltaN.numCells_corolla.{1} 1))
    · exact fun h => hij (congrFun ((DeltaN.cellEquiv _).injective h) 0)
    · exact (congrArg (fun φ => (φ x).isSome ↔ _) (h1 (DeltaN.cellHom _ _))).mpr
        (DeltaN.cut_map_cellHom_isSome_iff _ _ x)
    · exact (congrArg (fun φ => (φ x).isSome ↔ _) (h1 (DeltaN.cellHom _ _))).mpr
        (DeltaN.cut_map_cellHom_isSome_iff _ _ x)
    · exact (congrArg (fun φ => (φ x).isSome = true) (h1 m)).mpr (cut_map_mul_isSome m hm x)
    · have h3 := (hi.comp_left e₁.inv).comp_right e₁.hom
      have eq1 : (e₁.inv ≫ L ≫ e₂.hom) ≫ e₂.inv ≫ F ≫ e₁.hom = (e₁.inv ≫ L ≫ F) ≫ e₁.hom := by
        simp
      have eq2 : (e₁.inv ≫ 𝟙 _) ≫ e₁.hom = 𝟙 _ := by simp
      rw [eq2] at h3
      rw [eq1]
      exact h3
    · have h3 := (hj.comp_left e₁.inv).comp_right e₁.hom
      have eq1 : (e₁.inv ≫ L ≫ e₂.hom) ≫ e₂.inv ≫ F' ≫ e₁.hom = (e₁.inv ≫ L ≫ F') ≫ e₁.hom := by
        simp
      rw [comp_const, const_comp] at h3
      rw [eq1]
      exact h3
  have eq3 : e₁.hom ≫ ((e₁.inv ≫ L ≫ e₂.hom) ≫ e₂.inv ≫ T ≫ e₁.hom) ≫ e₁.inv = L ≫ T := by
    simp
  rw [← eq3]
  exact key.iso_comp_iso e₁ e₁.symm

end PluralFam

end InfinityCat
