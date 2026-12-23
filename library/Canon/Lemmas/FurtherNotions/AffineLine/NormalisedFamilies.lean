import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.CorepresentedFamilies
import Canon.Lemmas.FurtherNotions.AffineLine.GroundMaps
import Canon.Lemmas.FurtherNotions.AffineLine.NormalisedElements
import Canon.Lemmas.FurtherNotions.AffineLine.NormalisedSimplices
import Canon.Lemmas.FurtherNotions.AffineLine.UnderlyingSets

/-!
# The families of normalised chains

The simplices of a simplicial module are the families of chains in its normalised complex, or in
the morphisms from the ground ring to it.

## Main definitions and results

* `FurtherNotions.moduleFamilies K`: the map from the underlying simplicial sets to the families.
* `FurtherNotions.isIso_moduleFamilies`: it is an isomorphism.
-/

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry LanglandsSpectral EnrichedDGCategory

noncomputable section

namespace FurtherNotions

/-- The sign of the value of a family on a simplex. -/
def familySign (m : ℕ) : ℤ :=
  ∏ i ∈ Finset.range (m + 1), (-1) ^ i

/-- The signs square to one. -/
theorem familySign_mul_self (m : ℕ) : familySign m * familySign m = 1 := by
  rw [familySign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- The signs change by those of the faces. -/
theorem familySign_succ_mul (m : ℕ) (i : Fin (m + 2)) :
    familySign (m + 1) * (-1) ^ (i : ℕ) = faceSign m i * familySign m := by
  have h : faceSign m i = (-1) ^ (m + 1) * (-1) ^ (i : ℕ) := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ i.isLt)
    rw [faceSign, Int.coe_negOnePow_natCast, hj, Nat.add_sub_cancel_left, pow_add, mul_comm,
      ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [h, familySign, Finset.prod_range_succ, familySign]
  ring

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} (M : SimplicialObject (ModuleCat.{u} K))

/-- The morphisms from the ground ring to the normalised chains. -/
abbrev groundHom : ChainComplex (ModuleCat.{u} ℤ) ℤ :=
  hom (k := ℤ) (groundComplex K) ((normalisedChains K).obj M)

/-- The value of a simplex on a face. -/
def faceValue {n : SimplexCategory} (x : M.obj (op n)) (m : ℕ) (g : ⦋m⦌ ⟶ n) :
    (groundHom M).X (m : ℤ) :=
  (groundValue ((normalisedChains K).obj M) (m : ℤ)).symm
    (familySign m • (normalise M m).hom ((M.map g.op).hom x))

/-- The value at one of the value of a simplex. -/
theorem groundValue_faceValue {n : SimplexCategory} (x : M.obj (op n)) (m : ℕ) (g : ⦋m⦌ ⟶ n) :
    groundValue _ (m : ℤ) (faceValue M x m g) =
      familySign m • (normalise M m).hom ((M.map g.op).hom x) :=
  AddEquiv.apply_symm_apply _ _

/-- The family of a simplex. -/
def simplexFamily (n : SimplexCategory) : M.obj (op n) →+ familySubgroup (groundHom M) n where
  toFun x := ⟨faceValue M x, fun m g hg => by
      refine (groundValue _ (m : ℤ)).injective ((groundValue_faceValue M x m g).trans ?_)
      rw [map_zero]
      exact (congrArg (familySign m • ·) congr($(map_normalise_eq_zero M g hg) x)).trans
        (zsmul_zero _), fun g => by
      refine (groundValue _ (-1)).injective ((groundValue_d (by simp) _).trans ?_)
      rw [normalisedChains_d_neg, map_zero]
      rfl, fun m g => by
      refine (groundValue _ (m : ℤ)).injective ((groundValue_d (by simp) _).trans ?_)
      rw [groundValue_faceValue, facesSum, map_sum, map_zsmul, normalise_d_apply,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_zsmul, groundValue_faceValue, smul_smul, smul_smul, familySign_succ_mul]
      exact congrArg (fun y => (_ : ℤ) • (normalise M m).hom y)
        congr($((M.map_comp g.op (SimplexCategory.δ t).op).symm) x)⟩
  map_zero' := Subtype.ext (funext fun m => funext fun g =>
    (groundValue _ (m : ℤ)).injective ((groundValue_faceValue M 0 m g).trans (by simp)))
  map_add' x y := Subtype.ext (funext fun m => funext fun g =>
    (groundValue _ (m : ℤ)).injective ((groundValue_faceValue M (x + y) m g).trans (by
      rw [map_add, map_add, smul_add]
      exact ((map_add _ _ _).trans (congrArg₂ (· + ·) (groundValue_faceValue M x m g)
        (groundValue_faceValue M y m g))).symm)))

/-- The value on the whole simplex. -/
theorem groundValue_simplexFamily (n : ℕ) (x : M _⦋n⦌) :
    groundValue _ (n : ℤ) ((simplexFamily M ⦋n⦌ x).1 n (𝟙 _)) =
      familySign n • (normalise M n).hom x :=
  (groundValue_faceValue M x n (𝟙 _)).trans
    (congrArg (fun y => familySign n • (normalise M n).hom y) congr($(M.map_id (op ⦋n⦌)) x))

/-- A simplex with family zero has chain zero. -/
theorem normalise_eq_zero {n : ℕ} {x : M _⦋n⦌} (hx : simplexFamily M ⦋n⦌ x = 0) :
    (normalise M n).hom x = 0 := by
  have h := (groundValue_simplexFamily M n x).symm
  rw [hx] at h
  have h' := congrArg (familySign n • ·) (h.trans (map_zero _))
  simpa [smul_smul, familySign_mul_self] using h'

/-- The simplex whose family has a given value on the whole simplex. -/
def topSimplex {n : ℕ} (w : (groundHom M).X (n : ℤ)) : M _⦋n⦌ :=
  (normalisedSimplex M n).hom (familySign n • groundValue _ (n : ℤ) w)

/-- The family of that simplex has the given value. -/
theorem simplexFamily_topSimplex {n : ℕ} (w : (groundHom M).X (n : ℤ)) :
    (simplexFamily M ⦋n⦌ (topSimplex M w)).1 n (𝟙 _) = w := by
  refine (groundValue _ (n : ℤ)).injective ((groundValue_simplexFamily M n _).trans ?_)
  refine (congrArg (familySign n • ·) congr($(normalisedSimplex_normalise M n) _)).trans ?_
  exact (smul_smul _ _ _).trans ((congrArg (· • _) (familySign_mul_self n)).trans (one_smul _ _))

/-- The family of a restriction. -/
theorem simplexFamily_map {n n' : SimplexCategory} (θ : n' ⟶ n) (x : M.obj (op n)) :
    simplexFamily M n' ((M.map θ.op).hom x) = restrictFamily θ (simplexFamily M n x) :=
  Subtype.ext (funext fun m => funext fun g =>
    congrArg (fun y => (groundValue _ (m : ℤ)).symm (familySign m • (normalise M m).hom y))
      congr($((M.map_comp θ.op g.op).symm) x))

/-- The family of an image. -/
theorem simplexFamily_naturality {M' : SimplicialObject (ModuleCat.{u} K)} (f : M ⟶ M')
    {n : SimplexCategory} (x : M.obj (op n)) :
    simplexFamily M' n ((f.app (op n)).hom x) =
      mapFamily (postCycle (groundComplex K)
        ((chainMapCycles (ModuleCat.{u} K)).map ((normalisedChains K).map f))) n
        (simplexFamily M n x) := by
  refine Subtype.ext (funext fun m => funext fun g => (groundValue _ (m : ℤ)).injective ?_)
  refine (groundValue_faceValue M' _ m g).trans ?_
  refine Eq.trans ?_ (groundValue_postCycle _ (m : ℤ) (faceValue M x m g)).symm
  rw [groundValue_faceValue, map_zsmul]
  refine congrArg (familySign m • ·) ?_
  refine Eq.trans ?_ congr($((normalise_naturality M f m).symm) ((M.map g.op).hom x))
  exact congrArg (normalise M' m).hom congr($((f.naturality g.op).symm) x)

/-- The map of simplicial abelian groups from a simplicial module to the families. -/
def groupFamilies :
    M ⋙ forget₂ (ModuleCat.{u} K) AddCommGrpCat.{u} ⟶ chainFamilies.obj (groundHom M) where
  app n := AddCommGrpCat.ofHom (simplexFamily M n.unop)
  naturality _ _ θ := AddCommGrpCat.hom_ext (AddMonoidHom.ext (simplexFamily_map M θ.unop))

/-- **The simplices are the families.** -/
theorem bijective_groupFamilies (n : ℕ) :
    Function.Bijective ((groupFamilies M).app (op ⦋n⦌)) := by
  refine bijective_of_normalised _ ⟨?_, ?_⟩ ?_ ?_ n
  · exact (injective_iff_map_eq_zero (simplexFamily M ⦋0⦌)).2 fun x hx =>
      eq_zero_of_normalise_zero M x (normalise_eq_zero M hx)
  · exact fun y => ⟨topSimplex M (y.1 0 (𝟙 _)), chainFamilies.vertex_ext
      (simplexFamily_topSimplex M _)⟩
  · exact fun n x hδ hx => eq_zero_of_normalise_succ M n x hδ (normalise_eq_zero M hx)
  · intro n y hy
    refine ⟨topSimplex M (y.1 (n + 1) (𝟙 _)), ?_⟩
    refine (chainFamilies.eq_topFamily 0 fun j hj => ?_).trans ((congrArg _
      (simplexFamily_topSimplex M _)).trans (chainFamilies.eq_topFamily 0 fun j hj => ?_).symm)
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
      refine (δ_app (groupFamilies M) i.succ _).trans ?_
      exact (congrArg (simplexFamily M ⦋n⦌) (δ_normalisedSimplex M n i _)).trans (map_zero _)
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
      exact hy i

/-- The map from the underlying simplicial set of a simplicial module to the families. -/
def setFamilies : (underlyingSets K).obj M ⟶
    (familiesSpace (groundComplex K)).obj
      ((chainMapCycles (ModuleCat.{u} K)).obj ((normalisedChains K).obj M)) where
  app n := ↾fun x => ULift.up (simplexFamily M n.unop x.down)
  naturality n n' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact ULift.ext _ _ (simplexFamily_map M θ.unop x.down)

variable (K) in
/-- **The map from simplicial modules to the families of their normalised chains.** -/
def moduleFamilies : underlyingSets K ⟶
    normalisedChains K ⋙ chainMapCycles (ModuleCat.{u} K) ⋙ familiesSpace (groundComplex K) where
  app M := setFamilies M
  naturality M M' f := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact ULift.ext _ _ (simplexFamily_naturality M f x.down)

/-- **It is an isomorphism.** -/
instance isIso_moduleFamilies : IsIso (moduleFamilies K) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  have h : Function.Bijective (simplexFamily M n.unop) := bijective_groupFamilies M n.unop.len
  exact (Equiv.ulift.symm.bijective.comp h).comp Equiv.ulift.bijective

end FurtherNotions

end
