import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.NormalisedCycles

/-!
# The normalised chain of a simplex

A simplex of a simplicial module gives a normalised chain, naturally; degenerate simplices give
zero, and the differential is the alternating sum of the faces.  Every normalised chain comes from
exactly one simplex whose faces but the zeroth vanish.

## Main definitions and results

* `FurtherNotions.normalise M m`: the map.
* `FurtherNotions.normalise_d`, `FurtherNotions.map_normalise_eq_zero`, `FurtherNotions.normalise_naturality`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry LanglandsSpectral AlgebraicTopology
  AlgebraicTopology.DoldKan
open AlgebraicTopology.NormalizedMooreComplex (objX)

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} (M : SimplicialObject (ModuleCat.{u} K))

/-- The terms of the normalised chains. -/
def normalisedXIso (m : ℕ) :
    ((normalisedChains K).obj M).X (m : ℤ) ≅ (NormalizedMooreComplex.obj M).X m :=
  (NormalizedMooreComplex.obj M).extendXIso natDegrees rfl

/-- The projection of the simplices onto the normalised ones. -/
def projection (m : ℕ) : M _⦋m⦌ ⟶ (NormalizedMooreComplex.obj M).X m :=
  (PInftyToNormalizedMooreComplex M).f m

/-- The projection, in the simplices. -/
theorem projection_arrow (m : ℕ) : projection M m ≫ (objX M m).arrow = PInfty.f m :=
  Subobject.factorThru_arrow _ _ (factors_normalizedMooreComplex_PInfty m)

/-- The normalised chain of a simplex. -/
def normalise (m : ℕ) : M _⦋m⦌ ⟶ ((normalisedChains K).obj M).X (m : ℤ) :=
  projection M m ≫ (normalisedXIso M m).inv

/-- Degenerate simplices give zero. -/
theorem map_normalise_eq_zero {m : ℕ} {n : SimplexCategory} (g : ⦋m⦌ ⟶ n)
    (hg : ¬ Function.Injective g.toOrderHom) : M.map g.op ≫ normalise M m = 0 := by
  have h : M.map g.op ≫ projection M m = 0 := by
    refine (cancel_mono (objX M m).arrow).1 ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (M.map g.op ≫ ·) (projection_arrow M m)).trans
      ((degeneracy_comp_PInfty M m g fun h => hg (SimplexCategory.mono_iff_injective.1 h)).trans
        zero_comp.symm)
  rw [normalise, ← Category.assoc, h, zero_comp]

/-- The differential of the normalised chain of a simplex is the alternating sum of its faces. -/
theorem normalise_d (m : ℕ) :
    normalise M (m + 1) ≫ ((normalisedChains K).obj M).d ((m + 1 : ℕ) : ℤ) (m : ℤ) =
      (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • M.δ i) ≫ normalise M m := by
  have hd : ((normalisedChains K).obj M).d ((m + 1 : ℕ) : ℤ) (m : ℤ) =
      (normalisedXIso M (m + 1)).hom ≫ (NormalizedMooreComplex.obj M).d (m + 1) m ≫
        (normalisedXIso M m).inv :=
    (NormalizedMooreComplex.obj M).extend_d_eq natDegrees rfl rfl
  have hp : projection M (m + 1) ≫ (NormalizedMooreComplex.obj M).d (m + 1) m =
      (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • M.δ i) ≫ projection M m :=
    ((PInftyToNormalizedMooreComplex M).comm (m + 1) m).trans
      (congrArg (· ≫ projection M m) (AlternatingFaceMapComplex.obj_d_eq M m))
  rw [hd, normalise, normalise, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, hp,
    Category.assoc]

/-- The differential of the normalised chain of a simplex, on elements. -/
theorem normalise_d_apply (m : ℕ) (y : M _⦋m + 1⦌) :
    (((normalisedChains K).obj M).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom ((normalise M (m + 1)).hom y) =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • (normalise M m).hom ((M.δ i).hom y) := by
  refine congr($(normalise_d M m) y).trans ?_
  simp [ModuleCat.hom_sum]

/-- The normalised chains of simplices are natural. -/
theorem normalise_naturality {M' : SimplicialObject (ModuleCat.{u} K)} (f : M ⟶ M') (m : ℕ) :
    normalise M m ≫ ((normalisedChains K).map f).f (m : ℤ) = f.app (op ⦋m⦌) ≫ normalise M' m := by
  have hf : ((normalisedChains K).map f).f (m : ℤ) =
      (normalisedXIso M m).hom ≫ (NormalizedMooreComplex.map f).f m ≫
        (normalisedXIso M' m).inv :=
    HomologicalComplex.extendMap_f (NormalizedMooreComplex.map f) natDegrees rfl
  have hp : projection M m ≫ (NormalizedMooreComplex.map f).f m =
      f.app (op ⦋m⦌) ≫ projection M' m :=
    (HomologicalComplex.congr_hom (PInftyToNormalizedMooreComplex_naturality f) m).symm
  rw [hf, normalise, normalise, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, hp,
    Category.assoc]

/-- The normalised chains vanish below degree zero. -/
theorem normalisedChains_d_neg : ((normalisedChains K).obj M).d ((0 : ℕ) : ℤ) (-1) = 0 :=
  ((NormalizedMooreComplex.obj M).isZero_extend_X natDegrees (-1)
    fun i (h : (i : ℤ) = -1) => by omega).eq_of_tgt _ _

/-- A normalised simplex is its projection. -/
theorem arrow_projection (m : ℕ) : (objX M m).arrow ≫ projection M m = 𝟙 _ :=
  HomologicalComplex.congr_hom (splitMonoInclusionOfMooreComplexMap M).id m

/-- The simplex of a normalised chain. -/
def normalisedSimplex (m : ℕ) : ((normalisedChains K).obj M).X (m : ℤ) ⟶ M _⦋m⦌ :=
  (normalisedXIso M m).hom ≫ (objX M m).arrow

/-- It has the given chain. -/
theorem normalisedSimplex_normalise (m : ℕ) : normalisedSimplex M m ≫ normalise M m = 𝟙 _ := by
  have h : (objX M m).arrow ≫ projection M m ≫ (normalisedXIso M m).inv =
      (normalisedXIso M m).inv :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (normalisedXIso M m).inv) (arrow_projection M m)).trans (Category.id_comp _))
  exact (Category.assoc _ _ _).trans
    ((congrArg ((normalisedXIso M m).hom ≫ ·) h).trans (Iso.hom_inv_id _))

/-- The simplex of the normalised chain of a simplex. -/
theorem normalise_normalisedSimplex (m : ℕ) :
    normalise M m ≫ normalisedSimplex M m = (PInfty.f m : M _⦋m⦌ ⟶ M _⦋m⦌) := by
  refine Eq.trans ?_ (projection_arrow M m)
  exact (Category.assoc _ _ _).trans
    (congrArg (projection M m ≫ ·) (Iso.inv_hom_id_assoc (normalisedXIso M m) _))

/-- Its faces but the zeroth vanish. -/
theorem δ_normalisedSimplex (n : ℕ) (i : Fin (n + 1))
    (z : ((normalisedChains K).obj M).X ((n + 1 : ℕ) : ℤ)) :
    (M.δ i.succ).hom ((normalisedSimplex M (n + 1)).hom z) = 0 :=
  δ_succ_objX_arrow M n i _

/-- A vertex with chain zero is zero. -/
theorem eq_zero_of_normalise_zero (x : M _⦋0⦌) (hx : (normalise M 0).hom x = 0) : x = 0 := by
  have h := congr($(normalise_normalisedSimplex M 0) x)
  rw [PInfty_f_0] at h
  exact h.symm.trans ((congrArg (normalisedSimplex M 0).hom hx).trans (map_zero _))

/-- A simplex with chain zero, whose faces but the zeroth vanish, is zero. -/
theorem eq_zero_of_normalise_succ (n : ℕ) (x : M _⦋n + 1⦌)
    (hδ : ∀ i : Fin (n + 1), (M.δ i.succ).hom x = 0) (hx : (normalise M (n + 1)).hom x = 0) :
    x = 0 := by
  obtain ⟨z, rfl⟩ := exists_objX_arrow_eq M n x hδ
  have h := congr($(normalise_normalisedSimplex M (n + 1)) ((objX M (n + 1)).arrow.hom z))
  have h' := congr($(HomologicalComplex.congr_hom (inclusionOfMooreComplexMap_comp_PInfty M)
    (n + 1)) z)
  exact h'.symm.trans (h.symm.trans
    ((congrArg (normalisedSimplex M (n + 1)).hom hx).trans (map_zero _)))

end FurtherNotions

end
