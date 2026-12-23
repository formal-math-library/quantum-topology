import Canon.Lemmas.LanglandsSatake.Fibre.FamilyLiftFibre
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyPuncture
import Canon.Lemmas.LanglandsSatake.Fibre.FrameRows
import Canon.Lemmas.LanglandsSatake.Fibre.LineParameter
import Canon.Lemmas.LanglandsSatake.Fibre.ParameterChange
import Canon.Lemmas.LanglandsSatake.Fibre.RootPair

/-!
# The squares of a family over the line

Maps over the parameters commute cartesianly with a change of the parameters, as with the slice at a
rational point; the map to pairs of a family with a root commutes with such a change.  The line is
smooth of dimension one and the origin is cut out by its coordinate.

## Main results

* `LanglandsSatake.isPullback_parameterChange`: maps over the parameters and a change of them.
* `LanglandsSatake.parameterChange_familyRootPair`: the map to pairs.
* `LanglandsSatake.ker_lineOrigin`: the origin of the line.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Polynomial ClassicalLanglands
  DerivedGeometry ClassicalLanglands.ProperComparison

namespace LanglandsSatake

variable {k : Type u} [Field k] {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] (φ : R →ₐ[k] R')

/-- A change of the parameters of a product is cartesian over that of the parameters. -/
theorem isPullback_parameterChange_snd (X : Over (Spec (CommRingCat.of k))) :
    IsPullback (parameterChange φ X) prod.snd prod.snd (baseMap k φ) :=
  isPullback_prod_map_id X (baseMap k φ)

/-- **Maps over the parameters commute cartesianly with a change of them.** -/
theorem isPullback_parameterChange {X Y : Over (Spec (CommRingCat.of k))}
    {e : X ⨯ baseOver k R ⟶ Y ⨯ baseOver k R} {e' : X ⨯ baseOver k R' ⟶ Y ⨯ baseOver k R'}
    (he : e ≫ prod.snd = prod.snd) (he' : e' ≫ prod.snd = prod.snd)
    (h : parameterChange φ X ≫ e = e' ≫ parameterChange φ Y) :
    IsPullback (parameterChange φ X).left e'.left e.left (parameterChange φ Y).left := by
  refine IsPullback.map (Over.forget _) ?_
  refine IsPullback.of_bot ?_ h (isPullback_parameterChange_snd φ Y)
  rw [he, he']
  exact isPullback_parameterChange_snd φ X

/-- The translations of slots commute with a change of rings. -/
theorem map_slotTranslationGraph {H : Type u} [CommRing H] [HopfAlgebra k H]
    (ρ : MatrixRealisation k H) (a : ℕ) (s : R) (j : Fin ρ.count) :
    (slotTranslationGraph ρ a s j).map φ = slotTranslationGraph ρ a (φ s) j := by
  let _ : Algebra R R' := φ.toRingHom.toAlgebra
  show (squareRows _).map (algebraMap R R') = _
  rw [squareRows_map, slotTranslation_map]
  rfl

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) {a : ℕ} (B : ℕ)

/-- The shift to the coordinate of a root commutes with a change of the parameters. -/
theorem parameterChange_rootShift (s : R) :
    parameterChange φ _ ≫ rootShift ρ a s = rootShift ρ a (φ s) ≫ parameterChange φ _ :=
  parameterChange_familyActHom ρ φ _ _ _ _ fun j =>
    (map_slotTranslationGraph φ ρ a (-s) j).trans (by rw [map_neg])

/-- The shift of a family keeps the parameters. -/
theorem familyRootPair_snd (s : R) {f : R[X]} (hf : f.Monic) (hfa : f.natDegree = a) :
    familyRootPair ρ s B f hf hfa ≫ prod.snd = prod.snd := by
  rw [familyRootPair, Category.assoc, familyPair, prod.lift_snd, pairShift, prod.lift_snd]

/-- **The map to pairs of a family with a root commutes with a change of the parameters.** -/
theorem parameterChange_familyRootPair (s : R) {f : R[X]} (hf : f.Monic) (hfa : f.natDegree = a)
    {f' : R'[X]} (hf' : f'.Monic) (hfa' : f'.natDegree = a) (h : f.map φ.toRingHom = f') :
    parameterChange φ _ ≫ familyRootPair ρ s B f hf hfa =
      familyRootPair ρ (φ s) B f' hf' hfa' ≫ parameterChange φ _ := by
  have hs : parameterChange φ _ ≫ pairShift ρ s B =
      pairShift ρ (φ s) B ≫ parameterChange φ (graphAmbient ρ a B ⨯ ρ.latticeAmbient a k) := by
    have hm : parameterChange φ (graphAmbient ρ a B ⨯ ρ.latticeAmbient a k) ≫
        prod.map prod.snd (𝟙 _) = prod.map prod.snd (𝟙 _) ≫ parameterChange φ _ :=
      (prod_map_parameterChange φ prod.snd).symm
    refine Limits.prod.hom_ext (Limits.prod.hom_ext ?_ ?_) ?_
    · simp only [pairShift, parameterChange, Category.assoc, prod.lift_fst, prod.map_fst,
        prod.map_fst_assoc, Category.comp_id, Category.id_comp]
    · simp only [pairShift, Category.assoc, prod.lift_fst_assoc, prod.lift_snd]
      rw [reassoc_of% hm, reassoc_of% parameterChange_rootShift φ ρ s]
      simp only [parameterChange, prod.map_fst, prod.map_fst_assoc, prod.lift_fst_assoc,
        prod.lift_snd, Category.comp_id, Category.id_comp]
    · simp only [pairShift, parameterChange, Category.assoc, prod.lift_snd, prod.map_snd,
        prod.lift_snd_assoc]
  rw [familyRootPair, familyRootPair, reassoc_of% hs, parameterChange_familyPair ρ φ hf hfa hf'
    hfa' h, Category.assoc]

section Line

variable (k)

/-- **The origin of the line is cut out by its coordinate.** -/
theorem ker_lineOrigin :
    RingHom.ker (Polynomial.aeval (R := k) (0 : k)).toRingHom = Ideal.span {(X : k[X])} := by
  ext p
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, X_dvd_iff, coeff_zero_eq_eval_zero]
  rfl

/-- The origin sends `tᴺ` to itself and `(t - X)ᵃ` to `tᵃ`. -/
theorem map_lineOrigin_root :
    (rootPolynomial (X : k[X]) a).map (Polynomial.aeval (R := k) (0 : k)).toRingHom =
      (X : k[X]) ^ a := by
  simp [rootPolynomial]

end Line

end LanglandsSatake

end
