import Canon.Lemmas.FloerLinks.Webster.ClassLinear
import Canon.Lemmas.FloerLinks.Webster.ClassMap
import Canon.Lemmas.FloerLinks.Webster.DerivedSpan
import Canon.Lemmas.FloerLinks.Webster.ProjectiveModules

/-!
# The functor of a positive crossing on classes from its values on projectives

The functor of a positive crossing maps classes by the map of the crossing as soon as the values
of the bimodule on the projective modules of the triples have the classes that this map gives.

## Main results

* `FloerLinks.Webster.eulerSeries_derivedTensor`
* `FloerLinks.Webster.mapsClasses_positive_of_values`
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w} {n m : ℕ} {r : Fin n → (I → ℕ) × Bool}
  {r' : Fin m → (I → ℕ) × Bool}

variable (Q D col r) in
/-- A combination without graded dimensions has no vector. -/
abbrev VectorsSeparated : Prop :=
  ∀ (ν : Multiset I) (a : StendhalTriple (labels C w r) ν → QSeries),
    (∀ s, ∑ t, a t * gram C Q D (labels C w r) s t = 0) →
      ∑ t, (a t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) = 0

variable (Q D col r) in
/-- The graded dimensions of a combination depend only on its vector. -/
abbrev GramCompatible : Prop :=
  ∀ (ν : Multiset I) (a : StendhalTriple (labels C w r) ν → QSeries),
    ∑ t, (a t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) = 0 →
      ∀ s, ∑ t, a t * gram C Q D (labels C w r) s t = 0

variable [NeZero D]

/-- A left derived functor is linear on Euler characteristics with the values of the functor at
the projective modules of the triples, if these have the classes of a linear map. -/
theorem eulerSeries_derivedTensor {ν ν' : Multiset I}
    (hres : HasUpperResolutions C Q D (labels C w r) ν)
    (hspan : HasProjectiveSpan (Q := Q) C D (labels C w r) ν)
    (hsep : VectorsSeparated Q D col r) (hgram : GramCompatible Q D col r')
    {F : Mod C Q D (labels C w r) ν ⥤ Mod C Q D (labels C w r') ν'} [F.Additive]
    {hF : IsDegreeBounded C Q D F} (hshift : CommutesWithShifts F)
    {K : ScaledDerivedCategory C Q D (labels C w r) ν ⥤
      ScaledDerivedCategory C Q D (labels C w r') ν'}
    (hK : IsLeftDerived F hF K)
    (f : (RibbonDiagramB.obj (rowObj col.obj r)).obj.V →ₗ[ℤ[T;T⁻¹]]
      (RibbonDiagramB.obj (rowObj col.obj r')).obj.V)
    (b : StendhalTriple (labels C w r) ν → StendhalTriple (labels C w r') ν' → QSeries)
    (hb : ∀ t s, pieceSeries s (F.obj (projObj C Q D t)) =
      ∑ u, b t u * gram C Q D (labels C w r') s u)
    (hf : ∀ t, ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] f (projectiveVector col r t) : Completion col r') =
      ∑ u, (b t u ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r' u : Completion col r'))
    (X : ScaledDerivedCategory C Q D (labels C w r) ν)
    (a : StendhalTriple (labels C w r) ν → QSeries)
    (ha : ∀ s, eulerSeries s X = ∑ t, a t * gram C Q D (labels C w r) s t)
    (s : StendhalTriple (labels C w r') ν') :
    eulerSeries s (K.obj X) = ∑ t, a t * pieceSeries s (F.obj (projObj C Q D t)) := by
  refine eulerSeries_obj_eq_sum hres hK s (projObj C Q D)
    (exists_mul_pieceSeries_eq_sum hspan F hshift s) (fun c hc => ?_) X a
    (fun u => by simp only [pieceSeries_projObj]; exact ha u)
  simp only [pieceSeries_projObj] at hc
  let g : Completion col r →ₗ[QSeries] Completion col r' := LinearMap.baseChange QSeries f
  have h0 := (map_sum g _ _).symm.trans ((congrArg g (hsep ν c hc)).trans (map_zero g))
  have h1 : ∀ t, g (c t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) =
      ∑ u, ((c t * b t u) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r' u : Completion col r') := by
    intro t
    have h2 : g (c t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) =
        c t • ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] f (projectiveVector col r t) : Completion col r') := by
      show (LinearMap.baseChange QSeries f) (c t ⊗ₜ[ℤ[T;T⁻¹]] _) = _
      rw [LinearMap.baseChange_tmul]
      exact ((TensorProduct.smul_tmul' _ _ _).trans
        (congrArg (· ⊗ₜ[ℤ[T;T⁻¹]] _) (mul_one _))).symm
    rw [h2, hf t, Finset.smul_sum]
    exact Finset.sum_congr rfl fun u _ => TensorProduct.smul_tmul' _ _ _
  have h3 : ∑ u, ((∑ t, c t * b t u) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r' u :
      Completion col r') = 0 := by
    refine Eq.trans ?_ h0
    refine Eq.trans ?_ (Finset.sum_congr rfl fun t _ => (h1 t).symm)
    exact (Finset.sum_congr rfl fun u _ => TensorProduct.sum_tmul Finset.univ
      (fun t => c t * b t u) _).trans Finset.sum_comm
  have h4 := hgram ν' _ h3 s
  simp only [Finset.sum_mul] at h4
  rw [Finset.sum_comm] at h4
  simp only [hb, Finset.mul_sum, ← mul_assoc]
  exact h4

/-- **The functor of a positive crossing maps classes by the map of the crossing**, if the values
of its bimodule at the projective modules of the triples have the classes that this map gives. -/
theorem mapsClasses_positive_of_values (hD : (D : ℤ) = C.index) {n : ℕ}
    (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1))
    (hres : ∀ ν, HasUpperResolutions C Q D (labels C w r) ν)
    (hspan : ∀ ν, HasProjectiveSpan (Q := Q) C D (labels C w r) ν)
    (hsep : VectorsSeparated Q D col r)
    (hgram : GramCompatible Q D col (r ∘ ⇑(crossingPerm i)⁻¹))
    (hshift : ∀ ν, ∀ [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q (labels C w r) ν)
      (crossingBimodule C D Q (labels C w r) i ν).carrier)],
      CommutesWithShifts (tensorWith (crossingBimodule C D Q (labels C w r) i ν)))
    (hval : ∀ ν, ∀ [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q (labels C w r) ν)
      (crossingBimodule C D Q (labels C w r) i ν).carrier)],
      ∀ t : StendhalTriple (labels C w r) ν,
      ∃ b : StendhalTriple (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)) ν → QSeries,
        (∀ s, pieceSeries s ((tensorWith (crossingBimodule C D Q (labels C w r) i ν)).obj
            (projObj C Q D t)) =
          ∑ u, b u * gram C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)) s u) ∧
        ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] rtHom col (.positive r i (.nil _)) (projectiveVector col r t) :
            Completion col (r ∘ ⇑(crossingPerm i)⁻¹)) =
          ∑ u, (b u ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col (r ∘ ⇑(crossingPerm i)⁻¹) u :
            Completion col (r ∘ ⇑(crossingPerm i)⁻¹)))
    (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)))
    (hΦ : IsPositiveCrossing C D Q (labels C w r) i Φ) :
    MapsClasses Q D col (.positive r i (.nil _)) Φ := by
  classical
  choose K hK hiso using hΦ
  choose hfin hK using hK
  choose b hb hf using fun ν => @hval ν (hfin ν)
  intro X x hx
  let val : ∀ ν, StendhalTriple (labels C w r) ν → ∀ μ,
      StendhalTriple (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)) μ → QSeries := fun ν t =>
    Pi.single ν fun s => pieceSeries s ((@tensorWith _ C _ _ Q D _ _ _ _ _ _ _
      (crossingBimodule C D Q (labels C w r) i ν) (hfin ν)).obj (projObj C Q D t))
  refine isClass_baseChange_of_linear hD (rtHom col (.positive r i (.nil _))) Φ val
    (fun ν t => ⟨Pi.single ν (b ν t), (Set.finite_singleton ν).subset fun μ ⟨u, hu⟩ => ?_,
      fun μ s => ?_, ?_⟩)
    (fun X a _ ha μ s => ?_) X x hx
  · by_contra h
    exact hu (by rw [Pi.single_eq_of_ne h]; rfl)
  · rcases eq_or_ne μ ν with rfl | h
    · simp only [val, Pi.single_eq_same]
      exact hb μ t s
    · simp only [val, Pi.single_eq_of_ne h, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  · rw [hf ν t, finsum_eq_single _ ν fun μ h => ?_]
    · simp only [Pi.single_eq_same, finsum_eq_sum_of_fintype]
    · refine finsum_eq_zero_of_forall_eq_zero fun u => ?_
      rw [Pi.single_eq_of_ne h]
      exact TensorProduct.zero_tmul _ _
  · rw [finsum_eq_single _ μ fun ν h => Finset.sum_eq_zero fun t _ => by
      simp only [val, Pi.single_eq_of_ne h.symm, Pi.zero_apply, mul_zero]]
    obtain ⟨e⟩ := hiso μ
    refine (qSeries_ext (f := eulerSeries s (Φ.obj X μ)) (g := eulerSeries s ((K μ).obj (X μ)))
      fun j => eulerCoeff_congr s (e.app X) j).trans ?_
    simp only [val, Pi.single_eq_same]
    have := hfin μ
    exact @eulerSeries_derivedTensor _ _ _ C k _ Q D _ w hC hN S col _ _ r
      (r ∘ ⇑(crossingPerm i)⁻¹) _ μ μ (hres μ) (hspan μ) hsep hgram
      (tensorWith (crossingBimodule C D Q (labels C w r) i μ))
      (finiteBimoduleFunctor_additive _ _ _ _ _) _ (hshift μ) (K μ) (hK μ) _ (b μ) (hb μ)
      (hf μ) (X μ) (a μ) (fun s' => ha μ s') s

end FloerLinks.Webster
